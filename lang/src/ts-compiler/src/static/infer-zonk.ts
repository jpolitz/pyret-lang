import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError, StaticTypeError } from './errors';
import { InferContext, addValSlot } from './infer-context';
import { lookupEqualityDriverDefIdx, resolveEqualityCoreAdtIds } from './infer-expr';
import { lookupISchemaEntry } from './infer-tables';
import {
  CastSiteHintMeta,
  EMPTY_ZONK_STACKS,
  ICasesBranch,
  IExpr,
  IPolyBinder,
  ISchemaEntry,
  ITy,
  LetBinderHint,
  SessionSlotSig,
  ZonkStacks,
  deref,
  derefKey,
  iklit,
  isNonMethFieldTy,
  ityArrow,
  ityOpenRec,
  ityStr,
  mkRaiseFieldNotFoundIExpr,
  normalizeISchema,
  pickDefaultKeyName,
  pushBindersToZonkStacks,
  pushKeyToStacks,
  pushRowToStacks,
  pushTyToStacks,
  shiftIExprBvars,
  substSkolemsITy,
  unfoldRefineAll,
  wrapPolyBindersITy,
} from './infer-types';
import {
  buildAdtFunctionalUpdateIExpr,
  collectKeyBinderAvoid,
  collectRowBinderAvoid,
  formatMissingAdtFieldMsg,
  formatTypeMismatchMsg,
  joinInferTypes,
  makeInScopeKeyAllowPred,
  refreshBindersAvoidsInPlace,
  resolveOneDeferredPolyDot,
  unwrapMuExpr,
  zonkColKey,
  zonkSchema as rawZonkSchema,
  zonkTy as rawZonkTy,
} from './infer-unify';
import {
  AdtDecl,
  CasesBranchExpr,
  ColKey,
  CoreModuleUnit,
  DefEntry,
  Expr,
  FieldPolyInst,
  FixSig,
  JsAdtHookEntry,
  PolyArg,
  PrimName,
  RecordFieldExpr,
  RecordFieldTy,
  RefineDecl,
  Schema,
  SchemaEntry,
  TopDecl,
  Ty,
  ValIndex,
  colKeyLit,
  colKeyVar,
  tyArrow,
  tyBool,
  tyBot,
  tyData,
  tyForall,
  tyForallKey,
  tyForallRow,
  tyMeth,
  tyNothing,
  tyNum,
  tyOpenRec,
  tyRawArray,
  tyRecord,
  tyRef,
  tyRow,
  tySingStr,
  tyStr,
  tyTable,
  tyTop,
  tyTuple,
  tyVar,
} from './ir';
import {
  buildColValsTableFn,
  buildDynamicSelectColumnsFn,
  buildOneColTableFromListFn,
  buildReducerValsTableFn,
  buildRowColNamesFn,
  buildSanitizedColFromContentsFn,
  buildTableAllColumnsFn,
  buildTableAllRowsFn,
  buildTableColNFn,
  buildTableColNamesFn,
  buildTableExtractColFn,
  buildTableFilterByFn,
  buildTableFilterFn,
  buildTableMergeSortFn,
  buildTableReduceFn,
  buildTransformColValsFn,
} from './table-lower';
import {
  closeArrowTy,
  exitValBindersInTy,
  formatTy,
  isSubtype,
  keyApart,
  keyApartFromSchema,
  lookupRecordField,
  lookupSchemaEntry,
  noEqualsHook,
  noSurfaceMeth,
  openArrowTy,
  shiftAll,
  shiftValTy,
  substArrowParamsInTy,
  substArrowParamsInTyList,
  substKey0,
  substRow0,
  substTy0,
  substTyList,
  tyEq,
  unfoldMu,
  unfoldRefineHead,
  validMethSelfTy,
  validSelfCheck,
  wrapPolyBinders,
} from './types';

function pushValSyms(stacks: ZonkStacks, syms: readonly (number | undefined)[]): ZonkStacks {
  if (syms.length === 0) return stacks;
  return {
    ...stacks,
    valSyms: [...syms, ...(stacks.valSyms ?? [])],
  };
}

function peelCoreValArgExpr(e0: Expr): Expr {
  let cur = e0;
  for (;;) {
    if (cur.tag === 'sub' || cur.tag === 'ty-app' || cur.tag === 'key-app' || cur.tag === 'row-app') {
      cur = cur.expr;
    } else {
      return cur;
    }
  }
}

function extractCoreArgValIdx(e: Expr): ValIndex | undefined {
  const peeled = peelCoreValArgExpr(e);
  if (peeled.tag === 'bvar') {
    return { kind: 'local', idx: peeled.idx };
  }
  if (peeled.tag === 'gvar') {
    return { kind: 'global', defIdx: peeled.idx, derefTopRef: false };
  }
  if (peeled.tag === 'deref') {
    const inner = peelCoreValArgExpr(peeled.refExpr);
    if (inner.tag === 'gvar') {
      return { kind: 'global', defIdx: inner.idx, derefTopRef: true };
    }
  }
  return undefined;
}

function buildAllRefineDeclsForZonk(st: InferContext): RefineDecl[] {
  return st.refines.map((rm): RefineDecl => {
    if (rm.coreDecl !== undefined) {
      return rm.coreDecl;
    }
    const declStacks: ZonkStacks = {
      ...EMPTY_ZONK_STACKS,
      ty: rm.binders.map((b) => b.id).reverse(),
    };
    const decl: RefineDecl = {
      name: rm.name,
      ...(rm.isInlinePred ? { isInlinePred: true } : {}),
      variances: rm.variances,
      valParamTys: rm.valParams.map((vp) => rawZonkTy(vp.ty, declStacks, st)),
      baseTy: rawZonkTy(rm.baseTy, declStacks, st),
      ...(rm.hasPredicate && rm.predDefIdx >= 0 ? { predDefIdx: rm.predDefIdx } : {}),
    };
    rm.coreDecl = decl;
    return decl;
  });
}

function buildAllAdtDeclsForZonk(st: InferContext, modBaseAdts: number, fallbackLoc: Loc): AdtDecl[] {
  let ownEqIds: { readonly eqStepAdtId: number; readonly eqResAdtId: number; readonly eqModeAdtId: number } | undefined =
    undefined;
  return st.adts.map((am, adtIdx): AdtDecl => {
    const eqMeth = am.methods.get('_equals');
    if (eqMeth !== undefined) {
      if (adtIdx >= modBaseAdts) {
        if (ownEqIds === undefined) {
          ownEqIds = resolveEqualityCoreAdtIds(st, fallbackLoc);
        }
        return {
          name: am.name,
          variances: am.variances,
          variants: am.variants,
          equalsHook: {
            defIdx: eqMeth.defIdx,
            eqResAdtId: ownEqIds.eqResAdtId,
            eqModeAdtId: ownEqIds.eqModeAdtId,
          },
        };
      }
      const loadedEq = st.compiledTroveModules.get('equality');
      return {
        name: am.name,
        variances: am.variances,
        variants: am.variants,
        equalsHook: {
          defIdx: eqMeth.defIdx,
          eqResAdtId: loadedEq?.adts.get('EqualityResult') ?? 0,
          eqModeAdtId: loadedEq?.adts.get('EqualityMode') ?? 0,
        },
      };
    }
    return {
      name: am.name,
      variances: am.variances,
      variants: am.variants,
    };
  });
}

function getAllAdtDeclsForZonk(st: InferContext, fallbackLoc: Loc): readonly AdtDecl[] {
  const cached = (st as any).__activeAllAdtDecls as readonly AdtDecl[] | undefined;
  if (cached !== undefined && cached.length === st.adts.length) {
    return cached;
  }
  return buildAllAdtDeclsForZonk(st, st.adts.length, fallbackLoc);
}

const WITHIN3_PRIM_TO_DRIVER: ReadonlyMap<PrimName, string> = new Map<PrimName, string>([
  ['within3', '_sp-within3'],
  ['within-abs3', '_sp-within-abs3'],
  ['within-rel3', '_sp-within-rel3'],
  ['within-now3', '_sp-within-now3'],
  ['within-abs-now3', '_sp-within-abs-now3'],
  ['within-rel-now3', '_sp-within-rel-now3'],
]);

export function finalizeModuleUnit(st: InferContext, 
  unitName: string,
  modBaseAdts: number,
  modBaseRefines: number,
  modBaseDefs: number,
  endBodyIr: IExpr,
  endBodyTy: ITy,
  isLeaf: boolean,
  fallbackLoc: Loc
): CoreModuleUnit {
  if (!isLeaf && !(endBodyIr.tag === 'ilit' && endBodyIr.lit.tag === 'nothing')) {
    addValSlot(st, `$mod_body_${unitName}`, endBodyTy, endBodyIr, fallbackLoc);
  }
  const zonkTy = (t: ITy, s: ZonkStacks): Ty => rawZonkTy(t, s, st);

  for (let sIdx = modBaseDefs; sIdx < st.pendingDefs.length; sIdx++) {
    const slot = st.pendingDefs[sIdx];
    if (slot.slotKind === 'def' && slot.binders.length > 0) {
      refreshBindersAvoidsInPlace(st, slot.binders);
    }
  }

  const allAdtsForZonk = buildAllAdtDeclsForZonk(st, modBaseAdts, fallbackLoc);
  const unitAdts: AdtDecl[] = allAdtsForZonk.slice(modBaseAdts);
  const allRefinesForZonk = buildAllRefineDeclsForZonk(st);
  const unitRefines: RefineDecl[] = allRefinesForZonk.slice(modBaseRefines);
  const rootStacks: ZonkStacks = {
    ...EMPTY_ZONK_STACKS,
    coreRefines: allRefinesForZonk,
  };
  (st as any).__activeAllAdtDecls = allAdtsForZonk;
  try {

  for (let sIdx = modBaseDefs; sIdx < st.pendingDefs.length; sIdx++) {
    const slot = st.pendingDefs[sIdx];
    if (slot.closedTy !== undefined) continue;
    if (slot.slotKind === 'def') {
      if (slot.kind.tag === 'exact-ir') {
        slot.closedTy = slot.kind.ty;
      } else {
        const { cBinders, innerStacks } = pushBindersToZonkStacks(slot.binders, rootStacks);
        const m = slot.kind.paramTys.length;
        const pbs = slot.kind.paramBinders;
        const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
        const bodyStacks = pushValSyms(innerStacks, paramSyms);
        const cParams = slot.kind.paramTys.map((p) => closeArrowTy(m, 0, zonkTy(p, bodyStacks)));
        const cRet = closeArrowTy(m, 0, zonkTy(slot.kind.retTy, bodyStacks));
        slot.closedTy = wrapPolyBinders(cBinders, tyArrow(cParams, cRet));
      }
    } else if (slot.slotKind === 'val') {
      slot.closedTy = zonkTy(slot.ty, rootStacks);
    }
  }

  const unitDecls: TopDecl[] = [];
  let curFunGroup: DefEntry[] = [];
  const flushGroup = (): void => {
    if (curFunGroup.length > 0) {
      unitDecls.push({ tag: 'fun-group', defs: curFunGroup });
      curFunGroup = [];
    }
  };

  for (let sIdx = modBaseDefs; sIdx < st.pendingDefs.length; sIdx++) {
    const slot = st.pendingDefs[sIdx];
    if (slot.slotKind === 'def') {
      let entry: DefEntry;
      if (slot.kind.tag === 'exact-ir') {
        entry = { name: slot.name, ty: slot.kind.ty, body: slot.kind.body };
      } else {
        const { cBinders, innerStacks } = pushBindersToZonkStacks(slot.binders, rootStacks);
        const m = slot.kind.paramTys.length;
        const pbs = slot.kind.paramBinders;
        const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
        const bodyStacks = pushValSyms(innerStacks, paramSyms);
        const cParams = slot.kind.paramTys.map((p) => closeArrowTy(m, 0, zonkTy(p, bodyStacks)));
        const cRetOpen = zonkTy(slot.kind.retTy, bodyStacks);
        const cBody = zonkCheck(st, 
          slot.kind.body!,
          cRetOpen,
          bodyStacks,
          cParams.length,
          0,
          slot.kind.bodyLoc ?? slot.loc
        );
        const lamExpr: Expr = { tag: 'lam', params: cParams, body: cBody, loc: slot.loc };
        if (isLeaf && st.hasCandidateRefineCasts) {
          st.coreExprVcHints.set(lamExpr, {
            kind: 'lam-bind',
            params: slot.kind.paramTys.map((pt, pi) => ({
              name: pbs && pi < pbs.length ? pbs[pi].name : null,
              symId: pbs && pi < pbs.length ? pbs[pi].symId : undefined,
              ty: pt,
            })),
            stacks: bodyStacks,
          });
        }
        let fnExpr: Expr = lamExpr;
        for (let i = cBinders.length - 1; i >= 0; i--) {
          const cb = cBinders[i];
          if (cb.tag === 'ty') fnExpr = { tag: 'ty-lam', body: fnExpr, loc: slot.loc };
          else if (cb.tag === 'key') fnExpr = { tag: 'key-lam', avoid: cb.avoid, body: fnExpr, loc: slot.loc };
          else fnExpr = { tag: 'row-lam', avoid: cb.avoid, body: fnExpr, loc: slot.loc };
        }
        entry = {
          name: slot.name,
          ty: slot.closedTy!,
          body: fnExpr,
        };
      }
      curFunGroup.push(entry);
    } else if (slot.slotKind === 'val') {
      flushGroup();
      const cTy = slot.closedTy!;
      const cInit = zonkCheck(st, slot.val, cTy, rootStacks, 0, 0, slot.loc);
      unitDecls.push({ tag: 'val-decl', name: slot.name, ty: cTy, init: cInit });
    } else if (slot.slotKind === 'exact-val') {
      flushGroup();
      unitDecls.push({ tag: 'val-decl', name: slot.name, ty: slot.closedTy, init: slot.init });
    } else {
      throw new Error(`Unexpected imported slot inside finalizeModuleUnit for ${unitName}`);
    }
  }
  flushGroup();

  const jsAdtHooks: JsAdtHookEntry[] = [];
  for (let i = modBaseAdts; i < st.adts.length; i++) {
    const am = st.adts[i];
    const adtOffset = i - modBaseAdts;
    if (st.opts?.noPrelude !== true) {
      for (const [hk, mInfo] of am.methods.entries()) {
        if (hk !== '_equals') {
          jsAdtHooks.push({
            adtOffset,
            hook: hk,
            defOffset: mInfo.defIdx - modBaseDefs,
          });
        }
      }
      if (!am.methods.has('_chart-preview')) {
        const helperName = `_sp-chart-preview-${am.name}`;
        for (let di = modBaseDefs; di < st.pendingDefs.length; di++) {
          const ds = st.pendingDefs[di];
          if (ds.slotKind === 'def' && ds.name === helperName) {
            jsAdtHooks.push({
              adtOffset,
              hook: '_chart-preview',
              defOffset: di - modBaseDefs,
            });
            break;
          }
        }
      }
    }
  }
  const hookFields = {
    ...(jsAdtHooks.length > 0 ? { jsAdtHooks } : {}),
  };

  if (isLeaf) {
    const mainTy = zonkTy(endBodyTy, rootStacks);
    const main = zonkCheck(st, endBodyIr, mainTy, rootStacks, 0, 0, fallbackLoc);
    return {
      name: unitName,
      baseAdts: modBaseAdts,
      baseRefines: modBaseRefines,
      baseDefs: modBaseDefs,
      adts: unitAdts,
      refines: unitRefines,
      decls: unitDecls,
      main,
      mainTy,
      ...hookFields,
    };
  }
  return {
    name: unitName,
    baseAdts: modBaseAdts,
    baseRefines: modBaseRefines,
    baseDefs: modBaseDefs,
    adts: unitAdts,
    refines: unitRefines,
    decls: unitDecls,
    ...hookFields,
  };
  } finally {
    delete (st as any).__activeAllAdtDecls;
  }
}

export function extractSessionSlotSigs(st: InferContext, modBaseDefs: number): SessionSlotSig[] {
  const out: SessionSlotSig[] = [];
  for (let i = modBaseDefs; i < st.pendingDefs.length; i++) {
    const s = st.pendingDefs[i];
    out.push({
      name: s.name,
      binders: s.binders,
      closedTy: s.closedTy!,
      scheme: s.scheme,
    });
  }
  return out;
}

export function matchClosedTyVars(pat: Ty, actual: Ty, depth: number, solved: (Ty | undefined)[]): void {
  if (pat.tag === 'tvar') {
    const slot = pat.idx - depth;
    if (slot >= 0 && slot < solved.length && solved[slot] === undefined) {
      solved[slot] = actual;
    }
    return;
  }
  if (pat.tag === 'arrow' && actual.tag === 'arrow' && pat.params.length === actual.params.length) {
    for (let i = 0; i < pat.params.length; i++) {
      matchClosedTyVars(pat.params[i], actual.params[i], depth, solved);
    }
    matchClosedTyVars(pat.ret, actual.ret, depth, solved);
    return;
  }
  if (pat.tag === 'data' && actual.tag === 'data' && pat.adtId === actual.adtId && pat.args.length === actual.args.length) {
    for (let i = 0; i < pat.args.length; i++) {
      matchClosedTyVars(pat.args[i].ty, actual.args[i].ty, depth, solved);
    }
    return;
  }
  if (pat.tag === 'tuple' && actual.tag === 'tuple' && pat.elems.length === actual.elems.length) {
    for (let i = 0; i < pat.elems.length; i++) {
      matchClosedTyVars(pat.elems[i], actual.elems[i], depth, solved);
    }
    return;
  }
  if (pat.tag === 'raw-array' && actual.tag === 'raw-array') {
    matchClosedTyVars(pat.ty, actual.ty, depth, solved);
    return;
  }
  if (pat.tag === 'ref' && actual.tag === 'ref') {
    matchClosedTyVars(pat.ty, actual.ty, depth, solved);
    return;
  }
  if (pat.tag === 'forall' && actual.tag === 'forall') {
    matchClosedTyVars(pat.body, actual.body, depth + 1, solved);
    return;
  }
  if (
    pat.tag === 'refine' &&
    actual.tag === 'refine' &&
    pat.refineId === actual.refineId &&
    pat.args.length === actual.args.length
  ) {
    for (let i = 0; i < pat.args.length; i++) {
      matchClosedTyVars(pat.args[i].ty, actual.args[i].ty, depth, solved);
    }
    return;
  }
  if (pat.tag === 'refine') {
    matchClosedTyVars(pat.unfolded, actual, depth, solved);
    return;
  }
  if (actual.tag === 'refine') {
    matchClosedTyVars(pat, actual.unfolded, depth, solved);
  }
}

export function tryInstPolyRecordFields(
  expr: Expr,
  srcRec: Extract<Ty, { tag: 'record' }>,
  expected: Ty,
  loc?: Loc
): Expr | undefined {
  const uExpected = unfoldRefineHead(expected);
  let targetFields: { name: string; ty: Ty }[];
  if (uExpected.tag === 'record') {
    targetFields = uExpected.fields.map((f) => ({ name: f.name, ty: f.ty }));
  } else if (
    uExpected.tag === 'open-rec' &&
    uExpected.schema.tail.tag === 'closed' &&
    uExpected.schema.entries.every((e) => e.key.tag === 'lit')
  ) {
    targetFields = uExpected.schema.entries.map((e) => ({
      name: (e.key as Extract<ColKey, { tag: 'lit' }>).name,
      ty: e.ty,
    }));
  } else {
    return undefined;
  }

  const instMap = new Map<string, { polyArgs: PolyArg[]; params: readonly Ty[]; newFieldTy: Ty }>();
  for (const ef of targetFields) {
    const sf = srcRec.fields.find((x) => x.name === ef.name);
    if (!sf) return undefined;
    const isSrcMeth = sf.ty.tag === 'meth';
    const srcCallable = isSrcMeth ? sf.ty.fnTy : sf.ty;
    const dstCallable = ef.ty.tag === 'meth' ? ef.ty.fnTy : ef.ty;
    if (!isSrcMeth && ef.ty.tag === 'meth') return undefined;
    if (srcCallable.tag === 'forall' && dstCallable.tag !== 'forall') {
      const bodies: Ty[] = [];
      let cur: Ty = srcCallable;
      while (cur.tag === 'forall') {
        bodies.push(cur.body);
        cur = cur.body;
      }
      const k = bodies.length;
      const solved: (Ty | undefined)[] = new Array(k).fill(undefined);
      matchClosedTyVars(cur, dstCallable, 0, solved);
      const polyArgs: PolyArg[] = [];
      let instTy: Ty = srcCallable;
      for (let i = k - 1; i >= 0; i--) {
        const arg = solved[i] ?? tyBot;
        if (!noSurfaceMeth(arg)) return undefined;
        polyArgs.push({ tag: 'ty', ty: arg });
        instTy = substTy0(arg, (instTy as Extract<Ty, { tag: 'forall' }>).body);
      }
      if (instTy.tag !== 'arrow') return undefined;
      const newFieldTy: Ty = isSrcMeth ? tyMeth(sf.ty.selfTy, instTy) : instTy;
      instMap.set(ef.name, { polyArgs, params: instTy.params, newFieldTy });
    }
  }

  if (instMap.size === 0) return undefined;

  const insts: FieldPolyInst[] = [];
  const outFieldTys: RecordFieldTy[] = [];
  for (const sf of srcRec.fields) {
    const hit = instMap.get(sf.name);
    if (hit !== undefined) {
      insts.push({ name: sf.name, polyArgs: hit.polyArgs, params: hit.params });
      outFieldTys.push({ name: sf.name, ty: hit.newFieldTy });
    } else {
      outFieldTys.push(sf);
    }
  }

  const instRecTy = tyRecord(outFieldTys);
  if (!isSubtype(instRecTy, expected)) return undefined;
  const instExpr: Expr = { tag: 'inst-fields', expr, insts, loc };
  return tyEq(instRecTy, expected) ? instExpr : { tag: 'sub', expr: instExpr, ty: expected, loc };
}

export function zonkCoerce(st: InferContext, 
  expr0: Expr,
  ty0: Ty,
  expected: Ty,
  fallbackLoc?: Loc
): Expr {
  let expr = expr0;
  let ty = ty0;
  if (tyEq(ty, expected)) {
    return expr;
  }
  const loc = expr.loc ?? fallbackLoc;
  if (ty.tag === 'mu' && !isSubtype(ty, expected)) {
    const unfolded = unfoldMu(ty);
    if (isSubtype(unfolded, expected)) {
      expr = { tag: 'unfold', expr, loc };
      ty = unfolded;
      if (tyEq(ty, expected)) {
        return expr;
      }
    }
  }
  if (expected.tag === 'mu' && !isSubtype(ty, expected)) {
    const unfoldedExp = unfoldMu(expected);
    if (isSubtype(ty, unfoldedExp)) {
      const inner: Expr = tyEq(ty, unfoldedExp)
        ? expr
        : expr.tag === 'sub'
          ? { tag: 'sub', expr: expr.expr, ty: unfoldedExp, loc }
          : { tag: 'sub', expr, ty: unfoldedExp, loc };
      return { tag: 'fold', ty: expected, expr: inner, loc };
    }
  }
  if (!isSubtype(ty, expected)) {
    let polySrcExpr = expr;
    let polySrcTy = ty;
    if (polySrcTy.tag === 'mu') {
      const unf = unfoldMu(polySrcTy);
      if (unf.tag === 'record') {
        polySrcExpr = { tag: 'unfold', expr: polySrcExpr, loc };
        polySrcTy = unf;
      }
    }
    if (polySrcTy.tag === 'record') {
      const polyRecCoerced = tryInstPolyRecordFields(polySrcExpr, polySrcTy, expected, loc);
      if (polyRecCoerced !== undefined) {
        return polyRecCoerced;
      }
    }
    if (!tyEq(ty, expected) && !isSubtype(ty, expected)) {
      throw new StaticTypeError(formatTypeMismatchMsg(st, expected, ty), loc ?? dummyLoc);
    }
  }
  if (expr.tag === 'sub') {
    return { tag: 'sub', expr: expr.expr, ty: expected, loc };
  }
  return { tag: 'sub', expr, ty: expected, loc };
}

export function zonkCheck(st: InferContext, 
  ie: IExpr,
  expected: Ty,
  stacks: ZonkStacks,
  valDepth: number,
  activeTopLetCount: number,
  fallbackLoc?: Loc
): Expr {
  const { expr, ty } = zonkExpr(st, ie, stacks, valDepth, activeTopLetCount);
  return zonkCoerce(st, expr, ty, expected, fallbackLoc);
}

export function applySelfPolyBindersInZonk(
  baseExpr: Expr,
  basePolyTy: Ty,
  binders: readonly IPolyBinder[],
  stacks: ZonkStacks,
  loc?: Loc
): { expr: Expr; ty: Ty } {
  let curExpr = baseExpr;
  let curTy = basePolyTy;
  for (const b of binders) {
    if (b.kind === 'ty') {
      const pos = stacks.ty.indexOf(b.id);
      const cArg = pos >= 0 ? tyVar(pos) : tyTop;
      if (curTy.tag !== 'forall') {
        throw new StaticTypeError('Internal polymorphic self-application mismatch', loc ?? dummyLoc);
      }
      curExpr = { tag: 'ty-app', expr: curExpr, ty: cArg, loc };
      curTy = substTy0(cArg, curTy.body);
    } else if (b.kind === 'key') {
      const pos = stacks.key.indexOf(b.id);
      const cArg = pos >= 0 ? colKeyVar(pos) : colKeyLit(pickDefaultKeyName(b.id, b.avoid));
      if (curTy.tag !== 'forall-key') {
        throw new StaticTypeError('Internal key-polymorphic self-application mismatch', loc ?? dummyLoc);
      }
      curExpr = { tag: 'key-app', expr: curExpr, key: cArg, loc };
      curTy = substKey0(cArg, curTy.body);
    } else {
      const pos = stacks.row.indexOf(b.id);
      const cArg: Schema =
        pos >= 0
          ? { entries: [], tail: { tag: 'rvar', idx: pos }, ordered: false }
          : { entries: [], tail: { tag: 'closed' }, ordered: false };
      if (curTy.tag !== 'forall-row') {
        throw new StaticTypeError('Internal row-polymorphic self-application mismatch', loc ?? dummyLoc);
      }
      curExpr = { tag: 'row-app', expr: curExpr, schema: cArg, loc };
      curTy = substRow0(cArg, curTy.body);
    }
  }
  return { expr: curExpr, ty: curTy };
}

export function zonkExpr(st: InferContext, 
  ie: IExpr,
  stacks: ZonkStacks,
  valDepth: number,
  activeTopLetCount: number
): { expr: Expr; ty: Ty } {
  const zonkTy = (t: ITy, s: ZonkStacks): Ty => rawZonkTy(t, s, st);
  const zonkSchema = (sc: Parameters<typeof rawZonkSchema>[0], s: ZonkStacks): Schema => rawZonkSchema(sc, s, st);
  switch (ie.tag) {
    case 'iconst':
      return {
        expr: ie.expr,
        ty: shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.ty),
      };
    case 'ibvar': {
      if (ie.recSelfSig && ie.recSelfSig.binders.length > 0) {
        const polySelfTy = zonkTy(wrapPolyBindersITy(ie.recSelfSig.binders, ie.recSelfSig.bodyTy), stacks);
        return applySelfPolyBindersInZonk(
          { tag: 'bvar', idx: ie.idx, loc: ie.loc },
          polySelfTy,
          ie.recSelfSig.binders,
          stacks,
          ie.loc
        );
      }
      return { expr: { tag: 'bvar', idx: ie.idx, loc: ie.loc }, ty: zonkTy(ie.ty, stacks) };
    }
    case 'igvar': {
      const def = st.pendingDefs[ie.idx];
      let closedDefTy: Ty;
      if (def.closedTy !== undefined) {
        closedDefTy = def.closedTy;
      } else if (def.slotKind === 'imported') {
        closedDefTy = def.closedTy;
      } else if (def.slotKind === 'def') {
        if (def.kind.tag === 'exact-ir') {
          closedDefTy = def.kind.ty;
        } else {
          if (def.binders.length > 0) {
            refreshBindersAvoidsInPlace(st, def.binders);
          }
          const baseDefStacks: ZonkStacks = {
            ...EMPTY_ZONK_STACKS,
            coreRefines: stacks.coreRefines,
          };
          const { cBinders, innerStacks } = pushBindersToZonkStacks(def.binders, baseDefStacks);
          const m = def.kind.paramTys.length;
          const pbs = def.kind.paramBinders;
          const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
          const bodyStacks = pushValSyms(innerStacks, paramSyms);
          closedDefTy = wrapPolyBinders(
            cBinders,
            tyArrow(
              def.kind.paramTys.map((p) => closeArrowTy(m, 0, zonkTy(p, bodyStacks))),
              closeArrowTy(m, 0, zonkTy(def.kind.retTy, bodyStacks))
            )
          );
        }
        def.closedTy = closedDefTy;
      } else if (def.slotKind === 'val') {
        closedDefTy = zonkTy(def.ty, { ...EMPTY_ZONK_STACKS, coreRefines: stacks.coreRefines });
        def.closedTy = closedDefTy;
      } else {
        closedDefTy = tyRef(tyTop);
        def.closedTy = closedDefTy;
      }
      const shiftedDefTy = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, closedDefTy);
      const baseGvar: Expr = { tag: 'gvar', idx: ie.idx, loc: ie.loc };
      if (ie.capturedArity === 0 && def.binders.length > 0) {
        return applySelfPolyBindersInZonk(baseGvar, shiftedDefTy, def.binders, stacks, ie.loc);
      }
      return { expr: baseGvar, ty: shiftedDefTy };
    }
    case 'ilit':
      return {
        expr: { tag: 'lit', lit: ie.lit, loc: ie.loc },
        ty: ie.lit.tag === 'str' ? tySingStr(colKeyLit(ie.lit.val)) : ie.ty,
      };
    case 'ilam': {
      const m = ie.params.length;
      const pbs = ie.paramBinders;
      const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
      const bodyStacks = pushValSyms(stacks, paramSyms);
      const cParams = ie.params.map((p) => closeArrowTy(m, 0, zonkTy(p, bodyStacks)));
      const cRetOpen = zonkTy(ie.retTy, bodyStacks);
      const cRet = closeArrowTy(m, 0, cRetOpen);
      const cBody = zonkCheck(st, ie.body, cRetOpen, bodyStacks, valDepth + m, activeTopLetCount, ie.loc);
      const lamExpr: Expr = { tag: 'lam', params: cParams, body: cBody, loc: ie.loc };
      if (st.hasCandidateRefineCasts) {
        st.coreExprVcHints.set(lamExpr, {
          kind: 'lam-bind',
          params: ie.params.map((pt, pi) => ({
            name: pbs && pi < pbs.length ? pbs[pi].name : null,
            symId: pbs && pi < pbs.length ? pbs[pi].symId : undefined,
            ty: pt,
          })),
          stacks: bodyStacks,
        });
      }
      return {
        expr: lamExpr,
        ty: tyArrow(cParams, cRet),
      };
    }
    case 'imeth': {
      const cSelf = zonkTy(ie.selfTy, stacks);
      if (!validMethSelfTy(cSelf)) {
        throw new StaticTypeError("Invalid method 'self' type", ie.loc ?? dummyLoc);
      }
      const cFnTy = zonkTy(ie.fnTy, stacks);
      const selfStacks = pushValSyms(stacks, [undefined]);
      const cFnBody = zonkCheck(st, ie.fnBody, shiftValTy(1, cFnTy), selfStacks, valDepth + 1, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'meth-val', selfTy: cSelf, fnBody: cFnBody, loc: ie.loc },
        ty: tyMeth(cSelf, cFnTy),
      };
    }
    case 'itylam': {
      const nextStacks = pushTyToStacks(ie.paramId, stacks);
      const { expr: cBody, ty: cBodyTy } = zonkExpr(st, ie.body, nextStacks, valDepth, activeTopLetCount);
      return {
        expr: { tag: 'ty-lam', body: cBody, loc: ie.loc },
        ty: tyForall(cBodyTy),
      };
    }
    case 'ityapp': {
      const { expr: cBase, ty: cBaseTy0 } = zonkExpr(st, ie.expr, stacks, valDepth, activeTopLetCount);
      const cBaseTy = unfoldRefineHead(cBaseTy0);
      const cArg = zonkTy(ie.argTy, stacks);
      if (!noSurfaceMeth(cArg)) {
        throw new StaticTypeError('Bare method types cannot instantiate type parameters', ie.loc ?? dummyLoc);
      }
      if (cBaseTy.tag !== 'forall') {
        throw new StaticTypeError('Internal type application on non-forall type', ie.loc ?? dummyLoc);
      }
      return {
        expr: { tag: 'ty-app', expr: cBase, ty: cArg, loc: ie.loc },
        ty: substTy0(cArg, cBaseTy.body),
      };
    }
    case 'ikeylam': {
      const rawAvoid = collectKeyBinderAvoid(
        st,
        ie.paramId,
        ie.avoid,
        makeInScopeKeyAllowPred(new Set(stacks.key))
      );
      const cAvoid = rawAvoid.map((av) => zonkColKey(av, stacks.key));
      const nextStacks = pushKeyToStacks(ie.paramId, cAvoid, stacks);
      const { expr: cBody, ty: cBodyTy } = zonkExpr(st, ie.body, nextStacks, valDepth, activeTopLetCount);
      return {
        expr: { tag: 'key-lam', avoid: cAvoid, body: cBody, loc: ie.loc },
        ty: tyForallKey(cAvoid, cBodyTy),
      };
    }
    case 'ikeyapp': {
      const { expr: cBase, ty: cBaseTy0 } = zonkExpr(st, ie.expr, stacks, valDepth, activeTopLetCount);
      const cBaseTy = unfoldRefineHead(cBaseTy0);
      const cKey = zonkColKey(ie.argKey, stacks.key);
      if (cBaseTy.tag !== 'forall-key') {
        throw new StaticTypeError('Internal key application on non-forall-key type', ie.loc ?? dummyLoc);
      }
      for (const av of cBaseTy.avoid) {
        if (!keyApart(cKey, av, stacks.keyAvoids)) {
          throw new StaticTypeError(
            `Key argument ${cKey.tag === 'lit' ? `'${cKey.name}'` : `K#${cKey.idx}`} violates apartness constraint against ${av.tag === 'lit' ? `'${av.name}'` : `K#${av.idx}`}`,
            ie.loc ?? dummyLoc,
            'apartness-violation'
          );
        }
      }
      return {
        expr: { tag: 'key-app', expr: cBase, key: cKey, loc: ie.loc },
        ty: substKey0(cKey, cBaseTy.body),
      };
    }
    case 'irowlam': {
      const rawAvoid = collectRowBinderAvoid(
        st,
        ie.paramId,
        ie.avoid,
        makeInScopeKeyAllowPred(new Set(stacks.key))
      );
      const cAvoid = rawAvoid.map((av) => zonkColKey(av, stacks.key));
      const nextStacks = pushRowToStacks(ie.paramId, cAvoid, stacks);
      const { expr: cBody, ty: cBodyTy } = zonkExpr(st, ie.body, nextStacks, valDepth, activeTopLetCount);
      return {
        expr: { tag: 'row-lam', avoid: cAvoid, body: cBody, loc: ie.loc },
        ty: tyForallRow(cAvoid, cBodyTy),
      };
    }
    case 'irowapp': {
      const { expr: cBase, ty: cBaseTy0 } = zonkExpr(st, ie.expr, stacks, valDepth, activeTopLetCount);
      const cBaseTy = unfoldRefineHead(cBaseTy0);
      const cSchema: Schema = { ...zonkSchema(ie.argSchema, stacks), ordered: false };
      if (cBaseTy.tag !== 'forall-row') {
        throw new StaticTypeError('Internal row application on non-forall-row type', ie.loc ?? dummyLoc);
      }
      for (let i = 0; i < cSchema.entries.length; i++) {
        if (!noSurfaceMeth(cSchema.entries[i].ty)) {
          throw new StaticTypeError('Bare method types cannot instantiate row type parameters', ie.loc ?? dummyLoc);
        }
        for (let j = i + 1; j < cSchema.entries.length; j++) {
          if (!keyApart(cSchema.entries[i].key, cSchema.entries[j].key, stacks.keyAvoids)) {
            throw new StaticTypeError(
              'Duplicate or aliasing keys in row argument schema',
              ie.loc ?? dummyLoc,
              'apartness-violation'
            );
          }
        }
      }
      if (cSchema.tail.tag === 'slush' && !noSurfaceMeth(cSchema.tail.ty)) {
        throw new StaticTypeError('Bare method types cannot instantiate row type parameters', ie.loc ?? dummyLoc);
      }
      for (const av of cBaseTy.avoid) {
        if (!keyApartFromSchema(av, cSchema, stacks.keyAvoids, stacks.rowAvoids)) {
          throw new StaticTypeError(
            `Schema argument violates row apartness constraint for column/field ${av.tag === 'lit' ? `'${av.name}'` : `K#${av.idx}`}`,
            ie.loc ?? dummyLoc,
            'apartness-violation'
          );
        }
      }
      return {
        expr: { tag: 'row-app', expr: cBase, schema: cSchema, loc: ie.loc },
        ty: substRow0(cSchema, cBaseTy.body),
      };
    }
    case 'ifold': {
      const cMu = zonkTy(ie.muTy, stacks);
      const expectedUnfolded = unfoldMu(cMu);
      const cInner = zonkCheck(st, ie.expr, expectedUnfolded, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'fold', ty: cMu, expr: cInner, loc: ie.loc },
        ty: cMu,
      };
    }
    case 'iunfold': {
      const cMu = zonkTy(ie.muTy, stacks);
      const cInner = zonkCheck(st, ie.expr, cMu, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'unfold', expr: cInner, loc: ie.loc },
        ty: unfoldMu(cMu),
      };
    }
    case 'ituple': {
      const cElems: Expr[] = [];
      const cElemTys: Ty[] = [];
      for (const e of ie.elems) {
        const { expr: ce, ty: ct } = zonkExpr(st, e, stacks, valDepth, activeTopLetCount);
        cElems.push(ce);
        cElemTys.push(ct);
      }
      return {
        expr: { tag: 'tuple', elems: cElems, loc: ie.loc },
        ty: tyTuple(cElemTys),
      };
    }
    case 'ituple_get': {
      const cTupExpected = unfoldRefineHead(zonkTy(ie.tupTy, stacks));
      const cTup = zonkCheck(st, ie.tup, cTupExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      if (cTupExpected.tag !== 'tuple' || ie.idx < 0 || ie.idx >= cTupExpected.elems.length) {
        throw new StaticTypeError('Invalid tuple projection', ie.loc ?? dummyLoc);
      }
      return {
        expr: { tag: 'tuple-get', tup: cTup, idx: ie.idx, loc: ie.loc },
        ty: cTupExpected.elems[ie.idx],
      };
    }
    case 'irecord': {
      const cFields: RecordFieldExpr[] = [];
      const cFieldTys: RecordFieldTy[] = [];
      for (const f of ie.fields) {
        const { expr: cf, ty: cft } = zonkExpr(st, f.expr, stacks, valDepth, activeTopLetCount);
        cFields.push({ name: f.name, expr: cf });
        cFieldTys.push({ name: f.name, ty: cft });
      }
      return {
        expr: { tag: 'record', fields: cFields, loc: ie.loc },
        ty: tyRecord(cFieldTys),
      };
    }
    case 'irec_extend': {
      const cBaseExpected = unfoldRefineHead(zonkTy(ie.baseTy, stacks));
      const cBase = zonkCheck(st, ie.base, cBaseExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cUpdates: RecordFieldExpr[] = [];
      const cUpdateMap = new Map<string, Ty>();
      for (const u of ie.updates) {
        const { expr: cu, ty: cut } = zonkExpr(st, u.expr, stacks, valDepth, activeTopLetCount);
        cUpdates.push({ name: u.name, expr: cu });
        cUpdateMap.set(u.name, cut);
      }
      let synthResTy: Ty;
      if (cBaseExpected.tag === 'record') {
        const candMerged: RecordFieldTy[] = cBaseExpected.fields.map((bf) =>
          cUpdateMap.has(bf.name) ? { name: bf.name, ty: cUpdateMap.get(bf.name)! } : bf
        );
        for (const u of cUpdates) {
          if (!candMerged.some((mf) => mf.name === u.name)) {
            candMerged.push({ name: u.name, ty: cUpdateMap.get(u.name)! });
          }
        }
        const candResTy = tyRecord(candMerged);
        for (const bf of cBaseExpected.fields) {
          if (cUpdateMap.has(bf.name)) continue;
          if (bf.ty.tag === 'meth') {
            if (!validSelfCheck(candResTy, bf.ty.selfTy)) {
              throw new StaticTypeError(
                `Cannot extend object incompatibly with method '${bf.name}': extended object does not satisfy 'self' type`,
                ie.loc ?? dummyLoc
              );
            }
          }
        }
        synthResTy = candResTy;
      } else if (cBaseExpected.tag === 'open-rec') {
        const sObj: Schema = {
          entries: cBaseExpected.schema.entries,
          tail: cBaseExpected.schema.tail,
          ordered: false,
        };
        const sObjTy = tyOpenRec(sObj);
        for (let i = 0; i < ie.updates.length; i++) {
          const u = ie.updates[i];
          const declTy = lookupSchemaEntry(sObj.entries, colKeyLit(u.name));
          if (declTy === undefined) {
            throw new StaticTypeError(
              `Cannot extend undeclared field '${u.name}' on ${formatTy(cBaseExpected, st.adts)}`,
              ie.loc ?? dummyLoc
            );
          }
          const cut = cUpdateMap.get(u.name)!;
          if (noSurfaceMeth(cut)) {
            if (!tyEq(cut, declTy)) {
              cUpdates[i] = {
                name: u.name,
                expr: zonkCoerce(st, cUpdates[i].expr, cut, declTy, cUpdates[i].expr.loc ?? ie.loc),
              };
              cUpdateMap.set(u.name, declTy);
            }
          } else if (cut.tag === 'meth') {
            if (!validSelfCheck(sObjTy, cut.selfTy) || !isSubtype(cut.fnTy, declTy)) {
              throw new StaticTypeError(
                `Incompatible method override for '${u.name}' on ${formatTy(cBaseExpected, st.adts)}`,
                cUpdates[i].expr.loc ?? ie.loc ?? dummyLoc
              );
            }
          } else {
            throw new StaticTypeError('Cannot extend an open record with a bare method value', ie.loc ?? dummyLoc);
          }
        }
        synthResTy = sObjTy;
      } else {
        throw new StaticTypeError('Record extension requires a record or open-record base', ie.loc ?? dummyLoc);
      }
      return {
        expr: { tag: 'rec-extend', base: cBase, updates: cUpdates, loc: ie.loc },
        ty: synthResTy,
      };
    }
    case 'iget_field': {
      let { expr: rawRec, ty: rawRecTy } = zonkExpr(st, ie.expr, stacks, valDepth, activeTopLetCount);
      rawRecTy = unfoldRefineHead(rawRecTy);
      const cResTy = zonkTy(ie.resTy, stacks);
      if (rawRecTy.tag === 'mu') {
        rawRec = { tag: 'unfold', expr: rawRec, loc: ie.loc };
        rawRecTy = unfoldRefineHead(unfoldMu(rawRecTy));
      }
      if (rawRecTy.tag === 'record') {
        const fTy = lookupRecordField(rawRecTy.fields, ie.field);
        if (!fTy) {
          throw new StaticTypeError(`Missing field '${ie.field}'`, ie.loc ?? dummyLoc);
        }
        if (fTy.tag === 'meth') {
          if (!validSelfCheck(rawRecTy, fTy.selfTy)) {
            throw new StaticTypeError(
              `Invalid self type when projecting method '${ie.field}'`,
              ie.loc ?? dummyLoc
            );
          }
          return {
            expr: {
              tag: 'get-field',
              expr: rawRec,
              field: ie.field,
              loc: ie.loc,
            },
            ty: fTy.fnTy,
          };
        }
        return {
          expr: {
            tag: isNonMethFieldTy(fTy) ? 'get-field-direct' : 'get-field',
            expr: rawRec,
            field: ie.field,
            loc: ie.loc,
          },
          ty: fTy,
        };
      }
      if (rawRecTy.tag === 'open-rec') {
        const fTy = lookupSchemaEntry(rawRecTy.schema.entries, colKeyLit(ie.field));
        if (!fTy) {
          throw new StaticTypeError(
            `Cannot project '${ie.field}' from ${formatTy(rawRecTy, st.adts)}`,
            ie.loc ?? dummyLoc
          );
        }
        return {
          expr: {
            tag: isNonMethFieldTy(fTy) ? 'get-field-direct' : 'get-field',
            expr: rawRec,
            field: ie.field,
            loc: ie.loc,
          },
          ty: fTy,
        };
      }
      const targetOpen = tyOpenRec({
        entries: [{ key: colKeyLit(ie.field), ty: cResTy }],
        tail: { tag: 'closed' },
        ordered: false,
      });
      if (!isSubtype(rawRecTy, targetOpen)) {
        throw new StaticTypeError(
          `Cannot project '${ie.field}' from ${formatTy(rawRecTy, st.adts)}`,
          ie.loc ?? dummyLoc
        );
      }
      const coerced: Expr = tyEq(rawRecTy, targetOpen)
        ? rawRec
        : { tag: 'sub', expr: rawRec, ty: targetOpen, loc: ie.loc };
      return {
        expr: {
          tag: isNonMethFieldTy(cResTy) ? 'get-field-direct' : 'get-field',
          expr: coerced,
          field: ie.field,
          loc: ie.loc,
        },
        ty: cResTy,
      };
    }
    case 'irow_lit': {
      const cFields: RecordFieldExpr[] = [];
      const cEntries: SchemaEntry[] = [];
      for (const f of ie.fields) {
        const { expr: cf, ty: cft } = zonkExpr(st, f.expr, stacks, valDepth, activeTopLetCount);
        if (!noSurfaceMeth(cft)) {
          throw new StaticTypeError('Bare method values cannot be stored directly in table rows', ie.loc ?? dummyLoc);
        }
        cFields.push({ name: f.name, expr: cf });
        cEntries.push({ key: colKeyLit(f.name), ty: cft });
      }
      return {
        expr: { tag: 'row-lit', fields: cFields, loc: ie.loc },
        ty: tyRow({ entries: cEntries, tail: { tag: 'closed' }, ordered: false }),
      };
    }
    case 'irow_get': {
      const cColExpected = zonkTy(ie.colTy, stacks);
      const cCol = zonkCheck(st, ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cResTy = zonkTy(ie.resTy, stacks);
      if (ie.slushJoinTy !== undefined) {
        const cJoin = zonkTy(ie.slushJoinTy, stacks);
        const slushRowTy = tyRow({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        const cRow = zonkCheck(st, ie.row, slushRowTy, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'row-get', row: cRow, col: cCol, loc: ie.loc },
          ty: cJoin,
        };
      }
      const cRowExpected = zonkTy(ie.rowTy, stacks);
      const cRow = zonkCheck(st, ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'row-get', row: cRow, col: cCol, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'irow_get_opt': {
      const cRowExpected = unfoldRefineHead(zonkTy(ie.rowTy, stacks));
      const cRow = zonkCheck(st, ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const r0Stacks = pushValSyms(stacks, [undefined]);
      const cColSlotTy = ie.knownColTy !== undefined ? zonkTy(ie.knownColTy, r0Stacks) : tyStr;
      const cColInR0 = zonkCheck(st, shiftIExprBvars(st, ie.col, 1, 0), cColSlotTy, r0Stacks, valDepth + 1, activeTopLetCount, ie.loc);
      const cJoin = zonkTy(ie.elemJoinTy, stacks);
      const optMeta = st.adts[ie.optAdtId];
      const noneVarIdx = optMeta.variants.findIndex((v) => v.name === 'none');
      const someVarIdx = optMeta.variants.findIndex((v) => v.name === 'some');
      const optResTy = tyData(
        ie.optAdtId,
        optMeta.variances.map((vr) => ({ variance: vr, ty: cJoin }))
      );
      const bvarR0: Expr = { tag: 'bvar', idx: 1, loc: ie.loc };
      const bvarK0: Expr = { tag: 'bvar', idx: 0, loc: ie.loc };
      const hasColArg: Expr = tyEq(cColSlotTy, tyStr)
        ? bvarK0
        : { tag: 'sub', expr: bvarK0, ty: tyStr, loc: ie.loc };
      let rowForGet: Expr;
      if (ie.knownColTy !== undefined) {
        rowForGet = bvarR0;
      } else {
        const slushRowTy = tyRow({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        rowForGet = tyEq(cRowExpected, slushRowTy)
          ? bvarR0
          : { tag: 'sub', expr: bvarR0, ty: slushRowTy, loc: ie.loc };
      }
      const ifExpr: Expr = {
        tag: 'if',
        cond: { tag: 'row-has', row: bvarR0, col: hasColArg, loc: ie.loc },
        thenBranch: {
          tag: 'adt-ctor',
          adtId: ie.optAdtId,
          varIdx: someVarIdx,
          tyArgs: [cJoin],
          args: [{ tag: 'row-get', row: rowForGet, col: bvarK0, loc: ie.loc }],
          loc: ie.loc,
        },
        elseBranch: {
          tag: 'adt-ctor',
          adtId: ie.optAdtId,
          varIdx: noneVarIdx,
          tyArgs: [cJoin],
          allocId: 0,
          args: [],
          loc: ie.loc,
        },
        loc: ie.loc,
      };
      return {
        expr: {
          tag: 'let',
          ty: cRowExpected,
          val: cRow,
          body: {
            tag: 'let',
            ty: cColSlotTy,
            val: cColInR0,
            body: ifExpr,
            loc: ie.loc,
          },
          loc: ie.loc,
        },
        ty: optResTy,
      };
    }
    case 'itable_lit': {
      const cColTys = ie.colTys.map((t) => zonkTy(t, stacks));
      for (const ct of cColTys) {
        if (!noSurfaceMeth(ct)) {
          throw new StaticTypeError('Bare method values cannot be stored directly in table columns', ie.loc ?? dummyLoc);
        }
      }
      const cRows: Expr[][] = ie.rows.map((r) =>
        r.map((cell, cIdx) => zonkCheck(st, cell, cColTys[cIdx], stacks, valDepth, activeTopLetCount, ie.loc))
      );
      const cEntries: SchemaEntry[] = ie.cols.map((c, idx) => ({ key: colKeyLit(c), ty: cColTys[idx] }));
      return {
        expr: { tag: 'table-lit', cols: ie.cols, colTys: cColTys, rows: cRows, loc: ie.loc },
        ty: tyTable({ entries: cEntries, tail: { tag: 'closed' }, ordered: true }),
      };
    }
    case 'itable_row': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      if (
        cTblExpected.tag !== 'table' ||
        !cTblExpected.schema.ordered ||
        cTblExpected.schema.tail.tag !== 'closed'
      ) {
        throw new StaticTypeError(
          '.row(...) requires an OrderedTable with a closed static column order',
          ie.loc ?? dummyLoc,
          'unordered-table-row'
        );
      }
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const entries = cTblExpected.schema.entries;
      if (ie.args.length !== entries.length) {
        throw new StaticTypeError(
          `Expected ${entries.length} column value(s) in .row(...), got ${ie.args.length}`,
          ie.loc ?? dummyLoc,
          'row-arity-mismatch'
        );
      }
      const cArgs = ie.args.map((a, i) =>
        zonkCheck(st, a, entries[i].ty, stacks, valDepth, activeTopLetCount, ie.loc)
      );
      return {
        expr: { tag: 'table-row', tbl: cTbl, args: cArgs, loc: ie.loc },
        ty: tyRow({ ...cTblExpected.schema, ordered: false }),
      };
    }
    case 'itable_empty': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-empty', tbl: cTbl, loc: ie.loc },
        ty: cTblExpected,
      };
    }
    case 'itable_empty_from_row': {
      const cRowExpected = unfoldRefineHead(zonkTy(ie.rowTy, stacks));
      const cRow = zonkCheck(st, ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const resTy =
        cRowExpected.tag === 'row'
          ? tyTable({ ...cRowExpected.schema, ordered: false })
          : unfoldRefineHead(zonkTy(ie.resTy, stacks));
      return {
        expr: { tag: 'table-empty-from-row', row: cRow, loc: ie.loc },
        ty: resTy,
      };
    }
    case 'itable_len': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-len', tbl: cTbl, loc: ie.loc },
        ty: tyNum,
      };
    }
    case 'itable_row_n': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cIdx = zonkCheck(st, ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
      const resTy =
        cTblExpected.tag === 'table'
          ? tyRow({ ...cTblExpected.schema, ordered: false })
          : unfoldRefineHead(zonkTy(ie.resTy, stacks));
      return {
        expr: { tag: 'table-row-n', tbl: cTbl, idx: cIdx, loc: ie.loc },
        ty: resTy,
      };
    }
    case 'itable_add_row': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cRowExpected = unfoldRefineHead(zonkTy(ie.expectedRowTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cRow = zonkCheck(st, ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-add-row', tbl: cTbl, row: cRow, loc: ie.loc },
        ty: cTblExpected,
      };
    }
    case 'itable_stack': {
      const cT1Init = unfoldRefineHead(zonkTy(ie.t1Ty, stacks));
      let effTblTy = cT1Init;
      if (cT1Init.tag === 'table' && cT1Init.schema.ordered) {
        const { ty: t2RawTy } = zonkExpr(st, ie.t2, stacks, valDepth, activeTopLetCount);
        if (!isSubtype(t2RawTy, cT1Init)) {
          effTblTy = tyTable({ ...cT1Init.schema, ordered: false });
        }
      }
      const cT1 = zonkCheck(st, ie.t1, effTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
      const cT2 = zonkCheck(st, ie.t2, effTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-stack', t1: cT1, t2: cT2, loc: ie.loc },
        ty: effTblTy,
      };
    }
    case 'itable_hconcat': {
      if (ie.slushJoinTy !== undefined) {
        const cJoin = zonkTy(ie.slushJoinTy, stacks);
        const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        const cT1Ty = ie.slushKeepEntries ? unfoldRefineHead(zonkTy(ie.resTy, stacks)) : slushTblTy;
        const cT1 = zonkCheck(st, ie.t1, cT1Ty, stacks, valDepth, activeTopLetCount, ie.loc);
        const cT2 = zonkCheck(st, ie.t2, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-hconcat', t1: cT1, t2: cT2, loc: ie.loc },
          ty: cT1Ty,
        };
      }
      const cT1Expected = unfoldRefineHead(zonkTy(ie.t1Ty, stacks));
      const cT2Expected = unfoldRefineHead(zonkTy(ie.t2Ty, stacks));
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      if (cT1Expected.tag === 'table' && cT2Expected.tag === 'table') {
        for (const e2 of cT2Expected.schema.entries) {
          if (!keyApartFromSchema(e2.key, cT1Expected.schema, stacks.keyAvoids, stacks.rowAvoids)) {
            throw new StaticTypeError(
              `Duplicate or aliasing column ${e2.key.tag === 'lit' ? `'${e2.key.name}'` : `K#${e2.key.idx}`} when extending table`,
              ie.loc ?? dummyLoc,
              'apartness-violation'
            );
          }
        }
      }
      const cT1 = zonkCheck(st, ie.t1, cT1Expected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cT2 = zonkCheck(st, ie.t2, cT2Expected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-hconcat', t1: cT1, t2: cT2, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'itable_replace_col': {
      if (ie.slushJoinTy !== undefined) {
        const cJoin = zonkTy(ie.slushJoinTy, stacks);
        const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        const cTbl = zonkCheck(st, ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCol = zonkCheck(st, ie.col, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
        const cVals = zonkCheck(st, ie.valsTbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-replace-col', tbl: cTbl, col: cCol, valsTbl: cVals, loc: ie.loc },
          ty: slushTblTy,
        };
      }
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cColExpected = unfoldRefineHead(zonkTy(ie.colTy, stacks));
      const cValsExpected = unfoldRefineHead(zonkTy(ie.valsTblTy, stacks));
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cCol = zonkCheck(st, ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cVals = zonkCheck(st, ie.valsTbl, cValsExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-replace-col', tbl: cTbl, col: cCol, valsTbl: cVals, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'itable_drop': {
      if (ie.slushJoinTy !== undefined) {
        const cJoin = zonkTy(ie.slushJoinTy, stacks);
        const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        const cTbl = zonkCheck(st, ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCol = zonkCheck(st, ie.col, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-drop', tbl: cTbl, col: cCol, loc: ie.loc },
          ty: slushTblTy,
        };
      }
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cColExpected = unfoldRefineHead(zonkTy(ie.colTy, stacks));
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cCol = zonkCheck(st, ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-drop', tbl: cTbl, col: cCol, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'itable_rename': {
      if (ie.slushJoinTy !== undefined) {
        const cJoin = zonkTy(ie.slushJoinTy, stacks);
        const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
        const cTbl = zonkCheck(st, ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cOld = zonkCheck(st, ie.oldCol, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
        const cNew = zonkCheck(st, ie.newCol, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-rename', tbl: cTbl, oldCol: cOld, newCol: cNew, loc: ie.loc },
          ty: slushTblTy,
        };
      }
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cOldExpected = unfoldRefineHead(zonkTy(ie.oldColTy, stacks));
      const cNewExpected = unfoldRefineHead(zonkTy(ie.newColTy, stacks));
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      if (cTblExpected.tag === 'table' && cNewExpected.tag === 'sing-str') {
        if (!keyApartFromSchema(cNewExpected.key, cTblExpected.schema, stacks.keyAvoids, stacks.rowAvoids)) {
          throw new StaticTypeError(
            `Target column ${cNewExpected.key.tag === 'lit' ? `'${cNewExpected.key.name}'` : `K#${cNewExpected.key.idx}`} already exists or aliases in Table.rename-column`,
            ie.loc ?? dummyLoc,
            'apartness-violation'
          );
        }
      }
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cOld = zonkCheck(st, ie.oldCol, cOldExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cNew = zonkCheck(st, ie.newCol, cNewExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'table-rename', tbl: cTbl, oldCol: cOld, newCol: cNew, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'itable_select': {
      const cTblExpected = unfoldRefineHead(zonkTy(ie.tblTy, stacks));
      const cColExpected = ie.colTys.map((t) => unfoldRefineHead(zonkTy(t, stacks)));
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      for (let i = 0; i < cColExpected.length; i++) {
        const ci = cColExpected[i];
        if (ci.tag === 'sing-str') {
          for (let j = i + 1; j < cColExpected.length; j++) {
            const cj = cColExpected[j];
            if (cj.tag === 'sing-str' && !keyApart(ci.key, cj.key, stacks.keyAvoids)) {
              throw new StaticCompileError(
                'duplicate-column',
                `Duplicate or aliasing selected column ${ci.key.tag === 'lit' ? `'${ci.key.name}'` : `K#${ci.key.idx}`}`,
                ie.loc ?? dummyLoc
              );
            }
          }
        }
      }
      const cTbl = zonkCheck(st, ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
      const cCols = ie.cols.map((c, idx) =>
        zonkCheck(st, c, cColExpected[idx], stacks, valDepth, activeTopLetCount, ie.loc)
      );
      return {
        expr: { tag: 'table-select', tbl: cTbl, cols: cCols, loc: ie.loc },
        ty: cResTy,
      };
    }
    case 'itable_helper': {
      const op = ie.op;
      const cResTy = unfoldRefineHead(zonkTy(ie.resTy, stacks));
      switch (op.kind) {
        case 'row-col-names': {
          const cRowTy = unfoldRefineHead(zonkTy(op.rowTy, stacks));
          const cRow = zonkCheck(st, op.row, cRowTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildRowColNamesFn(cRowTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cRow], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-col-names': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableColNamesFn(cTblTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-all-rows': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cRowTy = unfoldRefineHead(zonkTy(op.rowTy, stacks));
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableAllRowsFn(cTblTy, cRowTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-extract-col': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cElemTy = zonkTy(op.elemTy, stacks);
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableExtractColFn(cTblTy, cColArgTy, cElemTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCol], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-col-n': {
          const cElemTy = zonkTy(op.elemTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cIdx = zonkCheck(st, op.colIdx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableColNFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cIdx], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-all-columns': {
          const cElemTy = zonkTy(op.elemTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableAllColumnsFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-filter': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cRowTy = unfoldRefineHead(zonkTy(op.rowTy, stacks));
          const unorderedRowTy =
            cTblTy.tag === 'table'
              ? tyRow({ ...cTblTy.schema, ordered: false })
              : cRowTy;
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cPred = zonkCheck(st, op.pred, tyArrow([cRowTy], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableFilterFn(cTblTy, cRowTy, unorderedRowTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cPred], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-filter-by': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cCellTy = zonkTy(op.cellTy, stacks);
          const cellTblTy =
            cColArgTy.tag === 'sing-str'
              ? cTblTy
              : tyTable({ entries: [], tail: { tag: 'slush', ty: cCellTy }, ordered: false });
          const unorderedRowTy =
            cTblTy.tag === 'table'
              ? tyRow({ ...cTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: cCellTy }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cPred = zonkCheck(st, op.pred, tyArrow([cCellTy], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableFilterByFn(cTblTy, cellTblTy, unorderedRowTy, cColArgTy, cCellTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCol, cPred], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'build-col-vals': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cRowTy = unfoldRefineHead(zonkTy(op.rowTy, stacks));
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cValTy = zonkTy(op.valTy, stacks);
          if (!noSurfaceMeth(cValTy)) {
            throw new StaticTypeError('Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
          }
          const cOneColTblTy = unfoldRefineHead(zonkTy(op.oneColTblTy, stacks));
          const oneColUnorderedRowTy =
            cOneColTblTy.tag === 'table'
              ? tyRow({ ...cOneColTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: cValTy }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cFn = zonkCheck(st, op.fn, tyArrow([cRowTy], cValTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildColValsTableFn(cTblTy, cRowTy, cColArgTy, cValTy, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCol, cFn], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'transform-col-vals': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cOldTy = zonkTy(op.oldTy, stacks);
          const cNewTy = zonkTy(op.newTy, stacks);
          if (!noSurfaceMeth(cNewTy)) {
            throw new StaticTypeError('Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
          }
          const cOneColTblTy = unfoldRefineHead(zonkTy(op.oneColTblTy, stacks));
          const oneColUnorderedRowTy =
            cOneColTblTy.tag === 'table'
              ? tyRow({ ...cOneColTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: cNewTy }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cFn = zonkCheck(st, op.fn, tyArrow([cOldTy], cNewTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTransformColValsFn(cTblTy, cColArgTy, cOldTy, cNewTy, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCol, cFn], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'one-col-from-list': {
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cValTy = zonkTy(op.valTy, stacks);
          if (!noSurfaceMeth(cValTy)) {
            throw new StaticTypeError('Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
          }
          const cOneColTblTy = unfoldRefineHead(zonkTy(op.oneColTblTy, stacks));
          const oneColUnorderedRowTy =
            cOneColTblTy.tag === 'table'
              ? tyRow({ ...cOneColTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: cValTy }, ordered: false });
          const lstExpectedTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cValTy }]);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cLst = zonkCheck(st, op.lst, lstExpectedTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildOneColTableFromListFn(cColArgTy, cValTy, op.listAdtId, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cCol, cLst], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'reducer-vals': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cSrcColArgTy = unfoldRefineHead(zonkTy(op.srcColArgTy, stacks));
          const cOutColArgTy = unfoldRefineHead(zonkTy(op.outColArgTy, stacks));
          const cInTy = zonkTy(op.inTy, stacks);
          const cAccTy = zonkTy(op.accTy, stacks);
          const cOutTy = zonkTy(op.outTy, stacks);
          if (!noSurfaceMeth(cOutTy)) {
            throw new StaticTypeError('Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
          }
          const cOneColTblTy = unfoldRefineHead(zonkTy(op.oneColTblTy, stacks));
          const oneColUnorderedRowTy =
            cOneColTblTy.tag === 'table'
              ? tyRow({ ...cOneColTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: cOutTy }, ordered: false });
          const pairTy = tyTuple([cAccTy, cOutTy]);
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cSrcCol = zonkCheck(st, op.srcCol, cSrcColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cOutCol = zonkCheck(st, op.outCol, cOutColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cOneFn = zonkCheck(st, op.oneFn, tyArrow([cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const cRedFn = zonkCheck(st, op.redFn, tyArrow([cAccTy, cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildReducerValsTableFn(
            cTblTy,
            cSrcColArgTy,
            cOutColArgTy,
            cInTy,
            cAccTy,
            cOutTy,
            cOneColTblTy,
            oneColUnorderedRowTy,
            ie.loc
          );
          return {
            expr: { tag: 'app', fn, args: [cTbl, cSrcCol, cOutCol, cOneFn, cRedFn], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-reduce': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const cColArgTy = unfoldRefineHead(zonkTy(op.colArgTy, stacks));
          const cInTy = zonkTy(op.inTy, stacks);
          const cAccTy = zonkTy(op.accTy, stacks);
          const cOutTy = zonkTy(op.outTy, stacks);
          const pairTy = tyTuple([cAccTy, cOutTy]);
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(st, op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cOneFn = zonkCheck(st, op.oneFn, tyArrow([cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const cRedFn = zonkCheck(st, op.redFn, tyArrow([cAccTy, cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableReduceFn(cTblTy, cColArgTy, cInTy, cAccTy, cOutTy, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCol, cOneFn, cRedFn], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'tbl-merge-sort': {
          const cTblTy = unfoldRefineHead(zonkTy(op.tblTy, stacks));
          const unorderedRowTy =
            cTblTy.tag === 'table'
              ? tyRow({ ...cTblTy.schema, ordered: false })
              : tyRow({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false });
          const cTbl = zonkCheck(st, op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCmp = zonkCheck(st, op.cmp, tyArrow([tyNum, tyNum], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildTableMergeSortFn(cTblTy, unorderedRowTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCmp], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'dyn-select-cols': {
          const cElemTy = zonkTy(op.elemTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
          const strListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: tyStr }]);
          const cTbl = zonkCheck(st, op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCols = zonkCheck(st, op.cols, strListTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildDynamicSelectColumnsFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
          return {
            expr: { tag: 'app', fn, args: [cTbl, cCols], loc: ie.loc },
            ty: cResTy,
          };
        }
        case 'load-col-from-contents': {
          const cCellTy = zonkTy(op.cellTy, stacks);
          const cColTy = zonkTy(op.colTy, stacks);
          if (!noSurfaceMeth(cColTy)) {
            throw new StaticTypeError('Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
          }
          const cOneColTblTy = unfoldRefineHead(zonkTy(op.oneColTblTy, stacks));
          const oneColUnorderedRowTy =
            cOneColTblTy.tag === 'table'
              ? tyRow({ ...cOneColTblTy.schema, ordered: false })
              : tyRow({ entries: [{ key: colKeyLit(op.colName), ty: cColTy }], tail: { tag: 'closed' }, ordered: false });
          const cellListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cCellTy }]);
          const rowsListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cellListTy }]);
          const sanExpected = tyArrow([cCellTy, tyStr, tyNum], cColTy);
          const cRows = zonkCheck(st, op.contents, rowsListTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cSan = zonkCheck(st, op.san, sanExpected, stacks, valDepth, activeTopLetCount, ie.loc);
          const fn = buildSanitizedColFromContentsFn(
            cCellTy,
            op.colName,
            op.colIdx,
            cColTy,
            op.listAdtId,
            cOneColTblTy,
            oneColUnorderedRowTy,
            ie.loc
          );
          return {
            expr: { tag: 'app', fn, args: [cRows, cSan], loc: ie.loc },
            ty: cResTy,
          };
        }
      }
    }
    case 'iadt_ctor': {
      const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, stacks));
      for (const ta of cTyArgs) {
        if (!noSurfaceMeth(ta)) {
          throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
        }
      }
      const vd = st.adts[ie.adtId].variants[ie.varIdx];
      const expectedFieldTys = vd.fields.map((f) => substTyList(cTyArgs, f.ty));
      const cArgs = ie.args.map((a, idx) =>
        zonkCheck(st, a, expectedFieldTys[idx], stacks, valDepth, activeTopLetCount, ie.loc)
      );
      const resTy = tyData(
        ie.adtId,
        st.adts[ie.adtId].variances.map((vr, idx) => ({ variance: vr, ty: cTyArgs[idx] }))
      );
      return {
        expr: {
          tag: 'adt-ctor',
          adtId: ie.adtId,
          varIdx: ie.varIdx,
          tyArgs: cTyArgs,
          allocId: ie.allocId,
          args: cArgs,
          loc: ie.loc,
        },
        ty: resTy,
      };
    }
    case 'icases': {
      const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, stacks));
      for (const ta of cTyArgs) {
        if (!noSurfaceMeth(ta)) {
          throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
        }
      }
      const cScrutTy = tyData(
        ie.adtId,
        st.adts[ie.adtId].variances.map((vr, idx) => ({ variance: vr, ty: cTyArgs[idx] }))
      );
      const cScrut = zonkCheck(st, ie.scrut, cScrutTy, stacks, valDepth, activeTopLetCount, ie.loc);
      const cRet = zonkTy(ie.retTy, stacks);
      const cBranches: CasesBranchExpr[] = ie.branches.map((br) => {
        const fCount = st.adts[ie.adtId].variants[br.varIdx].fields.length;
        const fbs = br.fieldBinders;
        const fieldSyms = Array.from({ length: fCount }, (_, fi) => (fbs && fi < fbs.length ? fbs[fi].symId : undefined));
        const brStacks = pushValSyms(stacks, fieldSyms);
        return {
          varIdx: br.varIdx,
          body: zonkCheck(st, br.body, shiftValTy(fCount, cRet), brStacks, valDepth + fCount, activeTopLetCount, ie.loc),
        };
      });
      const cElse = ie.elseBranch
        ? zonkCheck(st, ie.elseBranch, cRet, stacks, valDepth, activeTopLetCount, ie.loc)
        : undefined;
      const casesExpr: Expr = {
        tag: 'cases',
        adtId: ie.adtId,
        tyArgs: cTyArgs,
        retTy: cRet,
        scrut: cScrut,
        branches: cBranches,
        elseBranch: cElse,
        loc: ie.loc,
      };
      if (st.hasCandidateRefineCasts && ie.branches.some((b) => b.fieldBinders !== undefined)) {
        st.coreExprVcHints.set(casesExpr, {
          kind: 'cases-bind',
          branches: ie.branches
            .filter((b) => b.fieldBinders !== undefined)
            .map((b) => ({ varIdx: b.varIdx, fields: b.fieldBinders! })),
          stacks,
        });
      }
      return {
        expr: casesExpr,
        ty: cRet,
      };
    }
    case 'iis_adt': {
      const cArg = zonkCheck(st, ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'is-adt', adtId: ie.adtId, expr: cArg, loc: ie.loc },
        ty: tyBool,
      };
    }
    case 'iis_variant': {
      const cArg = zonkCheck(st, ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'is-variant', adtId: ie.adtId, varIdx: ie.varIdx, expr: cArg, loc: ie.loc },
        ty: tyBool,
      };
    }
    case 'ias_tag': {
      const cScrut = zonkCheck(st, ie.scrut, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
      const targetTy: Ty =
        ie.groundTag.kind === 'num'
          ? tyNum
          : ie.groundTag.kind === 'str'
            ? tyStr
            : ie.groundTag.kind === 'bool'
              ? tyBool
              : ie.groundTag.kind === 'nothing'
                ? tyNothing
                : tyData(ie.groundTag.adtId, []);
      const cElse = zonkCheck(st, ie.elseBranch, targetTy, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'as-tag', groundTag: ie.groundTag, scrut: cScrut, elseBranch: cElse, loc: ie.loc },
        ty: targetTy,
      };
    }
    case 'iletrec': {
      const k = ie.sigs.length;
      for (const s of ie.sigs) {
        if (s.binders.length > 0) {
          refreshBindersAvoidsInPlace(st, s.binders, stacks.key);
        }
      }
      const recSyms: (number | undefined)[] = ie.sigs.map((s) => s.symId);
      const recStacks = pushValSyms(stacks, recSyms);
      const outerSigZonkInfos = ie.sigs.map((s) => pushBindersToZonkStacks(s.binders, stacks));
      const recSigZonkInfos = ie.sigs.map((s) => pushBindersToZonkStacks(s.binders, recStacks));
      const cSigs: FixSig[] = ie.sigs.map((s, j) => {
        const { cBinders, innerStacks: outerInnerStacks } = outerSigZonkInfos[j];
        const m = s.params.length;
        const pbs = s.paramBinders;
        const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
        const outerBodyStacks = pushValSyms(outerInnerStacks, paramSyms);
        const allTyOnly = cBinders.every((cb) => cb.tag === 'ty');
        return {
          name: s.name,
          tyArity: allTyOnly && cBinders.length > 0 ? cBinders.length : undefined,
          binders: !allTyOnly && cBinders.length > 0 ? cBinders : undefined,
          params: s.params.map((p) => closeArrowTy(m, 0, zonkTy(p, outerBodyStacks))),
          ret: closeArrowTy(m, 0, zonkTy(s.ret, outerBodyStacks)),
        };
      });
      const recBodyStacksList: ZonkStacks[] = [];
      const cBodies: Expr[] = ie.bodies.map((b, j) => {
        const s = ie.sigs[j];
        const m = s.params.length;
        const pbs = s.paramBinders;
        const paramSyms = Array.from({ length: m }, (_, pi) => (pbs && pi < pbs.length ? pbs[pi].symId : undefined));
        const bodyStacks = pushValSyms(recSigZonkInfos[j].innerStacks, paramSyms);
        recBodyStacksList.push(bodyStacks);
        const cRetForBody = openArrowTy(m, 0, shiftValTy(k, cSigs[j].ret));
        return zonkCheck(st, 
          b,
          cRetForBody,
          bodyStacks,
          valDepth + k + m,
          activeTopLetCount,
          ie.loc
        );
      });
      const { expr: cBody, ty: cBodyTy } = zonkExpr(st, ie.body, recStacks, valDepth + k, activeTopLetCount);
      const letrecExpr: Expr = { tag: 'letrec', sigs: cSigs, bodies: cBodies, body: cBody, loc: ie.loc };
      if (st.hasCandidateRefineCasts) {
        st.coreExprVcHints.set(letrecExpr, {
          kind: 'letrec-bind',
          fnNames: ie.sigs.map((s) => s.name ?? null),
          fnSymIds: recSyms,
          paramLists: ie.sigs.map((s, j) => {
            const pbs = s.paramBinders;
            return {
              innerStacks: recBodyStacksList[j],
              params: s.params.map((pt, pi) => ({
                name: pbs && pi < pbs.length ? pbs[pi].name : null,
                symId: pbs && pi < pbs.length ? pbs[pi].symId : undefined,
                ty: pt,
              })),
            };
          }),
        });
      }
      return {
        expr: letrecExpr,
        ty: exitValBindersInTy(k, 'cov', cBodyTy),
      };
    }
    case 'iapp': {
      if (ie.rawFnTy !== undefined) {
        const cRawFn = unfoldRefineHead(zonkTy(ie.rawFnTy, stacks));
        if (cRawFn.tag === 'arrow' && cRawFn.params.length === ie.args.length) {
          const cFn = zonkCheck(st, ie.fn, cRawFn, stacks, valDepth, activeTopLetCount, ie.loc);
          const preParams = ie.fnParamTys.map((p) => zonkTy(p, stacks));
          const preArgs = ie.args.map((a, i) => ({
            expr: zonkCheck(st, a, preParams[i], stacks, valDepth, activeTopLetCount, ie.loc),
            ty: preParams[i],
          }));
          const actuals = preArgs.map((pa) => extractCoreArgValIdx(pa.expr));
          const instParams = substArrowParamsInTyList(actuals, 0, 'contra', cRawFn.params);
          const cArgs = preArgs.map((pa, i) => zonkCoerce(st, pa.expr, pa.ty, instParams[i], ie.loc));
          return {
            expr: { tag: 'app', fn: cFn, args: cArgs, loc: ie.loc },
            ty: substArrowParamsInTy(actuals, 0, 'cov', cRawFn.ret),
          };
        }
      }
      const cParams = ie.fnParamTys.map((p) => zonkTy(p, stacks));
      const cRet = zonkTy(ie.fnRetTy, stacks);
      const expectedFnTy = tyArrow(cParams, cRet);
      const cFn = zonkCheck(st, ie.fn, expectedFnTy, stacks, valDepth, activeTopLetCount, ie.loc);
      const cArgs = ie.args.map((a, i) =>
        zonkCheck(st, a, cParams[i], stacks, valDepth, activeTopLetCount, ie.loc)
      );
      const actuals = cArgs.map(extractCoreArgValIdx);
      return {
        expr: { tag: 'app', fn: cFn, args: cArgs, loc: ie.loc },
        ty: substArrowParamsInTy(actuals, 0, 'cov', cRet),
      };
    }
    case 'ieq_step': {
      const paramTys: readonly Ty[] = [tyTop, tyTop, tyBool, tyNum, tyNum];
      const cArgs = ie.args.map((a, i) =>
        zonkCheck(st, a, paramTys[i], stacks, valDepth, activeTopLetCount, ie.loc)
      );
      return {
        expr: {
          tag: 'eq-step',
          eqStepAdtId: ie.eqStepAdtId,
          eqResAdtId: ie.eqResAdtId,
          eqModeAdtId: ie.eqModeAdtId,
          args: cArgs,
          loc: ie.loc,
        },
        ty: tyData(ie.eqStepAdtId, []),
      };
    }
    case 'iprim': {
      if (
        (ie.prim === 'equal-always' ||
          ie.prim === 'not-equal-always' ||
          ie.prim === 'equal-now' ||
          ie.prim === 'roughly-equal' ||
          ie.prim === 'roughly-equal-now') &&
        ie.args.length === 2
      ) {
        const z0 = zonkExpr(st, ie.args[0], stacks, valDepth, activeTopLetCount);
        const z1 = zonkExpr(st, ie.args[1], stacks, valDepth, activeTopLetCount);
        const t0 = z0.ty;
        const t1 = z1.ty;
        const u0 = unfoldRefineHead(t0);
        const u1 = unfoldRefineHead(t1);
        if (ie.prim === 'equal-always' || ie.prim === 'not-equal-always') {
          const negate = ie.prim === 'not-equal-always';
          if (u0.tag === 'num' && u1.tag === 'num') {
            const n0: Expr = t0.tag === 'num' ? z0.expr : zonkCoerce(st, z0.expr, t0, tyNum, ie.loc);
            const n1: Expr = t1.tag === 'num' ? z1.expr : zonkCoerce(st, z1.expr, t1, tyNum, ie.loc);
            const eqE: Expr = { tag: 'prim', prim: 'num-equal', args: [n0, n1], loc: ie.loc };
            return {
              expr: negate ? { tag: 'prim', prim: 'bool-not', args: [eqE], loc: ie.loc } : eqE,
              ty: tyBool,
            };
          }
          if ((u0.tag === 'str' || u0.tag === 'sing-str') && (u1.tag === 'str' || u1.tag === 'sing-str')) {
            const s0: Expr = t0.tag === 'str' ? z0.expr : zonkCoerce(st, z0.expr, t0, tyStr, ie.loc);
            const s1: Expr = t1.tag === 'str' ? z1.expr : zonkCoerce(st, z1.expr, t1, tyStr, ie.loc);
            const eqE: Expr = { tag: 'prim', prim: 'str-equal', args: [s0, s1], loc: ie.loc };
            return {
              expr: negate ? { tag: 'prim', prim: 'bool-not', args: [eqE], loc: ie.loc } : eqE,
              ty: tyBool,
            };
          }
          if (u0.tag === 'bool' && u1.tag === 'bool') {
            const b0: Expr = t0.tag === 'bool' ? z0.expr : zonkCoerce(st, z0.expr, t0, tyBool, ie.loc);
            const b1Stacks = pushValSyms(stacks, [undefined]);
            const cRSh = zonkCheck(st, 
              shiftIExprBvars(st, ie.args[1], 1, 0),
              tyBool,
              b1Stacks,
              valDepth + 1,
              activeTopLetCount,
              ie.loc
            );
            const bvL: Expr = { tag: 'bvar', idx: 1, loc: ie.loc };
            const bvR: Expr = { tag: 'bvar', idx: 0, loc: ie.loc };
            const notR: Expr = { tag: 'prim', prim: 'bool-not', args: [bvR], loc: ie.loc };
            const cmp: Expr = negate
              ? { tag: 'if', cond: bvL, thenBranch: notR, elseBranch: bvR, loc: ie.loc }
              : { tag: 'if', cond: bvL, thenBranch: bvR, elseBranch: notR, loc: ie.loc };
            return {
              expr: {
                tag: 'let',
                ty: tyBool,
                val: b0,
                body: { tag: 'let', ty: tyBool, val: cRSh, body: cmp, loc: ie.loc },
                loc: ie.loc,
              },
              ty: tyBool,
            };
          }
          if (u0.tag === 'nothing' && u1.tag === 'nothing') {
            const ans: Expr = { tag: 'lit', lit: { tag: 'bool', val: !negate }, loc: ie.loc };
            return {
              expr: {
                tag: 'seq',
                first: z0.expr,
                second: { tag: 'seq', first: z1.expr, second: ans, loc: ie.loc },
                loc: ie.loc,
              },
              ty: tyBool,
            };
          }
        }
        const allAdts = getAllAdtDeclsForZonk(st, ie.loc ?? dummyLoc);
        const isNow = ie.prim === 'equal-now' || ie.prim === 'roughly-equal-now';
        if (
          (noEqualsHook(allAdts, isNow, t0) || noEqualsHook(allAdts, isNow, t1)) &&
          noSurfaceMeth(t0) &&
          noSurfaceMeth(t1)
        ) {
          return {
            expr: { tag: 'prim', prim: ie.prim, args: [z0.expr, z1.expr], loc: ie.loc },
            ty: tyBool,
          };
        }
        const c0 = zonkCoerce(st, z0.expr, t0, tyTop, ie.loc);
        const c1 = zonkCoerce(st, z1.expr, t1, tyTop, ie.loc);
        const driverName =
          ie.prim === 'equal-always'
            ? '_sp-eq-always'
            : ie.prim === 'not-equal-always'
              ? '_sp-not-eq-always'
              : ie.prim === 'equal-now'
                ? '_sp-eq-now'
                : ie.prim === 'roughly-equal'
                  ? '_sp-roughly-eq'
                  : '_sp-roughly-eq-now';
        const driverDefIdx = lookupEqualityDriverDefIdx(st, driverName, ie.loc ?? dummyLoc);
        return {
          expr: {
            tag: 'app',
            fn: { tag: 'gvar', idx: driverDefIdx, loc: ie.loc },
            args: [c0, c1],
            loc: ie.loc,
          },
          ty: tyBool,
        };
      }
      const withinDriverName = WITHIN3_PRIM_TO_DRIVER.get(ie.prim);
      if (withinDriverName !== undefined && ie.args.length === 3) {
        const cTol = zonkCheck(st, ie.args[0], tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
        const z1 = zonkExpr(st, ie.args[1], stacks, valDepth, activeTopLetCount);
        const z2 = zonkExpr(st, ie.args[2], stacks, valDepth, activeTopLetCount);
        const t1 = z1.ty;
        const t2 = z2.ty;
        const allAdts = getAllAdtDeclsForZonk(st, ie.loc ?? dummyLoc);
        const isNow =
          ie.prim === 'within-now3' || ie.prim === 'within-abs-now3' || ie.prim === 'within-rel-now3';
        if (
          (noEqualsHook(allAdts, isNow, t1) || noEqualsHook(allAdts, isNow, t2)) &&
          noSurfaceMeth(t1) &&
          noSurfaceMeth(t2)
        ) {
          return {
            expr: { tag: 'prim', prim: ie.prim, args: [cTol, z1.expr, z2.expr], loc: ie.loc },
            ty: tyBool,
          };
        }
        const c1 = zonkCoerce(st, z1.expr, t1, tyTop, ie.loc);
        const c2 = zonkCoerce(st, z2.expr, t2, tyTop, ie.loc);
        const driverDefIdx = lookupEqualityDriverDefIdx(st, withinDriverName, ie.loc ?? dummyLoc);
        return {
          expr: {
            tag: 'app',
            fn: { tag: 'gvar', idx: driverDefIdx, loc: ie.loc },
            args: [cTol, c1, c2],
            loc: ie.loc,
          },
          ty: tyBool,
        };
      }
      const isSpecialEqPrim = (p: PrimName): boolean =>
        p === 'equal-always' ||
        p === 'not-equal-always' ||
        p === 'equal-now' ||
        p === 'roughly-equal' ||
        p === 'roughly-equal-now';
      if (ie.args.length === 2 && ie.args[0].tag === 'iprim' && !isSpecialEqPrim(ie.args[0].prim)) {
        const frames: Extract<IExpr, { tag: 'iprim' }>[] = [];
        let cur: IExpr = ie;
        while (
          cur.tag === 'iprim' &&
          cur.args.length === 2 &&
          !isSpecialEqPrim(cur.prim)
        ) {
          frames.push(cur);
          cur = cur.args[0];
        }
        const lowest = frames[frames.length - 1];
        let accExpr = zonkCheck(
          st,
          cur,
          shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, lowest.paramTys[0]),
          stacks,
          valDepth,
          activeTopLetCount,
          lowest.loc
        );
        let accTy = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, lowest.paramTys[0]);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          const p0 = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, f.paramTys[0]);
          const p1 = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, f.paramTys[1]);
          const cLeft = i === frames.length - 1 ? accExpr : zonkCoerce(st, accExpr, accTy, p0, f.loc);
          const cRight = zonkCheck(st, f.args[1], p1, stacks, valDepth, activeTopLetCount, f.loc);
          accExpr = { tag: 'prim', prim: f.prim, args: [cLeft, cRight], loc: f.loc };
          accTy = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, f.retTy);
        }
        return { expr: accExpr, ty: accTy };
      }
      const cArgs: Expr[] = new Array(ie.args.length);
      for (let i = 0; i < ie.args.length; i++) {
        cArgs[i] = zonkCheck(
          st,
          ie.args[i],
          shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.paramTys[i]),
          stacks,
          valDepth,
          activeTopLetCount,
          ie.loc
        );
      }
      return {
        expr: { tag: 'prim', prim: ie.prim, args: cArgs, loc: ie.loc },
        ty: shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.retTy),
      };
    }
    case 'ilet':
    case 'iseq': {
      const frames: (
        | {
            kind: 'let';
            ty: Ty;
            ity: ITy;
            val: Expr;
            loc?: Loc;
            binderMeta?: LetBinderHint;
            bodyStacks: ZonkStacks;
          }
        | {
            kind: 'seq';
            first: Expr;
            loc?: Loc;
          }
      )[] = [];
      let cur: IExpr = ie;
      let curValDepth = valDepth;
      let curStacks = stacks;
      while (cur.tag === 'ilet' || cur.tag === 'iseq') {
        if (cur.tag === 'ilet') {
          const cTy = zonkTy(cur.ty, curStacks);
          const cVal = zonkCheck(st, cur.val, cTy, curStacks, curValDepth, activeTopLetCount, cur.loc);
          const nextStacks = pushValSyms(curStacks, [cur.binderMeta?.symId]);
          frames.push({
            kind: 'let',
            ty: cTy,
            ity: cur.ty,
            val: cVal,
            loc: cur.loc,
            binderMeta: cur.binderMeta,
            bodyStacks: nextStacks,
          });
          cur = cur.body;
          curValDepth++;
          curStacks = nextStacks;
        } else {
          const { expr: cFirst } = zonkExpr(st, cur.first, curStacks, curValDepth, activeTopLetCount);
          frames.push({ kind: 'seq', first: cFirst, loc: cur.loc });
          cur = cur.second;
        }
      }
      const { expr: cTail, ty: cTailTy } = zonkExpr(st, cur, curStacks, curValDepth, activeTopLetCount);
      let acc = cTail;
      let accTy = cTailTy;
      for (let i = frames.length - 1; i >= 0; i--) {
        const f = frames[i];
        if (f.kind === 'let') {
          const letExpr: Expr = {
            tag: 'let',
            ty: f.ty,
            val: f.val,
            body: acc,
            loc: f.loc,
          };
          if (st.hasCandidateRefineCasts && f.binderMeta !== undefined) {
            st.coreExprVcHints.set(letExpr, { kind: 'let-bind', meta: f.binderMeta, ty: f.ity, stacks: f.bodyStacks });
          }
          acc = letExpr;
          accTy = exitValBindersInTy(1, 'cov', accTy);
        } else {
          acc = { tag: 'seq', first: f.first, second: acc, loc: f.loc };
        }
      }
      return { expr: acc, ty: accTy };
    }
    case 'irefine_cast': {
      const cTargetTy = zonkTy(ie.targetTy, stacks);
      const cBaseTy = cTargetTy.tag === 'refine' ? cTargetTy.unfolded : zonkTy(ie.baseTy, stacks);
      const cVal = zonkCheck(st, ie.val, cBaseTy, stacks, valDepth, activeTopLetCount, ie.loc);
      const condStacks = pushValSyms(stacks, [undefined]);
      const cCond = zonkCheck(st, ie.cond, tyBool, condStacks, valDepth + 1, activeTopLetCount, ie.loc);
      const castExpr: Expr = {
        tag: 'refine-cast',
        ty: cTargetTy,
        label: ie.label,
        val: cVal,
        cond: cCond,
        loc: ie.loc,
      };
      if (st.hasCandidateRefineCasts && ie.castMeta !== undefined) {
        st.coreExprVcHints.set(castExpr, { kind: 'cast', meta: ie.castMeta, stacks });
      }
      return { expr: castExpr, ty: cTargetTy };
    }
    case 'iif': {
      const frames: {
        dir: 'else' | 'then';
        cond: Expr;
        fixedBranch: Expr;
        joinTy: Ty;
        loc?: Loc;
      }[] = [];
      let cur: IExpr = ie;
      let outerJoin: Ty | undefined = undefined;
      while (cur.tag === 'iif') {
        const cCond = zonkCheck(st, cur.cond, tyBool, stacks, valDepth, activeTopLetCount, cur.loc);
        const cJoin = zonkTy(cur.joinTy, stacks);
        if (outerJoin === undefined) outerJoin = cJoin;
        if (cur.thenBranch.tag === 'iif' && cur.elseBranch.tag !== 'iif') {
          const cElse = zonkCheck(st, cur.elseBranch, cJoin, stacks, valDepth, activeTopLetCount, cur.loc);
          frames.push({ dir: 'then', cond: cCond, fixedBranch: cElse, joinTy: cJoin, loc: cur.loc });
          cur = cur.thenBranch;
        } else {
          const cThen = zonkCheck(st, cur.thenBranch, cJoin, stacks, valDepth, activeTopLetCount, cur.loc);
          frames.push({ dir: 'else', cond: cCond, fixedBranch: cThen, joinTy: cJoin, loc: cur.loc });
          cur = cur.elseBranch;
        }
      }
      const lastJoin = frames[frames.length - 1].joinTy;
      let acc: Expr = zonkCheck(st, cur, lastJoin, stacks, valDepth, activeTopLetCount, frames[frames.length - 1].loc);
      for (let i = frames.length - 1; i >= 0; i--) {
        const f = frames[i];
        acc =
          f.dir === 'else'
            ? { tag: 'if', cond: f.cond, thenBranch: f.fixedBranch, elseBranch: acc, loc: f.loc }
            : { tag: 'if', cond: f.cond, thenBranch: acc, elseBranch: f.fixedBranch, loc: f.loc };
        if (i > 0) {
          const parentJoin = frames[i - 1].joinTy;
          if (!tyEq(f.joinTy, parentJoin)) {
            acc = { tag: 'sub', expr: acc, ty: parentJoin, loc: f.loc };
          }
        }
      }
      return { expr: acc, ty: outerJoin! };
    }
    case 'itry_catch': {
      const cRes = zonkTy(ie.resTy, stacks);
      const cBody = zonkCheck(st, ie.body, cRes, stacks, valDepth, activeTopLetCount, ie.loc);
      const cHandler = zonkCheck(st, 
        ie.handler,
        tyArrow([tyStr, tyTop], cRes),
        stacks,
        valDepth,
        activeTopLetCount,
        ie.loc
      );
      return {
        expr: { tag: 'try-catch', body: cBody, handler: cHandler, loc: ie.loc },
        ty: cRes,
      };
    }
    case 'iraise': {
      const cArg = zonkCheck(st, ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'raise', expr: cArg, loc: ie.loc },
        ty: tyBot,
      };
    }
    case 'ialloc_ref': {
      const cElem = zonkTy(ie.elemTy, stacks);
      if (!noSurfaceMeth(cElem)) {
        throw new StaticTypeError('Bare method values cannot be stored in mutable refs', ie.loc ?? dummyLoc);
      }
      const cInit = zonkCheck(st, ie.init, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'alloc-ref', ty: cElem, init: cInit, loc: ie.loc },
        ty: tyRef(cElem),
      };
    }
    case 'ialloc_uninit': {
      const cElem = zonkTy(ie.elemTy, stacks);
      if (!noSurfaceMeth(cElem)) {
        throw new StaticTypeError('Bare method values cannot be stored in uninitialized refs', ie.loc ?? dummyLoc);
      }
      return {
        expr: { tag: 'alloc-uninit', ty: cElem, ...(ie.name !== undefined ? { name: ie.name } : {}), loc: ie.loc },
        ty: tyRef(cElem),
      };
    }
    case 'ideref': {
      const cElem = zonkTy(ie.elemTy, stacks);
      const cRef = zonkCheck(st, ie.ref, tyRef(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'deref', refExpr: cRef, loc: ie.loc },
        ty: cElem,
      };
    }
    case 'iset_ref': {
      const cElem = zonkTy(ie.elemTy, stacks);
      const cRef = zonkCheck(st, ie.ref, tyRef(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
      const cVal = zonkCheck(st, ie.val, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'set-ref', refExpr: cRef, val: cVal, loc: ie.loc },
        ty: tyNothing,
      };
    }
    case 'iraw_array_lit': {
      const cElem = zonkTy(ie.elemTy, stacks);
      if (!noSurfaceMeth(cElem)) {
        throw new StaticTypeError('Bare method values cannot be stored in RawArray', ie.loc ?? dummyLoc);
      }
      const cElems = ie.elems.map((el) =>
        zonkCheck(st, el, cElem, stacks, valDepth, activeTopLetCount, ie.loc)
      );
      return {
        expr: { tag: 'raw-array-lit', elemTy: cElem, elems: cElems, loc: ie.loc },
        ty: tyRawArray(cElem),
      };
    }
    case 'iraw_array_of': {
      const cElem = zonkTy(ie.elemTy, stacks);
      if (!noSurfaceMeth(cElem)) {
        throw new StaticTypeError('Bare method values cannot be stored in RawArray', ie.loc ?? dummyLoc);
      }
      const cInit = zonkCheck(st, ie.init, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
      const cCount = zonkCheck(st, ie.count, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'raw-array-of', elemTy: cElem, init: cInit, count: cCount, loc: ie.loc },
        ty: tyRawArray(cElem),
      };
    }
    case 'iraw_array_get': {
      const cElem = zonkTy(ie.elemTy, stacks);
      const cArr = zonkCheck(st, ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
      const cIdx = zonkCheck(st, ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'raw-array-get', arr: cArr, idx: cIdx, loc: ie.loc },
        ty: cElem,
      };
    }
    case 'iraw_array_set': {
      const cElem = zonkTy(ie.elemTy, stacks);
      const cArr = zonkCheck(st, ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
      const cIdx = zonkCheck(st, ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
      const cVal = zonkCheck(st, ie.val, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'raw-array-set', arr: cArr, idx: cIdx, val: cVal, loc: ie.loc },
        ty: tyRawArray(cElem),
      };
    }
    case 'iraw_array_len': {
      const cElem = zonkTy(ie.elemTy, stacks);
      const cArr = zonkCheck(st, ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
      return {
        expr: { tag: 'raw-array-len', arr: cArr, loc: ie.loc },
        ty: tyNum,
      };
    }
    case 'iascribe': {
      const cTarget = zonkTy(ie.targetTy, stacks);
      const cExpr = zonkCheck(st, ie.expr, cTarget, stacks, valDepth, activeTopLetCount, ie.loc);
      return { expr: cExpr, ty: cTarget };
    }
    case 'ideferred_dot': {
      const dObj = unfoldRefineAll(ie.objTy);
      if (dObj.tag === 'data') {
        const meta = st.adts[dObj.adtId];
        const map = new Map<number, ITy>();
        for (let i = 0; i < meta.paramIds.length; i++) {
          map.set(meta.paramIds[i], dObj.args[i].ty);
        }
        const matchingBranches: ICasesBranch[] = [];
        let joinedFieldTy: ITy | undefined = undefined;
        for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
          const vFields = meta.variantFieldITys[vIdx];
          const fPos = vFields.findIndex((vf) => vf.name === ie.field);
          if (fPos >= 0) {
            const instFTy = substSkolemsITy(map, vFields[fPos].ty);
            joinedFieldTy = joinedFieldTy === undefined ? instFTy : joinInferTypes(st, joinedFieldTy, instFTy, ie.loc);
            matchingBranches.push({
              varIdx: vIdx,
              body: { tag: 'ibvar', idx: fPos, ty: instFTy, loc: ie.loc },
            });
          }
        }
        if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
          throw new StaticTypeError(formatMissingAdtFieldMsg(meta, ie.field), ie.loc);
        }
        const allCovered = matchingBranches.length === meta.variants.length;
        const elseBr: IExpr | undefined = allCovered
          ? undefined
          : mkRaiseFieldNotFoundIExpr(ie.field, ie.loc);
        return zonkExpr(st, 
          {
            tag: 'icases',
            adtId: dObj.adtId,
            tyArgs: dObj.args.map((a) => a.ty),
            scrutExpectedTy: dObj,
            retTy: ie.resTy,
            scrut: ie.expr,
            branches: matchingBranches,
            elseBranch: elseBr,
            loc: ie.loc,
          },
          stacks,
          valDepth,
          activeTopLetCount
        );
      }
      let isMeth = false;
      if (dObj.tag === 'record') {
        const rf = dObj.fields.find((x) => x.name === ie.field);
        if (rf && deref(rf.ty).tag === 'meth') isMeth = true;
      } else if (dObj.tag === 'open_rec') {
        const fEntry = lookupISchemaEntry(normalizeISchema(dObj.schema), iklit(ie.field));
        if (fEntry && deref(fEntry.ty).tag === 'meth') isMeth = true;
      }
      return zonkExpr(st, 
        {
          tag: 'iget_field',
          expr: ie.expr,
          recTy: dObj,
          field: ie.field,
          resTy: ie.resTy,
          eraseMeth: isMeth,
          loc: ie.loc,
        },
        stacks,
        valDepth,
        activeTopLetCount
      );
    }
    case 'ideferred_extend': {
      const dBase0 = unfoldRefineAll(ie.baseTy);
      if (dBase0.tag === 'data') {
        const lowered = buildAdtFunctionalUpdateIExpr(st, ie.base, dBase0, ie.updates, ie.loc);
        return zonkExpr(st, lowered, stacks, valDepth, activeTopLetCount);
      }
      const { ir: unwBaseIr, ty: unwBaseTy } = unwrapMuExpr(ie.base, dBase0, ie.loc);
      const dBase = deref(unwBaseTy);
      return zonkExpr(st, 
        {
          tag: 'irec_extend',
          base: unwBaseIr,
          baseTy: dBase,
          updates: ie.updates.map((u) => ({ name: u.name, expr: u.expr })),
          resTy: ie.resTy,
          loc: ie.loc,
        },
        stacks,
        valDepth,
        activeTopLetCount
      );
    }
    case 'ideferred_poly_dot': {
      resolveOneDeferredPolyDot(st, ie, true);
      return zonkExpr(st, ie.resolvedIr!, stacks, valDepth, activeTopLetCount);
    }
  }
}
