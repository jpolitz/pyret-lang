import * as A from '../ast';
import { Loc, dummyLoc } from '../srcloc';
import { lookupBuiltin, lookupBuiltinType } from './builtins';
import { StaticCompileError, StaticTypeError } from './errors';
import {
  InferContext,
  addExactDef,
  addValSlot,
  checkRefineBaseDeeplyImmutable,
  freshRUVar,
  freshSkolemId,
  freshUVar,
  getLoadedTroveWithDep,
  isUnshadowedBuiltin,
  lookupLocal,
  makeAdtITy,
  makeRefineITy,
} from './infer-context';
import { elaborateBuiltinValueInContext, inferExpr, tryResolveModuleExprChain } from './infer-expr';
import { compileTroveModule } from './infer-modules';
import {
  exprCallsListOnlyMethodOnId,
  exprHasLiteralRowLookupAndNoDynamic,
  exprUsesAsTableOnId,
  inferTypeParamKinds,
  unwrapParens,
} from './infer-prepass';
import { inferGlobalRefExpr } from './infer-tables';
import {
  AdtMeta,
  DestructOp,
  EMPTY_ZONK_STACKS,
  GlobalValRef,
  ICasesBranch,
  IExpr,
  IPolyBinder,
  IRecordField,
  IRowTail,
  ISchema,
  ISchemaEntry,
  ITy,
  IValIndex,
  LocalEntry,
  ModuleExports,
  PendingDef,
  RefineMeta,
  RefineValParam,
  ScopeEnv,
  TypeBinding,
  TypeParamBinding,
  ZonkStacks,
  abstractLocalSymsToArrowParams,
  checkValidIMethSelfTy,
  computeRefineVariances,
  deref,
  derefKey,
  iklit,
  ityArrow,
  ityBool,
  ityContainsParamValIndex,
  ityContainsRefine,
  ityData,
  ityMeth,
  ityOpenRec,
  ityRawArray,
  ityRecord,
  ityRef,
  ityRefine,
  ityRow,
  itySingStr,
  ityStr,
  ityTable,
  ityTop,
  ityTuple,
  ityUnion,
  mkRaiseFieldNotFoundIExpr,
  normalizeISchema,
  pushBindersToZonkStacks,
  stripEscapingLocalValIndices,
  substArrowParamsInITy,
  substSkolemsAll,
  tyToITy,
  unfoldRefineAll,
  wrapPolyBindersITy,
} from './infer-types';
import {
  constrainSub,
  defaultDirectionalAndGeneralize,
  finalizeBindersAvoids,
  flushDeferredPolyDots,
  formatITyForUser,
  instantiateScheme,
  requireKeyApart,
  unify,
  wrapIPolyLams,
  zonkTy,
} from './infer-unify';
import {
  AdtDecl,
  Expr,
  RecordFieldTy,
  Schema,
  Ty,
  colKeyLit,
  tyArrow,
  tyBool,
  tyData,
  tyForall,
  tyForallKey,
  tyForallRow,
  tyMeth,
  tyMu,
  tyNum,
  tyOpenRec,
  tyRawArray,
  tyRecord,
  tyRef,
  tyRefine,
  tyRow,
  tySingStr,
  tyTable,
  tyTop,
  tyTuple,
  tyUnion,
  tyVar,
} from './ir';
import { isARecordRow, isASingStr, isAValApp } from './parse';
import {
  computeAdtVariances,
  formatSurfaceTy,
  noSurfaceMeth,
  substTyList,
  wrapForall,
  wrapPolyBinders,
} from './types';

export function resolveTypeTarget(
  ann: A.Ann,
  scope: ScopeEnv
): TypeBinding | 'Union' | 'Table' | 'OrderedTable' | 'Row' | 'Ref' | 'RawArray' | undefined {
  if (A.isAName(ann)) {
    const nm = ann.id.toname();
    if (scope.typeParams.has(nm)) return undefined;
    const tb = scope.types.get(nm);
    if (tb !== undefined) return tb;
    if (nm === 'Union') return 'Union';
    if (nm === 'Table') return 'Table';
    if (nm === 'OrderedTable') return 'OrderedTable';
    if (nm === 'Row') return 'Row';
    if (nm === 'Ref') return 'Ref';
    if (nm === 'RawArray') return 'RawArray';
    return undefined;
  }
  if (A.isADot(ann)) {
    const mod = scope.modules.get(ann.obj.toname());
    if (!mod) {
      throw new StaticCompileError('bad-type-annotation', `Unknown module '${ann.obj.toname()}' in type '${ann.obj.toname()}.${ann.field}'`, ann.l);
    }
    const tb = mod.types.get(ann.field);
    if (!tb) {
      throw new StaticCompileError('bad-type-annotation', `Module '${ann.obj.toname()}' does not provide type '${ann.field}'`, ann.l);
    }
    return tb;
  }
  return undefined;
}

export function resolveSchemaAnn(st: InferContext, 
  recAnn: A.Ann,
  ordered: boolean,
  scope: ScopeEnv,
  level: number,
  ctxForPred: readonly LocalEntry[],
  allowBareAdtWildcards: boolean,
  loc: Loc
): ISchema {
  if (!A.isARecord(recAnn)) {
    throw new StaticCompileError('bad-type-annotation', 'Schema type argument must be a record/row specification { ... }', loc);
  }
  const entries: ISchemaEntry[] = [];
  const seenLits = new Set<string>();
  for (const f of recAnn.fields) {
    if (seenLits.has(f.name)) {
      throw new StaticCompileError('duplicate-column', `Duplicate column/field '${f.name}' in schema annotation`, f.l);
    }
    seenLits.add(f.name);
    const fTy = resolveAnn(st, f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards);
    entries.push({ key: iklit(f.name), ty: fTy });
  }
  let tail: IRowTail = { tag: 'closed' };
  if (isARecordRow(recAnn)) {
    for (const kf of recAnn.keyFields) {
      const knm = kf.keyVar.toname();
      const tp = scope.typeParams.get(knm);
      if (!tp || tp.kind !== 'key') {
        throw new StaticCompileError('bad-type-annotation', `Unbound or non-key type variable '${knm}' in [${knm}]`, kf.l);
      }
      const fTy = resolveAnn(st, kf.ann, scope, level, ctxForPred, false, allowBareAdtWildcards);
      entries.push({ key: { tag: 'kskolem', id: tp.id, name: tp.name }, ty: fTy });
    }
    if (recAnn.rowTail !== undefined) {
      if (ordered) {
        throw new StaticCompileError('bad-type-annotation', 'OrderedTable schema must be closed (cannot have a row tail)', recAnn.l);
      }
      if (recAnn.rowTail.kind === 'slush') {
        const slushTy = recAnn.rowTail.ty
          ? resolveAnn(st, recAnn.rowTail.ty, scope, level, ctxForPred, false, allowBareAdtWildcards)
          : ityTop;
        tail = { tag: 'slush', ty: slushTy };
      } else {
        const rAnn = recAnn.rowTail.ann;
        if (!A.isAName(rAnn) && !A.isATypeVar(rAnn)) {
          throw new StaticCompileError('bad-type-annotation', 'Row tail variable after | must be a row type parameter', A.annLoc(rAnn));
        }
        const rnm = rAnn.id.toname();
        const tp = scope.typeParams.get(rnm);
        if (!tp || tp.kind !== 'row') {
          throw new StaticCompileError('bad-type-annotation', `Unbound or non-row type variable '${rnm}' after |`, rAnn.l);
        }
        tail = { tag: 'rskolem', id: tp.id, name: tp.name };
      }
    }
  }

  for (let i = 0; i < entries.length; i++) {
    for (let j = i + 1; j < entries.length; j++) {
      requireKeyApart(st, entries[i].key, entries[j].key, recAnn.l);
    }
    if (tail.tag === 'rskolem') {
      st.rowAvoidConstraints.push({ rowId: tail.id, key: entries[i].key, loc: recAnn.l });
    }
  }

  return { entries, tail, ordered };
}

export function resolveTypeParamRef(tp: TypeParamBinding, loc: Loc): ITy {
  if (tp.kind === 'ty') return { tag: 'skolem', id: tp.id, name: tp.name };
  if (tp.kind === 'key') return itySingStr({ tag: 'kskolem', id: tp.id, name: tp.name });
  throw new StaticCompileError(
    'bad-type-annotation',
    `Row variable '${tp.name}' can only appear in a schema tail '| ${tp.name}'`,
    loc
  );
}

function resolveValArgToIndex(
  st: InferContext,
  valAst0: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy: ITy
): IValIndex {
  const valAst = unwrapParens(valAst0);
  if (A.isSId(valAst) && !A.isSUnderscore(valAst.id)) {
    const nm = valAst.id.toname();
    const locHit = lookupLocal(nm, ctx);
    if (locHit !== undefined) {
      if (locHit.refKind === 'var') {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement value argument '${nm}' cannot be a mutable 'var' binding`,
          valAst.l
        );
      }
      if (locHit.refKind === 'forward') {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement value argument '${nm}' cannot be a forward 'rec' binding`,
          valAst.l
        );
      }
      const entry = ctx[locHit.idx];
      if (entry.symId === undefined) {
        entry.symId = freshSkolemId(st);
      }
      const { ty: actualTy } = instantiateScheme(st, locHit.scheme, level, undefined, valAst.l);
      constrainSub(st, actualTy, expectedTy, valAst.l);
      return {
        kind: 'local',
        symId: entry.symId,
        level: entry.bindLevel ?? level,
        label: nm,
      };
    }
    const gRef = scope.values.get(nm);
    if (gRef !== undefined) {
      if (gRef.kind === 'internal-prim') {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Internal primitive '${nm}' cannot be used as a refinement value argument`,
          valAst.l
        );
      }
      if (gRef.kind === 'topref' && gRef.mutable) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement value argument '${nm}' cannot be a mutable 'var' binding`,
          valAst.l
        );
      }
      const { ty: actualTy } = inferGlobalRefExpr(st, gRef, level, valAst.l);
      constrainSub(st, actualTy, expectedTy, valAst.l);
      return {
        kind: 'global',
        defIdx: gRef.defIdx,
        derefTopRef: gRef.kind === 'topref',
        label: nm,
      };
    }
    const bEntry = lookupBuiltin(nm, st.contextName);
    if (bEntry !== undefined) {
      const elab = elaborateBuiltinValueInContext(st, bEntry, valAst.l);
      constrainSub(st, elab.ty, expectedTy, valAst.l);
      if (elab.iexpr.tag === 'igvar' && elab.iexpr.capturedArity === 0) {
        return {
          kind: 'global',
          defIdx: elab.iexpr.idx,
          derefTopRef: false,
          label: nm,
        };
      }
      const slotIdx = addValSlot(st, `$refine_bval_${nm}_${st.pendingDefs.length}`, elab.ty, elab.iexpr, valAst.l);
      return {
        kind: 'global',
        defIdx: slotIdx,
        derefTopRef: false,
        label: nm,
      };
    }
    throw new StaticTypeError(`Unbound identifier '${nm}' in refinement type argument`, valAst.l);
  }
  if (A.isSDot(valAst)) {
    const modChain = tryResolveModuleExprChain(valAst.obj, ctx, scope);
    if (modChain !== undefined) {
      const gRef = modChain.mod.values.get(valAst.field);
      if (!gRef) {
        throw new StaticTypeError(
          `Module '${modChain.modName}' does not provide value '${valAst.field}'`,
          valAst.l
        );
      }
      if (gRef.kind === 'internal-prim') {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Internal primitive '${valAst.field}' cannot be used as a refinement value argument`,
          valAst.l
        );
      }
      if (gRef.kind === 'topref' && gRef.mutable) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement value argument '${modChain.modName}.${valAst.field}' cannot be a mutable 'var' binding`,
          valAst.l
        );
      }
      const { ty: actualTy } = inferGlobalRefExpr(st, gRef, level, valAst.l);
      constrainSub(st, actualTy, expectedTy, valAst.l);
      return {
        kind: 'global',
        defIdx: gRef.defIdx,
        derefTopRef: gRef.kind === 'topref',
        label: `${modChain.modName}.${valAst.field}`,
      };
    }
  }
  throw new StaticCompileError(
    'bad-type-annotation',
    'Refinement value argument must be an immutable variable or module-qualified identifier',
    valAst.l
  );
}

function instantiateRefineType(
  st: InferContext,
  refineId: number,
  explicitTyArgs: readonly ITy[] | undefined,
  explicitValAsts: readonly A.Expr[] | undefined,
  allowWildcards: boolean,
  scope: ScopeEnv,
  level: number,
  ctxForPred: readonly LocalEntry[],
  loc: Loc
): ITy {
  const rm = st.refines[refineId];
  if (rm.valParams.length > 0 && explicitValAsts === undefined) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Refinement type '${rm.name}' expects ${rm.valParams.length} value argument(s), e.g. ${rm.name}(${rm.valParams.map((p) => p.name).join(', ')})`,
      loc
    );
  }
  if (rm.valParams.length === 0 && explicitValAsts !== undefined) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Type '${rm.name}' does not take value arguments`,
      loc
    );
  }
  if (explicitValAsts !== undefined && explicitValAsts.length !== rm.valParams.length) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Refinement type '${rm.name}' expects ${rm.valParams.length} value argument(s), got ${explicitValAsts.length}`,
      loc
    );
  }
  let argTys: readonly ITy[];
  if (explicitTyArgs !== undefined) {
    if (explicitTyArgs.length !== rm.binders.length) {
      throw new StaticCompileError(
        'bad-type-annotation',
        `Type '${rm.name}' expects ${rm.binders.length} type argument(s), got ${explicitTyArgs.length}`,
        loc
      );
    }
    argTys = explicitTyArgs;
  } else if (rm.binders.length === 0) {
    argTys = [];
  } else if (rm.valParams.length > 0 || allowWildcards) {
    argTys = rm.binders.map(() => freshUVar(st, level));
  } else {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Type '${rm.name}' expects ${rm.binders.length} type argument(s)`,
      loc
    );
  }

  const tyMap = new Map<number, ITy>();
  for (let i = 0; i < rm.binders.length; i++) {
    if (rm.binders[i].kind === 'ty') {
      tyMap.set(rm.binders[i].id, argTys[i]);
    }
  }
  const substMaps = { ty: tyMap, key: new Map(), row: new Map() };
  const valArgs: IValIndex[] = [];
  if (explicitValAsts !== undefined) {
    for (let j = 0; j < explicitValAsts.length; j++) {
      let expVpTy = tyMap.size > 0 ? substSkolemsAll(substMaps, rm.valParams[j].ty) : rm.valParams[j].ty;
      if (valArgs.length > 0 && ityContainsParamValIndex(expVpTy, 0)) {
        expVpTy = substArrowParamsInITy(expVpTy, valArgs, 0);
      }
      valArgs.push(resolveValArgToIndex(st, explicitValAsts[j], ctxForPred, scope, level, expVpTy));
    }
  }
  if (!allowWildcards && explicitTyArgs === undefined && argTys.some((a) => deref(a).tag === 'uvar')) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Type '${rm.name}' expects ${rm.binders.length} explicit type argument(s) in this position`,
      loc
    );
  }
  return makeRefineITy(st, refineId, argTys, valArgs);
}

function serializeCanonITyKey(
  t0: ITy,
  skolemPos: ReadonlyMap<number, number>,
  uvarPos: ReadonlyMap<number, number>,
  seenMu = new Set<number>()
): string {
  const d = deref(t0);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return d.tag;
    case 'sing_str': {
      const k = derefKey(d.key);
      return k.tag === 'klit' ? `s:${JSON.stringify(k.name)}` : `ks:${k.tag}`;
    }
    case 'skolem': {
      const p = skolemPos.get(d.id);
      return p !== undefined ? `$P${p}` : `sk:${d.id}`;
    }
    case 'uvar': {
      const p = uvarPos.get(d.id);
      return p !== undefined ? `$P${p}` : `uv:${d.id}`;
    }
    case 'dbvar':
      return `db:${d.idx}`;
    case 'arrow':
      return `(${d.params.map((p) => serializeCanonITyKey(p, skolemPos, uvarPos, seenMu)).join(',')}->${serializeCanonITyKey(d.ret, skolemPos, uvarPos, seenMu)})`;
    case 'meth':
      return `meth(${serializeCanonITyKey(d.selfTy, skolemPos, uvarPos, seenMu)},${serializeCanonITyKey(d.fnTy, skolemPos, uvarPos, seenMu)})`;
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
    case 'mu_db':
      return `${d.tag}(${serializeCanonITyKey(d.body, skolemPos, uvarPos, seenMu)})`;
    case 'imu_obj':
      if (seenMu.has(d.paramId)) return `mu_ref:${d.paramId}`;
      seenMu.add(d.paramId);
      return `imu(${d.fields.map((f) => `${f.name}:${serializeCanonITyKey(f.ty, skolemPos, uvarPos, seenMu)}`).join(',')})`;
    case 'tuple':
      return `tup(${d.elems.map((e) => serializeCanonITyKey(e, skolemPos, uvarPos, seenMu)).join(';')})`;
    case 'record':
      return `rec(${d.fields.map((f) => `${f.name}:${serializeCanonITyKey(f.ty, skolemPos, uvarPos, seenMu)}`).join(',')})`;
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const ents = s.entries
        .map((e) => {
          const k = derefKey(e.key);
          const ks = k.tag === 'klit' ? k.name : `${k.tag}`;
          return `${ks}:${serializeCanonITyKey(e.ty, skolemPos, uvarPos, seenMu)}`;
        })
        .sort()
        .join(',');
      const tl =
        s.tail.tag === 'closed'
          ? 'closed'
          : s.tail.tag === 'slush'
            ? `slush:${serializeCanonITyKey(s.tail.ty, skolemPos, uvarPos, seenMu)}`
            : s.tail.tag;
      return `${d.tag}[${s.ordered ? 'ord' : 'unord'}](${ents}|${tl})`;
    }
    case 'ref':
    case 'raw_array':
      return `${d.tag}(${serializeCanonITyKey(d.ty, skolemPos, uvarPos, seenMu)})`;
    case 'data':
      return `adt:${d.adtId}<${d.args.map((a) => serializeCanonITyKey(a.ty, skolemPos, uvarPos, seenMu)).join(',')}>`;
    case 'refine': {
      const vaKey = d.valArgs
        .map((va) =>
          va.kind === 'global'
            ? `g:${va.defIdx}:${va.derefTopRef ? 1 : 0}`
            : va.kind === 'local'
              ? `l:${va.symId}`
              : `p:${va.arrowDepth}:${va.paramIdx}`
        )
        .join(',');
      return `rf:${d.refineId}<${d.args.map((a) => serializeCanonITyKey(a.ty, skolemPos, uvarPos, seenMu)).join(',')}>(${vaKey})`;
    }
    case 'union':
      return `union(${serializeCanonITyKey(d.left, skolemPos, uvarPos, seenMu)},${serializeCanonITyKey(d.right, skolemPos, uvarPos, seenMu)})`;
  }
}

function internInlinePredAnn(
  st: InferContext,
  base: ITy,
  predExp: A.Expr,
  scope: ScopeEnv,
  level: number,
  ctxForPred: readonly LocalEntry[],
  loc: Loc
): ITy {
  const { ty: predTy } = inferExpr(st, predExp, ctxForPred, scope, level, ityArrow([base], ityBool));
  constrainSub(st, predTy, ityArrow([base], ityBool), loc);

  const inScopeTyIds = new Set<number>();
  for (const tp of scope.typeParams.values()) {
    if (tp.kind === 'ty') inScopeTyIds.add(tp.id);
  }

  const skolemPos = new Map<number, number>();
  const uvarPos = new Map<number, number>();
  const extractedArgs: ITy[] = [];
  const extractedNames: string[] = [];

  const collectFreePoly = (t0: ITy, seenMu = new Set<number>()): void => {
    const d = deref(t0);
    switch (d.tag) {
      case 'skolem':
        if (inScopeTyIds.has(d.id) && !skolemPos.has(d.id)) {
          skolemPos.set(d.id, extractedArgs.length);
          extractedArgs.push(d);
          extractedNames.push(d.name);
        }
        return;
      case 'uvar':
        if (d.generalizedParamId === undefined && !uvarPos.has(d.id)) {
          uvarPos.set(d.id, extractedArgs.length);
          extractedArgs.push(d);
          extractedNames.push(`T${extractedArgs.length}`);
        }
        return;
      case 'arrow':
        for (const p of d.params) collectFreePoly(p, seenMu);
        collectFreePoly(d.ret, seenMu);
        return;
      case 'meth':
        collectFreePoly(d.selfTy, seenMu);
        collectFreePoly(d.fnTy, seenMu);
        return;
      case 'forall_skolem':
      case 'forall_db':
      case 'forall_key_skolem':
      case 'forall_key_db':
      case 'forall_row_skolem':
      case 'forall_row_db':
      case 'mu_db':
        collectFreePoly(d.body, seenMu);
        return;
      case 'imu_obj':
        if (seenMu.has(d.paramId)) return;
        seenMu.add(d.paramId);
        for (const f of d.fields) collectFreePoly(f.ty, seenMu);
        return;
      case 'tuple':
        for (const e of d.elems) collectFreePoly(e, seenMu);
        return;
      case 'record':
        for (const f of d.fields) collectFreePoly(f.ty, seenMu);
        return;
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        for (const e of s.entries) collectFreePoly(e.ty, seenMu);
        if (s.tail.tag === 'slush') collectFreePoly(s.tail.ty, seenMu);
        return;
      }
      case 'ref':
      case 'raw_array':
        collectFreePoly(d.ty, seenMu);
        return;
      case 'data':
      case 'refine':
        for (const a of d.args) collectFreePoly(a.ty, seenMu);
        return;
      case 'union':
        collectFreePoly(d.left, seenMu);
        collectFreePoly(d.right, seenMu);
        return;
      default:
        return;
    }
  };
  collectFreePoly(base);

  const replaceWithCanonSkolems = (
    t0: ITy,
    canonSkolems: readonly ITy[],
    seenMu = new Map<number, Extract<ITy, { tag: 'imu_obj' }>>()
  ): ITy => {
    const d = deref(t0);
    switch (d.tag) {
      case 'skolem': {
        const p = skolemPos.get(d.id);
        return p !== undefined ? canonSkolems[p] : d;
      }
      case 'uvar': {
        const p = uvarPos.get(d.id);
        return p !== undefined ? canonSkolems[p] : d;
      }
      case 'arrow':
        return ityArrow(
          d.params.map((p) => replaceWithCanonSkolems(p, canonSkolems, seenMu)),
          replaceWithCanonSkolems(d.ret, canonSkolems, seenMu)
        );
      case 'meth':
        return ityMeth(
          replaceWithCanonSkolems(d.selfTy, canonSkolems, seenMu),
          replaceWithCanonSkolems(d.fnTy, canonSkolems, seenMu)
        );
      case 'tuple':
        return ityTuple(d.elems.map((e) => replaceWithCanonSkolems(e, canonSkolems, seenMu)));
      case 'record':
        return ityRecord(
          d.fields.map((f) => ({ name: f.name, ty: replaceWithCanonSkolems(f.ty, canonSkolems, seenMu) }))
        );
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        const entries = s.entries.map((e) => ({
          key: e.key,
          ty: replaceWithCanonSkolems(e.ty, canonSkolems, seenMu),
        }));
        const tail: IRowTail =
          s.tail.tag === 'slush'
            ? { tag: 'slush', ty: replaceWithCanonSkolems(s.tail.ty, canonSkolems, seenMu) }
            : s.tail;
        const ns: ISchema = { entries, tail, ordered: s.ordered };
        return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
      }
      case 'ref':
        return ityRef(replaceWithCanonSkolems(d.ty, canonSkolems, seenMu));
      case 'raw_array':
        return ityRawArray(replaceWithCanonSkolems(d.ty, canonSkolems, seenMu));
      case 'data':
        return ityData(
          d.adtId,
          d.args.map((a) => ({ variance: a.variance, ty: replaceWithCanonSkolems(a.ty, canonSkolems, seenMu) }))
        );
      case 'refine':
        return ityRefine(
          d.refineId,
          d.args.map((a) => ({ variance: a.variance, ty: replaceWithCanonSkolems(a.ty, canonSkolems, seenMu) })),
          d.valArgs,
          replaceWithCanonSkolems(d.unfolded, canonSkolems, seenMu)
        );
      case 'union':
        return ityUnion(
          replaceWithCanonSkolems(d.left, canonSkolems, seenMu),
          replaceWithCanonSkolems(d.right, canonSkolems, seenMu)
        );
      default:
        return d;
    }
  };

  checkRefineBaseDeeplyImmutable(st, base, inScopeTyIds, loc);

  const uExp = unwrapParens(predExp);
  let predKey: string;
  let predLabel: string;
  let localValArg: IValIndex | undefined = undefined;
  let globalPredRef: GlobalValRef | undefined = undefined;
  let builtinPredName: string | undefined = undefined;

  if (A.isSId(uExp) && !A.isSUnderscore(uExp.id)) {
    const nm = uExp.id.toname();
    predLabel = nm;
    const locHit = lookupLocal(nm, ctxForPred);
    if (locHit !== undefined) {
      if (locHit.refKind !== undefined) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement predicate '${nm}' cannot be a mutable 'var' or forward 'rec' binding`,
          predExp.l
        );
      }
      const entry = ctxForPred[locHit.idx];
      if (entry.symId === undefined) {
        entry.symId = freshSkolemId(st);
      }
      predKey = 'local-fn';
      localValArg = {
        kind: 'local',
        symId: entry.symId,
        level: entry.bindLevel ?? level,
        label: nm,
      };
    } else {
      const gRef = scope.values.get(nm);
      if (gRef !== undefined) {
        if (gRef.kind === 'internal-prim') {
          throw new StaticCompileError(
            'bad-type-annotation',
            `Internal primitive '${nm}' cannot be used in %(...)`,
            predExp.l
          );
        }
        if (gRef.kind === 'topref' && gRef.mutable) {
          throw new StaticCompileError(
            'bad-type-annotation',
            `Refinement predicate '${nm}' cannot be a mutable 'var' binding`,
            predExp.l
          );
        }
        predKey = `gdef:${gRef.defIdx}:${gRef.kind === 'topref' ? 1 : 0}`;
        globalPredRef = gRef;
      } else {
        const bHit = isUnshadowedBuiltin(st, nm, ctxForPred, scope);
        if (bHit === undefined) {
          throw new StaticCompileError('bad-type-annotation', `Unbound predicate '${nm}'`, predExp.l);
        }
        predKey = `builtin:${nm}`;
        builtinPredName = nm;
      }
    }
  } else if (A.isSDot(uExp)) {
    const modChain = tryResolveModuleExprChain(uExp.obj, ctxForPred, scope);
    const gRef = modChain?.mod.values.get(uExp.field);
    if (!modChain || !gRef) {
      throw new StaticCompileError(
        'bad-type-annotation',
        'Inline %(...) predicate must be an immutable function or module-qualified identifier',
        predExp.l
      );
    }
    if (gRef.kind === 'internal-prim' || (gRef.kind === 'topref' && gRef.mutable)) {
      throw new StaticCompileError(
        'bad-type-annotation',
        `Refinement predicate '${modChain.modName}.${uExp.field}' must be an immutable function`,
        predExp.l
      );
    }
    predLabel = `${modChain.modName}.${uExp.field}`;
    predKey = `gdef:${gRef.defIdx}:${gRef.kind === 'topref' ? 1 : 0}`;
    globalPredRef = gRef;
  } else {
    throw new StaticCompileError(
      'bad-type-annotation',
      'Inline %(...) predicate must be an immutable function identifier',
      predExp.l
    );
  }

  const capturedSymToIdx = new Map<number, number>();
  const capturedValArgs: IValIndex[] = [];
  const capturedRawValParams: { readonly name: string; readonly symId: number; readonly ty: ITy }[] = [];
  const collectFreeLocalVals = (t0: ITy, seenMu = new Set<number>()): void => {
    const d = deref(t0);
    switch (d.tag) {
      case 'refine':
        for (const a of d.args) collectFreeLocalVals(a.ty, seenMu);
        for (const va of d.valArgs) {
          if (va.kind === 'local' && !capturedSymToIdx.has(va.symId)) {
            const entry = ctxForPred.find((ce) => ce.symId === va.symId);
            if (entry === undefined) continue;
            collectFreeLocalVals(entry.scheme.bodyTy, seenMu);
            if (!capturedSymToIdx.has(va.symId)) {
              const idx = capturedValArgs.length;
              capturedSymToIdx.set(va.symId, idx);
              capturedValArgs.push(va);
              capturedRawValParams.push({
                name: va.label,
                symId: va.symId,
                ty: entry.scheme.bodyTy,
              });
            }
          }
        }
        collectFreeLocalVals(d.unfolded, seenMu);
        return;
      case 'arrow':
        for (const p of d.params) collectFreeLocalVals(p, seenMu);
        collectFreeLocalVals(d.ret, seenMu);
        return;
      case 'meth':
        collectFreeLocalVals(d.selfTy, seenMu);
        collectFreeLocalVals(d.fnTy, seenMu);
        return;
      case 'forall_skolem':
      case 'forall_db':
      case 'forall_key_skolem':
      case 'forall_key_db':
      case 'forall_row_skolem':
      case 'forall_row_db':
      case 'mu_db':
        collectFreeLocalVals(d.body, seenMu);
        return;
      case 'imu_obj':
        if (seenMu.has(d.paramId)) return;
        seenMu.add(d.paramId);
        for (const f of d.fields) collectFreeLocalVals(f.ty, seenMu);
        return;
      case 'tuple':
        for (const e of d.elems) collectFreeLocalVals(e, seenMu);
        return;
      case 'record':
        for (const f of d.fields) collectFreeLocalVals(f.ty, seenMu);
        return;
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        for (const e of s.entries) collectFreeLocalVals(e.ty, seenMu);
        if (s.tail.tag === 'slush') collectFreeLocalVals(s.tail.ty, seenMu);
        return;
      }
      case 'ref':
      case 'raw_array':
        collectFreeLocalVals(d.ty, seenMu);
        return;
      case 'data':
        for (const a of d.args) collectFreeLocalVals(a.ty, seenMu);
        return;
      case 'union':
        collectFreeLocalVals(d.left, seenMu);
        collectFreeLocalVals(d.right, seenMu);
        return;
      default:
        return;
    }
  };
  collectFreeLocalVals(base);
  for (const cvp of capturedRawValParams) {
    collectFreePoly(cvp.ty);
  }

  const baseKey =
    capturedSymToIdx.size === 0
      ? serializeCanonITyKey(base, skolemPos, uvarPos)
      : `${serializeCanonITyKey(base, skolemPos, uvarPos)}|cap(${capturedValArgs
          .map((v) => (v.kind === 'local' ? v.symId : ''))
          .join(',')})`;
  const inlineKey = `${baseKey}|%(${predKey})`;
  const allCallValArgs: IValIndex[] = [...capturedValArgs, ...(localValArg ? [localValArg] : [])];
  const existingRid = st.inlinePredRefineMap.get(inlineKey);
  if (existingRid !== undefined) {
    return makeRefineITy(st, existingRid, extractedArgs, allCallValArgs);
  }

  const canonParamIds = extractedArgs.map(() => freshSkolemId(st));
  const canonBinders: IPolyBinder[] = canonParamIds.map((id, i) => ({
    kind: 'ty' as const,
    id,
    name: extractedNames[i],
  }));
  const canonSkolems: ITy[] = canonParamIds.map((id, i) => ({
    tag: 'skolem' as const,
    id,
    name: extractedNames[i],
  }));
  const rawCanonBaseTy = extractedArgs.length > 0 ? replaceWithCanonSkolems(base, canonSkolems) : base;
  const rawCapturedVpTys = capturedRawValParams.map((cvp) =>
    extractedArgs.length > 0 ? replaceWithCanonSkolems(cvp.ty, canonSkolems) : cvp.ty
  );
  const rawLocalFnParamTy: ITy | undefined = localValArg ? ityArrow([rawCanonBaseTy], ityBool) : undefined;
  const absCanonBaseTy =
    capturedSymToIdx.size > 0
      ? abstractLocalSymsToArrowParams(rawCanonBaseTy, capturedSymToIdx, 0)
      : rawCanonBaseTy;
  const valParams: RefineValParam[] = [
    ...capturedRawValParams.map((cvp, idx) => ({
      name: cvp.name,
      ty:
        capturedSymToIdx.size > 0
          ? abstractLocalSymsToArrowParams(rawCapturedVpTys[idx], capturedSymToIdx, 0)
          : rawCapturedVpTys[idx],
    })),
    ...(rawLocalFnParamTy !== undefined
      ? [
          {
            name: predLabel,
            ty:
              capturedSymToIdx.size > 0
                ? abstractLocalSymsToArrowParams(rawLocalFnParamTy, capturedSymToIdx, 0)
                : rawLocalFnParamTy,
          },
        ]
      : []),
  ];
  const variances = computeRefineVariances(
    canonBinders,
    absCanonBaseTy,
    valParams.map((vp) => vp.ty)
  );

  const rawPredFnParamTys: ITy[] = [
    ...rawCapturedVpTys,
    ...(rawLocalFnParamTy !== undefined ? [rawLocalFnParamTy] : []),
    rawCanonBaseTy,
  ];
  const predParamBinders: { readonly name: string | null; readonly symId?: number }[] = [
    ...capturedRawValParams.map((cvp) => ({ name: cvp.name, symId: cvp.symId })),
    ...(rawLocalFnParamTy !== undefined ? [{ name: predLabel }] : []),
    { name: null },
  ];
  const predArrowTy = ityArrow([...valParams.map((vp) => vp.ty), absCanonBaseTy], ityBool);
  const valBvarIdx = valParams.length;
  let predBodyIr: IExpr;
  if (localValArg !== undefined) {
    const fnBvarIdx = capturedRawValParams.length;
    predBodyIr = {
      tag: 'iapp',
      fn: { tag: 'ibvar', idx: fnBvarIdx, ty: rawLocalFnParamTy!, loc },
      fnParamTys: [rawCanonBaseTy],
      fnRetTy: ityBool,
      args: [{ tag: 'ibvar', idx: valBvarIdx, ty: rawCanonBaseTy, loc }],
      loc,
    };
  } else if (globalPredRef !== undefined) {
    const { iexpr: gIr, ty: gTy } = inferGlobalRefExpr(st, globalPredRef, level + 1, loc);
    const expectedPredFnTy = ityArrow([rawCanonBaseTy], ityBool);
    constrainSub(st, gTy, expectedPredFnTy, loc);
    predBodyIr = {
      tag: 'iapp',
      fn: { tag: 'iascribe', expr: gIr, targetTy: expectedPredFnTy, loc },
      fnParamTys: [rawCanonBaseTy],
      fnRetTy: ityBool,
      args: [{ tag: 'ibvar', idx: valBvarIdx, ty: rawCanonBaseTy, loc }],
      loc,
    };
  } else {
    const bEntry = lookupBuiltin(builtinPredName!, st.contextName)!;
    const elab = elaborateBuiltinValueInContext(st, bEntry, loc);
    const expectedPredFnTy = ityArrow([rawCanonBaseTy], ityBool);
    constrainSub(st, elab.ty, expectedPredFnTy, loc);
    predBodyIr = {
      tag: 'iapp',
      fn: { tag: 'iascribe', expr: elab.iexpr, targetTy: expectedPredFnTy, loc },
      fnParamTys: [rawCanonBaseTy],
      fnRetTy: ityBool,
      args: [{ tag: 'ibvar', idx: valBvarIdx, ty: rawCanonBaseTy, loc }],
      loc,
    };
  }

  const predDefIdx = st.pendingDefs.length;
  st.pendingDefs.push({
    slotKind: 'def',
    name: `$inline_pred_${predDefIdx}`,
    binders: canonBinders,
    kind: {
      tag: 'fun',
      paramTys: rawPredFnParamTys,
      paramBinders: predParamBinders,
      retTy: ityBool,
      body: predBodyIr,
      bodyLoc: loc,
    },
    scheme: { binders: canonBinders, bodyTy: predArrowTy },
    loc,
  });

  const refineId = st.refines.length;
  const rMeta: RefineMeta = {
    refineId,
    name: predLabel,
    isInlinePred: true,
    inlinePredKey: inlineKey,
    binders: canonBinders,
    variances,
    valParams,
    baseTy: absCanonBaseTy,
    hasPredicate: true,
    predDefIdx,
  };
  st.refines.push(rMeta);
  st.inlinePredRefineMap.set(inlineKey, refineId);
  return makeRefineITy(st, refineId, extractedArgs, allCallValArgs);
}

export function instantiateTypeAlias(st: InferContext, 
  tb: Extract<TypeBinding, { kind: 'alias' }>,
  explicitArgs: readonly ITy[] | undefined,
  allowWildcards: boolean,
  level: number,
  loc: Loc
): ITy {
  if (tb.binders.length === 0) {
    if (explicitArgs && explicitArgs.length > 0) {
      throw new StaticCompileError('bad-type-annotation', `Type expects 0 type arguments, got ${explicitArgs.length}`, loc);
    }
    return tb.body;
  }
  if (!explicitArgs) {
    if (!allowWildcards) {
      throw new StaticCompileError('bad-type-annotation', `Type expects ${tb.binders.length} type argument(s)`, loc);
    }
    return instantiateScheme(st, { binders: tb.binders, bodyTy: tb.body }, level, undefined, loc).ty;
  }
  return instantiateScheme(st, { binders: tb.binders, bodyTy: tb.body }, level, explicitArgs, loc).ty;
}

export function resolveAnn(st: InferContext, 
  ann: A.Ann,
  scope: ScopeEnv,
  level: number,
  ctxForPred: readonly LocalEntry[],
  allowBlank: boolean,
  allowBareAdtWildcards: boolean,
  wildcardTopTableRow: boolean = false
): ITy {
  if (A.isABlank(ann)) {
    if (!allowBlank) {
      throw new StaticCompileError('bad-type-annotation', 'Unexpected blank annotation in concrete type position', dummyLoc);
    }
    return freshUVar(st, level);
  }
  if (A.isAAny(ann)) {
    return ityTop;
  }
  const uAnn: unknown = ann;
  if (isASingStr(uAnn)) {
    return itySingStr(iklit(uAnn.value));
  }
  if (A.isATypeVar(ann)) {
    const nm = ann.id.toname();
    const tp = scope.typeParams.get(nm);
    if (tp !== undefined) return resolveTypeParamRef(tp, ann.l);
    throw new StaticCompileError('bad-type-annotation', `Unbound type variable '${nm}'`, ann.l);
  }
  if (A.isAName(ann)) {
    const nm = ann.id.toname();
    const tp = scope.typeParams.get(nm);
    if (tp !== undefined) return resolveTypeParamRef(tp, ann.l);
    const tb = scope.types.get(nm);
    if (wildcardTopTableRow && (nm === 'Table' || nm === 'Row')) {
      const expectedTag = nm === 'Table' ? 'table' : 'row';
      const isUnshadowedBuiltin =
        tb === undefined ||
        (tb.kind === 'alias' &&
          tb.binders.length === 0 &&
          tb.body.tag === expectedTag &&
          tb.body.schema.entries.length === 0 &&
          tb.body.schema.tail.tag === 'slush' &&
          deref(tb.body.schema.tail.ty).tag === 'top');
      if (isUnshadowedBuiltin) {
        const rv = freshRUVar(st, level);
        rv.defaultToSlushTop = true;
        return nm === 'Table'
          ? ityTable({ entries: [], tail: rv, ordered: false })
          : ityRow({ entries: [], tail: rv, ordered: false });
      }
    }
    if (tb !== undefined) {
      if (tb.kind === 'alias') {
        return instantiateTypeAlias(st, tb, undefined, allowBareAdtWildcards, level, ann.l);
      }
      if (tb.kind === 'refine') {
        return instantiateRefineType(
          st,
          tb.refineId,
          undefined,
          undefined,
          allowBareAdtWildcards,
          scope,
          level,
          ctxForPred,
          ann.l
        );
      }
      const meta = st.adts[tb.adtId];
      if (meta.paramIds.length > 0) {
        if (allowBareAdtWildcards) {
          return makeAdtITy(st, 
            tb.adtId,
            meta.paramIds.map(() => freshUVar(st, level))
          );
        }
        throw new StaticCompileError('bad-type-annotation', `Type '${nm}' expects ${meta.paramIds.length} type argument(s)`, ann.l);
      }
      return makeAdtITy(st, tb.adtId, []);
    }
    if (nm === 'OrderedTable') {
      throw new StaticCompileError('bad-type-annotation', "OrderedTable requires a schema argument 'OrderedTable<{ ... }>'", ann.l);
    }
    if (nm === 'Ref' || nm === 'RawArray') {
      if (allowBareAdtWildcards) {
        const w = freshUVar(st, level);
        return nm === 'Ref' ? ityRef(w) : ityRawArray(w);
      }
      return nm === 'Ref' ? ityRef(ityTop) : ityRawArray(ityTop);
    }
    const builtinTy = lookupBuiltinType(nm);
    if (builtinTy !== undefined) return tyToITy(builtinTy);
    throw new StaticCompileError('bad-type-annotation', `Unknown type '${nm}'`, ann.l);
  }
  if (A.isADot(ann)) {
    const tb = resolveTypeTarget(ann, scope);
    if (
      !tb ||
      tb === 'Union' ||
      tb === 'Table' ||
      tb === 'OrderedTable' ||
      tb === 'Row' ||
      tb === 'Ref' ||
      tb === 'RawArray'
    ) {
      throw new StaticCompileError('bad-type-annotation', `Unknown qualified type '${ann.obj.toname()}.${ann.field}'`, ann.l);
    }
    if (tb.kind === 'alias') {
      return instantiateTypeAlias(st, tb, undefined, allowBareAdtWildcards, level, ann.l);
    }
    if (tb.kind === 'refine') {
      return instantiateRefineType(
        st,
        tb.refineId,
        undefined,
        undefined,
        allowBareAdtWildcards,
        scope,
        level,
        ctxForPred,
        ann.l
      );
    }
    const meta = st.adts[tb.adtId];
    if (meta.paramIds.length > 0) {
      if (allowBareAdtWildcards) {
        return makeAdtITy(st, 
          tb.adtId,
          meta.paramIds.map(() => freshUVar(st, level))
        );
      }
      throw new StaticCompileError(
        'bad-type-annotation',
        `Type '${ann.obj.toname()}.${ann.field}' expects ${meta.paramIds.length} type argument(s)`,
        ann.l
      );
    }
    return makeAdtITy(st, tb.adtId, []);
  }
  if (A.isAApp(ann)) {
    let target = resolveTypeTarget(ann.ann, scope);
    const targetBaseName = A.isAName(ann.ann)
      ? ann.ann.id.toname()
      : A.isADot(ann.ann)
        ? ann.ann.field
        : undefined;
    if (
      target !== undefined &&
      typeof target === 'object' &&
      target.kind === 'alias' &&
      target.binders.length === 0
    ) {
      if (
        targetBaseName === 'Table' &&
        target.body.tag === 'table' &&
        target.body.schema.entries.length === 0 &&
        target.body.schema.tail.tag === 'slush'
      ) {
        target = 'Table';
      } else if (
        targetBaseName === 'Row' &&
        target.body.tag === 'row' &&
        target.body.schema.entries.length === 0 &&
        target.body.schema.tail.tag === 'slush'
      ) {
        target = 'Row';
      }
    }
    if (target === 'Union') {
      if (ann.args.length < 2) {
        throw new StaticCompileError('bad-type-annotation', 'Union<...> requires at least 2 type arguments', ann.l);
      }
      const resolved = ann.args.map((a) =>
        resolveAnn(st, a, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
      let acc = resolved[0];
      for (let i = 1; i < resolved.length; i++) {
        acc = ityUnion(acc, resolved[i]);
      }
      return acc;
    }
    if (target === 'Table' || target === 'OrderedTable' || target === 'Row') {
      if (ann.args.length !== 1) {
        throw new StaticCompileError('bad-type-annotation', `${target}<...> expects exactly 1 schema argument`, ann.l);
      }
      const isOrd = target === 'OrderedTable';
      const sch = resolveSchemaAnn(st, ann.args[0], isOrd, scope, level, ctxForPred, allowBareAdtWildcards, ann.l);
      return target === 'Row' ? ityRow(sch) : ityTable(sch);
    }
    if (target === 'Ref' || target === 'RawArray') {
      if (ann.args.length !== 1) {
        throw new StaticCompileError('bad-type-annotation', `Type '${target}' expects 1 type argument, got ${ann.args.length}`, ann.l);
      }
      const elem = resolveAnn(st, ann.args[0], scope, level, ctxForPred, false, allowBareAdtWildcards);
      return target === 'Ref' ? ityRef(elem) : ityRawArray(elem);
    }
    if (target !== undefined) {
      const resolvedArgs = ann.args.map((a) =>
        resolveAnn(st, a, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
      if (target.kind === 'alias') {
        return instantiateTypeAlias(st, target, resolvedArgs, false, level, ann.l);
      }
      if (target.kind === 'refine') {
        return instantiateRefineType(
          st,
          target.refineId,
          resolvedArgs,
          undefined,
          allowBareAdtWildcards,
          scope,
          level,
          ctxForPred,
          ann.l
        );
      }
      const meta = st.adts[target.adtId];
      if (ann.args.length !== meta.paramIds.length) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Type '${meta.name}' expects ${meta.paramIds.length} type argument(s), got ${ann.args.length}`,
          ann.l
        );
      }
      return makeAdtITy(st, target.adtId, resolvedArgs);
    }
    throw new StaticCompileError('bad-type-annotation', 'Unknown parametric type constructor', ann.l);
  }
  if (A.isAArrow(ann)) {
    return ityArrow(
      ann.args.map((a) => resolveAnn(st, a, scope, level, ctxForPred, false, allowBareAdtWildcards)),
      resolveAnn(st, ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards)
    );
  }
  if (A.isAArrowArgnames(ann)) {
    return ityArrow(
      ann.args.map((f) => resolveAnn(st, f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards)),
      resolveAnn(st, ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards)
    );
  }
  if (A.isAMethod(ann)) {
    if (ann.args.length < 1) {
      throw new StaticCompileError('bad-type-annotation', 'Method type annotation must include a self type', ann.l);
    }
    const resolved = ann.args.map((a) =>
      resolveAnn(st, a, scope, level, ctxForPred, false, allowBareAdtWildcards)
    );
    const ret = resolveAnn(st, ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards);
    return ityMeth(resolved[0], ityArrow(resolved.slice(1), ret));
  }
  if (A.isATuple(ann)) {
    return ityTuple(
      ann.fields.map((f) => resolveAnn(st, f, scope, level, ctxForPred, false, allowBareAdtWildcards))
    );
  }
  if (isARecordRow(ann)) {
    const sch = resolveSchemaAnn(st, ann, false, scope, level, ctxForPred, allowBareAdtWildcards, ann.l);
    return ityOpenRec(sch);
  }
  if (A.isARecord(ann)) {
    const seen = new Set<string>();
    const fields: IRecordField[] = [];
    for (const f of ann.fields) {
      if (seen.has(f.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate field '${f.name}' in record type annotation`, f.l);
      }
      seen.add(f.name);
      fields.push({
        name: f.name,
        ty: resolveAnn(st, f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards),
      });
    }
    const hasBareMeth = (t0: ITy): boolean => {
      const dt = deref(t0);
      return dt.tag === 'meth' || (dt.tag === 'union' && (hasBareMeth(dt.left) || hasBareMeth(dt.right)));
    };
    if (!fields.some((f) => hasBareMeth(f.ty))) {
      return ityOpenRec({
        entries: fields.map((f) => ({ key: iklit(f.name), ty: f.ty })),
        tail: { tag: 'closed' },
        ordered: false,
      });
    }
    return ityRecord(fields);
  }
  if (isAValApp(uAnn)) {
    let baseTypeAnn = uAnn.ann;
    let explicitTyArgs: readonly ITy[] | undefined = undefined;
    if (A.isAApp(baseTypeAnn)) {
      explicitTyArgs = baseTypeAnn.args.map((a) =>
        resolveAnn(st, a, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
      baseTypeAnn = baseTypeAnn.ann;
    }
    const target = resolveTypeTarget(baseTypeAnn, scope);
    if (!target || typeof target !== 'object' || target.kind !== 'refine') {
      throw new StaticCompileError(
        'bad-type-annotation',
        'Value arguments (...) in type annotations require a value-parameterized refine type',
        uAnn.l
      );
    }
    return instantiateRefineType(
      st,
      target.refineId,
      explicitTyArgs,
      uAnn.valArgs,
      allowBareAdtWildcards,
      scope,
      level,
      ctxForPred,
      uAnn.l
    );
  }
  if (A.isAPred(ann)) {
    const base = resolveAnn(st, ann.ann, scope, level, ctxForPred, allowBlank, allowBareAdtWildcards, wildcardTopTableRow);
    return internInlinePredAnn(st, base, ann.exp, scope, level, ctxForPred, ann.l);
  }
  if (A.isAChecked(ann)) {
    return resolveAnn(st, ann.residual, scope, level, ctxForPred, allowBlank, allowBareAdtWildcards, wildcardTopTableRow);
  }
  throw new StaticCompileError('bad-type-annotation', `Unsupported type annotation '${(ann as any).$name}'`, A.annLoc(ann));
}

export function withPolyTypeParams(st: InferContext, 
  params: readonly A.Name[],
  scope: ScopeEnv,
  kinds?: readonly ('ty' | 'key' | 'row')[]
): { nextScope: ScopeEnv; binders: IPolyBinder[]; paramIds: number[] } {
  if (params.length === 0) return { nextScope: scope, binders: [], paramIds: [] };
  const nextMap = new Map(scope.typeParams);
  const seen = new Set<string>();
  const binders: IPolyBinder[] = [];
  const paramIds: number[] = [];
  for (let i = 0; i < params.length; i++) {
    const p = params[i];
    const nm = p.toname();
    if (seen.has(nm)) {
      throw new StaticCompileError('duplicate-binding', `Duplicate type parameter '${nm}'`, (p as any).l ?? dummyLoc);
    }
    seen.add(nm);
    const id = freshSkolemId(st);
    const knd = kinds ? kinds[i] : 'ty';
    paramIds.push(id);
    nextMap.set(nm, { kind: knd, id, name: nm });
    if (knd === 'ty') binders.push({ kind: 'ty', id, name: nm });
    else if (knd === 'key') binders.push({ kind: 'key', id, name: nm, avoid: [] });
    else binders.push({ kind: 'row', id, name: nm, avoid: [] });
  }
  return {
    nextScope: {
      values: scope.values,
      types: scope.types,
      typeParams: nextMap,
      modules: scope.modules,
    },
    binders,
    paramIds,
  };
}

export function withTypeParams(st: InferContext, params: readonly A.Name[], scope: ScopeEnv): { nextScope: ScopeEnv; paramIds: number[] } {
  const res = withPolyTypeParams(st, params, scope);
  return { nextScope: res.nextScope, paramIds: res.paramIds };
}

export function resolvePatternType(st: InferContext, 
  b: A.Bind,
  scope: ScopeEnv,
  level: number,
  ctx: readonly LocalEntry[],
  expected?: ITy,
  wildcardBareTableRow: boolean = false
): ITy {
  if (A.isSBind(b)) {
    if (A.isABlank(b.ann) && expected !== undefined) {
      return expected;
    }
    const annTy = resolveAnn(st, b.ann, scope, level, ctx, true, true, wildcardBareTableRow);
    if (expected !== undefined) {
      constrainSub(st, expected, annTy, b.l);
    }
    return annTy;
  }
  const expUnf = expected !== undefined ? unfoldRefineAll(expected) : undefined;
  const expElems =
    expUnf !== undefined && expUnf.tag === 'tuple' && expUnf.elems.length === b.fields.length
      ? expUnf.elems
      : undefined;
  const elemTys = b.fields.map((fb, idx) =>
    resolvePatternType(st, fb, scope, level, ctx, expElems ? expElems[idx] : undefined, wildcardBareTableRow)
  );
  const tupTy = ityTuple(elemTys);
  if (b.asName !== undefined) {
    if (!A.isSBind(b.asName)) {
      throw new StaticCompileError('well-formed', 'Invalid as-binding in tuple pattern', b.asName.l);
    }
    if (!A.isABlank(b.asName.ann)) {
      const asAnnTy = resolveAnn(st, b.asName.ann, scope, level, ctx, false, true);
      constrainSub(st, tupTy, asAnnTy, b.asName.l);
    }
  }
  if (expected !== undefined) {
    constrainSub(st, expected, tupTy, b.l);
  }
  return tupTy;
}

export function planDestructuringFromSlot(
  b: A.Bind,
  sourceOffsetFromCtxStart: (addedCount: number) => number,
  sourceTy: ITy,
  ops: DestructOp[],
  frameNames: Map<string, boolean>
): void {
  if (A.isSBind(b)) {
    const nm = A.isSUnderscore(b.id) ? null : b.id.toname();
    if (nm !== null) {
      if (frameNames.has(nm) && !b.shadows) {
        throw new StaticCompileError('duplicate-binding', `Duplicate binding '${nm}' without shadow`, b.l);
      }
      frameNames.set(nm, true);
    }
    return;
  }
  if (b.asName !== undefined && A.isSBind(b.asName)) {
    const asNm = A.isSUnderscore(b.asName.id) ? null : b.asName.id.toname();
    if (asNm !== null) {
      if (frameNames.has(asNm) && !b.asName.shadows) {
        throw new StaticCompileError('duplicate-binding', `Duplicate binding '${asNm}' without shadow`, b.asName.l);
      }
      frameNames.set(asNm, true);
      const curAdded = ops.length;
      ops.push({
        slotName: asNm,
        slotScheme: { binders: [], bodyTy: sourceTy },
        slotTy: sourceTy,
        buildVal: () => ({
          tag: 'ibvar',
          idx: sourceOffsetFromCtxStart(curAdded),
          ty: sourceTy,
          loc: b.asName!.l,
        }),
        loc: b.asName.l,
      });
    }
  }
  const dTup = unfoldRefineAll(sourceTy);
  const elemTys =
    dTup.tag === 'tuple' && dTup.elems.length === b.fields.length
      ? dTup.elems
      : b.fields.map(() => ityTop);
  for (let i = 0; i < b.fields.length; i++) {
    const fb = b.fields[i];
    const elemTy = elemTys[i];
    if (A.isSBind(fb)) {
      const nm = A.isSUnderscore(fb.id) ? null : fb.id.toname();
      if (nm !== null) {
        if (frameNames.has(nm) && !fb.shadows) {
          throw new StaticCompileError('duplicate-binding', `Duplicate binding '${nm}' without shadow`, fb.l);
        }
        frameNames.set(nm, true);
        const curAdded = ops.length;
        ops.push({
          slotName: nm,
          slotScheme: { binders: [], bodyTy: elemTy },
          slotTy: elemTy,
          buildVal: () => ({
            tag: 'ituple_get',
            tup: { tag: 'ibvar', idx: sourceOffsetFromCtxStart(curAdded), ty: sourceTy, loc: fb.l },
            tupTy: sourceTy,
            idx: i,
            elemTy,
            loc: fb.l,
          }),
          loc: fb.l,
        });
      }
    } else {
      const curAdded = ops.length;
      const nestedBaseAdded = curAdded + 1;
      ops.push({
        slotName: null,
        slotScheme: { binders: [], bodyTy: elemTy },
        slotTy: elemTy,
        buildVal: () => ({
          tag: 'ituple_get',
          tup: { tag: 'ibvar', idx: sourceOffsetFromCtxStart(curAdded), ty: sourceTy, loc: fb.l },
          tupTy: sourceTy,
          idx: i,
          elemTy,
          loc: fb.l,
        }),
        loc: fb.l,
      });
      planDestructuringFromSlot(
        fb,
        (laterAdded) => laterAdded - nestedBaseAdded,
        elemTy,
        ops,
        frameNames
      );
    }
  }
}

export function applyDestructOps(
  baseCtx: readonly LocalEntry[],
  ops: readonly DestructOp[],
  inferInner: (innerCtx: readonly LocalEntry[]) => { iexpr: IExpr; ty: ITy }
): { iexpr: IExpr; ty: ITy } {
  if (ops.length === 0) return inferInner(baseCtx);
  let curCtx = baseCtx.map((e) => ({ ...e }));
  const valIrs: IExpr[] = [];
  for (const op of ops) {
    const vIr = op.buildVal(curCtx);
    valIrs.push(vIr);
    curCtx = [{ name: op.slotName, scheme: op.slotScheme, shadowedInFrame: false }, ...curCtx];
  }
  const { iexpr: bodyIr, ty: bodyTy } = inferInner(curCtx);
  let acc = bodyIr;
  for (let i = ops.length - 1; i >= 0; i--) {
    acc = {
      tag: 'ilet',
      ty: ops[i].slotTy,
      val: valIrs[i],
      body: acc,
      loc: ops[i].loc,
      binderMeta: { name: ops[i].slotName, isPolyOrRef: ops[i].slotScheme.binders.length > 0 },
    };
  }
  return { iexpr: acc, ty: bodyTy };
}

export function buildCallableParams(st: InferContext, 
  args: readonly A.Bind[],
  scope: ScopeEnv,
  level: number,
  outerCtx: readonly LocalEntry[],
  expectedParamTys?: readonly ITy[],
  bodyAst?: A.Expr
): {
  paramTys: ITy[];
  baseParamEntries: LocalEntry[];
  destructOps: DestructOp[];
} {
  const paramTys: ITy[] = [];
  const baseParamEntries: LocalEntry[] = [];
  const destructOps: DestructOp[] = [];
  const frameNames = new Map<string, boolean>();
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    const rawExp = expectedParamTys && i < expectedParamTys.length ? expectedParamTys[i] : undefined;
    const exp =
      rawExp !== undefined && i > 0 && ityContainsParamValIndex(rawExp, 0)
        ? substArrowParamsInITy(
            rawExp,
            baseParamEntries.map((pe) =>
              pe.symId !== undefined
                ? { kind: 'local', symId: pe.symId, level: pe.bindLevel ?? level, label: pe.name ?? '_' }
                : null
            ),
            0
          )
        : rawExp;
    let pTy = resolvePatternType(st, arg, scope, level, [...baseParamEntries, ...outerCtx], exp, true);
    if (
      exp === undefined &&
      bodyAst !== undefined &&
      A.isSBind(arg) &&
      A.isABlank(arg.ann) &&
      !A.isSUnderscore(arg.id)
    ) {
      const paramName = arg.id.toname();
      if (exprUsesAsTableOnId(bodyAst, paramName)) {
        unify(st, pTy, ityTable({ entries: [], tail: freshRUVar(st, level), ordered: false }), arg.l);
        pTy = deref(pTy);
      } else if (exprCallsListOnlyMethodOnId(bodyAst, paramName)) {
        for (let ai = 0; ai < st.adts.length; ai++) {
          if (st.adts[ai].name === 'List' && st.adts[ai].paramIds.length === 1) {
            unify(st, pTy, makeAdtITy(st, ai, [freshUVar(st, level)]), arg.l);
            pTy = deref(pTy);
            break;
          }
        }
      }
    }
    paramTys.push(pTy);
    if (A.isSBind(arg)) {
      const nm = A.isSUnderscore(arg.id) ? null : arg.id.toname();
      if (nm !== null) {
        for (let j = 0; j < baseParamEntries.length; j++) {
          if (baseParamEntries[j].name === nm && !baseParamEntries[j].shadowedInFrame) {
            if (!arg.shadows) {
              throw new StaticCompileError('duplicate-binding', `Duplicate parameter name '${nm}' without shadow`, arg.l);
            }
            baseParamEntries[j].shadowedInFrame = true;
          }
        }
        frameNames.set(nm, true);
      }
      baseParamEntries.push({
        name: nm,
        scheme: { binders: [], bodyTy: pTy },
        symId: nm !== null ? freshSkolemId(st) : undefined,
        bindLevel: level,
        shadowedInFrame: false,
      });
    } else {
      baseParamEntries.push({
        name: null,
        scheme: { binders: [], bodyTy: pTy },
        shadowedInFrame: false,
      });
      const paramSlot = i;
      planDestructuringFromSlot(
        arg,
        (added) => added + paramSlot,
        pTy,
        destructOps,
        frameNames
      );
    }
  }
  return { paramTys, baseParamEntries, destructOps };
}

export function openExpectedArrowRet(
  expRet: ITy,
  baseParamEntries: readonly LocalEntry[],
  level: number
): ITy {
  if (!ityContainsParamValIndex(expRet, 0)) return expRet;
  const actuals: (IValIndex | null)[] = baseParamEntries.map((pe) =>
    pe.symId !== undefined
      ? { kind: 'local', symId: pe.symId, level: pe.bindLevel ?? level, label: pe.name ?? '_' }
      : null
  );
  return substArrowParamsInITy(expRet, actuals, 0);
}

export function buildCallableArrowITy(
  baseParamEntries: readonly LocalEntry[],
  paramTys: readonly ITy[],
  retTy: ITy,
  outerCtx?: readonly LocalEntry[]
): ITy {
  const paramSymToIdx = new Map<number, number>();
  for (let i = 0; i < baseParamEntries.length; i++) {
    const e = baseParamEntries[i];
    if (e.symId !== undefined && e.refKind === undefined) {
      paramSymToIdx.set(e.symId, i);
    }
  }
  let out: ITy =
    paramSymToIdx.size > 0
      ? ityArrow(
          paramTys.map((p) => abstractLocalSymsToArrowParams(p, paramSymToIdx, 0)),
          abstractLocalSymsToArrowParams(retTy, paramSymToIdx, 0)
        )
      : ityArrow(paramTys, retTy);
  if (outerCtx !== undefined && ityContainsRefine(out)) {
    const outerSymSet = new Set<number>();
    for (const oe of outerCtx) {
      if (oe.symId !== undefined) outerSymSet.add(oe.symId);
    }
    const disallowed = new Set<number>();
    const collectLocalSyms = (t0: ITy, seenMu = new Set<number>()): void => {
      const d = deref(t0);
      switch (d.tag) {
        case 'refine':
          for (const va of d.valArgs) {
            if (va.kind === 'local' && !outerSymSet.has(va.symId)) {
              disallowed.add(va.symId);
            }
          }
          for (const a of d.args) collectLocalSyms(a.ty, seenMu);
          collectLocalSyms(d.unfolded, seenMu);
          return;
        case 'arrow':
          for (const p of d.params) collectLocalSyms(p, seenMu);
          collectLocalSyms(d.ret, seenMu);
          return;
        case 'meth':
          collectLocalSyms(d.selfTy, seenMu);
          collectLocalSyms(d.fnTy, seenMu);
          return;
        case 'forall_skolem':
        case 'forall_db':
        case 'forall_key_skolem':
        case 'forall_key_db':
        case 'forall_row_skolem':
        case 'forall_row_db':
        case 'mu_db':
          collectLocalSyms(d.body, seenMu);
          return;
        case 'imu_obj':
          if (seenMu.has(d.paramId)) return;
          seenMu.add(d.paramId);
          for (const f of d.fields) collectLocalSyms(f.ty, seenMu);
          return;
        case 'tuple':
          for (const e of d.elems) collectLocalSyms(e, seenMu);
          return;
        case 'record':
          for (const f of d.fields) collectLocalSyms(f.ty, seenMu);
          return;
        case 'open_rec':
        case 'table':
        case 'row': {
          const s = normalizeISchema(d.schema);
          for (const e of s.entries) collectLocalSyms(e.ty, seenMu);
          if (s.tail.tag === 'slush') collectLocalSyms(s.tail.ty, seenMu);
          return;
        }
        case 'ref':
        case 'raw_array':
          collectLocalSyms(d.ty, seenMu);
          return;
        case 'data':
          for (const a of d.args) collectLocalSyms(a.ty, seenMu);
          return;
        case 'union':
          collectLocalSyms(d.left, seenMu);
          collectLocalSyms(d.right, seenMu);
          return;
        default:
          return;
      }
    };
    collectLocalSyms(out);
    if (disallowed.size > 0) {
      out = stripEscapingLocalValIndices(out, Infinity, disallowed, 'cov');
    }
  }
  return out;
}

export function ityMentionsBinderIds(
  t: ITy,
  tyIds: ReadonlySet<number>,
  keyIds: ReadonlySet<number>,
  rowIds: ReadonlySet<number>,
  seenMu?: Set<number>
): string | undefined {
  const d = deref(t);
  switch (d.tag) {
    case 'skolem':
      return tyIds.has(d.id) ? d.name : undefined;
    case 'uvar':
      return d.generalizedParamId !== undefined && tyIds.has(d.generalizedParamId) ? `T${d.generalizedParamId}` : undefined;
    case 'sing_str': {
      const k = derefKey(d.key);
      if (k.tag === 'kskolem' && keyIds.has(k.id)) return k.name;
      if (k.tag === 'kuvar' && k.generalizedParamId !== undefined && keyIds.has(k.generalizedParamId)) return `K${k.generalizedParamId}`;
      return undefined;
    }
    case 'arrow':
      for (const p of d.params) {
        const h = ityMentionsBinderIds(p, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      return ityMentionsBinderIds(d.ret, tyIds, keyIds, rowIds, seenMu);
    case 'meth':
      return (
        ityMentionsBinderIds(d.selfTy, tyIds, keyIds, rowIds, seenMu) ??
        ityMentionsBinderIds(d.fnTy, tyIds, keyIds, rowIds, seenMu)
      );
    case 'forall_skolem': {
      if (!tyIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
      const nextTy = new Set(tyIds);
      nextTy.delete(d.paramId);
      return ityMentionsBinderIds(d.body, nextTy, keyIds, rowIds, seenMu);
    }
    case 'forall_key_skolem': {
      if (!keyIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
      const nextKey = new Set(keyIds);
      nextKey.delete(d.paramId);
      return ityMentionsBinderIds(d.body, tyIds, nextKey, rowIds, seenMu);
    }
    case 'forall_row_skolem': {
      if (!rowIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
      const nextRow = new Set(rowIds);
      nextRow.delete(d.paramId);
      return ityMentionsBinderIds(d.body, tyIds, keyIds, nextRow, seenMu);
    }
    case 'forall_db':
    case 'forall_key_db':
    case 'forall_row_db':
    case 'mu_db':
      return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return undefined;
      s.add(d.paramId);
      for (const f of d.fields) {
        const h = ityMentionsBinderIds(f.ty, tyIds, keyIds, rowIds, s);
        if (h !== undefined) return h;
      }
      return undefined;
    }
    case 'tuple':
      for (const e of d.elems) {
        const h = ityMentionsBinderIds(e, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'record':
      for (const f of d.fields) {
        const h = ityMentionsBinderIds(f.ty, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) {
        const k = derefKey(e.key);
        if (k.tag === 'kskolem' && keyIds.has(k.id)) return k.name;
        if (k.tag === 'kuvar' && k.generalizedParamId !== undefined && keyIds.has(k.generalizedParamId)) return `K${k.generalizedParamId}`;
        const h = ityMentionsBinderIds(e.ty, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      if (s.tail.tag === 'slush') return ityMentionsBinderIds(s.tail.ty, tyIds, keyIds, rowIds, seenMu);
      if (s.tail.tag === 'rskolem' && rowIds.has(s.tail.id)) return s.tail.name;
      if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId !== undefined && rowIds.has(s.tail.generalizedParamId)) return `R${s.tail.generalizedParamId}`;
      return undefined;
    }
    case 'ref':
    case 'raw_array':
      return ityMentionsBinderIds(d.ty, tyIds, keyIds, rowIds, seenMu);
    case 'data':
      for (const a of d.args) {
        const h = ityMentionsBinderIds(a.ty, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'refine':
      for (const a of d.args) {
        const h = ityMentionsBinderIds(a.ty, tyIds, keyIds, rowIds, seenMu);
        if (h !== undefined) return h;
      }
      return ityMentionsBinderIds(d.unfolded, tyIds, keyIds, rowIds, seenMu);
    case 'union':
      return (
        ityMentionsBinderIds(d.left, tyIds, keyIds, rowIds, seenMu) ??
        ityMentionsBinderIds(d.right, tyIds, keyIds, rowIds, seenMu)
      );
    default:
      return undefined;
  }
}

export function ityMentionsDisallowedSkolem(t: ITy, allowedTyIds: ReadonlySet<number>, seenMu?: Set<number>): string | undefined {
  const d = deref(t);
  switch (d.tag) {
    case 'skolem':
      return allowedTyIds.has(d.id) ? undefined : d.name;
    case 'uvar':
      return d.generalizedParamId !== undefined && !allowedTyIds.has(d.generalizedParamId)
        ? `T${d.generalizedParamId}`
        : undefined;
    case 'sing_str': {
      const k = derefKey(d.key);
      if (k.tag === 'kskolem') return k.name;
      if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) return `K${k.generalizedParamId}`;
      return undefined;
    }
    case 'arrow':
      for (const p of d.params) {
        const h = ityMentionsDisallowedSkolem(p, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      return ityMentionsDisallowedSkolem(d.ret, allowedTyIds, seenMu);
    case 'meth':
      return (
        ityMentionsDisallowedSkolem(d.selfTy, allowedTyIds, seenMu) ??
        ityMentionsDisallowedSkolem(d.fnTy, allowedTyIds, seenMu)
      );
    case 'forall_skolem': {
      const nextAllowed = new Set(allowedTyIds);
      nextAllowed.add(d.paramId);
      return ityMentionsDisallowedSkolem(d.body, nextAllowed, seenMu);
    }
    case 'forall_db':
    case 'forall_key_db':
    case 'forall_row_db':
    case 'mu_db':
      return ityMentionsDisallowedSkolem(d.body, allowedTyIds, seenMu);
    case 'forall_key_skolem':
    case 'forall_row_skolem':
      return ityMentionsDisallowedSkolem(d.body, allowedTyIds, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return undefined;
      s.add(d.paramId);
      for (const f of d.fields) {
        const h = ityMentionsDisallowedSkolem(f.ty, allowedTyIds, s);
        if (h !== undefined) return h;
      }
      return undefined;
    }
    case 'tuple':
      for (const e of d.elems) {
        const h = ityMentionsDisallowedSkolem(e, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'record':
      for (const f of d.fields) {
        const h = ityMentionsDisallowedSkolem(f.ty, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) {
        const k = derefKey(e.key);
        if (k.tag === 'kskolem') return k.name;
        if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) return `K${k.generalizedParamId}`;
        const h = ityMentionsDisallowedSkolem(e.ty, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      if (s.tail.tag === 'slush') return ityMentionsDisallowedSkolem(s.tail.ty, allowedTyIds, seenMu);
      if (s.tail.tag === 'rskolem') return s.tail.name;
      if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId !== undefined) return `R${s.tail.generalizedParamId}`;
      return undefined;
    }
    case 'ref':
    case 'raw_array':
      return ityMentionsDisallowedSkolem(d.ty, allowedTyIds, seenMu);
    case 'data':
      for (const a of d.args) {
        const h = ityMentionsDisallowedSkolem(a.ty, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      return undefined;
    case 'refine':
      for (const a of d.args) {
        const h = ityMentionsDisallowedSkolem(a.ty, allowedTyIds, seenMu);
        if (h !== undefined) return h;
      }
      return ityMentionsDisallowedSkolem(d.unfolded, allowedTyIds, seenMu);
    case 'union':
      return (
        ityMentionsDisallowedSkolem(d.left, allowedTyIds, seenMu) ??
        ityMentionsDisallowedSkolem(d.right, allowedTyIds, seenMu)
      );
    default:
      return undefined;
  }
}

export function buildMethodExprAndTy(
  binders: readonly IPolyBinder[],
  selfTy: ITy,
  paramTys: readonly ITy[],
  bodyIr: IExpr,
  retTy: ITy,
  loc: Loc,
  selfLoc: Loc,
  paramBinders?: readonly { readonly name: string | null; readonly symId?: number }[]
): { methIr: IExpr; methTy: ITy } {
  if (!checkValidIMethSelfTy(selfTy)) {
    throw new StaticTypeError("Invalid method 'self' type", selfLoc);
  }
  if (binders.length > 0) {
    const tyIds = new Set<number>();
    const keyIds = new Set<number>();
    const rowIds = new Set<number>();
    for (const b of binders) {
      if (b.kind === 'ty') tyIds.add(b.id);
      else if (b.kind === 'key') keyIds.add(b.id);
      else rowIds.add(b.id);
    }
    const selfHit = ityMentionsBinderIds(selfTy, tyIds, keyIds, rowIds);
    if (selfHit !== undefined) {
      throw new StaticCompileError(
        'bad-type-annotation',
        `Method 'self' annotation cannot reference method type parameter '${selfHit}'`,
        selfLoc
      );
    }
  }
  const arrowPart = paramBinders
    ? buildCallableArrowITy(
        paramBinders.map((pb, idx) => ({
          name: pb.name,
          scheme: { binders: [], bodyTy: paramTys[idx] },
          symId: pb.symId,
          shadowedInFrame: false,
        })),
        paramTys,
        retTy
      )
    : ityArrow(paramTys, retTy);
  const fnTy = wrapPolyBindersITy(binders, arrowPart);
  const fnBody = wrapIPolyLams(
    binders,
    {
      tag: 'ilam',
      params: paramTys,
      ...(paramBinders ? { paramBinders } : {}),
      body: bodyIr,
      retTy,
      loc,
    },
    loc
  );
  return {
    methIr: { tag: 'imeth', selfTy, fnBody, fnTy, loc },
    methTy: ityMeth(selfTy, fnTy),
  };
}

export function elaborateSDataGroup(st: InferContext, 
  groupDatas: readonly A.SData[],
  scope: ScopeEnv,
  level: number,
  ctx: readonly LocalEntry[],
  localModuleExports?: ModuleExports,
  deferredMethodSink?: ((
    extraValues?: ReadonlyMap<string, GlobalValRef>,
    skipDirectionalDefault?: boolean
  ) => readonly ITy[])[]
): void {
  const entries = groupDatas.map((stmt) => {
    if (stmt.mixins.length > 0) {
      throw new StaticCompileError('well-formed', 'data deriving/mixins are not supported in Phase 3', stmt.l);
    }
    const adtId = st.adts.length;
    const { nextScope: adtScope, paramIds: adtParamIds } = withTypeParams(st, 
      stmt.params,
      scope.typeParams.size > 0 ? { ...scope, typeParams: new Map() } : scope
    );
    const k = adtParamIds.length;
    const meta: AdtMeta = {
      adtId,
      name: stmt.name,
      paramIds: adtParamIds,
      variances: new Array(k).fill('bivar'),
      variants: [],
      variantFieldITys: [],
      variantElemITys: [],
      variantFieldMutable: [],
      methods: new Map(),
      isAdtDefIdx: -1,
      variantCtorDefIdxs: [],
      variantPredDefIdxs: [],
    };
    st.adts.push(meta);
    scope.types.set(stmt.name, { kind: 'adt', adtId });
    if (localModuleExports) {
      localModuleExports.types.set(stmt.name, { kind: 'adt', adtId });
      localModuleExports.adts.set(stmt.name, adtId);
    }
    const isAdtName = A.makeCheckerName(stmt.name);
    let isAdtBody: Expr = {
      tag: 'lam',
      params: [tyTop],
      body: { tag: 'is-adt', adtId, expr: { tag: 'bvar', idx: 0, loc: stmt.l }, loc: stmt.l },
      loc: stmt.l,
    };
    for (let i = 0; i < k; i++) {
      isAdtBody = { tag: 'ty-lam', body: isAdtBody, loc: stmt.l };
    }
    const isAdtIdx = addExactDef(st, 
      isAdtName,
      wrapForall(k, tyArrow([tyTop], tyBool)),
      isAdtBody,
      adtParamIds,
      ityArrow([ityTop], ityBool),
      stmt.l
    );
    meta.isAdtDefIdx = isAdtIdx;
    const isAdtRef: GlobalValRef = {
      kind: 'def',
      defIdx: isAdtIdx,
      scheme: st.pendingDefs[isAdtIdx].scheme,
    };
    scope.values.set(isAdtName, isAdtRef);
    if (localModuleExports) localModuleExports.values.set(isAdtName, isAdtRef);
    return {
      stmt,
      adtId,
      adtScope,
      adtParamIds,
      k,
      meta,
      rawVariantFieldTysForVariance: [] as Ty[],
      rawVariantElemConcreteTys: [] as Ty[][],
      blankFieldUVars: [] as Extract<ITy, { tag: 'uvar' }>[],
    };
  });

  for (const ent of entries) {
    const { stmt, adtId, adtScope, adtParamIds, meta, rawVariantFieldTysForVariance, rawVariantElemConcreteTys } = ent;
    const seenVariants = new Set<string>();
    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      if (seenVariants.has(v.name)) {
        throw new StaticCompileError('duplicate-binding', `Duplicate variant '${v.name}' in data '${stmt.name}'`, v.l);
      }
      seenVariants.add(v.name);
      const isPredName = A.makeCheckerName(v.name);
      let isPredBody: Expr = {
        tag: 'lam',
        params: [tyTop],
        body: {
          tag: 'is-variant',
          adtId,
          varIdx: vIdx,
          expr: { tag: 'bvar', idx: 0, loc: v.l },
          loc: v.l,
        },
        loc: v.l,
      };
      for (let i = 0; i < ent.k; i++) {
        isPredBody = { tag: 'ty-lam', body: isPredBody, loc: v.l };
      }
      const predIdx = addExactDef(st, 
        isPredName,
        wrapForall(ent.k, tyArrow([tyTop], tyBool)),
        isPredBody,
        adtParamIds,
        ityArrow([ityTop], ityBool),
        v.l
      );
      meta.variantPredDefIdxs.push(predIdx);
      const predRef: GlobalValRef = {
        kind: 'def',
        defIdx: predIdx,
        scheme: st.pendingDefs[predIdx].scheme,
      };
      scope.values.set(isPredName, predRef);
      if (localModuleExports) localModuleExports.values.set(isPredName, predRef);
    }

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      if (A.isSSingletonVariant(v)) {
        meta.variantFieldITys.push([]);
        meta.variantElemITys.push([]);
        meta.variantFieldMutable.push([]);
        rawVariantElemConcreteTys.push([]);
        meta.variants.push({ name: v.name, isSingleton: true, fields: [] });
      } else {
        const seenFields = new Set<string>();
        const fieldITys: IRecordField[] = [];
        const elemITys: IRecordField[] = [];
        const fieldMuts: boolean[] = [];
        const elemConcretes: Ty[] = [];
        const fieldConcrete: RecordFieldTy[] = [];
        for (const m of v.members) {
          const isMut = A.isSMutable(m.memberType);
          if (!A.isSBind(m.bind) || A.isSUnderscore(m.bind.id)) {
            throw new StaticCompileError('well-formed', `Variant '${v.name}' fields must be named identifiers`, m.l);
          }
          const fnm = m.bind.id.toname();
          if (seenFields.has(fnm)) {
            throw new StaticCompileError('duplicate-field', `Duplicate field '${fnm}' in variant '${v.name}'`, m.l);
          }
          seenFields.add(fnm);
          const hasAnyMethods =
            stmt.sharedMembers.length > 0 || stmt.variants.some((vv) => vv.withMembers.length > 0);
          let elemITy: ITy;
          let isBlankUVar = false;
          if (A.isABlank(m.bind.ann)) {
            if (ent.k === 0) {
              const uv = freshUVar(st, 0);
              ent.blankFieldUVars.push(uv);
              st.pendingBlankAdtUVars.push(uv);
              elemITy = uv;
              isBlankUVar = true;
            } else {
              elemITy = ityTop;
            }
          } else {
            elemITy = resolveAnn(st, m.bind.ann, adtScope, level, ctx, false, false);
            const badCapture = ityMentionsDisallowedSkolem(elemITy, new Set(adtParamIds));
            if (badCapture !== undefined) {
              throw new StaticCompileError(
                'bad-type-annotation',
                `Data declaration '${stmt.name}' cannot capture outer type parameter '${badCapture}'`,
                m.l
              );
            }
          }
          const storedITy = isMut ? ityRef(elemITy) : elemITy;
          elemITys.push({ name: fnm, ty: elemITy });
          fieldITys.push({ name: fnm, ty: storedITy });
          fieldMuts.push(isMut);
          const elemConcrete = isBlankUVar ? tyTop : zonkTy(elemITy, { ...EMPTY_ZONK_STACKS, ty: adtParamIds });
          if (!noSurfaceMeth(elemConcrete)) {
            throw new StaticCompileError('bad-type-annotation', 'Bare method types cannot appear directly in ADT variant fields', m.l);
          }
          const storedConcrete = isMut ? tyRef(elemConcrete) : elemConcrete;
          elemConcretes.push(elemConcrete);
          fieldConcrete.push({ name: fnm, ty: storedConcrete });
          rawVariantFieldTysForVariance.push(storedConcrete);
        }
        meta.variantFieldITys.push(fieldITys);
        meta.variantElemITys.push(elemITys);
        meta.variantFieldMutable.push(fieldMuts);
        rawVariantElemConcreteTys.push(elemConcretes);
        meta.variants.push({ name: v.name, isSingleton: false, fields: fieldConcrete });
      }
    }
  }

  const groupIds = new Set<number>(entries.map((e) => e.adtId));
  const refreshGroupVariancesInTy = (t: Ty): Ty => {
    switch (t.tag) {
      case 'num':
      case 'str':
      case 'sing-str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
      case 'tvar':
        return t;
      case 'arrow':
        return tyArrow(t.params.map(refreshGroupVariancesInTy), refreshGroupVariancesInTy(t.ret));
      case 'meth':
        return tyMeth(
          refreshGroupVariancesInTy(t.selfTy),
          refreshGroupVariancesInTy(t.fnTy)
        );
      case 'forall':
        return tyForall(refreshGroupVariancesInTy(t.body));
      case 'forall-key':
        return tyForallKey(t.avoid, refreshGroupVariancesInTy(t.body));
      case 'forall-row':
        return tyForallRow(t.avoid, refreshGroupVariancesInTy(t.body));
      case 'mu':
        return tyMu(refreshGroupVariancesInTy(t.body));
      case 'tuple':
        return tyTuple(t.elems.map(refreshGroupVariancesInTy));
      case 'record':
        return tyRecord(t.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInTy(f.ty) })));
      case 'open-rec':
        return tyOpenRec(refreshGroupVariancesInSchema(t.schema));
      case 'table':
        return tyTable(refreshGroupVariancesInSchema(t.schema));
      case 'row':
        return tyRow(refreshGroupVariancesInSchema(t.schema));
      case 'ref':
        return tyRef(refreshGroupVariancesInTy(t.ty));
      case 'raw-array':
        return tyRawArray(refreshGroupVariancesInTy(t.ty));
      case 'union':
        return tyUnion(refreshGroupVariancesInTy(t.left), refreshGroupVariancesInTy(t.right));
      case 'data':
        return tyData(
          t.adtId,
          t.args.map((a, idx) => ({
            variance: groupIds.has(t.adtId) ? st.adts[t.adtId].variances[idx] : a.variance,
            ty: refreshGroupVariancesInTy(a.ty),
          }))
        );
      case 'refine':
        return tyRefine(
          t.refineId,
          t.args.map((a) => ({
            variance: a.variance,
            ty: refreshGroupVariancesInTy(a.ty),
          })),
          t.valArgs,
          refreshGroupVariancesInTy(t.unfolded)
        );
    }
  };
  const refreshGroupVariancesInSchema = (s: Schema): Schema => ({
    entries: s.entries.map((e) => ({ key: e.key, ty: refreshGroupVariancesInTy(e.ty) })),
    tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: refreshGroupVariancesInTy(s.tail.ty) } : s.tail,
    ordered: s.ordered,
  });
  const refreshGroupVariancesInITy = (t: ITy): ITy => {
    const d = deref(t);
    switch (d.tag) {
      case 'data':
        return ityData(
          d.adtId,
          d.args.map((a, idx) => ({
            variance: groupIds.has(d.adtId) ? st.adts[d.adtId].variances[idx] : a.variance,
            ty: refreshGroupVariancesInITy(a.ty),
          }))
        );
      case 'arrow':
        return ityArrow(d.params.map(refreshGroupVariancesInITy), refreshGroupVariancesInITy(d.ret));
      case 'meth':
        return ityMeth(
          refreshGroupVariancesInITy(d.selfTy),
          refreshGroupVariancesInITy(d.fnTy)
        );
      case 'forall_skolem':
        return {
          tag: 'forall_skolem',
          paramId: d.paramId,
          ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
          body: refreshGroupVariancesInITy(d.body),
        };
      case 'forall_db':
        return { tag: 'forall_db', body: refreshGroupVariancesInITy(d.body) };
      case 'forall_key_skolem':
        return {
          tag: 'forall_key_skolem',
          paramId: d.paramId,
          ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
          avoid: d.avoid,
          body: refreshGroupVariancesInITy(d.body),
        };
      case 'forall_key_db':
        return { tag: 'forall_key_db', avoid: d.avoid, body: refreshGroupVariancesInITy(d.body) };
      case 'forall_row_skolem':
        return {
          tag: 'forall_row_skolem',
          paramId: d.paramId,
          ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
          avoid: d.avoid,
          body: refreshGroupVariancesInITy(d.body),
        };
      case 'forall_row_db':
        return { tag: 'forall_row_db', avoid: d.avoid, body: refreshGroupVariancesInITy(d.body) };
      case 'mu_db':
        return { tag: 'mu_db', body: refreshGroupVariancesInITy(d.body) };
      case 'tuple':
        return ityTuple(d.elems.map(refreshGroupVariancesInITy));
      case 'record':
        return ityRecord(d.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) })));
      case 'open_rec':
        return ityOpenRec(refreshGroupVariancesInISchema(d.schema));
      case 'table':
        return ityTable(refreshGroupVariancesInISchema(d.schema));
      case 'row':
        return ityRow(refreshGroupVariancesInISchema(d.schema));
      case 'ref':
        return ityRef(refreshGroupVariancesInITy(d.ty));
      case 'raw_array':
        return ityRawArray(refreshGroupVariancesInITy(d.ty));
      case 'union':
        return ityUnion(refreshGroupVariancesInITy(d.left), refreshGroupVariancesInITy(d.right));
      case 'refine':
        return ityRefine(
          d.refineId,
          d.args.map((a) => ({ variance: a.variance, ty: refreshGroupVariancesInITy(a.ty) })),
          d.valArgs,
          refreshGroupVariancesInITy(d.unfolded)
        );
      default:
        return d;
    }
  };
  const refreshGroupVariancesInISchema = (s0: ISchema): ISchema => {
    const s = normalizeISchema(s0);
    return {
      entries: s.entries.map((e) => ({ key: e.key, ty: refreshGroupVariancesInITy(e.ty) })),
      tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: refreshGroupVariancesInITy(s.tail.ty) } : s.tail,
      ordered: s.ordered,
    };
  };

  for (let pass = 0; pass < entries.length + 1; pass++) {
    for (const ent of entries) {
      const knownAdtDecls: AdtDecl[] = st.adts.map((am) => ({
        name: am.name,
        variances: am.variances,
        variants: am.variants,
      }));
      const refreshedFields = ent.rawVariantFieldTysForVariance.map(refreshGroupVariancesInTy);
      ent.meta.variances = computeAdtVariances(ent.adtId, ent.k, refreshedFields, knownAdtDecls);
    }
  }

  const methodPhases: ((extraValues?: ReadonlyMap<string, GlobalValRef>) => void)[] = [];
  const allGroupMethodBodyTys: ITy[] = [];

  for (const ent of entries) {
    const { stmt, adtId, adtScope, adtParamIds, k, meta, rawVariantElemConcreteTys } = ent;
    const computedVars = meta.variances;
    meta.variants = meta.variants.map((vd) => ({
      name: vd.name,
      isSingleton: vd.isSingleton,
      fields: vd.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInTy(f.ty) })),
    }));
    meta.variantFieldITys = meta.variantFieldITys.map((vfs) =>
      vfs.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) }))
    );
    meta.variantElemITys = meta.variantElemITys.map((vfs) =>
      vfs.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) }))
    );
    const updatedVariantElemConcreteTys: Ty[][] = rawVariantElemConcreteTys.map((ec) =>
      ec.map((t) => refreshGroupVariancesInTy(t))
    );

    const adtSkolems: ITy[] = adtParamIds.map((pid, idx) => ({
      tag: 'skolem',
      id: pid,
      name: stmt.params[idx].toname(),
    }));
    const selfAdtITy = makeAdtITy(st, adtId, adtSkolems);

    const ctorTyArgsInForall = Array.from({ length: k }, (_, i) => tyVar(k - 1 - i));
    const ctorDataTyInForall = tyData(
      adtId,
      computedVars.map((vr, i) => ({ variance: vr, ty: ctorTyArgsInForall[i] }))
    );

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const vd = meta.variants[vIdx];
      const vAst = stmt.variants[vIdx];
      let ctorExpr: Expr;
      let ctorTy: Ty;
      let ctorBodyITy: ITy;

      if (vd.isSingleton) {
        let inner: Expr = {
          tag: 'adt-ctor',
          adtId,
          varIdx: vIdx,
          tyArgs: ctorTyArgsInForall,
          allocId: 0,
          args: [],
          loc: vAst.l,
        };
        for (let i = 0; i < k; i++) {
          inner = { tag: 'ty-lam', body: inner, loc: vAst.l };
        }
        ctorExpr = inner;
        ctorTy = wrapForall(k, ctorDataTyInForall);
        ctorBodyITy = selfAdtITy;
      } else {
        const vfElemITys = meta.variantElemITys[vIdx];
        const vfMuts = meta.variantFieldMutable[vIdx];
        const instParamTys = updatedVariantElemConcreteTys[vIdx].map((t) => substTyList(ctorTyArgsInForall, t));
        const ctorArgs: Expr[] = instParamTys.map((pTy, i) =>
          vfMuts[i]
            ? {
                tag: 'alloc-ref',
                ty: pTy,
                init: { tag: 'bvar', idx: i, loc: vAst.l },
                loc: vAst.l,
              }
            : { tag: 'bvar', idx: i, loc: vAst.l }
        );
        let inner: Expr = {
          tag: 'lam',
          params: instParamTys,
          body: {
            tag: 'adt-ctor',
            adtId,
            varIdx: vIdx,
            tyArgs: ctorTyArgsInForall,
            allocId: undefined,
            args: ctorArgs,
            loc: vAst.l,
          },
          loc: vAst.l,
        };
        for (let i = 0; i < k; i++) {
          inner = { tag: 'ty-lam', body: inner, loc: vAst.l };
        }
        ctorExpr = inner;
        ctorTy = wrapForall(k, tyArrow(instParamTys, ctorDataTyInForall));
        ctorBodyITy = ityArrow(vfElemITys.map((f) => f.ty), selfAdtITy);
      }

      const cIdx = addExactDef(st, vd.name, ctorTy, ctorExpr, adtParamIds, ctorBodyITy, vAst.l);
      meta.variantCtorDefIdxs.push(cIdx);
      const cRef: GlobalValRef = {
        kind: 'def',
        defIdx: cIdx,
        scheme: st.pendingDefs[cIdx].scheme,
      };
      scope.values.set(vd.name, cRef);
      if (localModuleExports) localModuleExports.values.set(vd.name, cRef);
    }

    const allMethodNames: string[] = [];
    const sharedByName = new Map<string, A.SMethodField>();
    const withByVariantAndName: Map<string, A.SMethodField>[] = stmt.variants.map(() => new Map());

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      for (const m of v.withMembers) {
        if (!A.isSMethodField(m)) {
          throw new StaticCompileError('well-formed', 'Only method members are supported in with: blocks in Phase 3', m.l);
        }
        if (m.args.length < 1) {
          throw new StaticCompileError('well-formed', `Method '${m.name}' must declare at least a 'self' parameter`, m.l);
        }
        if (withByVariantAndName[vIdx].has(m.name)) {
          throw new StaticCompileError('duplicate-field', `Duplicate method '${m.name}' on variant '${v.name}'`, m.l);
        }
        withByVariantAndName[vIdx].set(m.name, m);
        if (!allMethodNames.includes(m.name)) allMethodNames.push(m.name);
      }
    }
    for (const m of stmt.sharedMembers) {
      if (!A.isSMethodField(m)) {
        throw new StaticCompileError('well-formed', 'Only method members are supported in sharing: blocks in Phase 3', m.l);
      }
      if (m.args.length < 1) {
        throw new StaticCompileError('well-formed', `Method '${m.name}' must declare at least a 'self' parameter`, m.l);
      }
      if (sharedByName.has(m.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate method '${m.name}' in sharing:`, m.l);
      }
      sharedByName.set(m.name, m);
      if (!allMethodNames.includes(m.name)) allMethodNames.push(m.name);
    }

    const adtTyBinders: IPolyBinder[] = adtParamIds.map((id) => ({ kind: 'ty' as const, id }));

    const methodBuildSpecs: {
      mName: string;
      defIdx: number;
      methodBinders: IPolyBinder[];
      canonicalScope: ScopeEnv;
      paramTys: ITy[];
      retTy: ITy;
      repMethod: A.SMethodField;
    }[] = [];

    for (const mName of allMethodNames) {
      const rep =
        sharedByName.get(mName) ??
        withByVariantAndName.find((mp) => mp.has(mName))!.get(mName)!;
      const nonSelfBinds = rep.args.slice(1);
      let mScope: ScopeEnv;
      let mBinders: IPolyBinder[];
      let fullParamTys: ITy[];
      let retTy: ITy;

      if (mName === '_equals') {
        const allVariantsCovered =
          sharedByName.has('_equals') ||
          (stmt.variants.length > 0 && withByVariantAndName.every((mp) => mp.has('_equals')));
        if (!allVariantsCovered) {
          throw new StaticTypeError(
            `Method '_equals' on '${stmt.name}' must be defined in 'sharing:' (or on every variant)`,
            rep.l
          );
        }
        if (rep.args.length !== 4) {
          throw new StaticTypeError(
            `Method '_equals' on '${stmt.name}' must take 4 parameters (self, other, eq, mode), got ${rep.args.length}`,
            rep.l
          );
        }
        const { eqResultTy, eqModeTy, eqCbTy } = resolveEqualityProtocolTys(st, rep.l);
        if (rep.params.length === k) {
          const polyRes = withPolyTypeParams(st, rep.params, adtScope, rep.params.map(() => 'ty' as const));
          mScope = polyRes.nextScope;
          mBinders = polyRes.binders;
        } else if (rep.params.length === 0) {
          mScope = adtScope;
          mBinders = Array.from({ length: k }, (_, idx) => ({
            kind: 'ty' as const,
            id: freshSkolemId(st),
            name: `_other_${stmt.params[idx].toname()}`,
          }));
        } else if (k === 0) {
          throw new StaticTypeError(
            `Method '_equals' on non-parametric '${stmt.name}' cannot declare type parameters`,
            rep.l
          );
        } else {
          throw new StaticTypeError(
            `Method '_equals' on '${stmt.name}' must declare ${k} fresh type parameter(s) for 'other' (or 0 if unannotated), got ${rep.params.length}`,
            rep.l
          );
        }
        const otherSkolems: ITy[] = mBinders.map((b, idx) => ({
          tag: 'skolem',
          id: b.id,
          name: b.name ?? `_other_${idx}`,
        }));
        const expectedOtherTy = makeAdtITy(st, adtId, otherSkolems);
        fullParamTys = [selfAdtITy, expectedOtherTy, eqCbTy, eqModeTy];
        retTy = eqResultTy;
      } else {
        const mKinds = inferTypeParamKinds(rep.params, [rep.ann], nonSelfBinds, rep.body);
        const polyRes = withPolyTypeParams(st, rep.params, adtScope, mKinds);
        mScope = polyRes.nextScope;
        mBinders = polyRes.binders;
        const paramOnlyTys = nonSelfBinds.map((b) => resolvePatternType(st, b, mScope, level + 1, [], undefined, true));
        retTy = A.isABlank(rep.ann)
          ? freshUVar(st, level + 1)
          : resolveAnn(st, rep.ann, mScope, level + 1, [], false, true);
        fullParamTys = [selfAdtITy, ...paramOnlyTys];
      }

      const allBinders: IPolyBinder[] = [...adtTyBinders, ...mBinders];
      const arrowITy = ityArrow(fullParamTys, retTy);
      const defIdx = st.pendingDefs.length;
      st.pendingDefs.push({
        slotKind: 'def',
        name: `${stmt.name}.${mName}`,
        binders: allBinders,
        kind: {
          tag: 'fun',
          paramTys: fullParamTys,
          paramBinders: rep.args.map((b) => ({
            name: A.isSBind(b) && !A.isSUnderscore(b.id) ? b.id.toname() : null,
          })),
          retTy,
        },
        scheme: { binders: allBinders, bodyTy: arrowITy },
        loc: rep.l,
      });
      meta.methods.set(mName, {
        name: mName,
        defIdx,
        adtParamIds,
        methodBinders: mBinders,
        paramTys: fullParamTys,
        retTy,
      });
      methodBuildSpecs.push({
        mName,
        defIdx,
        methodBinders: mBinders,
        canonicalScope: mScope,
        paramTys: fullParamTys,
        retTy,
        repMethod: rep,
      });
    }

    methodPhases.push((extraValues) => {
      for (const spec of methodBuildSpecs) {
        const { mName, defIdx, methodBinders, paramTys, retTy, repMethod } = spec;
        const hasAnyVariantOverride = withByVariantAndName.some((mp) => mp.has(mName));
        const sharedImpl = sharedByName.get(mName);

        const inferOneMethodBody = (
          impl: A.SMethodField,
          extraInnerFieldCount: number
        ): IExpr => {
          if (mName === '_equals') {
            if (impl.args.length !== 4) {
              throw new StaticTypeError(
                `Method '_equals' on '${stmt.name}' must take 4 parameters (self, other, eq, mode), got ${impl.args.length}`,
                impl.l
              );
            }
            if (impl.params.length !== 0 && impl.params.length !== methodBinders.length) {
              throw new StaticTypeError(
                k === 0
                  ? `Method '_equals' on non-parametric '${stmt.name}' cannot declare type parameters`
                  : `Method '_equals' on '${stmt.name}' must declare ${k} fresh type parameter(s) for 'other' (or 0 if unannotated), got ${impl.params.length}`,
                impl.l
              );
            }
          } else {
            if (impl.params.length !== methodBinders.length) {
              throw new StaticCompileError(
                'well-formed',
                `Method '${mName}' type parameter count mismatch across variants`,
                impl.l
              );
            }
            if (impl.args.length !== paramTys.length) {
              throw new StaticCompileError(
                'well-formed',
                `Method '${mName}' parameter count mismatch across variants`,
                impl.l
              );
            }
          }
          const implTypeMap = new Map(adtScope.typeParams);
          for (let i = 0; i < impl.params.length; i++) {
            implTypeMap.set(impl.params[i].toname(), {
              kind: methodBinders[i].kind,
              id: methodBinders[i].id,
              name: impl.params[i].toname(),
            });
          }
          const implScope: ScopeEnv = {
            values: (extraValues as Map<string, GlobalValRef> | undefined) ?? scope.values,
            types: scope.types,
            typeParams: implTypeMap,
            modules: scope.modules,
          };

          const dummyVariantEntries: LocalEntry[] = Array.from(
            { length: extraInnerFieldCount },
            () => ({ name: null, scheme: { binders: [], bodyTy: ityTop }, shadowedInFrame: false })
          );
          const lamEntries: LocalEntry[] = [];
          const destructOps: DestructOp[] = [];
          const frameNames = new Map<string, boolean>();
          const adtParamIdSet = mName === '_equals' && adtParamIds.length > 0 ? new Set(adtParamIds) : undefined;

          for (let i = 0; i < impl.args.length; i++) {
            const b = impl.args[i];
            const expectedPTy = paramTys[i];
            const resolvedPTy = resolvePatternType(st, b, implScope, level + 1, [], expectedPTy, true);
            constrainSub(st, expectedPTy, resolvedPTy, b.l);
            if (mName === '_equals') {
              constrainSub(st, resolvedPTy, expectedPTy, b.l);
              if (
                i === 1 &&
                adtParamIdSet !== undefined &&
                ityMentionsBinderIds(resolvedPTy, adtParamIdSet, new Set(), new Set()) !== undefined
              ) {
                throw new StaticTypeError(
                  `Method '_equals' parameter 'other' on '${stmt.name}' must use fresh type parameters rather than '${stmt.name}''s own type parameters`,
                  b.l
                );
              }
            }
            if (A.isSBind(b)) {
              const nm = A.isSUnderscore(b.id) ? null : b.id.toname();
              if (nm !== null) {
                for (let j = 0; j < lamEntries.length; j++) {
                  if (lamEntries[j].name === nm && !lamEntries[j].shadowedInFrame) {
                    if (!b.shadows) {
                      throw new StaticCompileError('duplicate-binding', `Duplicate parameter '${nm}' without shadow`, b.l);
                    }
                    lamEntries[j].shadowedInFrame = true;
                  }
                }
                frameNames.set(nm, true);
              }
              lamEntries.push({
                name: nm,
                scheme: { binders: [], bodyTy: expectedPTy },
                shadowedInFrame: false,
              });
            } else {
              lamEntries.push({
                name: null,
                scheme: { binders: [], bodyTy: expectedPTy },
                shadowedInFrame: false,
              });
              const slotIdx = extraInnerFieldCount + i;
              planDestructuringFromSlot(
                b,
                (added) => added + slotIdx,
                expectedPTy,
                destructOps,
                frameNames
              );
            }
          }

          const baseCtx = [...dummyVariantEntries, ...lamEntries];
          if (!A.isABlank(impl.ann)) {
            const implRet = resolveAnn(st, impl.ann, implScope, level + 1, baseCtx, false, true);
            constrainSub(st, implRet, retTy, impl.l);
            if (mName === '_equals') {
              constrainSub(st, retTy, implRet, impl.l);
            }
          }
          const { iexpr: bIr, ty: bTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
            inferExpr(st, impl.body, innerCtx, implScope, level + 1, retTy)
          );
          constrainSub(st, bTy, retTy, impl.l);
          return bIr;
        };

        let finalBodyIr: IExpr;
        if (!hasAnyVariantOverride && sharedImpl !== undefined) {
          finalBodyIr = inferOneMethodBody(sharedImpl, 0);
        } else {
          const branches: ICasesBranch[] = [];
          for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
            const vImpl = withByVariantAndName[vIdx].get(mName);
            if (vImpl !== undefined) {
              const fCount = meta.variants[vIdx].fields.length;
              branches.push({
                varIdx: vIdx,
                body: inferOneMethodBody(vImpl, fCount),
              });
            }
          }
          const allCovered = branches.length === stmt.variants.length;
          let elseBr: IExpr | undefined = undefined;
          if (!allCovered) {
            if (sharedImpl !== undefined) {
              elseBr = inferOneMethodBody(sharedImpl, 0);
            } else {
              elseBr = mkRaiseFieldNotFoundIExpr(mName, repMethod.l);
            }
          }
          finalBodyIr = {
            tag: 'icases',
            adtId,
            tyArgs: adtSkolems,
            scrutExpectedTy: selfAdtITy,
            retTy,
            scrut: { tag: 'ibvar', idx: 0, ty: selfAdtITy, loc: repMethod.l },
            branches,
            elseBranch: elseBr,
            loc: repMethod.l,
          };
        }

        const finalizedMethodBinders = finalizeBindersAvoids(st, methodBinders);
        const finalizedAllBinders: IPolyBinder[] = [...adtTyBinders, ...finalizedMethodBinders];
        const def = st.pendingDefs[defIdx] as PendingDef;
        def.binders = finalizedAllBinders;
        def.scheme = { binders: finalizedAllBinders, bodyTy: def.scheme.bodyTy };
        meta.methods.set(mName, {
          name: mName,
          defIdx,
          adtParamIds,
          methodBinders: finalizedMethodBinders,
          paramTys,
          retTy,
        });
        if (def.kind.tag === 'fun') {
          def.kind.body = finalBodyIr;
        }
        allGroupMethodBodyTys.push(def.scheme.bodyTy);
      }
    });
  }

  const runMethodsAndHooks = (
    extraValues?: ReadonlyMap<string, GlobalValRef>,
    skipDirectionalDefault: boolean = false
  ): readonly ITy[] => {
    st.funOrMethodNesting++;
    try {
      for (const runMethods of methodPhases) {
        runMethods(extraValues);
      }
      flushDeferredPolyDots(st, false);
      if (!skipDirectionalDefault && allGroupMethodBodyTys.length > 0) {
        defaultDirectionalAndGeneralize(st, allGroupMethodBodyTys, level, [], false);
      }
    } finally {
      st.funOrMethodNesting--;
    }

    for (const ent of entries) {
      if (ent.blankFieldUVars.length === 0) continue;
      st.pendingBlankAdtFinalizers.push(() => {
        for (const uv of ent.blankFieldUVars) {
          if (deref(uv).tag === 'uvar') {
            unify(st, uv, ityTop, ent.stmt.l);
          }
        }
        const { stmt, adtId, meta } = ent;
        const ctorDataTy = tyData(adtId, []);
        for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
          const vd = meta.variants[vIdx];
          if (vd.isSingleton) continue;
          const vAst = stmt.variants[vIdx];
          const vfElemITys = meta.variantElemITys[vIdx];
          const vfMuts = meta.variantFieldMutable[vIdx];
          for (const f of vfElemITys) {
            const badCapture = ityMentionsDisallowedSkolem(f.ty, new Set());
            if (badCapture !== undefined) {
              throw new StaticCompileError(
                'bad-type-annotation',
                `Local data declaration '${stmt.name}' cannot capture outer type parameter '${badCapture}'`,
                vAst.l
              );
            }
          }
          const instParamTys = vfElemITys.map((f) => zonkTy(f.ty, EMPTY_ZONK_STACKS));
          for (const pTy of instParamTys) {
            if (!noSurfaceMeth(pTy)) {
              throw new StaticCompileError('bad-type-annotation', 'Bare method types cannot appear directly in ADT variant fields', vAst.l);
            }
          }
          meta.variants[vIdx] = {
            ...vd,
            fields: instParamTys.map((pTy, i) => ({
              name: vfElemITys[i].name,
              ty: vfMuts[i] ? tyRef(pTy) : pTy,
            })),
          };
          const ctorArgs: Expr[] = instParamTys.map((pTy, i) =>
            vfMuts[i]
              ? {
                  tag: 'alloc-ref',
                  ty: pTy,
                  init: { tag: 'bvar', idx: i, loc: vAst.l },
                  loc: vAst.l,
                }
              : { tag: 'bvar', idx: i, loc: vAst.l }
          );
          const cIdx = meta.variantCtorDefIdxs[vIdx];
          const cSlot = st.pendingDefs[cIdx] as PendingDef;
          const newCtorTy = tyArrow(instParamTys, ctorDataTy);
          cSlot.closedTy = newCtorTy;
          cSlot.kind = {
            tag: 'exact-ir',
            ty: newCtorTy,
            body: {
              tag: 'lam',
              params: instParamTys,
              body: {
                tag: 'adt-ctor',
                adtId,
                varIdx: vIdx,
                tyArgs: [],
                allocId: undefined,
                args: ctorArgs,
                loc: vAst.l,
              },
              loc: vAst.l,
            },
          };
        }
      });
    }

    return allGroupMethodBodyTys;
  };

  if (deferredMethodSink !== undefined) {
    deferredMethodSink.push(runMethodsAndHooks);
  } else {
    runMethodsAndHooks();
  }
}

function resolveEqualityProtocolTys(
  st: InferContext,
  loc: Loc
): { readonly eqResultTy: ITy; readonly eqModeTy: ITy; readonly eqCbTy: ITy } {
  let eqResAdtId: number | undefined = undefined;
  let eqModeAdtId: number | undefined = undefined;
  const eqMod =
    getLoadedTroveWithDep(st, 'equality') ??
    (!st.compilingTroveSet.has('equality') ? compileTroveModule(st, 'equality', loc) : undefined);
  if (eqMod !== undefined) {
    eqResAdtId = eqMod.adts.get('EqualityResult');
    eqModeAdtId = eqMod.adts.get('EqualityMode');
  }
  if (eqResAdtId === undefined || eqModeAdtId === undefined) {
    for (let i = 0; i < st.adts.length; i++) {
      const am = st.adts[i];
      if (
        eqResAdtId === undefined &&
        am.name === 'EqualityResult' &&
        am.paramIds.length === 0 &&
        am.variants.length === 3 &&
        am.variants[0].name === 'Equal' &&
        am.variants[1].name === 'NotEqual' &&
        am.variants[2].name === 'Unknown'
      ) {
        eqResAdtId = am.adtId;
      } else if (
        eqModeAdtId === undefined &&
        am.name === 'EqualityMode' &&
        am.paramIds.length === 0 &&
        am.variants.length === 2 &&
        am.variants[0].name === 'EqualAlways' &&
        am.variants[1].name === 'EqualNow'
      ) {
        eqModeAdtId = am.adtId;
      }
    }
  }
  if (eqResAdtId === undefined || eqModeAdtId === undefined) {
    throw new StaticTypeError(
      "Method '_equals' requires 'EqualityResult' and 'EqualityMode' from 'equality'",
      loc
    );
  }
  const eqResultTy = makeAdtITy(st, eqResAdtId, []);
  const eqModeTy = makeAdtITy(st, eqModeAdtId, []);
  const eqCbTy = ityArrow([ityTop, ityTop], eqResultTy);
  return { eqResultTy, eqModeTy, eqCbTy };
}

export function describeTypeBinding(st: InferContext, label: string, tb: TypeBinding | undefined): string {
  if (!tb) return `type ${label}`;
  if (tb.kind === 'alias') {
    const { cBinders, innerStacks } = pushBindersToZonkStacks(tb.binders, EMPTY_ZONK_STACKS);
    const zTy = wrapPolyBinders(cBinders, zonkTy(tb.body, innerStacks));
    const fmtStr = formatSurfaceTy(zTy, st.adts, { multiline: true, maxWidth: 72 });
    return `type ${label} = ${fmtStr}`;
  }
  if (tb.kind === 'refine') {
    const rm = st.refines[tb.refineId];
    if (!rm) return `refine ${label}`;
    const tpPart =
      rm.binders.length > 0
        ? `<${rm.binders.map((b, idx) => b.name ?? `T${idx + 1}`).join(', ')}>`
        : '';
    const vpPart =
      rm.valParams.length > 0
        ? `(${rm.valParams.map((vp) => `${vp.name} :: ${formatITyForUser(st, vp.ty)}`).join(', ')})`
        : '';
    return `refine ${rm.name}${tpPart}${vpPart} from ${formatITyForUser(st, rm.baseTy)}`;
  }
  const meta = st.adts[tb.adtId];
  if (!meta) return `type ${label}`;
  const arity = Math.max(meta.paramIds.length, meta.variances.length);
  const adtStacks: ZonkStacks = {
    ty: [...meta.paramIds].reverse(),
    key: [],
    row: [],
    keyAvoids: [],
    rowAvoids: [],
  };
  const formatWithParamHeader = (innerTy: Ty): string => {
    const wrapped = wrapForall(arity, innerTy);
    const full = formatSurfaceTy(wrapped, st.adts);
    const closeIdx = arity > 0 ? full.indexOf('>') : -1;
    return closeIdx >= 0 ? full.slice(closeIdx + 1) : full;
  };
  const sampleHdr = arity > 0 ? formatSurfaceTy(wrapForall(arity, tyNum), st.adts).slice(0, -'Number'.length) : '';
  const vStrs = meta.variants.map((v, vi) => {
    const vfs = meta.variantFieldITys[vi] ?? [];
    if (v.isSingleton || vfs.length === 0) return v.name;
    const fParts = vfs.map((vf, fi) => {
      const fTy: Ty = v.fields && v.fields[fi] !== undefined
        ? v.fields[fi].ty
        : zonkTy(vf.ty, adtStacks);
      return `${vf.name} :: ${formatWithParamHeader(fTy)}`;
    });
    return `${v.name}(${fParts.join(', ')})`;
  });
  return `data ${meta.name}${sampleHdr}: ${vStrs.join(' | ')}`;
}
