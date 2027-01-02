import * as A from '../ast';
import { Loc } from '../srcloc';
import { BUILTIN_TYPE_CTOR_NAMES, lookupBuiltin } from './builtins';
import { StaticCompileError } from './errors';
import {
  applyDestructOps,
  buildCallableArrowITy,
  buildCallableParams,
  describeTypeBinding,
  elaborateSDataGroup,
  ityMentionsDisallowedSkolem,
  openExpectedArrowRet,
  planDestructuringFromSlot,
  resolveAnn,
  resolvePatternType,
  withPolyTypeParams,
} from './infer-ann';
import { inferCheckBlockExpr, mkAppendTopOutput } from './infer-check';
import {
  InferContext,
  addExactDef,
  addValSlot,
  checkRefineBaseDeeplyImmutable,
  freshSkolemId,
  freshUVar,
  lookupLocal,
  withDiagContext,
} from './infer-context';
import { detectCtorOrigin, inferExpr, tryResolveModuleExprChain } from './infer-expr';
import {
  bodyReturnLoc,
  collectFreeTargetRefsInBind,
  collectFreeTargetRefsInDataMethods,
  bindNamesInPat,
  collectFreeTargetRefsInExpr,
  collectMethodNamesInDatas,
  inferTypeParamKinds,
  inferTypeParamKindsForScc,
  stratifyFunAndDataSCCs,
  stratifyFunGroupSCCs,
  unwrapParens,
} from './infer-prepass';
import { inferGlobalRefExpr } from './infer-tables';
import {
  DestructOp,
  EMPTY_ZONK_STACKS,
  GlobalValRef,
  IColKey,
  IExpr,
  IFixSig,
  IPolyBinder,
  ISchema,
  ITy,
  LocalEntry,
  ModuleExports,
  PendingDef,
  PolyScheme,
  RefineMeta,
  RefineValParam,
  ScopeEnv,
  SkolemSubstMaps,
  TypeBinding,
  TypeParamBinding,
  abstractLocalSymsToArrowParams,
  computeRefineVariances,
  deref,
  derefKey,
  exitToOuterCtxITy,
  hasActiveUVar,
  isPolySafeIExpr,
  ityArrow,
  ityBool,
  ityContainsRefine,
  ityNothing,
  ityRef,
  ityStr,
  ityTop,
  ityTuple,
  noISurfaceMeth,
  normalizeISchema,
  substSkolemsAll,
  substSkolemsColKey,
  unfoldRefineAll,
  wrapPolyBindersITy,
} from './infer-types';
import {
  addUniqueIColKey,
  applyIPolyApps,
  constrainSub,
  defaultDirectionalAndGeneralize,
  finalizeBindersAvoids,
  flushDeferredPolyDots,
  instantiateScheme,
  resolveModuleDeferredDotsAndBlankAdts,
  unify,
  wrapIPolyLams,
  zonkTy,
} from './infer-unify';
import { Lit, tyNothing } from './ir';
import { isSRefine, isSSection } from './parse';

function funBodyRefsToFuns(f: A.SFun, funNames: ReadonlySet<string>): Set<string> {
  const shadowed = new Set<string>();
  for (const a of f.args) bindNamesInPat(a, shadowed);
  const out = new Set<string>();
  collectFreeTargetRefsInExpr(f.body, funNames, shadowed, out);
  return out;
}

function funClosureFrom(
  seeds: Iterable<string>,
  funsByName: ReadonlyMap<string, A.SFun>,
  funNames: ReadonlySet<string>,
  memo: Map<string, Set<string>>
): Set<string> {
  const seen = new Set<string>();
  const work = [...seeds];
  while (work.length > 0) {
    const nm = work.pop()!;
    if (seen.has(nm)) continue;
    const f = funsByName.get(nm);
    if (f === undefined) continue;
    seen.add(nm);
    let refs = memo.get(nm);
    if (refs === undefined) {
      refs = funBodyRefsToFuns(f, funNames);
      memo.set(nm, refs);
    }
    for (const r of refs) if (!seen.has(r)) work.push(r);
  }
  return seen;
}

function hoistFunsAcrossRecsAndChecks(stmts: readonly A.Expr[]): readonly A.Expr[] {
  const isRunMember = (s: A.Expr): boolean => A.isSFun(s) || A.isSRec(s) || A.isSCheck(s) || A.isSContract(s);
  if (!stmts.some((s) => A.isSRec(s) || A.isSCheck(s))) return stmts;
  const out: A.Expr[] = [];
  let i = 0;
  while (i < stmts.length) {
    if (!isRunMember(stmts[i])) {
      out.push(stmts[i]);
      i++;
      continue;
    }
    let j = i;
    while (j < stmts.length && isRunMember(stmts[j])) j++;
    out.push(...reorderFunRun(stmts.slice(i, j)));
    i = j;
  }
  return out;
}

function reorderFunRun(run: readonly A.Expr[]): readonly A.Expr[] {
  const units: { readonly stmts: A.Expr[]; readonly fun?: A.SFun; readonly rec?: A.SRec }[] = [];
  let pendingContracts: A.Expr[] = [];
  for (const s of run) {
    if (A.isSContract(s)) {
      pendingContracts.push(s);
      continue;
    }
    units.push({
      stmts: [...pendingContracts, s],
      fun: A.isSFun(s) ? s : undefined,
      rec: A.isSRec(s) ? s : undefined,
    });
    pendingContracts = [];
  }
  const trailing = pendingContracts;
  const funUnits = units.filter((u) => u.fun !== undefined);
  if (funUnits.length < 2 || funUnits.length === units.length) return run;
  const funsByName = new Map<string, A.SFun>();
  for (const u of funUnits) funsByName.set(u.fun!.name, u.fun!);
  if (funsByName.size !== funUnits.length) return run;
  const funNames = new Set(funsByName.keys());
  const memo = new Map<string, Set<string>>();
  const unitIdxOfFun = new Map<string, number>();
  units.forEach((u, idx) => {
    if (u.fun !== undefined) unitIdxOfFun.set(u.fun.name, idx);
  });
  const stayInPlace = new Set<string>();
  units.forEach((u, idx) => {
    if (u.rec === undefined) return;
    const seeds = new Set<string>();
    collectFreeTargetRefsInExpr(u.rec.value, funNames, new Set<string>(), seeds);
    for (const nm of funClosureFrom(seeds, funsByName, funNames, memo)) {
      if (unitIdxOfFun.get(nm)! > idx) stayInPlace.add(nm);
    }
  });
  const firstFunIdx = units.findIndex((u) => u.fun !== undefined);
  const hoisted = funUnits.filter((u) => !stayInPlace.has(u.fun!.name));
  const hoistedSet = new Set(hoisted);
  const reordered: A.Expr[] = [];
  units.forEach((u, idx) => {
    if (idx === firstFunIdx) {
      for (const h of hoisted) reordered.push(...h.stmts);
      if (!hoistedSet.has(u)) reordered.push(...u.stmts);
      return;
    }
    if (hoistedSet.has(u)) return;
    reordered.push(...u.stmts);
  });
  reordered.push(...trailing);
  return reordered;
}

export function inferBlock(st: InferContext, 
  blockLoc: Loc,
  stmts0: readonly A.Expr[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  isTopLevel: boolean,
  moduleExports?: ModuleExports,
  expectedTy?: ITy,
  logTopOutputs: boolean = false,
  isQueryRootBlock: boolean = false
): { iexpr: IExpr; ty: ITy } {
  if (!isTopLevel) {
    const badSec = stmts0.find(isSSection);
    if (badSec !== undefined) {
      throw new StaticCompileError(
        'well-formed',
        'Non-top-level section declaration is not allowed',
        badSec.l
      );
    }
  }
  let stmts = stmts0.some(isSSection) ? stmts0.filter((s) => !isSSection(s)) : stmts0;
  const deferredTopChecks: A.SCheck[] = [];
  if (isTopLevel && stmts.length > 1) {
    const boundCounts = new Map<string, number>();
    const bump = (nm: string): void => {
      boundCounts.set(nm, (boundCounts.get(nm) ?? 0) + 1);
    };
    for (const stmtItem of stmts) {
      const uStmtItem: unknown = stmtItem;
      if (A.isSType(stmtItem)) {
        bump(stmtItem.name.toname());
      } else if (isSRefine(uStmtItem)) {
        bump(uStmtItem.name.toname());
      } else if (A.isSData(stmtItem)) {
        bump(stmtItem.name);
        bump(A.makeCheckerName(stmtItem.name));
        for (const v of stmtItem.variants) {
          bump(v.name);
          bump(A.makeCheckerName(v.name));
        }
      } else if (A.isSFun(stmtItem)) {
        bump(stmtItem.name);
      } else if (
        (A.isSLet(stmtItem) || A.isSVar(stmtItem) || A.isSRec(stmtItem)) &&
        A.isSBind(stmtItem.name) &&
        !A.isSUnderscore(stmtItem.name.id)
      ) {
        bump(stmtItem.name.id.toname());
      }
    }
    const knownTypes = new Set<string>([
      ...scope.types.keys(),
      ...BUILTIN_TYPE_CTOR_NAMES,
    ]);
    const annRefsOnlyKnownTypes = (ann: A.Ann): boolean => {
      if (A.isABlank(ann) || A.isAAny(ann)) return true;
      if (A.isAName(ann)) return knownTypes.has(ann.id.toname());
      if (A.isATypeVar(ann)) return true;
      if (A.isAApp(ann)) {
        return annRefsOnlyKnownTypes(ann.ann) && ann.args.every(annRefsOnlyKnownTypes);
      }
      if (A.isAArrow(ann)) {
        return ann.args.every(annRefsOnlyKnownTypes) && annRefsOnlyKnownTypes(ann.ret);
      }
      if (A.isATuple(ann)) {
        return ann.fields.every(annRefsOnlyKnownTypes);
      }
      if (A.isARecord(ann)) {
        return ann.fields.every((f) => annRefsOnlyKnownTypes(f.ann));
      }
      return false;
    };
    const hoisted: A.Expr[] = [];
    const rest: A.Expr[] = [];
    for (const stmtItem of stmts0) {
      if (
        A.isSData(stmtItem) &&
        stmtItem.params.length === 0 &&
        stmtItem.sharedMembers.length === 0 &&
        stmtItem._check === undefined &&
        stmtItem.mixins.length === 0 &&
        stmtItem.variants.every(
          (v) =>
            v.withMembers.length === 0 &&
            (A.isSSingletonVariant(v) ||
              v.members.every((m) => A.isSBind(m.bind) && annRefsOnlyKnownTypes(m.bind.ann)))
        ) &&
        (boundCounts.get(stmtItem.name) ?? 0) === 1 &&
        (boundCounts.get(A.makeCheckerName(stmtItem.name)) ?? 0) === 1 &&
        stmtItem.variants.every(
          (v) => (boundCounts.get(v.name) ?? 0) === 1 && (boundCounts.get(A.makeCheckerName(v.name)) ?? 0) === 1
        )
      ) {
        knownTypes.add(stmtItem.name);
        hoisted.push(stmtItem);
      } else {
        rest.push(stmtItem);
      }
    }
    if (hoisted.length > 0 && rest.length > 0) {
      stmts = [...hoisted, ...rest];
    }
  }
  if (stmts.length > 1) {
    let seenCheck = false;
    let hasCheckBeforeNonCheck = false;
    for (const s of stmts) {
      if (A.isSCheck(s)) seenCheck = true;
      else if (seenCheck) {
        hasCheckBeforeNonCheck = true;
        break;
      }
    }
    if (hasCheckBeforeNonCheck) {
      const nonChk: A.Expr[] = [];
      for (const s of stmts) {
        if (A.isSCheck(s)) deferredTopChecks.push(s);
        else nonChk.push(s);
      }
      stmts = nonChk;
    }
  }
  const isLetrecGroupMember = (s: A.Expr): boolean =>
    A.isSRec(s) ||
    A.isSFun(s) ||
    A.isSData(s) ||
    isSRefine(s) ||
    A.isSType(s) ||
    A.isSContract(s) ||
    A.isSCheck(s);

  if (stmts.some((s) => A.isSRec(s))) {
    const reordered: A.Expr[] = [];
    let si = 0;
    while (si < stmts.length) {
      if (!isLetrecGroupMember(stmts[si])) {
        reordered.push(stmts[si]);
        si++;
        continue;
      }
      let sj = si;
      let segHasRec = false;
      let segHasTypeOrData = false;
      while (sj < stmts.length && isLetrecGroupMember(stmts[sj])) {
        if (A.isSRec(stmts[sj])) segHasRec = true;
        if (A.isSType(stmts[sj]) || A.isSData(stmts[sj])) segHasTypeOrData = true;
        sj++;
      }
      if (segHasRec && segHasTypeOrData) {
        const early: A.Expr[] = [];
        const late: A.Expr[] = [];
        for (let k = si; k < sj; k++) {
          const cur = stmts[k];
          const uCur: unknown = cur;
          if (
            A.isSType(cur) ||
            (isSRefine(uCur) && uCur.body === undefined && uCur._check === undefined) ||
            (A.isSData(cur) &&
              cur.sharedMembers.length === 0 &&
              cur._check === undefined &&
              cur.mixins.length === 0 &&
              cur.variants.every((v) => v.withMembers.length === 0))
          ) {
            early.push(cur);
          } else {
            late.push(cur);
          }
        }
        reordered.push(...early, ...late);
      } else {
        for (let k = si; k < sj; k++) reordered.push(stmts[k]);
      }
      si = sj;
    }
    stmts = reordered;
  }

  stmts = hoistFunsAcrossRecsAndChecks(stmts);

  interface PendingTopDataMethodGroup {
    readonly run: (
      extraValues?: ReadonlyMap<string, GlobalValRef>,
      skipDirectionalDefault?: boolean
    ) => readonly ITy[];
    readonly funRefs: ReadonlySet<string>;
    readonly methodNames: ReadonlySet<string>;
  }
  const pendingContracts = new Map<string, { binders: IPolyBinder[]; ty: ITy; loc: Loc }>();
  const pendingTopDataMethods: PendingTopDataMethodGroup[] = [];

  interface ForwardSlotPlan {
    readonly stmtIdx: number;
    readonly segStart: number;
    readonly name: string;
    readonly isFun: boolean;
    elemTy: ITy;
    readonly refKind: 'forward';
    readonly loc: Loc;
    topDefIdx?: number;
    localDepth?: number;
  }

  const forwardByStmtIdx = new Map<number, ForwardSlotPlan>();
  const forwardFunsBySeg = new Map<number, Map<string, ForwardSlotPlan>>();
  const forwardPlansBySegStart = new Map<number, ForwardSlotPlan[]>();
  const stmtToSegStart = new Map<number, number>();
  const enteredSegments = new Set<number>();

  if (stmts.length > 0) {
    let si = 0;
    while (si < stmts.length) {
      if (!isLetrecGroupMember(stmts[si])) {
        si++;
        continue;
      }
      let sj = si;
      let segHasRec = false;
      while (sj < stmts.length && isLetrecGroupMember(stmts[sj])) {
        if (A.isSRec(stmts[sj])) segHasRec = true;
        stmtToSegStart.set(sj, si);
        sj++;
      }
      if (segHasRec) {
        const segPlans: ForwardSlotPlan[] = [];
        const segFunMap = new Map<string, ForwardSlotPlan>();
        const funNamesInSeg = new Map<string, { idx: number; loc: Loc }>();
        for (let k = si; k < sj; k++) {
          const cur = stmts[k];
          if (A.isSFun(cur) && !funNamesInSeg.has(cur.name)) {
            funNamesInSeg.set(cur.name, { idx: k, loc: cur.l });
          }
        }
        const neededFuns = new Set<string>();
        const allFunTargets = new Set<string>(funNamesInSeg.keys());
        const segFunsByName = new Map<string, A.SFun>();
        for (let k = si; k < sj; k++) {
          const cur = stmts[k];
          if (A.isSFun(cur) && !segFunsByName.has(cur.name)) segFunsByName.set(cur.name, cur);
        }
        const segFunRefMemo = new Map<string, Set<string>>();
        const seenNames = new Set<string>();
        for (let k = si; k < sj; k++) {
          const cur = stmts[k];
          if (A.isSRec(cur) && A.isSBind(cur.name) && !A.isSUnderscore(cur.name.id)) {
            const nm = cur.name.id.toname();
            if (!seenNames.has(nm)) {
              seenNames.add(nm);
              const plan: ForwardSlotPlan = {
                stmtIdx: k,
                segStart: si,
                name: nm,
                isFun: false,
                elemTy: freshUVar(st, level),
                refKind: 'forward',
                loc: cur.l,
              };
              forwardByStmtIdx.set(k, plan);
              segPlans.push(plan);
            }
            if (allFunTargets.size > 0) {
              const recDirect = new Set<string>();
              collectFreeTargetRefsInExpr(cur.value, allFunTargets, new Set<string>(), recDirect);
              const recFree = funClosureFrom(recDirect, segFunsByName, allFunTargets, segFunRefMemo);
              for (const fnm of recFree) {
                const fInfo = funNamesInSeg.get(fnm);
                if (fInfo && fInfo.idx > k) {
                  neededFuns.add(fnm);
                }
              }
            }
          }
        }
        for (const fnm of neededFuns) {
          if (seenNames.has(fnm)) continue;
          const fInfo = funNamesInSeg.get(fnm)!;
          const fPlan: ForwardSlotPlan = {
            stmtIdx: fInfo.idx,
            segStart: si,
            name: fnm,
            isFun: true,
            elemTy: freshUVar(st, level),
            refKind: 'forward',
            loc: fInfo.loc,
          };
          segFunMap.set(fnm, fPlan);
          segPlans.push(fPlan);
        }
        if (segPlans.length > 0) {
          forwardPlansBySegStart.set(si, segPlans);
        }
        if (segFunMap.size > 0) {
          forwardFunsBySeg.set(si, segFunMap);
        }
      }
      si = sj;
    }
  }

  function runDeferredTopChecksAfter(
    baseRes: { iexpr: IExpr; ty: ITy },
    curCtx: readonly LocalEntry[],
    curScope: ScopeEnv
  ): { iexpr: IExpr; ty: ITy } {
    if (deferredTopChecks.length === 0) return baseRes;
    const innerCtx: LocalEntry[] = [
      { name: null, scheme: { binders: [], bodyTy: baseRes.ty }, shadowedInFrame: false },
      ...curCtx,
    ];
    let tail: IExpr = { tag: 'ibvar', idx: 0, ty: baseRes.ty, loc: blockLoc };
    for (let ci = deferredTopChecks.length - 1; ci >= 0; ci--) {
      const chk = deferredTopChecks[ci];
      const { iexpr: chkIr } = inferExpr(st, chk, innerCtx, curScope, level);
      tail = { tag: 'iseq', first: chkIr, second: tail, loc: chk.l };
    }
    return {
      iexpr: { tag: 'ilet', ty: baseRes.ty, val: baseRes.iexpr, body: tail, loc: blockLoc },
      ty: baseRes.ty,
    };
  }

  type BlockRes = { iexpr: IExpr; ty: ITy };
  type BlockStep =
    | { readonly done: true; readonly res: BlockRes }
    | {
        readonly done: false;
        readonly nextIdx: number;
        readonly nextCtx: readonly LocalEntry[];
        readonly nextScope: ScopeEnv;
        readonly incFunNesting?: boolean;
        readonly wrap?: (res: BlockRes) => BlockRes;
      };

  let pendingFunNestingDecs = 0;

  function stepOnce(
    idx: number,
    curCtx: readonly LocalEntry[],
    curScope: ScopeEnv
  ): BlockStep {
    if (idx >= stmts.length) {
      if (!isTopLevel) {
        throw new StaticCompileError('well-formed', 'Block must end with an expression', blockLoc);
      }
      if (isQueryRootBlock && st.queryState.scheme === undefined && st.queryState.typeDef === undefined) {
        const errLoc = stmts.length > 0 ? stmts[stmts.length - 1].l : blockLoc;
        throw new StaticCompileError('well-formed', 'Type query expects an expression, not a definition', errLoc);
      }
      for (const [cName, cInfo] of pendingContracts) {
        throw new StaticCompileError('well-formed', `Contract for '${cName}' has no matching definition`, cInfo.loc);
      }
      return {
        done: true,
        res: runDeferredTopChecksAfter(
          {
            iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: blockLoc },
            ty: ityNothing,
          },
          curCtx,
          curScope
        ),
      };
    }

    const segPlans = !enteredSegments.has(idx) ? forwardPlansBySegStart.get(idx) : undefined;
    if (segPlans && segPlans.length > 0) {
      enteredSegments.add(idx);
      if (isTopLevel && moduleExports && curCtx.length === 0) {
        const nextValues = new Map(curScope.values);
        for (const fwd of segPlans) {
          const tlId = addValSlot(st, 
            fwd.name,
            ityRef(fwd.elemTy),
            { tag: 'ialloc_uninit', elemTy: fwd.elemTy, name: fwd.name, loc: fwd.loc },
            fwd.loc
          );
          fwd.topDefIdx = tlId;
          const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy: fwd.elemTy, mutable: false };
          nextValues.set(fwd.name, tlRef);
          moduleExports.values.set(fwd.name, tlRef);
        }
        const segScope: ScopeEnv = {
          values: nextValues,
          types: curScope.types,
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        return { done: false, nextIdx: idx, nextCtx: curCtx, nextScope: segScope };
      }
      let segCtx = curCtx;
      for (const fwd of segPlans) {
        fwd.localDepth = segCtx.length;
        segCtx = [
          {
            name: fwd.name,
            scheme: { binders: [], bodyTy: fwd.elemTy },
            refKind: fwd.refKind,
            shadowedInFrame: false,
          },
          ...segCtx,
        ];
      }
      return {
        done: false,
        nextIdx: idx,
        nextCtx: segCtx,
        nextScope: curScope,
        wrap: (segRes) => {
          let wrappedIr = segRes.iexpr;
          for (let i = segPlans.length - 1; i >= 0; i--) {
            const fwd = segPlans[i];
            wrappedIr = {
              tag: 'ilet',
              ty: ityRef(fwd.elemTy),
              val: { tag: 'ialloc_uninit', elemTy: fwd.elemTy, name: fwd.name, loc: fwd.loc },
              body: wrappedIr,
              loc: fwd.loc,
              binderMeta: { name: fwd.name, isPolyOrRef: true },
            };
          }
          return { iexpr: wrappedIr, ty: segRes.ty };
        },
      };
    }

    const stmt = stmts[idx];

    if (A.isSNewtype(stmt)) {
      throw new StaticCompileError(
        'unsupported-newtype',
        "'newtype' is not supported in Static Pyret; use a 'data' definition instead",
        stmt.l
      );
    }

    if (A.isSType(stmt)) {
      if (!isTopLevel && idx === stmts.length - 1) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a type definition', stmt.l);
      }
      const nextTypes = new Map(curScope.types);
      const nextScope: ScopeEnv = {
        values: curScope.values,
        types: nextTypes,
        typeParams: curScope.typeParams,
        modules: curScope.modules,
      };
      const pKinds = inferTypeParamKinds(stmt.params, [stmt.ann]);
      const { nextScope: aliasScope, binders: rawBinders } = withPolyTypeParams(st, stmt.params, nextScope, pKinds);
      const resolved = resolveAnn(st, stmt.ann, aliasScope, level, curCtx, false, false);
      const binders = finalizeBindersAvoids(st, rawBinders);
      const tb: TypeBinding = { kind: 'alias', binders, body: resolved };
      nextTypes.set(stmt.name.toname(), tb);
      if (isTopLevel && moduleExports) {
        moduleExports.types.set(stmt.name.toname(), tb);
      }
      return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
    }

    const uStmt: unknown = stmt;
    if (isSRefine(uStmt)) {
      const stmt = uStmt;
      if (!isTopLevel) {
        throw new StaticCompileError('well-formed', 'Non-top-level refine declaration is not allowed', stmt.l);
      }
      const rfName = stmt.name.toname();
      const nextTypes = new Map(curScope.types);
      const nextScope: ScopeEnv = {
        values: new Map(curScope.values),
        types: nextTypes,
        typeParams: curScope.typeParams,
        modules: curScope.modules,
      };
      const rfKinds = inferTypeParamKinds(stmt.params, [stmt.baseAnn], stmt.valParams, stmt.body);
      for (let ki = 0; ki < rfKinds.length; ki++) {
        if (rfKinds[ki] !== 'ty') {
          throw new StaticCompileError(
            'bad-type-annotation',
            `Type parameter '${stmt.params[ki].toname()}' in 'refine ${rfName}' must be a value type, not a table column key or row variable`,
            stmt.l
          );
        }
      }
      const { nextScope: rfScope, binders: rawBinders, paramIds } = withPolyTypeParams(st, stmt.params, nextScope);
      const ownParamIdSet = new Set(paramIds);
      const predLevel = level + 1;
      const vpCallable = buildCallableParams(st, stmt.valParams, rfScope, predLevel, curCtx);
      const vpSymToIdx = new Map<number, number>();
      for (let i = 0; i < vpCallable.baseParamEntries.length; i++) {
        const pe = vpCallable.baseParamEntries[i];
        if (pe.symId !== undefined) vpSymToIdx.set(pe.symId, i);
      }
      const valParams: RefineValParam[] = stmt.valParams.map((vp, i) => {
        if (!A.isSBind(vp) || A.isSUnderscore(vp.id)) {
          throw new StaticCompileError('well-formed', 'Refinement value parameters must be named bindings', vp.l);
        }
        const absVpTy =
          vpSymToIdx.size > 0
            ? abstractLocalSymsToArrowParams(vpCallable.paramTys[i], vpSymToIdx, 0)
            : vpCallable.paramTys[i];
        return { name: vp.id.toname(), ty: absVpTy };
      });
      const baseTy = resolveAnn(
        st,
        stmt.baseAnn,
        rfScope,
        predLevel,
        [...vpCallable.baseParamEntries, ...curCtx],
        false,
        false
      );
      const badCapture = ityMentionsDisallowedSkolem(baseTy, ownParamIdSet);
      if (badCapture !== undefined) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Refinement '${rfName}' cannot capture outer type parameter '${badCapture}'`,
          stmt.l
        );
      }
      checkRefineBaseDeeplyImmutable(st, baseTy, ownParamIdSet, A.annLoc(stmt.baseAnn));
      const absBaseTy =
        vpSymToIdx.size > 0 ? abstractLocalSymsToArrowParams(baseTy, vpSymToIdx, 0) : baseTy;
      const variances = computeRefineVariances(
        rawBinders,
        absBaseTy,
        valParams.map((vp) => vp.ty)
      );
      const binders = finalizeBindersAvoids(st, rawBinders);
      const hasPredicate = stmt.body !== undefined && stmt.valBind !== undefined;
      const vBindName =
        hasPredicate && A.isSBind(stmt.valBind!) && !A.isSUnderscore(stmt.valBind!.id)
          ? stmt.valBind!.id.toname()
          : null;
      const vBindSymId = vBindName !== null ? freshSkolemId(st) : undefined;
      let predDefIdx = -1;
      const fullPredParamTys = [...vpCallable.paramTys, baseTy];
      const predParamBinders = [
        ...vpCallable.baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId })),
        { name: vBindName, symId: vBindSymId },
      ];
      const predArrowTy = ityArrow([...valParams.map((vp) => vp.ty), absBaseTy], ityBool);
      if (hasPredicate) {
        predDefIdx = st.pendingDefs.length;
        st.pendingDefs.push({
          slotKind: 'def',
          name: `$refine_pred_${rfName}`,
          binders,
          kind: {
            tag: 'fun',
            paramTys: fullPredParamTys,
            paramBinders: predParamBinders,
            retTy: ityBool,
          },
          scheme: { binders, bodyTy: predArrowTy },
          loc: stmt.l,
        });
      }
      const refineId = st.refines.length;
      const rMeta: RefineMeta = {
        refineId,
        name: rfName,
        isInlinePred: false,
        binders,
        variances,
        valParams,
        baseTy: absBaseTy,
        hasPredicate,
        predDefIdx,
      };
      st.refines.push(rMeta);
      const tb: TypeBinding = { kind: 'refine', refineId };
      nextTypes.set(rfName, tb);
      if (moduleExports) {
        moduleExports.types.set(rfName, tb);
      }

      const elaboratePredBody = (extraValues?: ReadonlyMap<string, GlobalValRef>): readonly ITy[] => {
        if (!hasPredicate) return [];
        const vBind = stmt.valBind!;
        const vBindTy = resolvePatternType(
          st,
          vBind,
          rfScope,
          predLevel,
          [...vpCallable.baseParamEntries, ...curCtx],
          baseTy
        );
        constrainSub(st, baseTy, vBindTy, vBind.l);
        const allEntries: LocalEntry[] = vpCallable.baseParamEntries.map((e) => ({ ...e }));
        const allDestructOps: DestructOp[] = [...vpCallable.destructOps];
        if (A.isSBind(vBind)) {
          const vNm = A.isSUnderscore(vBind.id) ? null : vBind.id.toname();
          if (vNm !== null) {
            for (let j = 0; j < allEntries.length; j++) {
              if (allEntries[j].name === vNm && !allEntries[j].shadowedInFrame) {
                if (!vBind.shadows) {
                  throw new StaticCompileError(
                    'duplicate-binding',
                    `Duplicate parameter '${vNm}' in 'refine ${rfName}' without shadow`,
                    vBind.l
                  );
                }
                allEntries[j].shadowedInFrame = true;
              }
            }
          }
          allEntries.push({
            name: vNm,
            scheme: { binders: [], bodyTy: baseTy },
            symId: vBindSymId,
            bindLevel: predLevel,
            shadowedInFrame: false,
          });
        } else {
          allEntries.push({
            name: null,
            scheme: { binders: [], bodyTy: baseTy },
            shadowedInFrame: false,
          });
          const frameNames = new Map<string, boolean>();
          for (const e of allEntries) {
            if (e.name !== null && !e.shadowedInFrame) frameNames.set(e.name, true);
          }
          const slotIdx = vpCallable.baseParamEntries.length;
          planDestructuringFromSlot(vBind, (added) => added + slotIdx, baseTy, allDestructOps, frameNames);
        }
        const bodyScope: ScopeEnv = {
          values: (extraValues as Map<string, GlobalValRef> | undefined) ?? nextScope.values,
          types: nextScope.types,
          typeParams: rfScope.typeParams,
          modules: nextScope.modules,
        };
        const baseCtx = [...allEntries, ...curCtx];
        const { iexpr: bIr, ty: bTy } = applyDestructOps(baseCtx, allDestructOps, (innerCtx) =>
          inferExpr(st, stmt.body!, innerCtx, bodyScope, predLevel, ityBool)
        );
        withDiagContext(st, `in predicate of 'refine ${rfName}'`, () => {
          constrainSub(st, bTy, ityBool, bodyReturnLoc(stmt.body!));
        });
        const def = st.pendingDefs[predDefIdx] as PendingDef;
        if (def.kind.tag === 'fun') {
          def.kind.body = bIr;
          def.kind.bodyLoc = bodyReturnLoc(stmt.body!);
        }
        return [predArrowTy];
      };

      const upcomingFunNames = new Set<string>();
      if (isTopLevel && curCtx.length === 0 && hasPredicate) {
        let probe = idx + 1;
        while (
          probe < stmts.length &&
          (isSRefine(stmts[probe]) || A.isSType(stmts[probe]) || A.isSData(stmts[probe]))
        ) {
          probe++;
        }
        while (probe < stmts.length && (A.isSContract(stmts[probe]) || A.isSFun(stmts[probe]))) {
          const stProbe = stmts[probe];
          if (A.isSFun(stProbe)) upcomingFunNames.add(stProbe.name);
          probe++;
        }
      }
      const bodyFunRefs = new Set<string>();
      if (hasPredicate && upcomingFunNames.size > 0) {
        const boundSh = new Set<string>();
        for (const vp of stmt.valParams) {
          if (A.isSBind(vp) && !A.isSUnderscore(vp.id)) boundSh.add(vp.id.toname());
        }
        if (stmt.valBind && A.isSBind(stmt.valBind) && !A.isSUnderscore(stmt.valBind.id)) {
          boundSh.add(stmt.valBind.id.toname());
        }
        collectFreeTargetRefsInExpr(stmt.body!, upcomingFunNames, boundSh, bodyFunRefs);
      }

      if (
        isTopLevel &&
        curCtx.length === 0 &&
        hasPredicate &&
        upcomingFunNames.size > 0 &&
        (bodyFunRefs.size > 0 || pendingTopDataMethods.length > 0)
      ) {
        pendingTopDataMethods.push({
          run: (extraVals, skipDefault) => {
            const outTys = elaboratePredBody(extraVals);
            flushDeferredPolyDots(st, false);
            if (!skipDefault && outTys.length > 0) {
              defaultDirectionalAndGeneralize(st, outTys, level, [], false);
            }
            return outTys;
          },
          funRefs: bodyFunRefs,
          methodNames: new Set(),
        });
        if (stmt._check === undefined) {
          return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
        }
        return {
          done: false,
          nextIdx: idx + 1,
          nextCtx: curCtx,
          nextScope,
          wrap: (contRes) => {
            const chkIr = inferCheckBlockExpr(
              st,
              stmt._checkLoc ?? stmt.l,
              rfName,
              stmt._check!,
              curCtx,
              nextScope,
              level
            );
            if (moduleExports) {
              addValSlot(st, `$refine_where_${st.pendingDefs.length}`, ityNothing, chkIr, stmt.l);
              return contRes;
            }
            return { iexpr: { tag: 'iseq', first: chkIr, second: contRes.iexpr, loc: stmt.l }, ty: contRes.ty };
          },
        };
      }

      if (hasPredicate) {
        st.funOrMethodNesting++;
        try {
          const outTys = elaboratePredBody();
          flushDeferredPolyDots(st, false);
          if (outTys.length > 0) {
            defaultDirectionalAndGeneralize(st, outTys, level, [], false);
          }
        } finally {
          st.funOrMethodNesting--;
        }
      }

      if (stmt._check !== undefined) {
        const chkIr = inferCheckBlockExpr(
          st,
          stmt._checkLoc ?? stmt.l,
          rfName,
          stmt._check,
          curCtx,
          nextScope,
          level
        );
        if (moduleExports && curCtx.length === 0) {
          addValSlot(st, `$refine_where_${st.pendingDefs.length}`, ityNothing, chkIr, stmt.l);
          return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
        }
        return {
          done: false,
          nextIdx: idx + 1,
          nextCtx: curCtx,
          nextScope,
          wrap: (restRes) => ({
            iexpr: { tag: 'iseq', first: chkIr, second: restRes.iexpr, loc: stmt.l },
            ty: restRes.ty,
          }),
        };
      }
      return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
    }

    if (A.isSData(stmt)) {
      let scan = idx;
      const groupDatas: A.SData[] = [];
      while (scan < stmts.length && A.isSData(stmts[scan])) {
        groupDatas.push(stmts[scan] as A.SData);
        scan++;
      }
      if (!isTopLevel && scan === stmts.length) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a data definition', groupDatas[groupDatas.length - 1].l);
      }
      const nextScope: ScopeEnv = {
        values: new Map(curScope.values),
        types: new Map(curScope.types),
        typeParams: curScope.typeParams,
        modules: curScope.modules,
      };
      const hasAnyDataMethods = groupDatas.some(
        (d) => d.sharedMembers.length > 0 || d.variants.some((v) => v.withMembers.length > 0)
      );
      let dataFunRefs = new Set<string>();
      let dataMethodNames = new Set<string>();
      let upcomingFunNames = new Set<string>();
      if (isTopLevel && curCtx.length === 0 && hasAnyDataMethods) {
        let probe = scan;
        while (
          probe < stmts.length &&
          (isSRefine(stmts[probe]) || A.isSType(stmts[probe]) || A.isSData(stmts[probe]))
        ) {
          probe++;
        }
        while (probe < stmts.length && (A.isSContract(stmts[probe]) || A.isSFun(stmts[probe]))) {
          const stProbe = stmts[probe];
          if (A.isSFun(stProbe)) upcomingFunNames.add(stProbe.name);
          probe++;
        }
        if (upcomingFunNames.size > 0) {
          dataFunRefs = collectFreeTargetRefsInDataMethods(groupDatas, upcomingFunNames);
          dataMethodNames = collectMethodNamesInDatas(groupDatas);
        }
      }
      const deferDataMethodsToAdjacentFun =
        isTopLevel &&
        curCtx.length === 0 &&
        hasAnyDataMethods &&
        upcomingFunNames.size > 0 &&
        (dataFunRefs.size > 0 || pendingTopDataMethods.length > 0);
      if (deferDataMethodsToAdjacentFun) {
        st.funOrMethodNesting++;
        let handedOff = false;
        try {
          const localMethodSinks: ((
            extraValues?: ReadonlyMap<string, GlobalValRef>,
            skipDirectionalDefault?: boolean
          ) => readonly ITy[])[] = [];
          elaborateSDataGroup(st, 
            groupDatas,
            nextScope,
            level,
            curCtx,
            isTopLevel ? moduleExports : undefined,
            localMethodSinks
          );
          for (const runFn of localMethodSinks) {
            pendingTopDataMethods.push({
              run: runFn,
              funRefs: dataFunRefs,
              methodNames: dataMethodNames,
            });
          }
          handedOff = true;
          return {
            done: false,
            nextIdx: scan,
            nextCtx: curCtx,
            nextScope,
            incFunNesting: true,
            wrap: (contRes) => {
              try {
                const dataWhereChecks: IExpr[] = [];
                for (const gd of groupDatas) {
                  if (gd._check !== undefined) {
                    dataWhereChecks.push(
                      inferCheckBlockExpr(st, gd._checkLoc ?? gd.l, gd.name, gd._check, curCtx, nextScope, level)
                    );
                  }
                }
                if (isTopLevel && moduleExports && curCtx.length === 0 && dataWhereChecks.length > 0) {
                  for (let ci = 0; ci < dataWhereChecks.length; ci++) {
                    addValSlot(st, `$data_where_${st.pendingDefs.length}`, ityNothing, dataWhereChecks[ci], groupDatas[0].l);
                  }
                  return contRes;
                }
                if (dataWhereChecks.length === 0) {
                  return contRes;
                }
                let seqOut = contRes.iexpr;
                for (let ci = dataWhereChecks.length - 1; ci >= 0; ci--) {
                  seqOut = { tag: 'iseq', first: dataWhereChecks[ci], second: seqOut, loc: groupDatas[0].l };
                }
                return { iexpr: seqOut, ty: contRes.ty };
              } finally {
                st.funOrMethodNesting--;
                pendingFunNestingDecs--;
              }
            },
          };
        } finally {
          if (!handedOff) {
            st.funOrMethodNesting--;
          }
        }
      }
      elaborateSDataGroup(st, groupDatas, nextScope, level, curCtx, isTopLevel ? moduleExports : undefined);
      const dataWhereChecks: IExpr[] = [];
      for (const gd of groupDatas) {
        if (gd._check !== undefined) {
          dataWhereChecks.push(
            inferCheckBlockExpr(st, gd._checkLoc ?? gd.l, gd.name, gd._check, curCtx, nextScope, level)
          );
        }
      }
      if (isTopLevel && moduleExports && curCtx.length === 0 && dataWhereChecks.length > 0) {
        for (let ci = 0; ci < dataWhereChecks.length; ci++) {
          addValSlot(st, `$data_where_${st.pendingDefs.length}`, ityNothing, dataWhereChecks[ci], groupDatas[0].l);
        }
        return { done: false, nextIdx: scan, nextCtx: curCtx, nextScope };
      }
      if (dataWhereChecks.length === 0) {
        return { done: false, nextIdx: scan, nextCtx: curCtx, nextScope };
      }
      return {
        done: false,
        nextIdx: scan,
        nextCtx: curCtx,
        nextScope,
        wrap: (restRes) => {
          let seqOut = restRes.iexpr;
          for (let ci = dataWhereChecks.length - 1; ci >= 0; ci--) {
            seqOut = { tag: 'iseq', first: dataWhereChecks[ci], second: seqOut, loc: groupDatas[0].l };
          }
          return { iexpr: seqOut, ty: restRes.ty };
        },
      };
    }

    if (A.isSContract(stmt) || A.isSFun(stmt)) {
      let scan = idx;
      const groupFuns: A.SFun[] = [];
      const nextScope: ScopeEnv = {
        values: new Map(curScope.values),
        types: new Map(curScope.types),
        typeParams: curScope.typeParams,
        modules: curScope.modules,
      };
      while (scan < stmts.length) {
        const cur = stmts[scan];
        if (A.isSContract(cur)) {
          const cKinds = inferTypeParamKinds(cur.params, [cur.ann]);
          const { nextScope: cScope, binders: rawCBinders } = withPolyTypeParams(st, cur.params, nextScope, cKinds);
          const cTy = resolveAnn(st, cur.ann, cScope, level + 1, curCtx, false, true);
          pendingContracts.set(cur.name.toname(), {
            binders: finalizeBindersAvoids(st, rawCBinders),
            ty: cTy,
            loc: cur.l,
          });
          scan++;
        } else if (A.isSFun(cur)) {
          groupFuns.push(cur);
          scan++;
        } else {
          break;
        }
      }

      if (groupFuns.length === 0) {
        if (!isTopLevel && scan >= stmts.length) {
          throw new StaticCompileError('well-formed', 'Block cannot end with a standalone contract', stmt.l);
        }
        return { done: false, nextIdx: scan, nextCtx: curCtx, nextScope };
      }

      if (!isTopLevel && scan >= stmts.length) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a function definition', groupFuns[groupFuns.length - 1].l);
      }

      const seenInGroup = new Set<string>();
      for (const f of groupFuns) {
        if (seenInGroup.has(f.name)) {
          throw new StaticCompileError('duplicate-binding', `Duplicate function definition '${f.name}' in mutual block`, f.l);
        }
        seenInGroup.add(f.name);
      }

      const sccs = stratifyFunGroupSCCs(groupFuns);
      const groupLevel = level + 1;

      const remapContractToExplicitBinders = (
        contract: { binders: IPolyBinder[]; ty: ITy; loc: Loc },
        explicitBinders: IPolyBinder[],
        fParams: readonly A.Name[],
        fName: string,
        fnScope: ScopeEnv
      ): { finalBinders: IPolyBinder[]; contractTy: ITy } => {
        if (contract.binders.length > 0 && explicitBinders.length === 0) {
          return { finalBinders: contract.binders, contractTy: contract.ty };
        }
        if (contract.binders.length > 0 && contract.binders.length === explicitBinders.length) {
          const tyMap = new Map<number, ITy>();
          const keyMap = new Map<number, IColKey>();
          const rowMap = new Map<number, ISchema>();
          for (let k = 0; k < contract.binders.length; k++) {
            const cb = contract.binders[k];
            const surfIdx =
              cb.surfaceIdx !== undefined && cb.surfaceIdx >= 0 && cb.surfaceIdx < explicitBinders.length
                ? cb.surfaceIdx
                : k;
            const eb = explicitBinders[surfIdx];
            const nm = fParams[surfIdx].toname();
            if (cb.kind === 'ty') {
              tyMap.set(cb.id, { tag: 'skolem', id: eb.id, name: nm });
            } else if (cb.kind === 'key') {
              keyMap.set(cb.id, { tag: 'kskolem', id: eb.id, name: nm });
            } else {
              rowMap.set(cb.id, { entries: [], tail: { tag: 'rskolem', id: eb.id, name: nm }, ordered: false });
            }
          }
          const substMaps: SkolemSubstMaps = { ty: tyMap, key: keyMap, row: rowMap };
          for (let k = 0; k < contract.binders.length; k++) {
            const cb = contract.binders[k];
            const surfIdx =
              cb.surfaceIdx !== undefined && cb.surfaceIdx >= 0 && cb.surfaceIdx < explicitBinders.length
                ? cb.surfaceIdx
                : k;
            const eb = explicitBinders[surfIdx];
            const nm = fParams[surfIdx].toname();
            if (eb.kind !== 'ty' && eb.kind !== cb.kind) {
              throw new StaticCompileError(
                'bad-type-annotation',
                `Type parameter '${nm}' kind mismatch between contract and definition`,
                contract.loc
              );
            }
            if (cb.kind === 'key') {
              const mergedAvoid = [...(eb.kind === 'key' ? eb.avoid : [])];
              for (const av of cb.avoid) {
                addUniqueIColKey(mergedAvoid, substSkolemsColKey(substMaps, av));
              }
              explicitBinders[surfIdx] = { kind: 'key', id: eb.id, name: eb.name, avoid: mergedAvoid, surfaceIdx: surfIdx };
              (fnScope.typeParams as Map<string, TypeParamBinding>).set(nm, { kind: 'key', id: eb.id, name: nm });
            } else if (cb.kind === 'row') {
              const mergedAvoid = [...(eb.kind === 'row' ? eb.avoid : [])];
              for (const av of cb.avoid) {
                addUniqueIColKey(mergedAvoid, substSkolemsColKey(substMaps, av));
              }
              explicitBinders[surfIdx] = { kind: 'row', id: eb.id, name: eb.name, avoid: mergedAvoid, surfaceIdx: surfIdx };
              (fnScope.typeParams as Map<string, TypeParamBinding>).set(nm, { kind: 'row', id: eb.id, name: nm });
            }
          }
          const remapped = substSkolemsAll(substMaps, contract.ty);
          return { finalBinders: explicitBinders, contractTy: remapped };
        }
        if (contract.binders.length !== explicitBinders.length) {
          throw new StaticCompileError('bad-type-annotation', `Contract type parameter arity mismatch for '${fName}'`, contract.loc);
        }
        return { finalBinders: explicitBinders, contractTy: contract.ty };
      };

      const buildFunWhereStep = (
        whereCtx: readonly LocalEntry[],
        whereScope: ScopeEnv,
        extraWrap?: (res: BlockRes) => BlockRes
      ): BlockStep => {
        const funChecks: IExpr[] = [];
        for (const f of groupFuns) {
          if (f._check !== undefined) {
            funChecks.push(
              inferCheckBlockExpr(st, f._checkLoc ?? f.l, f.name, f._check, whereCtx, whereScope, level)
            );
          }
        }
        if (funChecks.length === 0) {
          return { done: false, nextIdx: scan, nextCtx: whereCtx, nextScope: whereScope, wrap: extraWrap };
        }
        if (isTopLevel && moduleExports && whereCtx.length === 0) {
          for (let ci = 0; ci < funChecks.length; ci++) {
            addValSlot(st, `$fun_where_${st.pendingDefs.length}`, ityNothing, funChecks[ci], groupFuns[0].l);
          }
          return { done: false, nextIdx: scan, nextCtx: whereCtx, nextScope: whereScope, wrap: extraWrap };
        }
        return {
          done: false,
          nextIdx: scan,
          nextCtx: whereCtx,
          nextScope: whereScope,
          wrap: (innerRes) => {
            let seqOut = innerRes.iexpr;
            for (let ci = funChecks.length - 1; ci >= 0; ci--) {
              seqOut = { tag: 'iseq', first: funChecks[ci], second: seqOut, loc: groupFuns[0].l };
            }
            const wrapped = { iexpr: seqOut, ty: innerRes.ty };
            return extraWrap ? extraWrap(wrapped) : wrapped;
          },
        };
      };

      const itMentionsForeignSccSkolem = (
        t0: ITy,
        ownIds: ReadonlySet<number>,
        allIds: ReadonlySet<number>,
        seenMu?: Set<number>
      ): boolean => {
        const d = deref(t0);
        switch (d.tag) {
          case 'skolem':
            return allIds.has(d.id) && !ownIds.has(d.id);
          case 'sing_str': {
            const dk = derefKey(d.key);
            return dk.tag === 'kskolem' && allIds.has(dk.id) && !ownIds.has(dk.id);
          }
          case 'arrow':
            return (
              d.params.some((p) => itMentionsForeignSccSkolem(p, ownIds, allIds, seenMu)) ||
              itMentionsForeignSccSkolem(d.ret, ownIds, allIds, seenMu)
            );
          case 'meth':
            return (
              itMentionsForeignSccSkolem(d.selfTy, ownIds, allIds, seenMu) ||
              itMentionsForeignSccSkolem(d.fnTy, ownIds, allIds, seenMu)
            );
          case 'forall_skolem':
          case 'forall_db':
          case 'forall_key_skolem':
          case 'forall_key_db':
          case 'forall_row_skolem':
          case 'forall_row_db':
          case 'mu_db':
            return itMentionsForeignSccSkolem(d.body, ownIds, allIds, seenMu);
          case 'imu_obj': {
            const s = seenMu ?? new Set<number>();
            if (s.has(d.paramId)) return false;
            s.add(d.paramId);
            return d.fields.some((f) => itMentionsForeignSccSkolem(f.ty, ownIds, allIds, s));
          }
          case 'tuple':
            return d.elems.some((e) => itMentionsForeignSccSkolem(e, ownIds, allIds, seenMu));
          case 'record':
            return d.fields.some((f) => itMentionsForeignSccSkolem(f.ty, ownIds, allIds, seenMu));
          case 'open_rec':
          case 'table':
          case 'row': {
            const ns = normalizeISchema(d.schema);
            if (ns.tail.tag === 'rskolem' && allIds.has(ns.tail.id) && !ownIds.has(ns.tail.id)) {
              return true;
            }
            if (ns.tail.tag === 'slush' && itMentionsForeignSccSkolem(ns.tail.ty, ownIds, allIds, seenMu)) {
              return true;
            }
            return ns.entries.some((e) => {
              const dk = derefKey(e.key);
              if (dk.tag === 'kskolem' && allIds.has(dk.id) && !ownIds.has(dk.id)) return true;
              return itMentionsForeignSccSkolem(e.ty, ownIds, allIds, seenMu);
            });
          }
          case 'ref':
          case 'raw_array':
            return itMentionsForeignSccSkolem(d.ty, ownIds, allIds, seenMu);
          case 'data':
            return d.args.some((a) => itMentionsForeignSccSkolem(a.ty, ownIds, allIds, seenMu));
          case 'refine':
            return (
              d.args.some((a) => itMentionsForeignSccSkolem(a.ty, ownIds, allIds, seenMu)) ||
              itMentionsForeignSccSkolem(d.unfolded, ownIds, allIds, seenMu)
            );
          case 'union':
            return (
              itMentionsForeignSccSkolem(d.left, ownIds, allIds, seenMu) ||
              itMentionsForeignSccSkolem(d.right, ownIds, allIds, seenMu)
            );
          default:
            return false;
        }
      };

      if (isTopLevel && curCtx.length === 0) {
        st.funOrMethodNesting++;
        try {
          const allDataFunRefs = new Set<string>();
          const allDataMethodNames = new Set<string>();
          for (const pdm of pendingTopDataMethods) {
            for (const r of pdm.funRefs) allDataFunRefs.add(r);
            for (const m of pdm.methodNames) allDataMethodNames.add(m);
          }
          const topSccs =
            pendingTopDataMethods.length > 0
              ? stratifyFunAndDataSCCs(groupFuns, allDataFunRefs, allDataMethodNames)
              : sccs.map((scc) => ({ funs: scc, includeData: false }));
          for (const topScc of topSccs) {
            const sccFuns = topScc.funs;
            if (sccFuns.length === 0) {
              if (topScc.includeData) {
                const deferredDataBodyTys: ITy[] = [];
                while (pendingTopDataMethods.length > 0) {
                  const ent = pendingTopDataMethods.shift()!;
                  deferredDataBodyTys.push(...ent.run(nextScope.values, true));
                }
                flushDeferredPolyDots(st, false);
                if (deferredDataBodyTys.length > 0) {
                  defaultDirectionalAndGeneralize(st, deferredDataBodyTys, level, [], false);
                }
              }
              continue;
            }
            const sccParamKinds = inferTypeParamKindsForScc(sccFuns);
            const groupSpecs: {
              f: A.SFun;
              defIdx: number;
              fnScope: ScopeEnv;
              explicitBinders: IPolyBinder[];
              ownSkolemIds: ReadonlySet<number>;
              blankUnconstrainedRet: boolean;
              paramTys: ITy[];
              baseParamEntries: LocalEntry[];
              destructOps: DestructOp[];
              retTy: ITy;
              arrowTy: ITy;
            }[] = [];

            for (let fIdx = 0; fIdx < sccFuns.length; fIdx++) {
              const f = sccFuns[fIdx];
              const fKinds = sccParamKinds[fIdx];
              const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(st, f.params, nextScope, fKinds);
              const contract = pendingContracts.get(f.name);
              let expParams: readonly ITy[] | undefined = undefined;
              let expRet: ITy | undefined = undefined;
              let finalBinders = explicitBinders;
              const finalFnScope = fnScope;

              if (contract !== undefined) {
                pendingContracts.delete(f.name);
                const remapped = remapContractToExplicitBinders(contract, explicitBinders, f.params, f.name, fnScope);
                finalBinders = remapped.finalBinders;
                const dc = deref(remapped.contractTy);
                if (dc.tag !== 'arrow' || dc.params.length !== f.args.length) {
                  throw new StaticCompileError(
                    'bad-type-annotation',
                    `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                    contract.loc
                  );
                }
                expParams = dc.params;
                expRet = dc.ret;
              }

              const { paramTys, baseParamEntries, destructOps } = buildCallableParams(st, 
                f.args,
                finalFnScope,
                groupLevel,
                [],
                expParams,
                f.body
              );
              const blankUnconstrainedRet = A.isABlank(f.ann) && expRet === undefined;
              const openedExpRet =
                expRet !== undefined ? openExpectedArrowRet(expRet, baseParamEntries, groupLevel) : undefined;
              const retTy = A.isABlank(f.ann)
                ? (openedExpRet ?? freshUVar(st, groupLevel))
                : resolveAnn(st, f.ann, finalFnScope, groupLevel, baseParamEntries, false, true);
              if (openedExpRet !== undefined) {
                constrainSub(st, retTy, openedExpRet, f.l);
              }
              finalBinders = finalizeBindersAvoids(st, finalBinders);
              const ownSkolemIds = new Set(finalBinders.map((b) => b.id));
              const arrowTy = buildCallableArrowITy(baseParamEntries, paramTys, retTy);
              const defIdx = st.pendingDefs.length;
              const scheme: PolyScheme = { binders: finalBinders, bodyTy: arrowTy };
              st.pendingDefs.push({
                slotKind: 'def',
                name: f.name,
                binders: finalBinders,
                kind: {
                  tag: 'fun',
                  paramTys,
                  paramBinders: baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId })),
                  retTy,
                },
                scheme,
                loc: f.l,
              });
              const gRef: GlobalValRef = { kind: 'def', defIdx, scheme };
              nextScope.values.set(f.name, gRef);
              if (moduleExports) moduleExports.values.set(f.name, gRef);
              groupSpecs.push({
                f,
                defIdx,
                fnScope: finalFnScope,
                explicitBinders: finalBinders,
                ownSkolemIds,
                blankUnconstrainedRet,
                paramTys,
                baseParamEntries,
                destructOps,
                retTy,
                arrowTy,
              });
            }

            const hasPolyRowOrKey =
              groupSpecs.length > 1 &&
              groupSpecs.some((gs) => gs.explicitBinders.some((b) => b.kind === 'row' || b.kind === 'key'));
            const allSccIds = new Set<number>();
            for (const gs of groupSpecs) {
              for (const b of gs.explicitBinders) allSccIds.add(b.id);
            }
            const maxPasses = hasPolyRowOrKey ? groupSpecs.length + 2 : 1;
            for (let pass = 0; pass < maxPasses; pass++) {
              const prevAvoidSnap = groupSpecs.map((gs) =>
                gs.explicitBinders.map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`)).join('|')
              );
              for (const gs of groupSpecs) {
                const { iexpr: bIr, ty: bTy } = applyDestructOps(gs.baseParamEntries, gs.destructOps, (innerCtx) =>
                  inferExpr(st, gs.f.body, innerCtx, gs.fnScope, groupLevel, gs.retTy)
                );
                const retLoc = bodyReturnLoc(gs.f.body);
                withDiagContext(st, `in return value of '${gs.f.name}'`, () => {
                  constrainSub(st, bTy, gs.retTy, retLoc);
                });
                const d = st.pendingDefs[gs.defIdx] as PendingDef;
                if (d.kind.tag === 'fun') {
                  d.kind.body = bIr;
                  d.kind.bodyLoc = retLoc;
                }
              }
              flushDeferredPolyDots(st, false);
              if (!hasPolyRowOrKey) break;
              let anyChanged = false;
              for (let gi = 0; gi < groupSpecs.length; gi++) {
                const gs = groupSpecs[gi];
                if (gs.blankUnconstrainedRet && itMentionsForeignSccSkolem(gs.retTy, gs.ownSkolemIds, allSccIds)) {
                  gs.retTy = freshUVar(st, groupLevel);
                  gs.arrowTy = buildCallableArrowITy(gs.baseParamEntries, gs.paramTys, gs.retTy);
                  const d = st.pendingDefs[gs.defIdx] as PendingDef;
                  if (d.kind.tag === 'fun') {
                    d.kind = { ...d.kind, retTy: gs.retTy };
                  }
                  anyChanged = true;
                }
                if (gs.explicitBinders.length > 0) {
                  const finalized = finalizeBindersAvoids(st, gs.explicitBinders);
                  gs.explicitBinders = finalized;
                  const nextSnap = finalized
                    .map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`))
                    .join('|');
                  if (nextSnap !== prevAvoidSnap[gi]) anyChanged = true;
                  const d = st.pendingDefs[gs.defIdx] as PendingDef;
                  d.binders = finalized;
                  d.scheme = { binders: finalized, bodyTy: gs.arrowTy };
                  const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                  nextScope.values.set(gs.f.name, updatedRef);
                  if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
                }
              }
              if (!anyChanged) break;
            }

            const deferredDataBodyTys: ITy[] = [];
            if (topScc.includeData) {
              while (pendingTopDataMethods.length > 0) {
                const ent = pendingTopDataMethods.shift()!;
                deferredDataBodyTys.push(...ent.run(nextScope.values, true));
              }
              flushDeferredPolyDots(st, false);
            }

            for (const gs of groupSpecs) {
              const refreshedArrow = buildCallableArrowITy(gs.baseParamEntries, gs.paramTys, gs.retTy, []);
              if (refreshedArrow !== gs.arrowTy) {
                gs.arrowTy = refreshedArrow;
                const d = st.pendingDefs[gs.defIdx] as PendingDef;
                d.scheme = { binders: d.binders, bodyTy: gs.arrowTy };
                const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                nextScope.values.set(gs.f.name, updatedRef);
                if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
              }
            }

            if (!topScc.includeData && groupSpecs.length === 1 && groupSpecs[0].explicitBinders.length === 0) {
              const gs = groupSpecs[0];
              const extraBinders = defaultDirectionalAndGeneralize(st, [gs.arrowTy], level, [], true);
              if (extraBinders.length > 0) {
                const d = st.pendingDefs[gs.defIdx] as PendingDef;
                d.binders = extraBinders;
                d.scheme = { binders: extraBinders, bodyTy: gs.arrowTy };
                const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                nextScope.values.set(gs.f.name, updatedRef);
                if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
              }
            } else {
              for (const gs of groupSpecs) {
                if (gs.explicitBinders.length > 0) {
                  const finalized = finalizeBindersAvoids(st, gs.explicitBinders);
                  const d = st.pendingDefs[gs.defIdx] as PendingDef;
                  d.binders = finalized;
                  d.scheme = { binders: finalized, bodyTy: gs.arrowTy };
                  const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                  nextScope.values.set(gs.f.name, updatedRef);
                  if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
                }
              }
              defaultDirectionalAndGeneralize(st, 
                [...groupSpecs.map((gs) => gs.arrowTy), ...deferredDataBodyTys],
                level,
                [],
                false
              );
            }
          }
          if (pendingTopDataMethods.length > 0) {
            const leftoverDataBodyTys: ITy[] = [];
            while (pendingTopDataMethods.length > 0) {
              const ent = pendingTopDataMethods.shift()!;
              leftoverDataBodyTys.push(...ent.run(nextScope.values, true));
            }
            flushDeferredPolyDots(st, false);
            if (leftoverDataBodyTys.length > 0) {
              defaultDirectionalAndGeneralize(st, leftoverDataBodyTys, level, [], false);
            }
          }
        } finally {
          st.funOrMethodNesting--;
        }
        const curSegStart = stmtToSegStart.get(idx);
        const segFuns = curSegStart !== undefined ? forwardFunsBySeg.get(curSegStart) : undefined;
        if (segFuns) {
          for (const gf of groupFuns) {
            const fPlan = segFuns.get(gf.name);
            if (fPlan && fPlan.topDefIdx !== undefined) {
              const gRef = nextScope.values.get(gf.name);
              if (gRef) {
                const { iexpr: fValIr, ty: fValTy } = inferGlobalRefExpr(st, gRef, level, gf.l);
                constrainSub(st, fValTy, fPlan.elemTy, gf.l);
                addValSlot(st, 
                  `$fun_fwd_init_${st.pendingDefs.length}`,
                  ityNothing,
                  {
                    tag: 'iset_ref',
                    ref: { tag: 'igvar', idx: fPlan.topDefIdx, ty: ityRef(fPlan.elemTy), capturedArity: 0, loc: gf.l },
                    elemTy: fPlan.elemTy,
                    val: fValIr,
                    loc: gf.l,
                  },
                  gf.l
                );
              }
            }
          }
        }
        return buildFunWhereStep(curCtx, nextScope);
      } else {
        const sccWraps: { sigs: IFixSig[]; bodies: IExpr[]; loc: Loc }[] = [];
        let sccCtx = curCtx;
        for (let sccIdx = 0; sccIdx < sccs.length; sccIdx++) {
          const sccFuns = sccs[sccIdx];
          const sccParamKinds = inferTypeParamKindsForScc(sccFuns);
          const specs: {
            f: A.SFun;
            fnScope: ScopeEnv;
            explicitBinders: IPolyBinder[];
            ownSkolemIds: ReadonlySet<number>;
            blankUnconstrainedRet: boolean;
            paramTys: ITy[];
            baseParamEntries: LocalEntry[];
            destructOps: DestructOp[];
            retTy: ITy;
            arrowTy: ITy;
          }[] = [];

          for (let fIdx = 0; fIdx < sccFuns.length; fIdx++) {
            const f = sccFuns[fIdx];
            const fKinds = sccParamKinds[fIdx];
            const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(st, f.params, nextScope, fKinds);
            const contract = pendingContracts.get(f.name);
            let expParams: readonly ITy[] | undefined = undefined;
            let expRet: ITy | undefined = undefined;
            let finalBinders = explicitBinders;
            if (contract !== undefined) {
              pendingContracts.delete(f.name);
              const remapped = remapContractToExplicitBinders(contract, explicitBinders, f.params, f.name, fnScope);
              finalBinders = remapped.finalBinders;
              const dc = deref(remapped.contractTy);
              if (dc.tag !== 'arrow' || dc.params.length !== f.args.length) {
                throw new StaticCompileError(
                  'bad-type-annotation',
                  `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                  contract.loc
                );
              }
              expParams = dc.params;
              expRet = dc.ret;
            }
            const { paramTys, baseParamEntries, destructOps } = buildCallableParams(st, 
              f.args,
              fnScope,
              groupLevel,
              sccCtx,
              expParams,
              f.body
            );
            const blankUnconstrainedRet = A.isABlank(f.ann) && expRet === undefined;
            const openedExpRet =
              expRet !== undefined ? openExpectedArrowRet(expRet, baseParamEntries, groupLevel) : undefined;
            const retTy = A.isABlank(f.ann)
              ? (openedExpRet ?? freshUVar(st, groupLevel))
              : resolveAnn(st, f.ann, fnScope, groupLevel, [...baseParamEntries, ...sccCtx], false, true);
            if (openedExpRet !== undefined) {
              constrainSub(st, retTy, openedExpRet, f.l);
            }
            finalBinders = finalizeBindersAvoids(st, finalBinders);
            const ownSkolemIds = new Set(finalBinders.map((b) => b.id));
            const arrowTy = buildCallableArrowITy(baseParamEntries, paramTys, retTy);
            specs.push({
              f,
              fnScope,
              explicitBinders: finalBinders,
              ownSkolemIds,
              blankUnconstrainedRet,
              paramTys,
              baseParamEntries,
              destructOps,
              retTy,
              arrowTy,
            });
          }

          const recSelfSigs = specs.map((s) =>
            specs.length === 1 && s.explicitBinders.length === 0
              ? { binders: [] as IPolyBinder[], bodyTy: s.arrowTy }
              : undefined
          );
          const recSymIds: number[] = specs.map(() => freshSkolemId(st));
          const recEntries: LocalEntry[] = specs.map((s, rIdx) => ({
            name: s.f.name,
            scheme: { binders: s.explicitBinders, bodyTy: s.arrowTy },
            symId: recSymIds[rIdx],
            recSelfSig: recSelfSigs[rIdx],
            shadowedInFrame: false,
          }));
          const bodies: IExpr[] = [];
          const hasPolyRowOrKey =
            specs.length > 1 &&
            specs.some((s) => s.explicitBinders.some((b) => b.kind === 'row' || b.kind === 'key'));
          const allSccIds = new Set<number>();
          for (const s of specs) {
            for (const b of s.explicitBinders) allSccIds.add(b.id);
          }
          const maxPasses = hasPolyRowOrKey ? specs.length + 2 : 1;
          for (let pass = 0; pass < maxPasses; pass++) {
            bodies.length = 0;
            const prevAvoidSnap = specs.map((s) =>
              s.explicitBinders.map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`)).join('|')
            );
            for (const s of specs) {
              const fnBaseCtx = [...s.baseParamEntries, ...recEntries, ...sccCtx];
              const { iexpr: bIr, ty: bTy } = applyDestructOps(fnBaseCtx, s.destructOps, (innerCtx) =>
                inferExpr(st, s.f.body, innerCtx, s.fnScope, groupLevel, s.retTy)
              );
              withDiagContext(st, `in return value of '${s.f.name}'`, () => {
                constrainSub(st, bTy, s.retTy, bodyReturnLoc(s.f.body));
              });
              bodies.push(bIr);
            }
            flushDeferredPolyDots(st, false);
            if (!hasPolyRowOrKey) break;
            let anyChanged = false;
            for (let si = 0; si < specs.length; si++) {
              const s = specs[si];
              if (s.blankUnconstrainedRet && itMentionsForeignSccSkolem(s.retTy, s.ownSkolemIds, allSccIds)) {
                s.retTy = freshUVar(st, groupLevel);
                s.arrowTy = buildCallableArrowITy(s.baseParamEntries, s.paramTys, s.retTy);
                anyChanged = true;
              }
              if (s.explicitBinders.length > 0) {
                const finalized = finalizeBindersAvoids(st, s.explicitBinders);
                s.explicitBinders = finalized;
                const nextSnap = finalized
                  .map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`))
                  .join('|');
                if (nextSnap !== prevAvoidSnap[si]) anyChanged = true;
              }
              recEntries[si] = {
                ...recEntries[si],
                scheme: { binders: s.explicitBinders, bodyTy: s.arrowTy },
              };
            }
            if (!anyChanged) break;
          }

          const sigs: IFixSig[] = [];
          const postRecEntries: LocalEntry[] = [];
          for (let rIdx = 0; rIdx < specs.length; rIdx++) {
            const s = specs[rIdx];
            s.arrowTy = buildCallableArrowITy(s.baseParamEntries, s.paramTys, s.retTy, sccCtx);
            const canGen = specs.length === 1 && s.explicitBinders.length === 0;
            const extraBinders = defaultDirectionalAndGeneralize(st, [s.arrowTy], level, sccCtx, canGen);
            if (recSelfSigs[rIdx] !== undefined && extraBinders.length > 0) {
              recSelfSigs[rIdx]!.binders = extraBinders;
            }
            const allBinders = finalizeBindersAvoids(st, [...s.explicitBinders, ...extraBinders]);
            sigs.push({
              name: s.f.name,
              symId: recSymIds[rIdx],
              binders: allBinders,
              params: s.paramTys,
              paramBinders: s.baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId })),
              ret: s.retTy,
            });
            postRecEntries.push({
              name: s.f.name,
              scheme: { binders: allBinders, bodyTy: s.arrowTy },
              symId: recSymIds[rIdx],
              shadowedInFrame: false,
            });
          }

          sccWraps.push({ sigs, bodies, loc: sccFuns[0].l });
          sccCtx = [...postRecEntries, ...sccCtx];
        }
        const finalSccCtx = sccCtx;
        const curSegStart = stmtToSegStart.get(idx);
        const segFuns = curSegStart !== undefined ? forwardFunsBySeg.get(curSegStart) : undefined;
        return buildFunWhereStep(finalSccCtx, nextScope, (afterFunsRes) => {
          let bodyIr = afterFunsRes.iexpr;
          if (segFuns) {
            for (let fi = groupFuns.length - 1; fi >= 0; fi--) {
              const gf = groupFuns[fi];
              const fPlan = segFuns.get(gf.name);
              if (!fPlan) continue;
              let valSlotIdx = -1;
              let valScheme: PolyScheme | undefined = undefined;
              let refSlotIdx = -1;
              for (let ci = 0; ci < finalSccCtx.length; ci++) {
                const ce = finalSccCtx[ci];
                if (ce.name === gf.name) {
                  if (valSlotIdx < 0 && ce.refKind === undefined) {
                    valSlotIdx = ci;
                    valScheme = ce.scheme;
                  } else if (refSlotIdx < 0 && ce.refKind === 'forward') {
                    refSlotIdx = ci;
                  }
                }
              }
              if (valSlotIdx >= 0 && refSlotIdx >= 0 && valScheme) {
                const rawBvar: IExpr = {
                  tag: 'ibvar',
                  idx: valSlotIdx,
                  ty: wrapPolyBindersITy(valScheme.binders, valScheme.bodyTy),
                  loc: gf.l,
                };
                let fnValIr: IExpr = rawBvar;
                let fnValTy = valScheme.bodyTy;
                if (valScheme.binders.length > 0) {
                  const inst = instantiateScheme(st, valScheme, level, undefined, gf.l);
                  fnValIr = applyIPolyApps(rawBvar, inst.polyArgs, inst.ty, gf.l);
                  fnValTy = inst.ty;
                }
                constrainSub(st, fnValTy, fPlan.elemTy, gf.l);
                const setIr: IExpr = {
                  tag: 'iset_ref',
                  ref: { tag: 'ibvar', idx: refSlotIdx, ty: ityRef(fPlan.elemTy), loc: gf.l },
                  elemTy: fPlan.elemTy,
                  val: fnValIr,
                  loc: gf.l,
                };
                bodyIr = { tag: 'iseq', first: setIr, second: bodyIr, loc: gf.l };
              }
            }
          }
          for (let si = sccWraps.length - 1; si >= 0; si--) {
            const sw = sccWraps[si];
            bodyIr = { tag: 'iletrec', sigs: sw.sigs, bodies: sw.bodies, body: bodyIr, loc: sw.loc };
          }
          return { iexpr: bodyIr, ty: afterFunsRes.ty };
        });
      }
    }

    if (A.isSVar(stmt)) {
      if (!isTopLevel && idx === stmts.length - 1) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a var binding', stmt.l);
      }
      if (!A.isSBind(stmt.name)) {
        throw new StaticCompileError('well-formed', 'Mutable var binding cannot be a tuple pattern', stmt.name.l);
      }
      const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
      let hasAnn = !A.isABlank(stmt.name.ann);
      let elemTy = hasAnn ? resolveAnn(st, stmt.name.ann, curScope, level, curCtx, false, true) : freshUVar(st, level);
      if (nm !== null) {
        const contract = pendingContracts.get(nm);
        if (contract !== undefined) {
          pendingContracts.delete(nm);
          if (contract.binders.length > 0) {
            throw new StaticCompileError('bad-type-annotation', 'Mutable var binding cannot have a polymorphic contract', contract.loc);
          }
          hasAnn = true;
          if (A.isABlank(stmt.name.ann)) {
            elemTy = contract.ty;
          } else {
            unify(st, elemTy, contract.ty, stmt.l);
          }
        }
      }
      const { iexpr: initIr, ty: initTy } = inferExpr(st, 
        stmt.value,
        curCtx,
        curScope,
        level,
        hasAnn && !hasActiveUVar(elemTy) ? elemTy : undefined
      );
      if (!hasAnn && deref(initTy).tag === 'sing_str') {
        unify(st, elemTy, ityStr, stmt.l);
      }
      if (nm !== null) {
        withDiagContext(st, `for '${nm}'`, () => constrainSub(st, initTy, elemTy, stmt.l));
      } else {
        constrainSub(st, initTy, elemTy, stmt.l);
      }

      if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
        const tlId = addValSlot(st, 
          nm,
          ityRef(elemTy),
          { tag: 'ialloc_ref', elemTy, init: initIr, loc: stmt.l },
          stmt.l
        );
        const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy, mutable: true };
        const nextScope: ScopeEnv = {
          values: new Map(curScope.values),
          types: curScope.types,
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        nextScope.values.set(nm, tlRef);
        moduleExports.values.set(nm, tlRef);
        return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
      }

      const nextCtx: LocalEntry[] = [
        {
          name: nm,
          scheme: { binders: [], bodyTy: elemTy },
          refKind: 'var',
          shadowedInFrame: false,
        },
        ...curCtx,
      ];
      return {
        done: false,
        nextIdx: idx + 1,
        nextCtx,
        nextScope: curScope,
        wrap: ({ iexpr: restIr, ty: restTy }) => ({
          iexpr: {
            tag: 'ilet',
            ty: ityRef(elemTy),
            val: { tag: 'ialloc_ref', elemTy, init: initIr, loc: stmt.l },
            body: restIr,
            loc: stmt.l,
            binderMeta: { name: nm, isPolyOrRef: true },
          },
          ty: restTy,
        }),
      };
    }

    if (A.isSRec(stmt)) {
      if (!isTopLevel && idx === stmts.length - 1) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a rec binding', stmt.l);
      }
      if (!A.isSBind(stmt.name)) {
        throw new StaticCompileError('well-formed', 'Recursive rec binding cannot be a tuple pattern', stmt.name.l);
      }
      const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
      const fwdPlan = forwardByStmtIdx.get(idx);
      let boundTy = A.isABlank(stmt.name.ann)
        ? (fwdPlan ? fwdPlan.elemTy : freshUVar(st, level))
        : resolveAnn(st, stmt.name.ann, curScope, level, curCtx, false, true);
      let explicitBinders: IPolyBinder[] = [];
      if (nm !== null) {
        const contract = pendingContracts.get(nm);
        if (contract !== undefined) {
          pendingContracts.delete(nm);
          explicitBinders = contract.binders;
          if (A.isABlank(stmt.name.ann)) {
            boundTy = contract.ty;
          } else {
            unify(st, boundTy, contract.ty, stmt.l);
          }
        }
      }
      const slotElemTy = wrapPolyBindersITy(explicitBinders, boundTy);
      if (fwdPlan !== undefined) {
        unify(st, fwdPlan.elemTy, slotElemTy, stmt.l);
      }
      const { iexpr: rawValIr, ty: valTy } = inferExpr(st, 
        stmt.value,
        curCtx,
        curScope,
        level + 1,
        hasActiveUVar(boundTy) ? undefined : boundTy
      );
      if (nm !== null) {
        withDiagContext(st, `for '${nm}'`, () => constrainSub(st, valTy, boundTy, stmt.l));
      } else {
        constrainSub(st, valTy, boundTy, stmt.l);
      }
      if (explicitBinders.length > 0 && !isPolySafeIExpr(rawValIr)) {
        throw new StaticCompileError('well-formed', 'Polymorphic rec binding must be a syntactic value', stmt.l);
      }
      const valIr = wrapIPolyLams(explicitBinders, rawValIr, stmt.l);
      if (fwdPlan !== undefined) {
        if (fwdPlan.topDefIdx !== undefined) {
          addValSlot(st, 
            `$rec_init_${st.pendingDefs.length}`,
            ityNothing,
            {
              tag: 'iset_ref',
              ref: { tag: 'igvar', idx: fwdPlan.topDefIdx, ty: ityRef(slotElemTy), capturedArity: 0, loc: stmt.l },
              elemTy: slotElemTy,
              val: valIr,
              loc: stmt.l,
            },
            stmt.l
          );
          return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope: curScope };
        }
        const slotIdx = curCtx.length - 1 - fwdPlan.localDepth!;
        const setIr: IExpr = {
          tag: 'iset_ref',
          ref: { tag: 'ibvar', idx: slotIdx, ty: ityRef(slotElemTy), loc: stmt.l },
          elemTy: slotElemTy,
          val: valIr,
          loc: stmt.l,
        };
        return {
          done: false,
          nextIdx: idx + 1,
          nextCtx: curCtx,
          nextScope: curScope,
          wrap: ({ iexpr: restIr, ty: restTy }) => ({
            iexpr: { tag: 'iseq', first: setIr, second: restIr, loc: stmt.l },
            ty: restTy,
          }),
        };
      }
      if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
        const tlId = addValSlot(st, 
          nm,
          ityRef(slotElemTy),
          { tag: 'ialloc_ref', elemTy: slotElemTy, init: valIr, loc: stmt.l },
          stmt.l
        );
        const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy: slotElemTy, mutable: false };
        const nextScope: ScopeEnv = {
          values: new Map(curScope.values),
          types: curScope.types,
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        nextScope.values.set(nm, tlRef);
        moduleExports.values.set(nm, tlRef);
        return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
      }
      const nextCtx: LocalEntry[] = [
        {
          name: nm,
          scheme: { binders: [], bodyTy: slotElemTy },
          refKind: 'forward',
          shadowedInFrame: false,
        },
        ...curCtx,
      ];
      return {
        done: false,
        nextIdx: idx + 1,
        nextCtx,
        nextScope: curScope,
        wrap: ({ iexpr: restIr, ty: restTy }) => ({
          iexpr: {
            tag: 'ilet',
            ty: ityRef(slotElemTy),
            val: { tag: 'ialloc_ref', elemTy: slotElemTy, init: valIr, loc: stmt.l },
            body: restIr,
            loc: stmt.l,
            binderMeta: { name: nm, isPolyOrRef: true },
          },
          ty: restTy,
        }),
      };
    }

    if (A.isSLet(stmt)) {
      if (!isTopLevel && idx === stmts.length - 1) {
        throw new StaticCompileError('well-formed', 'Block cannot end with a let binding', stmt.l);
      }
      if (A.isSBind(stmt.name)) {
        const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
        const rhsLevel = level + 1;
        let boundTy = resolveAnn(st, stmt.name.ann, curScope, rhsLevel, curCtx, true, true);
        let explicitBinders: IPolyBinder[] = [];
        if (nm !== null) {
          const contract = pendingContracts.get(nm);
          if (contract !== undefined) {
            pendingContracts.delete(nm);
            explicitBinders = contract.binders;
            if (A.isABlank(stmt.name.ann)) {
              boundTy = contract.ty;
            } else {
              unify(st, boundTy, contract.ty, stmt.l);
            }
          }
        }
        const { iexpr: rawValIr, ty: valTy } = inferExpr(st, 
          stmt.value,
          curCtx,
          curScope,
          rhsLevel,
          hasActiveUVar(boundTy) ? undefined : boundTy
        );
        if (nm !== null) {
          withDiagContext(st, `for '${nm}'`, () => constrainSub(st, valTy, boundTy, stmt.l));
        } else {
          constrainSub(st, valTy, boundTy, stmt.l);
        }
        if (explicitBinders.length > 0 && !isPolySafeIExpr(rawValIr)) {
          throw new StaticCompileError('well-formed', 'Polymorphic let binding must be a syntactic value', stmt.l);
        }
        const canGen = explicitBinders.length === 0 && A.isABlank(stmt.name.ann) && isPolySafeIExpr(rawValIr);
        const extraBinders = defaultDirectionalAndGeneralize(st, [boundTy], level, curCtx, canGen);
        const allGenBinders = finalizeBindersAvoids(st, [...explicitBinders, ...extraBinders]);

        const extractDirectLit = (ie0: IExpr): Lit | undefined => {
          if (ie0.tag === 'ilit') return ie0.lit;
          if (ie0.tag === 'iascribe' && ie0.expr.tag === 'ilit') return ie0.expr.lit;
          return undefined;
        };

        if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
          const rhsCtorOrigin = detectCtorOrigin(st, stmt.value, curCtx, curScope);
          const unwRhs = unwrapParens(stmt.value);
          if (A.isABlank(stmt.name.ann) && explicitBinders.length === 0) {
            let aliased: GlobalValRef | undefined = undefined;
            if (A.isSId(unwRhs) && !A.isSUnderscore(unwRhs.id)) {
              aliased = curScope.values.get(unwRhs.id.toname());
            } else if (A.isSDot(unwRhs) && A.isSId(unwrapParens(unwRhs.obj))) {
              const mNm = (unwrapParens(unwRhs.obj) as A.SId).id.toname();
              const mExp = curScope.modules.get(mNm);
              if (mExp !== undefined) {
                aliased = mExp.values.get(unwRhs.field);
              }
            }
            if (aliased !== undefined && (aliased.kind === 'def' || aliased.kind === 'val')) {
              const aliasedWithOrigin: GlobalValRef = rhsCtorOrigin
                ? { ...aliased, ctorOrigin: rhsCtorOrigin }
                : aliased;
              const nextScope: ScopeEnv = {
                values: new Map(curScope.values),
                types: curScope.types,
                typeParams: curScope.typeParams,
                modules: curScope.modules,
              };
              nextScope.values.set(nm, aliasedWithOrigin);
              moduleExports.values.set(nm, aliasedWithOrigin);
              return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
            }
          }
          const directLit = extractDirectLit(rawValIr);
          if (directLit !== undefined && allGenBinders.length === 0 && !ityContainsRefine(boundTy)) {
            const cTy = zonkTy(boundTy, EMPTY_ZONK_STACKS);
            const defIdx = addExactDef(st, 
              nm,
              cTy,
              { tag: 'lit', lit: directLit, loc: stmt.l },
              [],
              boundTy,
              stmt.l
            );
            const gRef: GlobalValRef = { kind: 'def', defIdx, scheme: st.pendingDefs[defIdx].scheme };
            const nextScope: ScopeEnv = {
              values: new Map(curScope.values),
              types: curScope.types,
              typeParams: curScope.typeParams,
              modules: curScope.modules,
            };
            nextScope.values.set(nm, gRef);
            moduleExports.values.set(nm, gRef);
            return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
          }
          const valIr = wrapIPolyLams(allGenBinders, rawValIr, stmt.l);
          const slotTy = wrapPolyBindersITy(allGenBinders, boundTy);
          const tlId = addValSlot(st, nm, slotTy, valIr, stmt.l, allGenBinders, boundTy);
          const tlRef: GlobalValRef = {
            kind: 'val',
            defIdx: tlId,
            ty: slotTy,
            scheme: { binders: allGenBinders, bodyTy: boundTy },
            ctorOrigin: rhsCtorOrigin,
          };
          const nextScope: ScopeEnv = {
            values: new Map(curScope.values),
            types: curScope.types,
            typeParams: curScope.typeParams,
            modules: curScope.modules,
          };
          nextScope.values.set(nm, tlRef);
          moduleExports.values.set(nm, tlRef);
          return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
        }

        const valIr = wrapIPolyLams(allGenBinders, rawValIr, stmt.l);
        const slotTy = wrapPolyBindersITy(allGenBinders, boundTy);
        const letSymId = nm !== null ? freshSkolemId(st) : undefined;
        const nextCtx = [
          {
            name: nm,
            scheme: { binders: allGenBinders, bodyTy: boundTy },
            ctorOrigin: detectCtorOrigin(st, stmt.value, curCtx, curScope),
            symId: letSymId,
            bindLevel: level,
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
        return {
          done: false,
          nextIdx: idx + 1,
          nextCtx,
          nextScope: curScope,
          wrap: ({ iexpr: restIr, ty: restTy }) => ({
            iexpr: {
              tag: 'ilet',
              ty: slotTy,
              val: valIr,
              body: restIr,
              loc: stmt.l,
              binderMeta: { name: nm, symId: letSymId, isPolyOrRef: allGenBinders.length > 0 },
            },
            ty: restTy,
          }),
        };
      } else {
        const patTy = resolvePatternType(st, stmt.name, curScope, level, curCtx);
        const { iexpr: valIr, ty: valTy } = inferExpr(st, 
          stmt.value,
          curCtx,
          curScope,
          level,
          hasActiveUVar(patTy) ? undefined : patTy
        );
        constrainSub(st, valTy, patTy, stmt.l);
        if (isTopLevel && moduleExports && curCtx.length === 0) {
          const rootTupSlot = addValSlot(st, `$tup_${st.pendingDefs.length}`, patTy, valIr, stmt.l);
          const nextValues = new Map(curScope.values);
          const bindTopTuplePat = (pat: A.Bind, srcIr: IExpr, srcTy: ITy): void => {
            if (A.isSBind(pat)) {
              if (!A.isSUnderscore(pat.id)) {
                const nm = pat.id.toname();
                const sId = addValSlot(st, nm, srcTy, srcIr, pat.l);
                const ref: GlobalValRef = {
                  kind: 'val',
                  defIdx: sId,
                  ty: srcTy,
                  scheme: { binders: [], bodyTy: srcTy },
                };
                nextValues.set(nm, ref);
                moduleExports.values.set(nm, ref);
              }
              return;
            }
            if (A.isSTupleBind(pat)) {
              if (pat.asName && A.isSBind(pat.asName) && !A.isSUnderscore(pat.asName.id)) {
                const asNm = pat.asName.id.toname();
                const sId = addValSlot(st, asNm, srcTy, srcIr, pat.asName.l);
                const ref: GlobalValRef = {
                  kind: 'val',
                  defIdx: sId,
                  ty: srcTy,
                  scheme: { binders: [], bodyTy: srcTy },
                };
                nextValues.set(asNm, ref);
                moduleExports.values.set(asNm, ref);
              }
              const dSrc = unfoldRefineAll(srcTy);
              const elemTys: ITy[] =
                dSrc.tag === 'tuple' && dSrc.elems.length === pat.fields.length
                  ? [...dSrc.elems]
                  : pat.fields.map(() => freshUVar(st, level));
              const canonTupTy = ityTuple(elemTys);
              if (!(dSrc.tag === 'tuple' && dSrc.elems.length === pat.fields.length)) {
                unify(st, srcTy, canonTupTy, pat.l);
              }
              for (let fi = 0; fi < pat.fields.length; fi++) {
                const fPat = pat.fields[fi];
                const eTy = elemTys[fi];
                const projIr: IExpr = {
                  tag: 'ituple_get',
                  tup: srcIr,
                  tupTy: canonTupTy,
                  idx: fi,
                  elemTy: eTy,
                  loc: fPat.l,
                };
                if (A.isSTupleBind(fPat)) {
                  const subSlot = addValSlot(st, `$tup_${st.pendingDefs.length}`, eTy, projIr, fPat.l);
                  bindTopTuplePat(
                    fPat,
                    { tag: 'igvar', idx: subSlot, ty: eTy, capturedArity: 0, loc: fPat.l },
                    eTy
                  );
                } else {
                  bindTopTuplePat(fPat, projIr, eTy);
                }
              }
            }
          };
          bindTopTuplePat(
            stmt.name,
            { tag: 'igvar', idx: rootTupSlot, ty: patTy, capturedArity: 0, loc: stmt.l },
            patTy
          );
          const nextScope: ScopeEnv = {
            values: nextValues,
            types: curScope.types,
            typeParams: curScope.typeParams,
            modules: curScope.modules,
          };
          return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope };
        }
        const ops: DestructOp[] = [];
        const frameNames = new Map<string, boolean>();
        planDestructuringFromSlot(stmt.name, (added) => added, patTy, ops, frameNames);
        let destructCtx: LocalEntry[] = [
          { name: null, scheme: { binders: [], bodyTy: patTy }, shadowedInFrame: false },
          ...curCtx,
        ].map((e) => ({ ...e }));
        const destructValIrs: IExpr[] = [];
        for (const op of ops) {
          destructValIrs.push(op.buildVal(destructCtx));
          destructCtx = [{ name: op.slotName, scheme: op.slotScheme, shadowedInFrame: false }, ...destructCtx];
        }
        return {
          done: false,
          nextIdx: idx + 1,
          nextCtx: destructCtx,
          nextScope: curScope,
          wrap: (innerRes) => {
            let acc = innerRes.iexpr;
            for (let i = ops.length - 1; i >= 0; i--) {
              acc = {
                tag: 'ilet',
                ty: ops[i].slotTy,
                val: destructValIrs[i],
                body: acc,
                loc: ops[i].loc,
                binderMeta: { name: ops[i].slotName, isPolyOrRef: ops[i].slotScheme.binders.length > 0 },
              };
            }
            return { iexpr: { tag: 'ilet', ty: patTy, val: valIr, body: acc, loc: stmt.l }, ty: innerRes.ty };
          },
        };
      }
    }

    if (idx === stmts.length - 1) {
      for (const [cName, cInfo] of pendingContracts) {
        throw new StaticCompileError('well-formed', `Contract for '${cName}' has no matching definition`, cInfo.loc);
      }
      if (isQueryRootBlock) {
        if (A.isSCheck(stmt) || A.isSCheckTest(stmt)) {
          throw new StaticCompileError('well-formed', 'Type query expects an expression, not a check block', stmt.l);
        }

        const unw = unwrapParens(stmt);
        if (A.isSId(unw) && !A.isSUnderscore(unw.id)) {
          const nm = unw.id.toname();
          const locHit = lookupLocal(nm, curCtx);
          if (locHit !== undefined) {
            st.queryState.scheme = locHit.scheme;
          } else {
            const gRef = curScope.values.get(nm);
            if (gRef !== undefined) {
              if (gRef.kind === 'def') st.queryState.scheme = gRef.scheme;
              else if (gRef.kind === 'val') st.queryState.scheme = gRef.scheme ?? { binders: [], bodyTy: gRef.ty };
              else if (gRef.kind === 'topref') st.queryState.scheme = { binders: [], bodyTy: gRef.elemTy };
            } else if (!lookupBuiltin(nm, st.contextName)) {
              if (curScope.types.has(nm)) {
                st.queryState.typeDef = describeTypeBinding(st, nm, curScope.types.get(nm));
                return {
                  done: true,
                  res: runDeferredTopChecksAfter(
                    { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                    curCtx,
                    curScope
                  ),
                };
              }
              if (BUILTIN_TYPE_CTOR_NAMES.has(nm)) {
                st.queryState.typeDef = `type ${nm}`;
                return {
                  done: true,
                  res: runDeferredTopChecksAfter(
                    { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                    curCtx,
                    curScope
                  ),
                };
              }
            }
          }
        } else if (A.isSDot(unw)) {
          const modChain = tryResolveModuleExprChain(unwrapParens(unw.obj), curCtx, curScope);
          if (modChain !== undefined) {
            const vRef = modChain.mod.values.get(unw.field);
            if (vRef !== undefined) {
              if (vRef.kind === 'def') st.queryState.scheme = vRef.scheme;
              else if (vRef.kind === 'val') st.queryState.scheme = vRef.scheme ?? { binders: [], bodyTy: vRef.ty };
              else if (vRef.kind === 'topref') st.queryState.scheme = { binders: [], bodyTy: vRef.elemTy };
            } else if (!modChain.mod.modules.has(unw.field) && modChain.mod.types.has(unw.field)) {
              st.queryState.typeDef = describeTypeBinding(st, 
                `${modChain.modName}.${unw.field}`,
                modChain.mod.types.get(unw.field)
              );
              return {
                done: true,
                res: runDeferredTopChecksAfter(
                  { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                  curCtx,
                  curScope
                ),
              };
            }
          }
        }

        if (st.queryState.scheme !== undefined) {
          const lastRes = inferExpr(st, stmt, curCtx, curScope, level, expectedTy);
          return { done: true, res: runDeferredTopChecksAfter(lastRes, curCtx, curScope) };
        }

        const qDotStart = st.deferredDotNodes.length;
        const qExtStart = st.deferredExtendNodes.length;
        const qBlankStart = st.pendingBlankAdtFinalizers.length;
        const rhsLevel = level + 1;
        const qRes = inferExpr(st, stmt, curCtx, curScope, rhsLevel, expectedTy);
        resolveModuleDeferredDotsAndBlankAdts(st, qDotStart, qBlankStart, qExtStart);
        const canGen = isPolySafeIExpr(qRes.iexpr);
        const genBinders = finalizeBindersAvoids(st, 
          defaultDirectionalAndGeneralize(st, [qRes.ty], level, curCtx, canGen)
        );
        st.queryState.scheme = { binders: genBinders, bodyTy: qRes.ty };
        const valIr = wrapIPolyLams(genBinders, qRes.iexpr, stmt.l);
        const slotTy = wrapPolyBindersITy(genBinders, qRes.ty);
        const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l };
        return {
          done: true,
          res: runDeferredTopChecksAfter(
            {
              iexpr: { tag: 'ilet', ty: slotTy, val: valIr, body: nothingIr, loc: stmt.l },
              ty: ityNothing,
            },
            curCtx,
            curScope
          ),
        };
      }
      const lastRes = inferExpr(st, stmt, curCtx, curScope, level, expectedTy);
      if (logTopOutputs && !A.isSCheck(stmt) && !A.isSCheckTest(stmt) && deref(lastRes.ty).tag !== 'nothing' && noISurfaceMeth(lastRes.ty)) {
        const bLast: IExpr = { tag: 'ibvar', idx: 0, ty: lastRes.ty, loc: stmt.l };
        const appendIr = mkAppendTopOutput({ tag: 'iascribe', expr: bLast, targetTy: ityTop, loc: stmt.l }, stmt.l);
        const loggedRes = {
          iexpr: {
            tag: 'ilet',
            ty: lastRes.ty,
            val: lastRes.iexpr,
            body: { tag: 'iseq', first: appendIr, second: bLast, loc: stmt.l },
            loc: stmt.l,
          } as IExpr,
          ty: lastRes.ty,
        };
        return { done: true, res: runDeferredTopChecksAfter(loggedRes, curCtx, curScope) };
      }
      return { done: true, res: runDeferredTopChecksAfter(lastRes, curCtx, curScope) };
    }

    const { iexpr: firstIr, ty: firstTy } = inferExpr(st, stmt, curCtx, curScope, level);
    let effectiveFirstIr = firstIr;
    if (logTopOutputs && !A.isSCheck(stmt) && !A.isSCheckTest(stmt) && deref(firstTy).tag !== 'nothing' && noISurfaceMeth(firstTy)) {
      const bFirst: IExpr = { tag: 'ibvar', idx: 0, ty: firstTy, loc: stmt.l };
      const appendIr = mkAppendTopOutput({ tag: 'iascribe', expr: bFirst, targetTy: ityTop, loc: stmt.l }, stmt.l);
      effectiveFirstIr = {
        tag: 'ilet',
        ty: firstTy,
        val: firstIr,
        body: { tag: 'iseq', first: appendIr, second: bFirst, loc: stmt.l },
        loc: stmt.l,
      };
    }
    if (isTopLevel && moduleExports && curCtx.length === 0) {
      addValSlot(st, `$stmt_${st.pendingDefs.length}`, firstTy, effectiveFirstIr, stmt.l);
      return { done: false, nextIdx: idx + 1, nextCtx: curCtx, nextScope: curScope };
    }
    return {
      done: false,
      nextIdx: idx + 1,
      nextCtx: curCtx,
      nextScope: curScope,
      wrap: ({ iexpr: restIr, ty: restTy }) => ({
        iexpr: { tag: 'iseq', first: effectiveFirstIr, second: restIr, loc: stmt.l },
        ty: restTy,
      }),
    };
  }

  const postWrappers: ((res: BlockRes) => BlockRes)[] = [];
  try {
    let curIdx = 0;
    let curCtx: readonly LocalEntry[] = ctx;
    let curScope: ScopeEnv = scope;
    let finalRes: BlockRes | undefined = undefined;
    while (finalRes === undefined) {
      const out = stepOnce(curIdx, curCtx, curScope);
      if (out.done) {
        finalRes = out.res;
      } else {
        if (out.incFunNesting) pendingFunNestingDecs++;
        if (out.wrap) postWrappers.push(out.wrap);
        const segStart = stmtToSegStart.get(curIdx);
        if (segStart !== undefined && out.nextIdx > curIdx && out.nextScope !== curScope) {
          for (const plan of forwardPlansBySegStart.get(segStart) ?? []) {
            if (plan.isFun || plan.stmtIdx < out.nextIdx) continue;
            if (plan.topDefIdx !== undefined) {
              const ref = curScope.values.get(plan.name)!;
              out.nextScope.values.set(plan.name, ref);
              moduleExports!.values.set(plan.name, ref);
            } else {
              for (let i = 0; i < out.nextCtx.length - curCtx.length; i++) {
                if (out.nextCtx[i].name === plan.name) out.nextCtx[i].shadowedInFrame = true;
              }
            }
          }
        }
        curIdx = out.nextIdx;
        curCtx = out.nextCtx;
        curScope = out.nextScope;
      }
    }
    for (let w = postWrappers.length - 1; w >= 0; w--) {
      finalRes = postWrappers[w](finalRes);
    }
    if (!isTopLevel || curCtx !== ctx) {
      const resLoc = 'loc' in finalRes.iexpr ? finalRes.iexpr.loc : undefined;
      finalRes = {
        iexpr: finalRes.iexpr,
        ty: exitToOuterCtxITy(finalRes.ty, ctx, resLoc),
      };
    }
    return finalRes;
  } finally {
    if (pendingFunNestingDecs > 0) {
      st.funOrMethodNesting -= pendingFunNestingDecs;
      pendingFunNestingDecs = 0;
    }
  }
}
