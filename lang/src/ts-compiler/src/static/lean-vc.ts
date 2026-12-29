import { dummyLoc } from '../srcloc';
import { StaticTypeError } from './errors';
import { InferContext } from './infer-context';
import {
  CastSiteHintMeta,
  ExtractedCoreVc,
  ITy,
  RecordedAsCast,
  StaticModuleSession,
  VcSolverContext,
  VcSolverDecision,
  ZonkStacks,
  deref,
  derefKey,
  normalizeISchema,
} from './infer-types';
import { zonkTy as rawZonkTy } from './infer-unify';
import { AdtDecl, CoreModuleUnit, DefEntry, Expr, TopDecl } from './ir';
import {
  WasmCheckerInstance,
  genVcsDagCli,
  genVcsLeafWasm,
  getLoadedLeanWasm,
  vcRegisterDepWasm,
  vcResetDepsWasm,
  vcTruncateDepsWasm,
} from './lean-bridge';
import {
  AstPath,
  WireParamHintTriple,
  WirePathHint,
  WireValPredArg,
  WireValPredSpec,
  WireVcGenOutput,
} from './wire';

export function normalizeVerifiedVcsSet(
  input: ReadonlySet<string> | readonly string[] | undefined
): ReadonlySet<string> {
  if (!input) return new Set();
  if (input instanceof Set) return input;
  return new Set(Array.from(input));
}

export function serializeVerifiedVcsKey(
  input: ReadonlySet<string> | readonly string[] | undefined
): string {
  const s = normalizeVerifiedVcsSet(input);
  if (s.size === 0) return '';
  return Array.from(s).sort().join(',');
}

function isListLikeAdtMeta(adt: AdtDecl | undefined, adtId: number): boolean {
  if (!adt || adt.variances.length !== 1 || adt.variants.length !== 2) return false;
  const v0 = adt.variants[0];
  const v1 = adt.variants[1];
  if (v0.fields.length !== 0 || v1.fields.length !== 2) return false;
  const f0 = v1.fields[0].ty;
  const f1 = v1.fields[1].ty;
  return (
    f0.tag === 'tvar' &&
    f0.idx === 0 &&
    f1.tag === 'data' &&
    f1.adtId === adtId &&
    f1.args.length === 1 &&
    f1.args[0].ty.tag === 'tvar' &&
    f1.args[0].ty.idx === 0
  );
}

function ityToValPredSpec(
  st: InferContext,
  rawTy: ITy,
  stacks: ZonkStacks,
  symIdStack: readonly (number | undefined)[]
): WireValPredSpec {
  const t = deref(rawTy);
  switch (t.tag) {
    case 'num':
      return { kind: 'num' };
    case 'str':
    case 'sing_str':
      return { kind: 'str' };
    case 'bool':
      return { kind: 'bool' };
    case 'nothing':
      return { kind: 'nothing' };
    case 'data': {
      const am = st.adts[t.adtId];
      if (t.args.length === 1 && isListLikeAdtMeta(am, t.adtId)) {
        return {
          kind: 'list',
          adtId: t.adtId,
          elemTy: rawZonkTy(t.args[0].ty, stacks, st),
          elemPred: ityToValPredSpec(st, t.args[0].ty, stacks, symIdStack),
        };
      }
      return {
        kind: 'adtOther',
        adtId: t.adtId,
        erasedTy: rawZonkTy(t, stacks, st),
        argPreds: t.args.map((a) => ityToValPredSpec(st, a.ty, stacks, symIdStack)),
      };
    }
    case 'record': {
      if (t.fields.length === 0) return { kind: 'anyVal' };
      if (t.fields.some((f) => deref(f.ty).tag === 'meth')) {
        const preds = t.fields
          .filter((f) => deref(f.ty).tag !== 'meth')
          .map((f) => ityToValPredSpec(st, f.ty, stacks, symIdStack));
        return preds.length === 0 ? { kind: 'anyVal' } : { kind: 'recordSeedOnly', preds };
      }
      return {
        kind: 'record',
        fields: t.fields.map((f) => ({
          name: f.name,
          pred: ityToValPredSpec(st, f.ty, stacks, symIdStack),
        })),
      };
    }
    case 'open_rec': {
      const s = normalizeISchema(t.schema);
      if (s.entries.length === 0) return { kind: 'anyVal' };
      if (s.entries.some((e) => derefKey(e.key).tag !== 'klit' || deref(e.ty).tag === 'meth')) {
        const preds = s.entries
          .filter((e) => deref(e.ty).tag !== 'meth')
          .map((e) => ityToValPredSpec(st, e.ty, stacks, symIdStack));
        return preds.length === 0 ? { kind: 'anyVal' } : { kind: 'recordSeedOnly', preds };
      }
      return {
        kind: 'record',
        fields: s.entries.map((e) => ({
          name: (derefKey(e.key) as { readonly tag: 'klit'; readonly name: string }).name,
          pred: ityToValPredSpec(st, e.ty, stacks, symIdStack),
        })),
      };
    }
    case 'refine': {
      const base = ityToValPredSpec(st, t.unfolded, stacks, symIdStack);
      const rm = st.refines[t.refineId];
      const predDefIdx = rm && rm.hasPredicate && rm.predDefIdx >= 0 ? rm.predDefIdx : undefined;
      const tyArgs = t.args.map((a) => rawZonkTy(a.ty, stacks, st));
      const valArgs: WireValPredArg[] = t.valArgs.map((va): WireValPredArg => {
        if (va.kind === 'local') {
          const idx = symIdStack.indexOf(va.symId);
          return idx >= 0 ? { kind: 'local', idx } : { kind: 'unres' };
        }
        if (va.kind === 'global' && !va.derefTopRef) {
          return { kind: 'global', defIdx: va.defIdx };
        }
        return { kind: 'unres' };
      });
      return {
        kind: 'refine',
        base,
        ...(predDefIdx !== undefined ? { predDefIdx } : {}),
        tyArgs,
        valArgs,
      };
    }
    default:
      return { kind: 'anyVal' };
  }
}

function collectPathHintsInModule(
  st: InferContext,
  leafUnit: CoreModuleUnit
): {
  readonly hints: readonly WirePathHint[];
  readonly castPaths: readonly AstPath[];
  readonly castMetaBySiteId: ReadonlyMap<number, CastSiteHintMeta>;
} {
  const hints: WirePathHint[] = [];
  const castPaths: AstPath[] = [];
  const castMetaBySiteId = new Map<number, CastSiteHintMeta>();

  const walkExpr = (e: Expr, path: readonly number[], symIds: readonly (number | undefined)[]): void => {
    const hint = st.coreExprVcHints.get(e);
    if (e.tag === 'refine-cast' && hint?.kind === 'cast') {
      const actualPred = ityToValPredSpec(st, hint.meta.actualTy, hint.stacks, symIds);
      hints.push({
        kind: 'cast',
        path,
        siteId: hint.meta.siteId,
        actualPred,
      });
      castPaths.push(path);
      castMetaBySiteId.set(hint.meta.siteId, hint.meta);
      walkExpr(e.val, [...path, 0], symIds);
      return;
    }

    switch (e.tag) {
      case 'bvar':
      case 'gvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        return;
      case 'lam': {
        let nextSymIds: (number | undefined)[];
        if (hint?.kind === 'lam-bind' && hint.params.length === e.params.length) {
          nextSymIds = [...hint.params.map((p) => p.symId), ...symIds];
          const params: WireParamHintTriple[] = hint.params.map((p) => ({
            name: p.name,
            isPolyOrRef: false,
            pred: ityToValPredSpec(st, p.ty, hint.stacks, nextSymIds),
          }));
          hints.push({ kind: 'lam-bind', path, params });
        } else {
          nextSymIds = [...new Array(e.params.length).fill(undefined), ...symIds];
        }
        walkExpr(e.body, [...path, 0], nextSymIds);
        return;
      }
      case 'meth-val':
        walkExpr(e.fnBody, [...path, 0], [undefined, ...symIds]);
        return;
      case 'let': {
        walkExpr(e.val, [...path, 0], symIds);
        const nextSymIds = [hint?.kind === 'let-bind' ? hint.meta.symId : undefined, ...symIds];
        if (hint?.kind === 'let-bind') {
          const isPolyOrRef = Boolean(hint.meta.isPolyOrRef);
          const pred = isPolyOrRef
            ? ({ kind: 'anyVal' } as const)
            : ityToValPredSpec(st, hint.ty, hint.stacks, nextSymIds);
          hints.push({
            kind: 'let-bind',
            path,
            name: hint.meta.name,
            isPolyOrRef,
            pred,
          });
        }
        walkExpr(e.body, [...path, 1], nextSymIds);
        return;
      }
      case 'cases': {
        walkExpr(e.scrut, [...path, 0], symIds);
        const adt = st.adts[e.adtId];
        const branchHints: {
          varIdx: number;
          fields: { name: string | null; pred: WireValPredSpec }[];
        }[] = [];
        for (let bi = 0; bi < e.branches.length; bi++) {
          const br = e.branches[bi];
          const arity = adt && adt.variants[br.varIdx] ? adt.variants[br.varIdx].fields.length : 0;
          const matchedHint =
            hint?.kind === 'cases-bind'
              ? hint.branches.find((hb) => hb.varIdx === br.varIdx && hb.fields.length === arity)
              : undefined;
          let nextSymIds: (number | undefined)[];
          if (matchedHint && hint?.kind === 'cases-bind') {
            nextSymIds = [...matchedHint.fields.map((f) => f.symId), ...symIds];
            branchHints.push({
              varIdx: br.varIdx,
              fields: matchedHint.fields.map((f) => ({
                name: f.name,
                pred: ityToValPredSpec(st, f.ty, hint.stacks, nextSymIds),
              })),
            });
          } else {
            nextSymIds = [...new Array(arity).fill(undefined), ...symIds];
          }
          walkExpr(br.body, [...path, bi + 1], nextSymIds);
        }
        if (branchHints.length > 0) {
          hints.push({ kind: 'cases-bind', path, branches: branchHints });
        }
        if (e.elseBranch) {
          walkExpr(e.elseBranch, [...path, e.branches.length + 1], symIds);
        }
        return;
      }
      case 'letrec': {
        const k = e.sigs.length;
        const recSymIds: (number | undefined)[] =
          hint?.kind === 'letrec-bind' && hint.fnSymIds && hint.fnSymIds.length === k
            ? [...hint.fnSymIds]
            : new Array(k).fill(undefined);
        if (hint?.kind === 'letrec-bind' && hint.paramLists.length === k) {
          const paramLists: WireParamHintTriple[][] = [];
          for (let bi = 0; bi < e.bodies.length; bi++) {
            const pl = hint.paramLists[bi];
            const m = e.sigs[bi]?.params.length ?? 0;
            if (pl && pl.params.length === m) {
              const bodySymIds = [...pl.params.map((p) => p.symId), ...recSymIds, ...symIds];
              paramLists.push(
                pl.params.map((p) => ({
                  name: p.name,
                  isPolyOrRef: false,
                  pred: ityToValPredSpec(st, p.ty, pl.innerStacks, bodySymIds),
                }))
              );
              walkExpr(e.bodies[bi], [...path, bi], bodySymIds);
            } else {
              const bodySymIds = [...new Array(m).fill(undefined), ...recSymIds, ...symIds];
              paramLists.push([]);
              walkExpr(e.bodies[bi], [...path, bi], bodySymIds);
            }
          }
          hints.push({
            kind: 'letrec-bind',
            path,
            fnNames: hint.fnNames,
            paramLists,
          });
        } else {
          for (let bi = 0; bi < e.bodies.length; bi++) {
            const m = e.sigs[bi]?.params.length ?? 0;
            walkExpr(e.bodies[bi], [...path, bi], [...new Array(m).fill(undefined), ...recSymIds, ...symIds]);
          }
        }
        walkExpr(e.body, [...path, e.bodies.length], [...recSymIds, ...symIds]);
        return;
      }
      case 'rec-lam': {
        const k = e.sigs.length;
        const recSymIds: (number | undefined)[] =
          hint?.kind === 'letrec-bind' && hint.fnSymIds && hint.fnSymIds.length === k
            ? [...hint.fnSymIds]
            : new Array(k).fill(undefined);
        for (let bi = 0; bi < e.bodies.length; bi++) {
          const m = e.sigs[bi]?.params.length ?? 0;
          walkExpr(e.bodies[bi], [...path, bi], [...new Array(m).fill(undefined), ...recSymIds, ...symIds]);
        }
        return;
      }
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        walkExpr(e.body, [...path, 0], symIds);
        return;
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'inst-fields':
      case 'get-field':
      case 'get-field-direct':
      case 'is-adt':
      case 'is-variant':
      case 'sub':
      case 'raise':
        walkExpr(e.expr, [...path, 0], symIds);
        return;
      case 'tuple-get':
        walkExpr(e.tup, [...path, 0], symIds);
        return;
      case 'row-col-count':
      case 'table-empty-from-row':
        walkExpr(e.row, [...path, 0], symIds);
        return;
      case 'table-empty1':
        walkExpr(e.col, [...path, 0], symIds);
        return;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        walkExpr(e.tbl, [...path, 0], symIds);
        return;
      case 'alloc-ref':
        walkExpr(e.init, [...path, 0], symIds);
        return;
      case 'deref':
        walkExpr(e.refExpr, [...path, 0], symIds);
        return;
      case 'raw-array-len':
        walkExpr(e.arr, [...path, 0], symIds);
        return;
      case 'row-lit1':
        walkExpr(e.col, [...path, 0], symIds);
        walkExpr(e.val, [...path, 1], symIds);
        return;
      case 'row-get':
      case 'row-has':
        walkExpr(e.row, [...path, 0], symIds);
        walkExpr(e.col, [...path, 1], symIds);
        return;
      case 'row-col-name-n':
        walkExpr(e.row, [...path, 0], symIds);
        walkExpr(e.idx, [...path, 1], symIds);
        return;
      case 'table-col-name-n':
      case 'table-row-n':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.idx, [...path, 1], symIds);
        return;
      case 'table-add-row':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.row, [...path, 1], symIds);
        return;
      case 'table-stack':
      case 'table-hconcat':
        walkExpr(e.t1, [...path, 0], symIds);
        walkExpr(e.t2, [...path, 1], symIds);
        return;
      case 'table-drop':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.col, [...path, 1], symIds);
        return;
      case 'set-ref':
        walkExpr(e.refExpr, [...path, 0], symIds);
        walkExpr(e.val, [...path, 1], symIds);
        return;
      case 'raw-array-of':
        walkExpr(e.init, [...path, 0], symIds);
        walkExpr(e.count, [...path, 1], symIds);
        return;
      case 'raw-array-get':
        walkExpr(e.arr, [...path, 0], symIds);
        walkExpr(e.idx, [...path, 1], symIds);
        return;
      case 'as-tag':
        walkExpr(e.scrut, [...path, 0], symIds);
        walkExpr(e.elseBranch, [...path, 1], symIds);
        return;
      case 'seq':
        walkExpr(e.first, [...path, 0], symIds);
        walkExpr(e.second, [...path, 1], symIds);
        return;
      case 'try-catch':
        walkExpr(e.body, [...path, 0], symIds);
        walkExpr(e.handler, [...path, 1], symIds);
        return;
      case 'refine-cast':
        walkExpr(e.val, [...path, 0], symIds);
        walkExpr(e.cond, [...path, 1], [undefined, ...symIds]);
        return;
      case 'table-cell':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.rowIdx, [...path, 1], symIds);
        walkExpr(e.col, [...path, 2], symIds);
        return;
      case 'table-cell-index':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.rowIdx, [...path, 1], symIds);
        walkExpr(e.colIdx, [...path, 2], symIds);
        return;
      case 'table-replace-col':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.col, [...path, 1], symIds);
        walkExpr(e.valsTbl, [...path, 2], symIds);
        return;
      case 'table-rename':
        walkExpr(e.tbl, [...path, 0], symIds);
        walkExpr(e.oldCol, [...path, 1], symIds);
        walkExpr(e.newCol, [...path, 2], symIds);
        return;
      case 'raw-array-set':
        walkExpr(e.arr, [...path, 0], symIds);
        walkExpr(e.idx, [...path, 1], symIds);
        walkExpr(e.val, [...path, 2], symIds);
        return;
      case 'if':
        walkExpr(e.cond, [...path, 0], symIds);
        walkExpr(e.thenBranch, [...path, 1], symIds);
        walkExpr(e.elseBranch, [...path, 2], symIds);
        return;
      case 'tuple':
      case 'raw-array-lit':
        for (let i = 0; i < e.elems.length; i++) walkExpr(e.elems[i], [...path, i], symIds);
        return;
      case 'adt-ctor':
      case 'prim':
      case 'eq-step':
        for (let i = 0; i < e.args.length; i++) walkExpr(e.args[i], [...path, i], symIds);
        return;
      case 'record':
      case 'row-lit':
        for (let i = 0; i < e.fields.length; i++) walkExpr(e.fields[i].expr, [...path, i], symIds);
        return;
      case 'rec-extend':
        walkExpr(e.base, [...path, 0], symIds);
        for (let i = 0; i < e.updates.length; i++) walkExpr(e.updates[i].expr, [...path, i + 1], symIds);
        return;
      case 'table-row':
        walkExpr(e.tbl, [...path, 0], symIds);
        for (let i = 0; i < e.args.length; i++) walkExpr(e.args[i], [...path, i + 1], symIds);
        return;
      case 'table-select':
        walkExpr(e.tbl, [...path, 0], symIds);
        for (let i = 0; i < e.cols.length; i++) walkExpr(e.cols[i], [...path, i + 1], symIds);
        return;
      case 'app':
        walkExpr(e.fn, [...path, 0], symIds);
        for (let i = 0; i < e.args.length; i++) walkExpr(e.args[i], [...path, i + 1], symIds);
        return;
      case 'table-lit':
        for (let r = 0; r < e.rows.length; r++) {
          for (let c = 0; c < e.rows[r].length; c++) {
            walkExpr(e.rows[r][c], [...path, r, c], symIds);
          }
        }
        return;
    }
  };

  for (let dIdx = 0; dIdx < leafUnit.decls.length; dIdx++) {
    const decl = leafUnit.decls[dIdx];
    if (decl.tag === 'fun-group') {
      for (let fIdx = 0; fIdx < decl.defs.length; fIdx++) {
        walkExpr(decl.defs[fIdx].body, [0, dIdx, fIdx], []);
      }
    } else {
      walkExpr(decl.init, [1, dIdx], []);
    }
  }
  if (leafUnit.main) {
    walkExpr(leafUnit.main, [2], []);
  }

  return { hints, castPaths, castMetaBySiteId };
}

function stepPaths(stepIdx: number, paths: readonly AstPath[]): AstPath[] {
  const out: AstPath[] = [];
  for (const p of paths) {
    if (p.length > 0 && p[0] === stepIdx) out.push(p.slice(1));
  }
  return out;
}

function hasHerePath(paths: readonly AstPath[]): boolean {
  return paths.some((p) => p.length === 0);
}

function transformExprAtPaths(
  e: Expr,
  paths: readonly AstPath[],
  onMatch: (node: Expr, goChild: (idx: number, ce: Expr) => Expr) => Expr
): Expr {
  if (paths.length === 0) return e;
  const go = (idx: number, ce: Expr): Expr => transformExprAtPaths(ce, stepPaths(idx, paths), onMatch);
  const go2 = (r: number, c: number, ce: Expr): Expr =>
    transformExprAtPaths(ce, stepPaths(c, stepPaths(r, paths)), onMatch);

  if (hasHerePath(paths)) {
    return onMatch(e, go);
  }

  switch (e.tag) {
    case 'bvar':
    case 'gvar':
    case 'lit':
    case 'ref-val':
    case 'arr-val':
    case 'alloc-uninit':
      return e;
    case 'lam':
    case 'ty-lam':
    case 'key-lam':
    case 'row-lam':
      return { ...e, body: go(0, e.body) };
    case 'meth-val':
      return { ...e, fnBody: go(0, e.fnBody) };
    case 'ty-app':
    case 'key-app':
    case 'row-app':
    case 'fold':
    case 'unfold':
    case 'inst-fields':
    case 'get-field':
    case 'get-field-direct':
    case 'is-adt':
    case 'is-variant':
    case 'sub':
    case 'raise':
      return { ...e, expr: go(0, e.expr) };
    case 'tuple-get':
      return { ...e, tup: go(0, e.tup) };
    case 'row-col-count':
    case 'table-empty-from-row':
      return { ...e, row: go(0, e.row) };
    case 'table-empty1':
      return { ...e, col: go(0, e.col) };
    case 'table-len':
    case 'table-col-count':
    case 'table-empty':
      return { ...e, tbl: go(0, e.tbl) };
    case 'alloc-ref':
      return { ...e, init: go(0, e.init) };
    case 'deref':
      return { ...e, refExpr: go(0, e.refExpr) };
    case 'raw-array-len':
      return { ...e, arr: go(0, e.arr) };
    case 'row-lit1':
      return { ...e, col: go(0, e.col), val: go(1, e.val) };
    case 'row-get':
    case 'row-has':
      return { ...e, row: go(0, e.row), col: go(1, e.col) };
    case 'row-col-name-n':
      return { ...e, row: go(0, e.row), idx: go(1, e.idx) };
    case 'table-col-name-n':
    case 'table-row-n':
      return { ...e, tbl: go(0, e.tbl), idx: go(1, e.idx) };
    case 'table-add-row':
      return { ...e, tbl: go(0, e.tbl), row: go(1, e.row) };
    case 'table-stack':
    case 'table-hconcat':
      return { ...e, t1: go(0, e.t1), t2: go(1, e.t2) };
    case 'table-drop':
      return { ...e, tbl: go(0, e.tbl), col: go(1, e.col) };
    case 'set-ref':
      return { ...e, refExpr: go(0, e.refExpr), val: go(1, e.val) };
    case 'raw-array-of':
      return { ...e, init: go(0, e.init), count: go(1, e.count) };
    case 'raw-array-get':
      return { ...e, arr: go(0, e.arr), idx: go(1, e.idx) };
    case 'as-tag':
      return { ...e, scrut: go(0, e.scrut), elseBranch: go(1, e.elseBranch) };
    case 'let':
      return { ...e, val: go(0, e.val), body: go(1, e.body) };
    case 'seq':
      return { ...e, first: go(0, e.first), second: go(1, e.second) };
    case 'try-catch':
      return { ...e, body: go(0, e.body), handler: go(1, e.handler) };
    case 'refine-cast':
      return { ...e, val: go(0, e.val), cond: go(1, e.cond) };
    case 'table-cell':
      return { ...e, tbl: go(0, e.tbl), rowIdx: go(1, e.rowIdx), col: go(2, e.col) };
    case 'table-cell-index':
      return { ...e, tbl: go(0, e.tbl), rowIdx: go(1, e.rowIdx), colIdx: go(2, e.colIdx) };
    case 'table-replace-col':
      return { ...e, tbl: go(0, e.tbl), col: go(1, e.col), valsTbl: go(2, e.valsTbl) };
    case 'table-rename':
      return { ...e, tbl: go(0, e.tbl), oldCol: go(1, e.oldCol), newCol: go(2, e.newCol) };
    case 'raw-array-set':
      return { ...e, arr: go(0, e.arr), idx: go(1, e.idx), val: go(2, e.val) };
    case 'if':
      return { ...e, cond: go(0, e.cond), thenBranch: go(1, e.thenBranch), elseBranch: go(2, e.elseBranch) };
    case 'rec-lam':
      return { ...e, bodies: e.bodies.map((b, i) => go(i, b)) };
    case 'letrec':
      return { ...e, bodies: e.bodies.map((b, i) => go(i, b)), body: go(e.bodies.length, e.body) };
    case 'tuple':
    case 'raw-array-lit':
      return { ...e, elems: e.elems.map((x, i) => go(i, x)) };
    case 'adt-ctor':
    case 'prim':
    case 'eq-step':
      return { ...e, args: e.args.map((a, i) => go(i, a)) };
    case 'record':
    case 'row-lit':
      return { ...e, fields: e.fields.map((f, i) => ({ ...f, expr: go(i, f.expr) })) };
    case 'rec-extend':
      return { ...e, base: go(0, e.base), updates: e.updates.map((f, i) => ({ ...f, expr: go(i + 1, f.expr) })) };
    case 'table-row':
      return { ...e, tbl: go(0, e.tbl), args: e.args.map((a, i) => go(i + 1, a)) };
    case 'table-select':
      return { ...e, tbl: go(0, e.tbl), cols: e.cols.map((c, i) => go(i + 1, c)) };
    case 'app':
      return { ...e, fn: go(0, e.fn), args: e.args.map((a, i) => go(i + 1, a)) };
    case 'table-lit':
      return { ...e, rows: e.rows.map((row, r) => row.map((cell, c) => go2(r, c, cell))) };
    case 'cases':
      return {
        ...e,
        scrut: go(0, e.scrut),
        branches: e.branches.map((b, i) => ({ ...b, body: go(i + 1, b.body) })),
        ...(e.elseBranch ? { elseBranch: go(e.branches.length + 1, e.elseBranch) } : {}),
      };
  }
}

function transformModuleAtPaths(
  m: CoreModuleUnit,
  paths: readonly AstPath[],
  onMatch: (node: Expr, goChild: (idx: number, ce: Expr) => Expr) => Expr
): CoreModuleUnit {
  if (paths.length === 0) return m;
  const nextDecls: TopDecl[] = m.decls.map((decl, dIdx): TopDecl => {
    if (decl.tag === 'fun-group') {
      const sub0 = stepPaths(dIdx, stepPaths(0, paths));
      if (sub0.length === 0) return decl;
      return {
        ...decl,
        defs: decl.defs.map((fd, fIdx) => {
          const fp = stepPaths(fIdx, sub0);
          return fp.length === 0 ? fd : { ...fd, body: transformExprAtPaths(fd.body, fp, onMatch) };
        }),
      };
    }
    const vp = stepPaths(dIdx, stepPaths(1, paths));
    return vp.length === 0 ? decl : { ...decl, init: transformExprAtPaths(decl.init, vp, onMatch) };
  });
  const mPaths = stepPaths(2, paths);
  const nextMain = m.main && mPaths.length > 0 ? transformExprAtPaths(m.main, mPaths, onMatch) : m.main;
  return {
    ...m,
    decls: nextDecls,
    ...(nextMain !== undefined ? { main: nextMain } : {}),
  };
}

let syncedVcWasmInst: WasmCheckerInstance | undefined = undefined;
let syncedVcSession: StaticModuleSession | undefined = undefined;
let syncedVcModUnits: CoreModuleUnit[] = [];

function syncVcDepsToWasm(
  session: StaticModuleSession,
  depUnits: readonly CoreModuleUnit[],
  wasm: WasmCheckerInstance
): void {
  if (syncedVcWasmInst !== wasm || syncedVcSession !== session) {
    const r = vcResetDepsWasm(wasm);
    if (!r.ok) throw new Error(`Lean vc-reset-deps failed: ${r.error}`);
    syncedVcWasmInst = wasm;
    syncedVcSession = session;
    syncedVcModUnits = [];
  }
  let commonLen = 0;
  const minLen = Math.min(syncedVcModUnits.length, depUnits.length);
  while (commonLen < minLen && syncedVcModUnits[commonLen] === depUnits[commonLen]) {
    commonLen++;
  }
  if (commonLen < syncedVcModUnits.length) {
    const t = vcTruncateDepsWasm(commonLen, wasm);
    if (!t.ok) throw new Error(`Lean vc-truncate-deps failed: ${t.error}`);
    syncedVcModUnits.length = commonLen;
  }
  for (let i = commonLen; i < depUnits.length; i++) {
    const reg = vcRegisterDepWasm(depUnits[i], wasm);
    if (!reg.ok) throw new Error(`Lean vc-register-dep failed: ${reg.error}`);
    syncedVcModUnits.push(depUnits[i]);
  }
}

function callLeanVcGen(
  st: InferContext,
  depUnits: readonly CoreModuleUnit[],
  leafUnit: CoreModuleUnit,
  hints: readonly WirePathHint[],
  verifiedHashes: readonly string[]
): WireVcGenOutput {
  const wasm = getLoadedLeanWasm();
  if (wasm) {
    syncVcDepsToWasm(st.session, depUnits, wasm);
    const res = genVcsLeafWasm(leafUnit, hints, verifiedHashes, wasm);
    if (!res.ok) {
      throw new Error(`Lean VCGen failed: ${res.error}`);
    }
    return res.output;
  }
  const res = genVcsDagCli(depUnits, leafUnit, hints, verifiedHashes);
  if (!res.ok) {
    throw new Error(`Lean CLI VCGen failed: ${res.error}`);
  }
  return res.output;
}

export function buildCanonicalVcSolverContext(
  depUnits: readonly CoreModuleUnit[],
  leafUnit: CoreModuleUnit,
  _castPaths: readonly AstPath[] = []
): VcSolverContext {
  const adts: AdtDecl[] = [];
  const defs: DefEntry[] = [];
  const appendUnit = (u: CoreModuleUnit): void => {
    for (const a of u.adts) adts.push(a);
    for (const d of u.decls) {
      if (d.tag === 'fun-group') {
        for (const fd of d.defs) defs.push(fd);
      } else {
        defs.push({ name: d.name, ty: d.ty, body: d.init });
      }
    }
  };
  for (const u of depUnits) appendUnit(u);
  appendUnit(leafUnit);
  return { adts, defs, leafUri: leafUnit.name };
}

function lookupSolverDecision(
  decisions: ReadonlyMap<string, VcSolverDecision> | Readonly<Record<string, VcSolverDecision>>,
  vcHash: string
): VcSolverDecision | undefined {
  if (decisions instanceof Map) {
    return decisions.get(vcHash);
  }
  const rec = decisions as Readonly<Record<string, VcSolverDecision>>;
  return Object.prototype.hasOwnProperty.call(rec, vcHash) ? rec[vcHash] : undefined;
}

export function finalizeAndApplyLeanVcs(
  st: InferContext,
  depUnits: readonly CoreModuleUnit[],
  leafUnit: CoreModuleUnit
): CoreModuleUnit {
  if (!st.hasCandidateRefineCasts) {
    return leafUnit;
  }

  const { hints, castPaths, castMetaBySiteId } = collectPathHintsInModule(st, leafUnit);
  if (castPaths.length === 0) {
    return leafUnit;
  }

  const baseVerifiedSet = normalizeVerifiedVcsSet(st.opts?.verifiedVcs);
  let vcOut = callLeanVcGen(st, depUnits, leafUnit, hints, Array.from(baseVerifiedSet));

  if (typeof st.opts?.vcSolver === 'function') {
    const solverCtx = buildCanonicalVcSolverContext(depUnits, leafUnit, castPaths);
    const extractedVcs: ExtractedCoreVc[] = [];
    for (const vcItem of vcOut.vcs) {
      const meta = castMetaBySiteId.get(vcItem.siteId);
      const prev = meta ? st.recordedAsCasts[meta.castRecordIdx] : undefined;
      const castKind: 'inferred' | 'explicit' = prev?.kind === 'explicit' ? 'explicit' : 'inferred';
      extractedVcs.push({
        siteId: vcItem.siteId,
        loc: prev?.loc ?? dummyLoc,
        castKind,
        refineName: prev?.refineName ?? '',
        fromTypeText: prev?.fromTypeText ?? '',
        toTypeText: prev?.toTypeText ?? '',
        vcHash: vcItem.vcHash,
        leanModuleName: vcItem.leanModuleName,
        leanVcSource: vcItem.leanVcSource,
        isPredicateStoreFree: vcItem.isPredicateStoreFree,
        binders: vcItem.binders,
        pathFacts: vcItem.pathFacts,
        valExpr: vcItem.valExpr,
        condOnBvar0Expr: vcItem.condOnBvar0Expr,
      });
    }

    const decisions = st.opts.vcSolver(extractedVcs, solverCtx);
    if (decisions) {
      for (const evc of extractedVcs) {
        const dec = lookupSolverDecision(decisions, evc.vcHash);
        if (dec !== undefined && typeof dec === 'object' && dec.status === 'counterexample') {
          const label = evc.refineName || evc.toTypeText || 'refinement';
          const detail = dec.message ? `: ${dec.message}` : '';
          throw new StaticTypeError(
            `Refinement predicate for '${label}' failed static verification${detail}`,
            evc.loc
          );
        }
      }

      const newlyProved: string[] = [];
      for (const evc of extractedVcs) {
        if (!evc.isPredicateStoreFree || baseVerifiedSet.has(evc.vcHash)) continue;
        const dec = lookupSolverDecision(decisions, evc.vcHash);
        if (dec === 'proved' || (dec !== undefined && typeof dec === 'object' && dec.status === 'proved')) {
          newlyProved.push(evc.vcHash);
        }
      }

      if (newlyProved.length > 0) {
        const combinedSet = new Set<string>(baseVerifiedSet);
        for (const h of newlyProved) combinedSet.add(h);
        vcOut = callLeanVcGen(st, depUnits, leafUnit, hints, Array.from(combinedSet));
      }
    }
  }

  const totalStepsByCastIdx = new Map<number, number>();
  for (const meta of castMetaBySiteId.values()) {
    totalStepsByCastIdx.set(meta.castRecordIdx, meta.stepCountForCast);
  }

  const elidedSiteSet = new Set<number>(vcOut.elidedSiteIds);
  const verifiedCountByCastIdx = new Map<number, number>();

  for (const vcItem of vcOut.vcs) {
    const meta = castMetaBySiteId.get(vcItem.siteId);
    if (!meta) continue;
    const prev = st.recordedAsCasts[meta.castRecordIdx];
    if (prev && meta.stepCountForCast === 1) {
      st.recordedAsCasts[meta.castRecordIdx] = {
        ...prev,
        vcHash: vcItem.vcHash,
        leanModuleName: vcItem.leanModuleName,
        leanVcSource: vcItem.leanVcSource,
        isPredicateStoreFree: vcItem.isPredicateStoreFree,
      };
    }
    if (elidedSiteSet.has(vcItem.siteId)) {
      verifiedCountByCastIdx.set(
        meta.castRecordIdx,
        (verifiedCountByCastIdx.get(meta.castRecordIdx) ?? 0) + 1
      );
    }
  }

  for (const [castIdx, verCount] of verifiedCountByCastIdx.entries()) {
    const needed = totalStepsByCastIdx.get(castIdx) ?? 1;
    const prev = st.recordedAsCasts[castIdx];
    if (prev && verCount >= needed && (prev.kind === 'inferred' || prev.kind === 'explicit')) {
      const nextEntry: RecordedAsCast = {
        ...prev,
        kind: 'verified',
        origKind: prev.kind,
      };
      st.recordedAsCasts[castIdx] = nextEntry;
    }
  }

  if (vcOut.elidedCastPaths.length === 0) {
    return leafUnit;
  }

  return transformModuleAtPaths(leafUnit, vcOut.elidedCastPaths, (node, goChild) => {
    if (node.tag === 'refine-cast') {
      const innerVal = goChild(0, node.val);
      return innerVal.loc !== undefined || node.loc === undefined ? innerVal : { ...innerVal, loc: node.loc };
    }
    return node;
  });
}
