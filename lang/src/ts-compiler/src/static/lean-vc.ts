import { dummyLoc } from '../srcloc';
import { StaticTypeError } from './errors';
import { InferContext } from './infer-context';
import {
  CastSiteHintMeta,
  ExtractedCoreVc,
  RecordedAsCast,
  StaticModuleSession,
  VcSolverContext,
  VcSolverDecision,
} from './infer-types';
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

function getExprAtAstPath(m: CoreModuleUnit, path: AstPath): Expr | undefined {
  let cur: Expr | undefined;
  let offset = 0;
  if (path.length >= 3 && path[0] === 0) {
    const decl = m.decls[path[1]];
    if (!decl || decl.tag !== 'fun-group') return undefined;
    cur = decl.defs[path[2]]?.body;
    offset = 3;
  } else if (path.length >= 2 && path[0] === 1) {
    const decl = m.decls[path[1]];
    if (!decl || decl.tag !== 'val-decl') return undefined;
    cur = decl.init;
    offset = 2;
  } else if (path.length >= 1 && path[0] === 2) {
    cur = m.main;
    offset = 1;
  } else {
    return undefined;
  }

  while (cur !== undefined && offset < path.length) {
    const idx = path[offset];
    if (cur.tag === 'table-lit') {
      if (offset + 1 >= path.length) return undefined;
      const c = path[offset + 1];
      cur = cur.rows[idx]?.[c];
      offset += 2;
      continue;
    }
    offset += 1;
    switch (cur.tag) {
      case 'bvar':
      case 'gvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        return undefined;
      case 'lam':
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        cur = idx === 0 ? cur.body : undefined;
        break;
      case 'meth-val':
        cur = idx === 0 ? cur.fnBody : undefined;
        break;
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
        cur = idx === 0 ? cur.expr : undefined;
        break;
      case 'tuple-get':
        cur = idx === 0 ? cur.tup : undefined;
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        cur = idx === 0 ? cur.row : undefined;
        break;
      case 'table-empty1':
        cur = idx === 0 ? cur.col : undefined;
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        cur = idx === 0 ? cur.tbl : undefined;
        break;
      case 'alloc-ref':
        cur = idx === 0 ? cur.init : undefined;
        break;
      case 'deref':
        cur = idx === 0 ? cur.refExpr : undefined;
        break;
      case 'raw-array-len':
        cur = idx === 0 ? cur.arr : undefined;
        break;
      case 'row-lit1':
        cur = idx === 0 ? cur.col : idx === 1 ? cur.val : undefined;
        break;
      case 'row-get':
      case 'row-has':
        cur = idx === 0 ? cur.row : idx === 1 ? cur.col : undefined;
        break;
      case 'row-col-name-n':
        cur = idx === 0 ? cur.row : idx === 1 ? cur.idx : undefined;
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.idx : undefined;
        break;
      case 'table-add-row':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.row : undefined;
        break;
      case 'table-stack':
      case 'table-hconcat':
        cur = idx === 0 ? cur.t1 : idx === 1 ? cur.t2 : undefined;
        break;
      case 'table-drop':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.col : undefined;
        break;
      case 'set-ref':
        cur = idx === 0 ? cur.refExpr : idx === 1 ? cur.val : undefined;
        break;
      case 'raw-array-of':
        cur = idx === 0 ? cur.init : idx === 1 ? cur.count : undefined;
        break;
      case 'raw-array-get':
        cur = idx === 0 ? cur.arr : idx === 1 ? cur.idx : undefined;
        break;
      case 'as-tag':
        cur = idx === 0 ? cur.scrut : idx === 1 ? cur.elseBranch : undefined;
        break;
      case 'let':
        cur = idx === 0 ? cur.val : idx === 1 ? cur.body : undefined;
        break;
      case 'seq':
        cur = idx === 0 ? cur.first : idx === 1 ? cur.second : undefined;
        break;
      case 'try-catch':
        cur = idx === 0 ? cur.body : idx === 1 ? cur.handler : undefined;
        break;
      case 'refine-cast':
        cur = idx === 0 ? cur.val : idx === 1 ? cur.cond : undefined;
        break;
      case 'table-cell':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.rowIdx : idx === 2 ? cur.col : undefined;
        break;
      case 'table-cell-index':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.rowIdx : idx === 2 ? cur.colIdx : undefined;
        break;
      case 'table-replace-col':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.col : idx === 2 ? cur.valsTbl : undefined;
        break;
      case 'table-rename':
        cur = idx === 0 ? cur.tbl : idx === 1 ? cur.oldCol : idx === 2 ? cur.newCol : undefined;
        break;
      case 'raw-array-set':
        cur = idx === 0 ? cur.arr : idx === 1 ? cur.idx : idx === 2 ? cur.val : undefined;
        break;
      case 'if':
        cur = idx === 0 ? cur.cond : idx === 1 ? cur.thenBranch : idx === 2 ? cur.elseBranch : undefined;
        break;
      case 'rec-lam':
        cur = cur.bodies[idx];
        break;
      case 'letrec':
        cur = idx < cur.bodies.length ? cur.bodies[idx] : idx === cur.bodies.length ? cur.body : undefined;
        break;
      case 'tuple':
      case 'raw-array-lit':
        cur = cur.elems[idx];
        break;
      case 'adt-ctor':
      case 'prim':
      case 'eq-step':
        cur = cur.args[idx];
        break;
      case 'record':
      case 'row-lit':
        cur = cur.fields[idx]?.expr;
        break;
      case 'rec-extend':
        cur = idx === 0 ? cur.base : cur.updates[idx - 1]?.expr;
        break;
      case 'table-row':
        cur = idx === 0 ? cur.tbl : cur.args[idx - 1];
        break;
      case 'table-select':
        cur = idx === 0 ? cur.tbl : cur.cols[idx - 1];
        break;
      case 'app':
        cur = idx === 0 ? cur.fn : cur.args[idx - 1];
        break;
      case 'cases':
        cur =
          idx === 0
            ? cur.scrut
            : idx - 1 < cur.branches.length
              ? cur.branches[idx - 1].body
              : idx === cur.branches.length + 1
                ? cur.elseBranch
                : undefined;
        break;
    }
  }
  return cur;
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
  verifiedHashes: readonly string[]
): WireVcGenOutput {
  const wasm = getLoadedLeanWasm();
  if (wasm) {
    syncVcDepsToWasm(st.session, depUnits, wasm);
    const res = genVcsLeafWasm(leafUnit, verifiedHashes, wasm);
    if (!res.ok) {
      throw new Error(`Lean VCGen failed: ${res.error}`);
    }
    return res.output;
  }
  const res = genVcsDagCli(depUnits, leafUnit, verifiedHashes);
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

  const baseVerifiedSet = normalizeVerifiedVcsSet(st.opts?.verifiedVcs);
  let vcOut = callLeanVcGen(st, depUnits, leafUnit, Array.from(baseVerifiedSet));
  if (vcOut.vcs.length === 0) {
    return leafUnit;
  }

  const castMetaBySiteId = new Map<number, CastSiteHintMeta>();
  for (const vcItem of vcOut.vcs) {
    const expr = getExprAtAstPath(leafUnit, vcItem.castPath);
    const meta = expr ? st.coreExprCastMeta.get(expr) : undefined;
    if (meta) {
      castMetaBySiteId.set(vcItem.siteId, meta);
    }
  }

  if (typeof st.opts?.vcSolver === 'function') {
    const castPaths = vcOut.vcs.map((v) => v.castPath);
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
        vcOut = callLeanVcGen(st, depUnits, leafUnit, Array.from(combinedSet));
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
