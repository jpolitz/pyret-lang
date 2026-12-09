import { AdtDecl, CoreModuleDAG, CoreModuleUnit, CoreProgram, Expr, FixSig, GroundTag, NumVal, PrimName } from './ir';

const PAUSABLE_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'io-input',
  'io-prompt',
  'fs-read-file',
  'to-string',
  'to-repr',
  'print-val',
  'equal-always',
  'not-equal-always',
  'equal-now',
  'roughly-equal',
  'roughly-equal-now',
  'within3',
  'within-abs3',
  'within-rel3',
  'within-now3',
  'within-abs-now3',
  'within-rel-now3',
]);

const PURE_NO_LOC_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'num-lt',
  'num-le',
  'num-gt',
  'num-ge',
  'str-equal',
  'str-append',
  'str-length',
  'str-lt',
  'str-le',
  'str-gt',
  'str-ge',
  'bool-not',
  'is-boolean',
  'is-number',
  'is-string',
  'is-nothing',
  'is-function',
  'is-tuple',
  'is-object',
  'is-table',
  'is-row',
  'is-raw-array',
  'is-ref',
]);

export interface CodegenOptions {
  readonly exportVar?: string;
}

interface EnvSlot {
  readonly sym: string;
  readonly refKind?: 'unboxed' | 'init-ref';
  readonly flatArity?: number;
  readonly isSelfTarget?: boolean;
}

type SelfTarget =
  | { readonly kind: 'gvar'; readonly defIdx: number; readonly arity: number }
  | { readonly kind: 'self-bvar'; readonly sym: string; readonly arity: number };

type Stmt =
  | { readonly tag: 'loc'; readonly locStr: string }
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string }
  | { readonly tag: 'expr'; readonly code: string }
  | { readonly tag: 'letrec-init'; readonly slots: readonly string[]; readonly factoryCall: string }
  | { readonly tag: 'call'; readonly lhs: string; readonly callExpr: string; readonly resumePc: number; readonly callLoc?: string }
  | { readonly tag: 'tail-self-call'; readonly tmpVars: readonly string[]; readonly callLoc?: string }
  | { readonly tag: 'branch'; readonly cond: string; readonly thenPc: number; readonly elsePc: number; readonly joinPc: number }
  | { readonly tag: 'cases-switch'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly pc: number }[]; readonly defaultPc: number; readonly joinPc: number }
  | { readonly tag: 'jump'; readonly pc: number }
  | { readonly tag: 'inline-if'; readonly cond: string; readonly thenStmts: readonly Stmt[]; readonly elseStmts: readonly Stmt[] }
  | { readonly tag: 'inline-cases'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly stmts: readonly Stmt[] }[]; readonly defaultStmts: readonly Stmt[] }
  | { readonly tag: 'raise'; readonly valAtom: string; readonly raiseLoc?: string }
  | { readonly tag: 'ret'; readonly expr: string };

function escapeJsString(s: string): string {
  return JSON.stringify(s)
    .replace(/\u2028/g, '\\u2028')
    .replace(/\u2029/g, '\\u2029');
}

function formatLoc(loc?: Expr['loc']): string | undefined {
  if (!loc || loc.$name !== 'srcloc') return undefined;
  return `${loc.source}:${loc.startLine}:${loc.startColumn}-${loc.endLine}:${loc.endColumn}`;
}

function cleanFnName(raw?: string): string | undefined {
  if (!raw || raw.startsWith('$') || raw.startsWith('__pyret_')) return undefined;
  return raw;
}

function unwrapErased(e0: Expr): Expr {
  let cur = e0;
  for (;;) {
    if (
      cur.tag === 'sub' ||
      cur.tag === 'ty-app' ||
      cur.tag === 'key-app' ||
      cur.tag === 'row-app' ||
      cur.tag === 'fold' ||
      cur.tag === 'unfold'
    ) {
      cur = cur.expr;
      continue;
    }
    if (cur.tag === 'ty-lam' || cur.tag === 'key-lam' || cur.tag === 'row-lam') {
      cur = cur.body;
      continue;
    }
    return cur;
  }
}

function referencesGvarFrom(root: Expr, minIdx: number): boolean {
  const stack: Expr[] = [root];
  while (stack.length > 0) {
    const e = stack.pop()!;
    switch (e.tag) {
      case 'gvar':
        if (e.idx >= minIdx) return true;
        break;
      case 'bvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
      case 'lam':
      case 'meth-val':
        stack.push(e.body);
        break;
      case 'rec-lam':
        for (const b of e.bodies) stack.push(b);
        break;
      case 'letrec':
        for (const b of e.bodies) stack.push(b);
        stack.push(e.body);
        break;
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'is-adt':
      case 'is-variant':
      case 'raise':
        stack.push(e.expr);
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push(el);
        break;
      case 'tuple-get':
        stack.push(e.tup);
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push(f.expr);
        break;
      case 'rec-extend':
        stack.push(e.base);
        for (const f of e.updates) stack.push(f.expr);
        break;
      case 'row-lit1':
        stack.push(e.col, e.val);
        break;
      case 'row-get':
      case 'row-has':
        stack.push(e.row, e.col);
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push(e.row);
        break;
      case 'row-col-name-n':
        stack.push(e.row, e.idx);
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push(c);
        }
        break;
      case 'table-empty1':
        stack.push(e.col);
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push(e.tbl);
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push(e.tbl, e.idx);
        break;
      case 'table-cell':
        stack.push(e.tbl, e.rowIdx, e.col);
        break;
      case 'table-cell-index':
        stack.push(e.tbl, e.rowIdx, e.colIdx);
        break;
      case 'table-row':
        stack.push(e.tbl);
        for (const a of e.args) stack.push(a);
        break;
      case 'table-add-row':
        stack.push(e.tbl, e.row);
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push(e.t1, e.t2);
        break;
      case 'table-replace-col':
        stack.push(e.tbl, e.col, e.valsTbl);
        break;
      case 'table-drop':
        stack.push(e.tbl, e.col);
        break;
      case 'table-rename':
        stack.push(e.tbl, e.oldCol, e.newCol);
        break;
      case 'table-select':
        stack.push(e.tbl);
        for (const c of e.cols) stack.push(c);
        break;
      case 'alloc-ref':
        stack.push(e.init);
        break;
      case 'deref':
        stack.push(e.refExpr);
        break;
      case 'set-ref':
        stack.push(e.refExpr, e.val);
        break;
      case 'raw-array-of':
        stack.push(e.init, e.count);
        break;
      case 'raw-array-get':
        stack.push(e.arr, e.idx);
        break;
      case 'raw-array-set':
        stack.push(e.arr, e.idx, e.val);
        break;
      case 'raw-array-len':
        stack.push(e.arr);
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push(a);
        break;
      case 'cases':
        stack.push(e.scrut);
        for (const b of e.branches) stack.push(b.body);
        if (e.elseBranch !== undefined) stack.push(e.elseBranch);
        break;
      case 'let':
        stack.push(e.val, e.body);
        break;
      case 'seq':
        stack.push(e.first, e.second);
        break;
      case 'if':
        stack.push(e.cond, e.thenBranch, e.elseBranch);
        break;
      case 'as-tag':
        stack.push(e.scrut, e.elseBranch);
        break;
      case 'prim':
        for (const a of e.args) stack.push(a);
        break;
      case 'try-catch':
        stack.push(e.body, e.handler);
        break;
      case 'app':
        stack.push(e.fn);
        for (const a of e.args) stack.push(a);
        break;
    }
  }
  return false;
}

function inferExprFlatLamArity(
  e0: Expr,
  envFlat: readonly (number | undefined)[],
  knownFlatGvars: ReadonlyMap<number, number>
): number | undefined {
  const u = unwrapErased(e0);
  if (u.tag === 'gvar') {
    return knownFlatGvars.get(u.idx);
  }
  if (u.tag === 'bvar') {
    return envFlat[u.idx];
  }
  return undefined;
}

function hasDeepInlineControl(root: Expr, limit: number): boolean {
  const stack: { e: Expr; depth: number }[] = [{ e: root, depth: 0 }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
    if (depth > limit) return true;
    switch (e.tag) {
      case 'bvar':
      case 'gvar':
      case 'lit':
      case 'lam':
      case 'rec-lam':
      case 'meth-val':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
      case 'letrec':
        stack.push({ e: e.body, depth });
        break;
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'is-adt':
      case 'is-variant':
      case 'raise':
        stack.push({ e: e.expr, depth });
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push({ e: el, depth });
        break;
      case 'tuple-get':
        stack.push({ e: e.tup, depth });
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push({ e: f.expr, depth });
        break;
      case 'rec-extend':
        stack.push({ e: e.base, depth });
        for (const f of e.updates) stack.push({ e: f.expr, depth });
        break;
      case 'row-lit1':
        stack.push({ e: e.col, depth }, { e: e.val, depth });
        break;
      case 'row-get':
      case 'row-has':
        stack.push({ e: e.row, depth }, { e: e.col, depth });
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push({ e: e.row, depth });
        break;
      case 'row-col-name-n':
        stack.push({ e: e.row, depth }, { e: e.idx, depth });
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push({ e: c, depth });
        }
        break;
      case 'table-empty1':
        stack.push({ e: e.col, depth });
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push({ e: e.tbl, depth });
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push({ e: e.tbl, depth }, { e: e.idx, depth });
        break;
      case 'table-cell':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.col, depth });
        break;
      case 'table-cell-index':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.colIdx, depth });
        break;
      case 'table-row':
        stack.push({ e: e.tbl, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'table-add-row':
        stack.push({ e: e.tbl, depth }, { e: e.row, depth });
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push({ e: e.t1, depth }, { e: e.t2, depth });
        break;
      case 'table-replace-col':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth }, { e: e.valsTbl, depth });
        break;
      case 'table-drop':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth });
        break;
      case 'table-rename':
        stack.push({ e: e.tbl, depth }, { e: e.oldCol, depth }, { e: e.newCol, depth });
        break;
      case 'table-select':
        stack.push({ e: e.tbl, depth });
        for (const c of e.cols) stack.push({ e: c, depth });
        break;
      case 'alloc-ref':
        stack.push({ e: e.init, depth });
        break;
      case 'deref':
        stack.push({ e: e.refExpr, depth });
        break;
      case 'set-ref':
        stack.push({ e: e.refExpr, depth }, { e: e.val, depth });
        break;
      case 'raw-array-of':
        stack.push({ e: e.init, depth }, { e: e.count, depth });
        break;
      case 'raw-array-get':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth });
        break;
      case 'raw-array-set':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth }, { e: e.val, depth });
        break;
      case 'raw-array-len':
        stack.push({ e: e.arr, depth });
        break;
      case 'adt-ctor':
      case 'prim':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'cases':
        stack.push({ e: e.scrut, depth });
        for (const b of e.branches) stack.push({ e: b.body, depth: depth + 1 });
        if (e.elseBranch !== undefined) stack.push({ e: e.elseBranch, depth: depth + 1 });
        break;
      case 'let':
        stack.push({ e: e.val, depth }, { e: e.body, depth });
        break;
      case 'seq':
        stack.push({ e: e.first, depth }, { e: e.second, depth });
        break;
      case 'if':
        stack.push(
          { e: e.cond, depth },
          { e: e.thenBranch, depth: depth + 1 },
          { e: e.elseBranch, depth: depth + 1 }
        );
        break;
      case 'as-tag':
        stack.push(
          { e: e.scrut, depth },
          { e: e.elseBranch, depth: depth + 1 }
        );
        break;
      case 'try-catch':
        stack.push({ e: e.body, depth }, { e: e.handler, depth });
        break;
      case 'app':
        stack.push({ e: e.fn, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
    }
  }
  return false;
}

function canSuspendExpr(
  root: Expr,
  initEnvFlat: readonly (number | undefined)[],
  adts: readonly AdtDecl[],
  knownFlatGvars: ReadonlyMap<number, number>,
  selfTarget?: SelfTarget,
  initTailPos: boolean = false
): boolean {
  const stack: { e: Expr; envFlat: readonly (number | undefined)[]; tail: boolean }[] = [
    { e: root, envFlat: initEnvFlat, tail: initTailPos },
  ];
  while (stack.length > 0) {
    const { e, envFlat, tail } = stack.pop()!;
    switch (e.tag) {
      case 'bvar':
      case 'gvar':
      case 'lit':
      case 'lam':
      case 'rec-lam':
      case 'meth-val':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        stack.push({ e: e.body, envFlat, tail });
        break;
      case 'letrec': {
        const innerEnv = [...new Array<number | undefined>(e.sigs.length).fill(undefined), ...envFlat];
        stack.push({ e: e.body, envFlat: innerEnv, tail });
        break;
      }
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
        stack.push({ e: e.expr, envFlat, tail });
        break;
      case 'get-field':
      case 'is-adt':
      case 'is-variant':
      case 'raise':
        stack.push({ e: e.expr, envFlat, tail: false });
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push({ e: el, envFlat, tail: false });
        break;
      case 'tuple-get':
        stack.push({ e: e.tup, envFlat, tail: false });
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push({ e: f.expr, envFlat, tail: false });
        break;
      case 'rec-extend':
        stack.push({ e: e.base, envFlat, tail: false });
        for (const f of e.updates) stack.push({ e: f.expr, envFlat, tail: false });
        break;
      case 'row-lit1':
        stack.push({ e: e.col, envFlat, tail: false }, { e: e.val, envFlat, tail: false });
        break;
      case 'row-get':
      case 'row-has':
        stack.push({ e: e.row, envFlat, tail: false }, { e: e.col, envFlat, tail: false });
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push({ e: e.row, envFlat, tail: false });
        break;
      case 'row-col-name-n':
        stack.push({ e: e.row, envFlat, tail: false }, { e: e.idx, envFlat, tail: false });
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push({ e: c, envFlat, tail: false });
        }
        break;
      case 'table-empty1':
        stack.push({ e: e.col, envFlat, tail: false });
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push({ e: e.tbl, envFlat, tail: false });
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push({ e: e.tbl, envFlat, tail: false }, { e: e.idx, envFlat, tail: false });
        break;
      case 'table-cell':
        stack.push(
          { e: e.tbl, envFlat, tail: false },
          { e: e.rowIdx, envFlat, tail: false },
          { e: e.col, envFlat, tail: false }
        );
        break;
      case 'table-cell-index':
        stack.push(
          { e: e.tbl, envFlat, tail: false },
          { e: e.rowIdx, envFlat, tail: false },
          { e: e.colIdx, envFlat, tail: false }
        );
        break;
      case 'table-row':
        stack.push({ e: e.tbl, envFlat, tail: false });
        for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
        break;
      case 'table-add-row':
        stack.push({ e: e.tbl, envFlat, tail: false }, { e: e.row, envFlat, tail: false });
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push({ e: e.t1, envFlat, tail: false }, { e: e.t2, envFlat, tail: false });
        break;
      case 'table-replace-col':
        stack.push(
          { e: e.tbl, envFlat, tail: false },
          { e: e.col, envFlat, tail: false },
          { e: e.valsTbl, envFlat, tail: false }
        );
        break;
      case 'table-drop':
        stack.push({ e: e.tbl, envFlat, tail: false }, { e: e.col, envFlat, tail: false });
        break;
      case 'table-rename':
        stack.push(
          { e: e.tbl, envFlat, tail: false },
          { e: e.oldCol, envFlat, tail: false },
          { e: e.newCol, envFlat, tail: false }
        );
        break;
      case 'table-select':
        stack.push({ e: e.tbl, envFlat, tail: false });
        for (const c of e.cols) stack.push({ e: c, envFlat, tail: false });
        break;
      case 'alloc-ref':
        stack.push({ e: e.init, envFlat, tail: false });
        break;
      case 'deref':
        stack.push({ e: e.refExpr, envFlat, tail: false });
        break;
      case 'set-ref':
        stack.push({ e: e.refExpr, envFlat, tail: false }, { e: e.val, envFlat, tail: false });
        break;
      case 'raw-array-of':
        stack.push({ e: e.init, envFlat, tail: false }, { e: e.count, envFlat, tail: false });
        break;
      case 'raw-array-get':
        stack.push({ e: e.arr, envFlat, tail: false }, { e: e.idx, envFlat, tail: false });
        break;
      case 'raw-array-set':
        stack.push(
          { e: e.arr, envFlat, tail: false },
          { e: e.idx, envFlat, tail: false },
          { e: e.val, envFlat, tail: false }
        );
        break;
      case 'raw-array-len':
        stack.push({ e: e.arr, envFlat, tail: false });
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
        break;
      case 'cases':
        stack.push({ e: e.scrut, envFlat, tail: false });
        for (const b of e.branches) {
          const fCount = adts[e.adtId]?.variants[b.varIdx]?.fields.length ?? 0;
          const bEnv = fCount > 0 ? [...new Array<number | undefined>(fCount).fill(undefined), ...envFlat] : envFlat;
          stack.push({ e: b.body, envFlat: bEnv, tail });
        }
        if (e.elseBranch !== undefined) {
          stack.push({ e: e.elseBranch, envFlat, tail });
        }
        break;
      case 'let': {
        stack.push({ e: e.val, envFlat, tail: false });
        const vFlat = inferExprFlatLamArity(e.val, envFlat, knownFlatGvars);
        stack.push({ e: e.body, envFlat: [vFlat, ...envFlat], tail });
        break;
      }
      case 'seq':
        stack.push({ e: e.first, envFlat, tail: false }, { e: e.second, envFlat, tail });
        break;
      case 'if':
        stack.push(
          { e: e.cond, envFlat, tail: false },
          { e: e.thenBranch, envFlat, tail },
          { e: e.elseBranch, envFlat, tail }
        );
        break;
      case 'as-tag':
        stack.push(
          { e: e.scrut, envFlat, tail: false },
          { e: e.elseBranch, envFlat, tail }
        );
        break;
      case 'prim':
        if (PAUSABLE_PRIMS.has(e.prim)) return true;
        for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
        break;
      case 'try-catch':
        return true;
      case 'app': {
        const uFn = unwrapErased(e.fn);
        if (uFn.tag === 'lam' && uFn.params.length === e.args.length) {
          const argFlats = e.args.map((a) => inferExprFlatLamArity(a, envFlat, knownFlatGvars));
          for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
          stack.push({ e: uFn.body, envFlat: [...argFlats, ...envFlat], tail });
          break;
        }
        if (uFn.tag === 'gvar' && knownFlatGvars.get(uFn.idx) === e.args.length) {
          for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
          break;
        }
        if (uFn.tag === 'bvar' && envFlat[uFn.idx] === e.args.length) {
          for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
          break;
        }
        if (
          tail &&
          selfTarget !== undefined &&
          selfTarget.kind === 'gvar' &&
          uFn.tag === 'gvar' &&
          uFn.idx === selfTarget.defIdx &&
          e.args.length === selfTarget.arity
        ) {
          for (const a of e.args) stack.push({ e: a, envFlat, tail: false });
          break;
        }
        return true;
      }
    }
  }
  return false;
}

function collectFreeBvars(root: Expr, initDepth: number, adts: readonly AdtDecl[], out: Set<number>): void {
  const stack: { e: Expr; depth: number }[] = [{ e: root, depth: initDepth }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
    switch (e.tag) {
      case 'bvar':
        if (e.idx >= depth) {
          out.add(e.idx - depth);
        }
        break;
      case 'gvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        stack.push({ e: e.body, depth });
        break;
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'is-adt':
      case 'is-variant':
      case 'raise':
        stack.push({ e: e.expr, depth });
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push({ e: el, depth });
        break;
      case 'tuple-get':
        stack.push({ e: e.tup, depth });
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push({ e: f.expr, depth });
        break;
      case 'rec-extend':
        stack.push({ e: e.base, depth });
        for (const f of e.updates) stack.push({ e: f.expr, depth });
        break;
      case 'row-lit1':
        stack.push({ e: e.col, depth }, { e: e.val, depth });
        break;
      case 'row-get':
      case 'row-has':
        stack.push({ e: e.row, depth }, { e: e.col, depth });
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push({ e: e.row, depth });
        break;
      case 'row-col-name-n':
        stack.push({ e: e.row, depth }, { e: e.idx, depth });
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push({ e: c, depth });
        }
        break;
      case 'table-empty1':
        stack.push({ e: e.col, depth });
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push({ e: e.tbl, depth });
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push({ e: e.tbl, depth }, { e: e.idx, depth });
        break;
      case 'table-cell':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.col, depth });
        break;
      case 'table-cell-index':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.colIdx, depth });
        break;
      case 'table-row':
        stack.push({ e: e.tbl, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'table-add-row':
        stack.push({ e: e.tbl, depth }, { e: e.row, depth });
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push({ e: e.t1, depth }, { e: e.t2, depth });
        break;
      case 'table-replace-col':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth }, { e: e.valsTbl, depth });
        break;
      case 'table-drop':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth });
        break;
      case 'table-rename':
        stack.push({ e: e.tbl, depth }, { e: e.oldCol, depth }, { e: e.newCol, depth });
        break;
      case 'table-select':
        stack.push({ e: e.tbl, depth });
        for (const c of e.cols) stack.push({ e: c, depth });
        break;
      case 'alloc-ref':
        stack.push({ e: e.init, depth });
        break;
      case 'deref':
        stack.push({ e: e.refExpr, depth });
        break;
      case 'set-ref':
        stack.push({ e: e.refExpr, depth }, { e: e.val, depth });
        break;
      case 'raw-array-of':
        stack.push({ e: e.init, depth }, { e: e.count, depth });
        break;
      case 'raw-array-get':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth });
        break;
      case 'raw-array-set':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth }, { e: e.val, depth });
        break;
      case 'raw-array-len':
        stack.push({ e: e.arr, depth });
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'cases':
        stack.push({ e: e.scrut, depth });
        for (const br of e.branches) {
          const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
          stack.push({ e: br.body, depth: depth + fCount });
        }
        if (e.elseBranch) {
          stack.push({ e: e.elseBranch, depth });
        }
        break;
      case 'seq':
        stack.push({ e: e.first, depth }, { e: e.second, depth });
        break;
      case 'try-catch':
        stack.push({ e: e.body, depth }, { e: e.handler, depth });
        break;
      case 'if':
        stack.push({ e: e.cond, depth }, { e: e.thenBranch, depth }, { e: e.elseBranch, depth });
        break;
      case 'as-tag':
        stack.push({ e: e.scrut, depth }, { e: e.elseBranch, depth });
        break;
      case 'prim':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'app':
        stack.push({ e: e.fn, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'let':
        stack.push({ e: e.val, depth }, { e: e.body, depth: depth + 1 });
        break;
      case 'lam':
        stack.push({ e: e.body, depth: depth + e.params.length });
        break;
      case 'meth-val':
        stack.push({ e: e.body, depth: depth + e.params.length + 1 });
        break;
      case 'rec-lam': {
        const k = e.sigs.length;
        for (let j = 0; j < k; j++) {
          stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
        }
        break;
      }
      case 'letrec': {
        const k = e.sigs.length;
        for (let j = 0; j < k; j++) {
          stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
        }
        stack.push({ e: e.body, depth: depth + k });
        break;
      }
    }
  }
}

function classifyLocalRef(body: Expr, adts: readonly AdtDecl[]): 'unboxed' | 'init-ref' {
  const stack: { e: Expr; depth: number }[] = [{ e: body, depth: 0 }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
    switch (e.tag) {
      case 'bvar':
        if (e.idx === depth) return 'init-ref';
        break;
      case 'gvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'deref': {
        const uRef = unwrapErased(e.refExpr);
        if (uRef.tag === 'bvar' && uRef.idx === depth) {
          break;
        }
        stack.push({ e: e.refExpr, depth });
        break;
      }
      case 'set-ref': {
        stack.push({ e: e.val, depth });
        const uRef = unwrapErased(e.refExpr);
        if (uRef.tag === 'bvar' && uRef.idx === depth) {
          break;
        }
        stack.push({ e: e.refExpr, depth });
        break;
      }
      case 'lam': {
        const free = new Set<number>();
        collectFreeBvars(e.body, e.params.length, adts, free);
        if (free.has(depth)) return 'init-ref';
        break;
      }
      case 'meth-val': {
        const free = new Set<number>();
        collectFreeBvars(e.body, e.params.length + 1, adts, free);
        if (free.has(depth)) return 'init-ref';
        break;
      }
      case 'rec-lam': {
        const k = e.sigs.length;
        const free = new Set<number>();
        for (let j = 0; j < k; j++) {
          collectFreeBvars(e.bodies[j], e.sigs[j].params.length + k, adts, free);
        }
        if (free.has(depth)) return 'init-ref';
        break;
      }
      case 'letrec': {
        const k = e.sigs.length;
        const free = new Set<number>();
        for (let j = 0; j < k; j++) {
          collectFreeBvars(e.bodies[j], e.sigs[j].params.length + k, adts, free);
        }
        if (free.has(depth)) return 'init-ref';
        stack.push({ e: e.body, depth: depth + k });
        break;
      }
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        stack.push({ e: e.body, depth });
        break;
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'is-adt':
      case 'is-variant':
      case 'raise':
        stack.push({ e: e.expr, depth });
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push({ e: el, depth });
        break;
      case 'tuple-get':
        stack.push({ e: e.tup, depth });
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push({ e: f.expr, depth });
        break;
      case 'rec-extend':
        stack.push({ e: e.base, depth });
        for (const f of e.updates) stack.push({ e: f.expr, depth });
        break;
      case 'row-lit1':
        stack.push({ e: e.col, depth }, { e: e.val, depth });
        break;
      case 'row-get':
      case 'row-has':
        stack.push({ e: e.row, depth }, { e: e.col, depth });
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push({ e: e.row, depth });
        break;
      case 'row-col-name-n':
        stack.push({ e: e.row, depth }, { e: e.idx, depth });
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push({ e: c, depth });
        }
        break;
      case 'table-empty1':
        stack.push({ e: e.col, depth });
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push({ e: e.tbl, depth });
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push({ e: e.tbl, depth }, { e: e.idx, depth });
        break;
      case 'table-cell':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.col, depth });
        break;
      case 'table-cell-index':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.colIdx, depth });
        break;
      case 'table-row':
        stack.push({ e: e.tbl, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'table-add-row':
        stack.push({ e: e.tbl, depth }, { e: e.row, depth });
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push({ e: e.t1, depth }, { e: e.t2, depth });
        break;
      case 'table-replace-col':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth }, { e: e.valsTbl, depth });
        break;
      case 'table-drop':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth });
        break;
      case 'table-rename':
        stack.push({ e: e.tbl, depth }, { e: e.oldCol, depth }, { e: e.newCol, depth });
        break;
      case 'table-select':
        stack.push({ e: e.tbl, depth });
        for (const c of e.cols) stack.push({ e: c, depth });
        break;
      case 'alloc-ref':
        stack.push({ e: e.init, depth });
        break;
      case 'raw-array-of':
        stack.push({ e: e.init, depth }, { e: e.count, depth });
        break;
      case 'raw-array-get':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth });
        break;
      case 'raw-array-set':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth }, { e: e.val, depth });
        break;
      case 'raw-array-len':
        stack.push({ e: e.arr, depth });
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'cases':
        stack.push({ e: e.scrut, depth });
        for (const br of e.branches) {
          const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
          stack.push({ e: br.body, depth: depth + fCount });
        }
        if (e.elseBranch) {
          stack.push({ e: e.elseBranch, depth });
        }
        break;
      case 'seq':
        stack.push({ e: e.first, depth }, { e: e.second, depth });
        break;
      case 'try-catch': {
        const free = new Set<number>();
        collectFreeBvars(e.body, 0, adts, free);
        collectFreeBvars(e.handler, 0, adts, free);
        if (free.has(depth)) return 'init-ref';
        break;
      }
      case 'if':
        stack.push({ e: e.cond, depth }, { e: e.thenBranch, depth }, { e: e.elseBranch, depth });
        break;
      case 'as-tag':
        stack.push({ e: e.scrut, depth }, { e: e.elseBranch, depth });
        break;
      case 'prim':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'app':
        stack.push({ e: e.fn, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'let':
        stack.push({ e: e.val, depth }, { e: e.body, depth: depth + 1 });
        break;
    }
  }
  return 'unboxed';
}

function isSmallIntAtom(s: string, maxAbs: number = 1073741823): boolean {
  if (!/^-?\d+$/.test(s)) return false;
  const n = Number(s);
  return Number.isInteger(n) && Math.abs(n) <= maxAbs;
}

function wrapSlowLoc(locStr: string | undefined, callCode: string): string {
  return locStr !== undefined ? `($rt.curLoc = ${escapeJsString(locStr)}, ${callCode})` : callCode;
}

const LAZY_LOC_NUM_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'num-add',
  'num-sub',
  'num-mul',
]);

function renderGroundTagTest(g: GroundTag, atom: string): string {
  switch (g.kind) {
    case 'num':
      return `$prims["is-number"](${atom})`;
    case 'str':
      return `(typeof ${atom} === "string")`;
    case 'bool':
      return `(typeof ${atom} === "boolean")`;
    case 'nothing':
      return `(${atom} === $NOTHING)`;
    case 'adt0':
      return `$rt.isAdt(${atom}, ${g.adtId})`;
  }
}

function renderPrimRhs(prim: PrimName, argAtoms: readonly string[], locStr?: string): string {
  const a = argAtoms[0];
  const b = argAtoms[1];
  switch (prim) {
    case 'num-add': {
      const slow = wrapSlowLoc(locStr, `$rt.numAdd(${a}, ${b})`);
      if (isSmallIntAtom(b)) {
        return `(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} + ${b}) || 0 : ${slow})`;
      }
      if (isSmallIntAtom(a)) {
        return `(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} + ${b}) || 0 : ${slow})`;
      }
      return `(typeof ${a} === "number" && typeof ${b} === "number" && (${a} | 0) === ${a} && (${b} | 0) === ${b} ? (${a} + ${b}) || 0 : ${slow})`;
    }
    case 'num-sub': {
      const slow = wrapSlowLoc(locStr, `$rt.numSub(${a}, ${b})`);
      if (isSmallIntAtom(b)) {
        return `(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} - ${b}) || 0 : ${slow})`;
      }
      if (isSmallIntAtom(a)) {
        return `(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} - ${b}) || 0 : ${slow})`;
      }
      return `(typeof ${a} === "number" && typeof ${b} === "number" && (${a} | 0) === ${a} && (${b} | 0) === ${b} ? (${a} - ${b}) || 0 : ${slow})`;
    }
    case 'num-mul': {
      const slow = wrapSlowLoc(locStr, `$rt.numMul(${a}, ${b})`);
      if (isSmallIntAtom(b, 1000000)) {
        return `(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} * ${b}) || 0 : ${slow})`;
      }
      if (isSmallIntAtom(a, 1000000)) {
        return `(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} * ${b}) || 0 : ${slow})`;
      }
      return slow;
    }
    case 'num-div':
      return `$rt.numDiv(${a}, ${b})`;
    case 'num-lt':
      if (isSmallIntAtom(b)) return `(typeof ${a} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`;
      if (isSmallIntAtom(a)) return `(typeof ${b} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`;
      return `(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`;
    case 'num-le':
      if (isSmallIntAtom(b)) return `(typeof ${a} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`;
      if (isSmallIntAtom(a)) return `(typeof ${b} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`;
      return `(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`;
    case 'num-gt':
      if (isSmallIntAtom(b)) return `(typeof ${a} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`;
      if (isSmallIntAtom(a)) return `(typeof ${b} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`;
      return `(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`;
    case 'num-ge':
      if (isSmallIntAtom(b)) return `(typeof ${a} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`;
      if (isSmallIntAtom(a)) return `(typeof ${b} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`;
      return `(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`;
    case 'str-equal':
      return `(${a} === ${b})`;
    case 'str-append':
      return `(${a} + ${b})`;
    case 'str-length':
      return `${a}.length`;
    case 'bool-not':
      return `(!${a})`;
    case 'is-boolean':
      return `(typeof ${a} === "boolean")`;
    case 'is-string':
      return `(typeof ${a} === "string")`;
    case 'is-nothing':
      return `(${a} === $NOTHING)`;
    default:
      return `$prims[${escapeJsString(prim)}](${argAtoms.join(', ')})`;
  }
}

function createCodegenContext(adts: readonly AdtDecl[], knownFlatGvars: Map<number, number>) {
  const hoistedDecls: string[] = [];
  const litInits: string[] = [];
  const litMap = new Map<string, string>();
  const localFunGvars = new Map<number, { readonly fnName: string; readonly arity: number }>();
  let nextFnId = 0;
  let nextLitId = 0;

  function internNumLit(nv: NumVal): string {
    if (
      nv.tag === 'exact' &&
      nv.den === 1n &&
      nv.num >= -9000000000000000n &&
      nv.num <= 9000000000000000n
    ) {
      return nv.num === 0n ? '0' : nv.num.toString(10);
    }
    const key = nv.tag === 'exact' ? `E:${nv.num}:${nv.den}` : `R:${nv.bits}`;
    const existing = litMap.get(key);
    if (existing !== undefined) return existing;
    const varName = `$lit${nextLitId++}`;
    litMap.set(key, varName);
    if (nv.tag === 'exact') {
      litInits.push(`const ${varName} = $rt.exactLit(${escapeJsString(nv.num.toString(10))}, ${escapeJsString(nv.den.toString(10))});`);
    } else {
      litInits.push(`const ${varName} = $rt.roughLit(${nv.bits.toString(10)}n);`);
    }
    return varName;
  }

  function buildFunctionUnit(
    baseName: string,
    paramCount: number,
    body: Expr,
    baseEnv: readonly EnvSlot[],
    unitOpts?: { readonly allowFlat?: boolean; readonly selfTarget?: SelfTarget }
  ): { entryName: string; resumeName: string; code: string; isFlat: boolean } {
    const entryName = baseName;
    const resumeName = `${baseName}_r`;
    const execName = `${baseName}_e`;
    const selfTarget = unitOpts?.selfTarget;

    let localCount = paramCount;
    const allocLocal = (): string => `l${localCount++}`;

    const paramVars: string[] = [];
    const paramSlots: EnvSlot[] = [];
    for (let i = 0; i < paramCount; i++) {
      const pv = `l${i}`;
      paramVars.push(pv);
      paramSlots.push({ sym: pv });
    }
    const fullEnv: EnvSlot[] = [...paramSlots, ...baseEnv];

    const blocks: Stmt[][] = [[]];
    let curBlock = 0;
    let hasCalls = false;
    let hasJumps = false;
    let hasTailSelfCall = false;

    function newBlock(): number {
      const idx = blocks.length;
      blocks.push([]);
      return idx;
    }

    function matchesSelfCall(fnExpr: Expr, arity: number, env: readonly EnvSlot[]): boolean {
      if (selfTarget === undefined || arity !== selfTarget.arity) return false;
      const u = unwrapErased(fnExpr);
      if (selfTarget.kind === 'gvar') {
        return u.tag === 'gvar' && u.idx === selfTarget.defIdx;
      }
      if (u.tag === 'bvar') {
        const sl = env[u.idx];
        return Boolean(sl && sl.isSelfTarget && sl.sym === selfTarget.sym);
      }
      return false;
    }

    function lowerInto(
      e: Expr,
      env: readonly EnvSlot[],
      inlineBuf?: Stmt[],
      inTailPos: boolean = false
    ): string {
      const push = (s: Stmt): void => {
        if (inlineBuf !== undefined) {
          inlineBuf.push(s);
        } else {
          blocks[curBlock].push(s);
        }
      };

      const pushLoc = (loc?: Expr['loc']): void => {
        const ls = formatLoc(loc);
        if (ls !== undefined) {
          push({ tag: 'loc', locStr: ls });
        }
      };

      const envFlatFlags = (): (number | undefined)[] => env.map((x) => x.flatArity);

      switch (e.tag) {
        case 'sub':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
          return lowerInto(e.expr, env, inlineBuf, inTailPos);
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          return lowerInto(e.body, env, inlineBuf, inTailPos);
        case 'bvar':
          return env[e.idx].sym;
        case 'gvar':
          return `$defs[${e.idx}]`;
        case 'lit': {
          switch (e.lit.tag) {
            case 'nothing':
              return '$NOTHING';
            case 'bool':
              return e.lit.val ? 'true' : 'false';
            case 'str':
              return escapeJsString(e.lit.val);
            case 'num':
              return internNumLit(e.lit.val);
          }
        }
        case 'lam': {
          const factoryRes = compileLamFactory(e.params.length, e.body, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: factoryRes.expr });
          return slot;
        }
        case 'meth-val': {
          const factoryExpr = compileMethFactory(e.params.length, e.body, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: factoryExpr });
          return slot;
        }
        case 'rec-lam': {
          const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${groupExpr}[${e.idx}]` });
          return slot;
        }
        case 'letrec': {
          const k = e.sigs.length;
          const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, env);
          const fnVars: string[] = [];
          const fnSlots: EnvSlot[] = [];
          for (let j = 0; j < k; j++) {
            const v = allocLocal();
            fnVars.push(v);
            fnSlots.push({ sym: v });
          }
          push({ tag: 'letrec-init', slots: fnVars, factoryCall: groupExpr });
          return lowerInto(e.body, [...fnSlots, ...env], inlineBuf, inTailPos);
        }
        case 'tuple': {
          const elemAtoms = e.elems.map((el) => lowerInto(el, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTuple([${elemAtoms.join(', ')}])` });
          return slot;
        }
        case 'tuple-get': {
          const tupAtom = lowerInto(e.tup, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${tupAtom}.elems[${e.idx}]` });
          return slot;
        }
        case 'record': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRecord([${fieldPairs.join(', ')}])` });
          return slot;
        }
        case 'rec-extend': {
          const baseAtom = lowerInto(e.base, env, inlineBuf);
          const updatePairs = e.updates.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const lateJs = `[${e.lateMeths.map(escapeJsString).join(', ')}]`;
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.recExtend(${baseAtom}, [${updatePairs.join(', ')}], ${lateJs})` });
          return slot;
        }
        case 'get-field': {
          const objAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getField(${objAtom}, ${escapeJsString(e.field)})` });
          return slot;
        }
        case 'row-lit': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow([${fieldPairs.join(', ')}])` });
          return slot;
        }
        case 'row-lit1': {
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow1(${colAtom}, ${valAtom})` });
          return slot;
        }
        case 'row-get': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowGet(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-has': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowHas(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-col-count': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColCount(${rowAtom})` });
          return slot;
        }
        case 'row-col-name-n': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColNameN(${rowAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-lit': {
          const colJs = `[${e.cols.map(escapeJsString).join(', ')}]`;
          const rowArrays = e.rows.map((r) => {
            const cellAtoms = r.map((c) => lowerInto(c, env, inlineBuf));
            return `[${cellAtoms.join(', ')}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTable(${colJs}, [${rowArrays.join(', ')}])` });
          return slot;
        }
        case 'table-empty1': {
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty1(${colAtom})` });
          return slot;
        }
        case 'table-empty-from-row': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmptyFromRow(${rowAtom})` });
          return slot;
        }
        case 'table-len': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableLen(${tblAtom})` });
          return slot;
        }
        case 'table-col-count': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColCount(${tblAtom})` });
          return slot;
        }
        case 'table-col-name-n': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColNameN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-row-n': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRowN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-cell': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCell(${tblAtom}, ${rIdxAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-cell-index': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const cIdxAtom = lowerInto(e.colIdx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCellIndex(${tblAtom}, ${rIdxAtom}, ${cIdxAtom})` });
          return slot;
        }
        case 'table-row': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRow(${tblAtom}, [${argAtoms.join(', ')}])` });
          return slot;
        }
        case 'table-empty': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty(${tblAtom})` });
          return slot;
        }
        case 'table-add-row': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableAddRow(${tblAtom}, ${rowAtom})` });
          return slot;
        }
        case 'table-stack': {
          const t1Atom = lowerInto(e.t1, env, inlineBuf);
          const t2Atom = lowerInto(e.t2, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableStack(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-hconcat': {
          const t1Atom = lowerInto(e.t1, env, inlineBuf);
          const t2Atom = lowerInto(e.t2, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableHConcat(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-replace-col': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const vtAtom = lowerInto(e.valsTbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableReplaceCol(${tblAtom}, ${colAtom}, ${vtAtom})` });
          return slot;
        }
        case 'table-drop': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableDrop(${tblAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-rename': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const oldAtom = lowerInto(e.oldCol, env, inlineBuf);
          const newAtom = lowerInto(e.newCol, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRename(${tblAtom}, ${oldAtom}, ${newAtom})` });
          return slot;
        }
        case 'table-select': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtoms = e.cols.map((c) => lowerInto(c, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableSelect(${tblAtom}, [${colAtoms.join(', ')}])` });
          return slot;
        }
        case 'ref-val': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getStoreRef(${e.locIdx})` });
          return slot;
        }
        case 'alloc-ref': {
          const initAtom = lowerInto(e.init, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocRef(${initAtom})` });
          return slot;
        }
        case 'alloc-uninit': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocUninit()` });
          return slot;
        }
        case 'deref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar') {
            const sl = env[uRef.idx];
            if (sl.refKind === 'unboxed') {
              const slot = allocLocal();
              push({ tag: 'assign', lhs: slot, rhs: sl.sym });
              return slot;
            }
            if (sl.refKind === 'init-ref') {
              const slot = allocLocal();
              push({ tag: 'assign', lhs: slot, rhs: `${sl.sym}.val` });
              return slot;
            }
          }
          const rAtom = lowerInto(e.refExpr, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.deref(${rAtom})` });
          return slot;
        }
        case 'set-ref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar') {
            const sl = env[uRef.idx];
            if (sl.refKind === 'unboxed') {
              const vAtom = lowerInto(e.val, env, inlineBuf);
              push({ tag: 'assign', lhs: sl.sym, rhs: vAtom });
              return '$NOTHING';
            }
            if (sl.refKind === 'init-ref') {
              const vAtom = lowerInto(e.val, env, inlineBuf);
              push({ tag: 'expr', code: `${sl.sym}.val = ${vAtom};` });
              return '$NOTHING';
            }
          }
          const rAtom = lowerInto(e.refExpr, env, inlineBuf);
          const vAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.setRef(${rAtom}, ${vAtom})` });
          return slot;
        }
        case 'arr-val': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getStoreArr(${e.locIdx})` });
          return slot;
        }
        case 'raw-array-lit': {
          const elAtoms = e.elems.map((el) => lowerInto(el, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRawArray([${elAtoms.join(', ')}])` });
          return slot;
        }
        case 'raw-array-of': {
          const initAtom = lowerInto(e.init, env, inlineBuf);
          const cntAtom = lowerInto(e.count, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayOf(${initAtom}, ${cntAtom})` });
          return slot;
        }
        case 'raw-array-get': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayGet(${arrAtom}, ${idxAtom})` });
          return slot;
        }
        case 'raw-array-set': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArraySet(${arrAtom}, ${idxAtom}, ${valAtom})` });
          return slot;
        }
        case 'raw-array-len': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayLen(${arrAtom})` });
          return slot;
        }
        case 'adt-ctor': {
          if (e.args.length === 0 && adts[e.adtId]?.variants[e.varIdx]?.isSingleton) {
            return `$singletons[${e.adtId}][${e.varIdx}]`;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const slot = allocLocal();
          const ar = argAtoms.length;
          if (ar >= 1 && ar <= 4) {
            const vName = escapeJsString(adts[e.adtId]?.variants[e.varIdx]?.name ?? `variant_${e.varIdx}`);
            push({
              tag: 'assign',
              lhs: slot,
              rhs: `$rt.mkAdt${ar}(${e.adtId}, ${e.varIdx}, ${vName}, ${argAtoms.join(', ')})`,
            });
          } else {
            push({
              tag: 'assign',
              lhs: slot,
              rhs: `$rt.mkAdt(${e.adtId}, ${e.varIdx}, [${argAtoms.join(', ')}], $adts)`,
            });
          }
          return slot;
        }
        case 'is-adt': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isAdt(${valAtom}, ${e.adtId})` });
          return slot;
        }
        case 'is-variant': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isVariant(${valAtom}, ${e.adtId}, ${e.varIdx})` });
          return slot;
        }
        case 'as-tag': {
          const scrutAtom = lowerInto(e.scrut, env, inlineBuf, false);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom });
          const resSlot = allocLocal();
          const condExpr = renderGroundTagTest(e.groundTag, scrutSlot);
          const curFlats = envFlatFlags();
          if (
            inlineBuf !== undefined ||
            (!canSuspendExpr(e.elseBranch, curFlats, adts, knownFlatGvars, selfTarget, inTailPos) &&
              !hasDeepInlineControl(e.elseBranch, 64))
          ) {
            const thenStmts: Stmt[] = [{ tag: 'assign', lhs: resSlot, rhs: scrutSlot }];
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts, inTailPos);
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom });
            push({ tag: 'inline-if', cond: condExpr, thenStmts, elseStmts });
            return resSlot;
          }
          hasJumps = true;
          const thenPc = newBlock();
          const elsePc = newBlock();
          const joinPc = newBlock();
          blocks[curBlock].push({ tag: 'branch', cond: condExpr, thenPc, elsePc, joinPc });
          curBlock = thenPc;
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: scrutSlot });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          curBlock = elsePc;
          const elseAtom = lowerInto(e.elseBranch, env, undefined, inTailPos);
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: elseAtom });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          curBlock = joinPc;
          return resSlot;
        }
        case 'cases': {
          const scrutAtom = lowerInto(e.scrut, env, inlineBuf);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom });
          const resSlot = allocLocal();
          const curFlats = envFlatFlags();
          const branchesCanSuspend =
            e.branches.some((b) => {
              const fCount = adts[e.adtId].variants[b.varIdx].fields.length;
              const bFlats = fCount > 0 ? [...new Array<number | undefined>(fCount).fill(undefined), ...curFlats] : curFlats;
              return canSuspendExpr(b.body, bFlats, adts, knownFlatGvars, selfTarget, inTailPos);
            }) ||
            (e.elseBranch !== undefined && canSuspendExpr(e.elseBranch, curFlats, adts, knownFlatGvars, selfTarget, inTailPos));

          if (inlineBuf !== undefined || (!branchesCanSuspend && !hasDeepInlineControl(e, 64))) {
            const inlineCases: { varIdx: number; stmts: Stmt[] }[] = [];
            for (const br of e.branches) {
              const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
              const fSlots: EnvSlot[] = [];
              const brStmts: Stmt[] = [];
              for (let fi = 0; fi < fCount; fi++) {
                const fs = allocLocal();
                fSlots.push({ sym: fs });
                const proj = fCount <= 4 ? `${scrutSlot}.f${fi}` : `${scrutSlot}.fields[${fi}]`;
                brStmts.push({ tag: 'assign', lhs: fs, rhs: proj });
              }
              const bAtom = lowerInto(br.body, [...fSlots, ...env], brStmts, inTailPos);
              brStmts.push({ tag: 'assign', lhs: resSlot, rhs: bAtom });
              inlineCases.push({ varIdx: br.varIdx, stmts: brStmts });
            }
            const defStmts: Stmt[] = [];
            if (e.elseBranch !== undefined) {
              const eAtom = lowerInto(e.elseBranch, env, defStmts, inTailPos);
              defStmts.push({ tag: 'assign', lhs: resSlot, rhs: eAtom });
            } else {
              defStmts.push({ tag: 'raise', valAtom: escapeJsString('cases: unmatched variant') });
            }
            push({ tag: 'inline-cases', scrutVar: scrutSlot, cases: inlineCases, defaultStmts: defStmts });
            return resSlot;
          }

          hasJumps = true;
          const joinPc = newBlock();
          const switchCases: { varIdx: number; pc: number }[] = [];
          const dispatchBlock = curBlock;

          for (const br of e.branches) {
            const brPc = newBlock();
            switchCases.push({ varIdx: br.varIdx, pc: brPc });
            curBlock = brPc;
            const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
            const fSlots: EnvSlot[] = [];
            for (let fi = 0; fi < fCount; fi++) {
              const fs = allocLocal();
              fSlots.push({ sym: fs });
              const proj = fCount <= 4 ? `${scrutSlot}.f${fi}` : `${scrutSlot}.fields[${fi}]`;
              blocks[curBlock].push({ tag: 'assign', lhs: fs, rhs: proj });
            }
            const bAtom = lowerInto(br.body, [...fSlots, ...env], undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: bAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          }

          const defPc = newBlock();
          curBlock = defPc;
          if (e.elseBranch !== undefined) {
            const eAtom = lowerInto(e.elseBranch, env, undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: eAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          } else {
            blocks[curBlock].push({ tag: 'raise', valAtom: escapeJsString('cases: unmatched variant') });
          }

          blocks[dispatchBlock].push({
            tag: 'cases-switch',
            scrutVar: scrutSlot,
            cases: switchCases,
            defaultPc: defPc,
            joinPc,
          });
          curBlock = joinPc;
          return resSlot;
        }
        case 'let': {
          let cur: Expr = e;
          let curEnv = env;
          while (cur.tag === 'let') {
            const uVal = unwrapErased(cur.val);
            if (uVal.tag === 'alloc-ref') {
              const refClass = classifyLocalRef(cur.body, adts);
              const initAtom = lowerInto(uVal.init, curEnv, inlineBuf, false);
              const slot = allocLocal();
              if (refClass === 'unboxed') {
                push({ tag: 'assign', lhs: slot, rhs: initAtom });
                curEnv = [{ sym: slot, refKind: 'unboxed' }, ...curEnv];
              } else {
                push({ tag: 'assign', lhs: slot, rhs: `$rt.allocRef(${initAtom})` });
                curEnv = [{ sym: slot, refKind: 'init-ref' }, ...curEnv];
              }
              cur = cur.body;
              continue;
            }
            if (uVal.tag === 'lam') {
              const lamRes = compileLamFactory(uVal.params.length, uVal.body, curEnv);
              const slot = allocLocal();
              push({ tag: 'assign', lhs: slot, rhs: lamRes.expr });
              curEnv = [{ sym: slot, flatArity: lamRes.isFlat ? uVal.params.length : undefined }, ...curEnv];
              cur = cur.body;
              continue;
            }
            const curFlats = curEnv.map((x) => x.flatArity);
            const aliasFlat = inferExprFlatLamArity(cur.val, curFlats, knownFlatGvars);
            const valAtom = lowerInto(cur.val, curEnv, inlineBuf, false);
            const slot = allocLocal();
            push({ tag: 'assign', lhs: slot, rhs: valAtom });
            curEnv = [{ sym: slot, flatArity: aliasFlat }, ...curEnv];
            cur = cur.body;
          }
          return lowerInto(cur, curEnv, inlineBuf, inTailPos);
        }
        case 'seq': {
          let cur: Expr = e;
          while (cur.tag === 'seq') {
            lowerInto(cur.first, env, inlineBuf, false);
            cur = cur.second;
          }
          return lowerInto(cur, env, inlineBuf, inTailPos);
        }
        case 'if': {
          const resSlot = allocLocal();
          const curFlats = envFlatFlags();
          if (
            inlineBuf !== undefined ||
            (!canSuspendExpr(e, curFlats, adts, knownFlatGvars, selfTarget, inTailPos) && !hasDeepInlineControl(e, 64))
          ) {
            const condAtom = lowerInto(e.cond, env, inlineBuf, false);
            const thenStmts: Stmt[] = [];
            const thenAtom = lowerInto(e.thenBranch, env, thenStmts, inTailPos);
            thenStmts.push({ tag: 'assign', lhs: resSlot, rhs: thenAtom });
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts, inTailPos);
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom });
            push({ tag: 'inline-if', cond: condAtom, thenStmts, elseStmts });
            return resSlot;
          }
          hasJumps = true;
          const joinPc = newBlock();
          let curIf: Expr = e;
          while (true) {
            const uIf = unwrapErased(curIf);
            if (uIf.tag !== 'if') {
              const finalAtom = lowerInto(curIf, env, undefined, inTailPos);
              blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: finalAtom });
              blocks[curBlock].push({ tag: 'jump', pc: joinPc });
              break;
            }
            const condAtom = lowerInto(uIf.cond, env, undefined, false);
            const thenPc = newBlock();
            const elsePc = newBlock();
            blocks[curBlock].push({ tag: 'branch', cond: condAtom, thenPc, elsePc, joinPc });

            curBlock = thenPc;
            const thenAtom = lowerInto(uIf.thenBranch, env, undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: thenAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });

            curBlock = elsePc;
            curIf = uIf.elseBranch;
          }
          curBlock = joinPc;
          return resSlot;
        }
        case 'prim': {
          const pLoc = formatLoc(e.loc);
          if (PAUSABLE_PRIMS.has(e.prim)) {
            hasCalls = true;
            const argAtoms = e.args.map((a) => lowerInto(a, env));
            const resSlot = allocLocal();
            const resumePc = newBlock();
            blocks[curBlock].push({
              tag: 'call',
              lhs: resSlot,
              callExpr: `$prims[${escapeJsString(e.prim)}](${argAtoms.join(', ')})`,
              resumePc,
              callLoc: pLoc,
            });
            curBlock = resumePc;
            return resSlot;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const resSlot = allocLocal();
          const lazyLoc = LAZY_LOC_NUM_PRIMS.has(e.prim);
          if (!lazyLoc && !PURE_NO_LOC_PRIMS.has(e.prim)) {
            pushLoc(e.loc);
          }
          push({
            tag: 'assign',
            lhs: resSlot,
            rhs: renderPrimRhs(e.prim, argAtoms, lazyLoc ? pLoc : undefined),
          });
          return resSlot;
        }
        case 'app': {
          const uFn = unwrapErased(e.fn);
          if (uFn.tag === 'lam' && uFn.params.length === e.args.length) {
            const curFlats = envFlatFlags();
            const argSlots: EnvSlot[] = [];
            for (const a of e.args) {
              const ua = unwrapErased(a);
              if (ua.tag === 'lam') {
                const lamRes = compileLamFactory(ua.params.length, ua.body, env);
                const sl = allocLocal();
                push({ tag: 'assign', lhs: sl, rhs: lamRes.expr });
                argSlots.push({ sym: sl, flatArity: lamRes.isFlat ? ua.params.length : undefined });
              } else {
                const aFlat = inferExprFlatLamArity(a, curFlats, knownFlatGvars);
                const aAtom = lowerInto(a, env, inlineBuf, false);
                const sl = allocLocal();
                push({ tag: 'assign', lhs: sl, rhs: aAtom });
                argSlots.push({ sym: sl, flatArity: aFlat });
              }
            }
            return lowerInto(uFn.body, [...argSlots, ...env], inlineBuf, inTailPos);
          }
          if (inTailPos && matchesSelfCall(e.fn, e.args.length, env)) {
            hasTailSelfCall = true;
            const tmpVars: string[] = [];
            for (const a of e.args) {
              const aAtom = lowerInto(a, env, inlineBuf, false);
              const tv = allocLocal();
              push({ tag: 'assign', lhs: tv, rhs: aAtom });
              tmpVars.push(tv);
            }
            push({ tag: 'tail-self-call', tmpVars, callLoc: formatLoc(e.loc) });
            return '$NOTHING';
          }
          if (uFn.tag === 'gvar' && knownFlatGvars.get(uFn.idx) === e.args.length) {
            const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf, false));
            const resSlot = allocLocal();
            const directFlat = localFunGvars.get(uFn.idx);
            const calleeJs = directFlat && directFlat.arity === e.args.length ? directFlat.fnName : `$defs[${uFn.idx}]`;
            pushLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${calleeJs}(${argAtoms.join(', ')})` });
            return resSlot;
          }
          if (uFn.tag === 'bvar' && env[uFn.idx]?.flatArity === e.args.length) {
            const fnSym = env[uFn.idx].sym;
            const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf, false));
            const resSlot = allocLocal();
            pushLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${fnSym}(${argAtoms.join(', ')})` });
            return resSlot;
          }
          hasCalls = true;
          const directNonFlat = uFn.tag === 'gvar' ? localFunGvars.get(uFn.idx) : undefined;
          const fnAtom =
            directNonFlat && directNonFlat.arity === e.args.length
              ? directNonFlat.fnName
              : lowerInto(e.fn, env);
          const argAtoms = e.args.map((a) => lowerInto(a, env));
          const resSlot = allocLocal();
          const resumePc = newBlock();
          blocks[curBlock].push({
            tag: 'call',
            lhs: resSlot,
            callExpr: `${fnAtom}(${argAtoms.join(', ')})`,
            resumePc,
            callLoc: formatLoc(e.loc),
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'try-catch': {
          hasCalls = true;
          const bodyThunkExpr = compileLamFactory(0, e.body, env).expr;
          const bodySlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: bodySlot, rhs: bodyThunkExpr });
          const handlerFnExpr = compileTryHandlerExpr(e.handler, env);
          const handlerSlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: handlerSlot, rhs: handlerFnExpr });
          const resSlot = allocLocal();
          const resumePc = newBlock();
          blocks[curBlock].push({
            tag: 'call',
            lhs: resSlot,
            callExpr: `$rt.runTryCatch(${bodySlot}, ${handlerSlot})`,
            resumePc,
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'raise': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const resSlot = allocLocal();
          push({ tag: 'raise', valAtom, raiseLoc: formatLoc(e.loc) });
          return resSlot;
        }
      }
    }

    const resultAtom = lowerInto(body, fullEnv, undefined, true);
    blocks[curBlock].push({ tag: 'ret', expr: resultAtom });

    const allLocals: string[] = [];
    for (let i = 0; i < localCount; i++) {
      allLocals.push(`l${i}`);
    }
    const extraLocals = allLocals.slice(paramCount);
    const isFlat = Boolean(unitOpts?.allowFlat && !hasCalls && !hasJumps && !hasTailSelfCall);
    const usesPcMachine = hasCalls || hasJumps;

    function renderStmtList(stmts: readonly Stmt[], indent: string): string {
      const lines: string[] = [];
      for (const s of stmts) {
        switch (s.tag) {
          case 'loc':
            lines.push(`${indent}$rt.curLoc = ${escapeJsString(s.locStr)};`);
            break;
          case 'assign':
            lines.push(`${indent}${s.lhs} = ${s.rhs};`);
            break;
          case 'expr':
            lines.push(`${indent}${s.code}`);
            break;
          case 'letrec-init': {
            lines.push(`${indent}{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
            break;
          }
          case 'call': {
            const locJs = s.callLoc !== undefined ? escapeJsString(s.callLoc) : undefined;
            if (locJs !== undefined) {
              lines.push(`${indent}$rt.curLoc = $trace[$rt.depth] = ${locJs};`);
            }
            lines.push(`${indent}${s.lhs} = ${s.callExpr};`);
            lines.push(`${indent}if ($isP(${s.lhs})) {`);
            lines.push(`${indent}  $rt.depth--;`);
            lines.push(`${indent}  return $rt.awaitThen(${s.lhs}, ${resumeName}, ${s.resumePc}, [${allLocals.join(', ')}], ${locJs ?? '""'});`);
            lines.push(`${indent}}`);
            lines.push(`${indent}$ans = ${s.lhs};`);
            if (hasJumps || hasTailSelfCall) {
              lines.push(`${indent}$pc = ${s.resumePc};`);
              lines.push(`${indent}break;`);
            }
            break;
          }
          case 'tail-self-call': {
            const locJs = s.callLoc !== undefined ? escapeJsString(s.callLoc) : '""';
            for (let pi = 0; pi < paramVars.length; pi++) {
              lines.push(`${indent}${paramVars[pi]} = ${s.tmpVars[pi]};`);
            }
            lines.push(`${indent}if (--$rt.gas <= 0) {`);
            lines.push(`${indent}  $rt.depth--;`);
            lines.push(`${indent}  return $rt.yieldThen(${resumeName}, 0, [${paramVars.join(', ')}], ${locJs});`);
            lines.push(`${indent}}`);
            if (usesPcMachine) {
              lines.push(`${indent}$pc = 0;`);
            }
            lines.push(`${indent}continue $loop;`);
            break;
          }
          case 'branch':
            lines.push(`${indent}if (${s.cond}) { $pc = ${s.thenPc}; break; } else { $pc = ${s.elsePc}; break; }`);
            break;
          case 'cases-switch': {
            lines.push(`${indent}switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`${indent}  case ${c.varIdx}: $pc = ${c.pc}; break;`);
            }
            lines.push(`${indent}  default: $pc = ${s.defaultPc}; break;`);
            lines.push(`${indent}}`);
            lines.push(`${indent}break;`);
            break;
          }
          case 'jump':
            lines.push(`${indent}$pc = ${s.pc}; break;`);
            break;
          case 'inline-if':
            lines.push(`${indent}if (${s.cond}) {`);
            lines.push(renderStmtList(s.thenStmts, indent + '  '));
            lines.push(`${indent}} else {`);
            lines.push(renderStmtList(s.elseStmts, indent + '  '));
            lines.push(`${indent}}`);
            break;
          case 'inline-cases': {
            lines.push(`${indent}switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`${indent}  case ${c.varIdx}: {`);
              lines.push(renderStmtList(c.stmts, indent + '    '));
              lines.push(`${indent}    break;`);
              lines.push(`${indent}  }`);
            }
            lines.push(`${indent}  default: {`);
            lines.push(renderStmtList(s.defaultStmts, indent + '    '));
            lines.push(`${indent}    break;`);
            lines.push(`${indent}  }`);
            lines.push(`${indent}}`);
            break;
          }
          case 'raise':
            if (s.raiseLoc !== undefined) {
              lines.push(`${indent}$rt.curLoc = ${escapeJsString(s.raiseLoc)};`);
            }
            lines.push(`${indent}return $rt.raiseUser(${s.valAtom});`);
            break;
          case 'ret':
            if (!isFlat) {
              lines.push(`${indent}$rt.depth--;`);
            }
            lines.push(`${indent}return ${s.expr};`);
            break;
        }
      }
      return lines.join('\n');
    }

    function tryRenderStructuredFastPath(
      startPc: number,
      stopPc: number | null,
      indent: string,
      depth: number
    ): string | null {
      if (depth > 32) return null;
      const fastLines: string[] = [];
      let cur: number | null = startPc;
      let steps = 0;
      while (cur !== null && cur !== stopPc) {
        if (++steps > 96) return null;
        const stmts = blocks[cur];
        let nextPc: number | null = null;
        let terminated = false;
        for (const s of stmts) {
          switch (s.tag) {
            case 'loc':
              fastLines.push(`${indent}$rt.curLoc = ${escapeJsString(s.locStr)};`);
              break;
            case 'assign':
              fastLines.push(`${indent}${s.lhs} = ${s.rhs};`);
              break;
            case 'expr':
              fastLines.push(`${indent}${s.code}`);
              break;
            case 'letrec-init':
              fastLines.push(`${indent}{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
              break;
            case 'call': {
              const locJs = s.callLoc !== undefined ? escapeJsString(s.callLoc) : undefined;
              if (locJs !== undefined) {
                fastLines.push(`${indent}$rt.curLoc = $trace[$rt.depth] = ${locJs};`);
              }
              fastLines.push(`${indent}${s.lhs} = ${s.callExpr};`);
              fastLines.push(`${indent}if ($isP(${s.lhs})) {`);
              fastLines.push(`${indent}  $rt.depth--;`);
              fastLines.push(`${indent}  return $rt.awaitThen(${s.lhs}, ${resumeName}, ${s.resumePc}, [${allLocals.join(', ')}], ${locJs ?? '""'});`);
              fastLines.push(`${indent}}`);
              nextPc = s.resumePc;
              terminated = true;
              break;
            }
            case 'tail-self-call': {
              const locJs = s.callLoc !== undefined ? escapeJsString(s.callLoc) : '""';
              for (let pi = 0; pi < paramVars.length; pi++) {
                fastLines.push(`${indent}${paramVars[pi]} = ${s.tmpVars[pi]};`);
              }
              fastLines.push(`${indent}if (--$rt.gas <= 0) {`);
              fastLines.push(`${indent}  $rt.depth--;`);
              fastLines.push(`${indent}  return $rt.yieldThen(${resumeName}, 0, [${paramVars.join(', ')}], ${locJs});`);
              fastLines.push(`${indent}}`);
              fastLines.push(`${indent}continue $loop;`);
              nextPc = null;
              terminated = true;
              break;
            }
            case 'branch': {
              const thenBody = tryRenderStructuredFastPath(s.thenPc, s.joinPc, indent + '  ', depth + 1);
              if (thenBody === null) return null;
              const elseBody = tryRenderStructuredFastPath(s.elsePc, s.joinPc, indent + '  ', depth + 1);
              if (elseBody === null) return null;
              fastLines.push(`${indent}if (${s.cond}) {`);
              if (thenBody.length > 0) fastLines.push(thenBody);
              fastLines.push(`${indent}} else {`);
              if (elseBody.length > 0) fastLines.push(elseBody);
              fastLines.push(`${indent}}`);
              nextPc = s.joinPc;
              terminated = true;
              break;
            }
            case 'cases-switch': {
              fastLines.push(`${indent}switch (${s.scrutVar}.$var) {`);
              for (const c of s.cases) {
                const cBody = tryRenderStructuredFastPath(c.pc, s.joinPc, indent + '    ', depth + 1);
                if (cBody === null) return null;
                fastLines.push(`${indent}  case ${c.varIdx}: {`);
                if (cBody.length > 0) fastLines.push(cBody);
                fastLines.push(`${indent}    break;`);
                fastLines.push(`${indent}  }`);
              }
              const dBody = tryRenderStructuredFastPath(s.defaultPc, s.joinPc, indent + '    ', depth + 1);
              if (dBody === null) return null;
              fastLines.push(`${indent}  default: {`);
              if (dBody.length > 0) fastLines.push(dBody);
              fastLines.push(`${indent}    break;`);
              fastLines.push(`${indent}  }`);
              fastLines.push(`${indent}}`);
              nextPc = s.joinPc;
              terminated = true;
              break;
            }
            case 'jump':
              if (s.pc !== stopPc) return null;
              nextPc = null;
              terminated = true;
              break;
            case 'inline-if':
              fastLines.push(`${indent}if (${s.cond}) {`);
              fastLines.push(renderStmtList(s.thenStmts, indent + '  '));
              fastLines.push(`${indent}} else {`);
              fastLines.push(renderStmtList(s.elseStmts, indent + '  '));
              fastLines.push(`${indent}}`);
              break;
            case 'inline-cases': {
              fastLines.push(`${indent}switch (${s.scrutVar}.$var) {`);
              for (const c of s.cases) {
                fastLines.push(`${indent}  case ${c.varIdx}: {`);
                fastLines.push(renderStmtList(c.stmts, indent + '    '));
                fastLines.push(`${indent}    break;`);
                fastLines.push(`${indent}  }`);
              }
              fastLines.push(`${indent}  default: {`);
              fastLines.push(renderStmtList(s.defaultStmts, indent + '    '));
              fastLines.push(`${indent}    break;`);
              fastLines.push(`${indent}  }`);
              fastLines.push(`${indent}}`);
              break;
            }
            case 'raise':
              if (s.raiseLoc !== undefined) {
                fastLines.push(`${indent}$rt.curLoc = ${escapeJsString(s.raiseLoc)};`);
              }
              fastLines.push(`${indent}return $rt.raiseUser(${s.valAtom});`);
              nextPc = null;
              terminated = true;
              break;
            case 'ret':
              fastLines.push(`${indent}$rt.depth--;`);
              fastLines.push(`${indent}return ${s.expr};`);
              nextPc = null;
              terminated = true;
              break;
          }
          if (terminated) break;
        }
        cur = nextPc;
      }
      return fastLines.join('\n');
    }

    if (isFlat) {
      const flatLines: string[] = [];
      flatLines.push(`function ${entryName}(${paramVars.join(', ')}) {`);
      if (extraLocals.length > 0) {
        flatLines.push(`  let ${extraLocals.join(', ')};`);
      }
      flatLines.push(renderStmtList(blocks[0], '  '));
      flatLines.push(`}`);
      return { entryName, resumeName: entryName, code: flatLines.join('\n'), isFlat: true };
    }

    const structuredFastBody =
      usesPcMachine && blocks.length <= 48
        ? tryRenderStructuredFastPath(0, null, hasTailSelfCall ? '    ' : '  ', 0)
        : null;

    const lines: string[] = [];
    lines.push(`function ${entryName}(${paramVars.join(', ')}) {`);
    lines.push(`  if (--$rt.gas <= 0 || $rt.depth >= $rt.maxDepth) {`);
    lines.push(`    return $rt.yieldThen(${resumeName}, 0, [${paramVars.join(', ')}], "");`);
    lines.push(`  }`);
    lines.push(`  $rt.depth++;`);
    if (!usesPcMachine) {
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`  $loop: for (;;) {`);
        lines.push(renderStmtList(blocks[0], '    '));
        lines.push(`  }`);
      } else {
        lines.push(renderStmtList(blocks[0], '  '));
      }
    } else if (structuredFastBody !== null) {
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`  $loop: for (;;) {`);
        lines.push(structuredFastBody);
        lines.push(`  }`);
      } else {
        lines.push(structuredFastBody);
      }
    } else {
      lines.push(`  return ${execName}(0, undefined, null${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''});`);
    }
    lines.push(`}`);

    if (!usesPcMachine) {
      lines.push(`function ${resumeName}(_pc, _ans, $l) {`);
      if (paramCount > 0) {
        lines.push(`  return ${execName}(${paramVars.map((_, i) => `$l[${i}]`).join(', ')});`);
      } else {
        lines.push(`  return ${execName}();`);
      }
      lines.push(`}`);

      lines.push(`function ${execName}(${paramVars.join(', ')}) {`);
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`  $loop: for (;;) {`);
        lines.push(renderStmtList(blocks[0], '    '));
        lines.push(`  }`);
      } else {
        lines.push(renderStmtList(blocks[0], '  '));
      }
      lines.push(`}`);
    } else {
      lines.push(`function ${resumeName}($pc, $ans, $l) {`);
      lines.push(`  return ${execName}($pc, $ans, $l);`);
      lines.push(`}`);

      lines.push(`function ${execName}($pc, $ans, $saved${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''}) {`);
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      if (allLocals.length > 0) {
        lines.push(`  if ($saved !== null) {`);
        lines.push(`    ${allLocals.map((v, i) => `${v} = $saved[${i}];`).join(' ')}`);
        lines.push(`  }`);
      }
      const resumeTargets = new Map<number, string>();
      for (const blk of blocks) {
        for (const st of blk) {
          if (st.tag === 'call') {
            resumeTargets.set(st.resumePc, st.lhs);
          }
        }
      }
      if (hasJumps || hasTailSelfCall) {
        lines.push(`  ${hasTailSelfCall ? '$loop: ' : ''}for (;;) {`);
        lines.push(`    switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`      case ${bIdx}: {`);
          const targetVar = resumeTargets.get(bIdx);
          if (targetVar !== undefined) {
            lines.push(`        ${targetVar} = $ans;`);
          }
          lines.push(renderStmtList(blocks[bIdx], '        '));
          lines.push(`      }`);
        }
        lines.push(`    }`);
        lines.push(`  }`);
      } else {
        lines.push(`  switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`    case ${bIdx}:`);
          const targetVar = resumeTargets.get(bIdx);
          if (targetVar !== undefined) {
            lines.push(`      ${targetVar} = $ans;`);
          }
          lines.push(renderStmtList(blocks[bIdx], '      '));
        }
        lines.push(`  }`);
      }
      lines.push(`}`);
    }

    return { entryName, resumeName, code: lines.join('\n'), isFlat: false };
  }

  function unwrapTwoArgLam(e: Expr): Expr | null {
    const cur = unwrapErased(e);
    if (cur.tag === 'lam' && cur.params.length === 2) {
      return cur.body;
    }
    return null;
  }

  function compileTryHandlerExpr(handler: Expr, outerEnv: readonly EnvSlot[]): string {
    const directBody = unwrapTwoArgLam(handler);
    if (directBody !== null) {
      return compileLamFactory(2, directBody, outerEnv, false).expr;
    }
    const thunkExpr = compileLamFactory(0, handler, outerEnv, false).expr;
    const id = nextFnId++;
    const mkName = `$mk_tch${id}`;
    const wrapper = [
      `function ${mkName}($ht) {`,
      `  return function(l0, l1) {`,
      `    const $h = $ht();`,
      `    return $isP($h) ? $h.then(function($fn) { return $fn(l0, l1); }) : $h(l0, l1);`,
      `  };`,
      `}`,
    ].join('\n');
    hoistedDecls.push(wrapper);
    return `${mkName}(${thunkExpr})`;
  }

  function compileLamFactory(
    paramCount: number,
    body: Expr,
    outerEnv: readonly EnvSlot[],
    allowFlat: boolean = true
  ): { expr: string; isFlat: boolean } {
    const freeSet = new Set<number>();
    collectFreeBvars(body, paramCount, adts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const id = nextFnId++;
    if (sortedFree.length === 0) {
      const unit = buildFunctionUnit(`$fn${id}`, paramCount, body, [], { allowFlat });
      hoistedDecls.push(unit.code);
      return { expr: unit.entryName, isFlat: unit.isFlat };
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mappedOuter: EnvSlot[] = new Array(maxFree + 1).fill({ sym: '$UNREACHABLE' });
    const capParams: string[] = [];
    const capArgs: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      const orig = outerEnv[u];
      capParams.push(capVar);
      capArgs.push(orig.sym);
      mappedOuter[u] = {
        sym: capVar,
        refKind: orig.refKind === 'init-ref' ? 'init-ref' : undefined,
        flatArity: orig.flatArity,
      };
    }
    const unit = buildFunctionUnit(`$fn${id}`, paramCount, body, mappedOuter, { allowFlat });
    const factoryName = `$mk_fn${id}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${unit.code}\nreturn ${unit.entryName};\n}`
    );
    return { expr: `${factoryName}(${capArgs.join(', ')})`, isFlat: unit.isFlat };
  }

  function compileMethFactory(nonSelfParamCount: number, body: Expr, outerEnv: readonly EnvSlot[]): string {
    const totalParams = nonSelfParamCount + 1;
    const freeSet = new Set<number>();
    collectFreeBvars(body, totalParams, adts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const id = nextFnId++;
    if (sortedFree.length === 0) {
      const unit = buildFunctionUnit(`$mth${id}`, totalParams, body, [], { allowFlat: true });
      hoistedDecls.push(unit.code);
      return `$rt.mkMeth(${unit.entryName}, ${nonSelfParamCount})`;
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mappedOuter: EnvSlot[] = new Array(maxFree + 1).fill({ sym: '$UNREACHABLE' });
    const capParams: string[] = [];
    const capArgs: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      const orig = outerEnv[u];
      capParams.push(capVar);
      capArgs.push(orig.sym);
      mappedOuter[u] = {
        sym: capVar,
        refKind: orig.refKind === 'init-ref' ? 'init-ref' : undefined,
        flatArity: orig.flatArity,
      };
    }
    const unit = buildFunctionUnit(`$mth${id}`, totalParams, body, mappedOuter, { allowFlat: true });
    const factoryName = `$mk_mth${id}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${unit.code}\nreturn $rt.mkMeth(${unit.entryName}, ${nonSelfParamCount});\n}`
    );
    return `${factoryName}(${capArgs.join(', ')})`;
  }

  function compileRecGroupFactory(
    sigs: readonly FixSig[],
    bodies: readonly Expr[],
    outerEnv: readonly EnvSlot[]
  ): string {
    const k = sigs.length;
    const freeSet = new Set<number>();
    for (let j = 0; j < k; j++) {
      collectFreeBvars(bodies[j], sigs[j].params.length + k, adts, freeSet);
    }
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const groupId = nextFnId++;
    const capParams: string[] = [];
    const capArgs: string[] = [];
    const maxFree = sortedFree.length > 0 ? sortedFree[sortedFree.length - 1] : -1;
    const mappedOuter: EnvSlot[] = maxFree >= 0 ? new Array(maxFree + 1).fill({ sym: '$UNREACHABLE' }) : [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      const orig = outerEnv[u];
      capParams.push(capVar);
      capArgs.push(orig.sym);
      mappedOuter[u] = {
        sym: capVar,
        refKind: orig.refKind === 'init-ref' ? 'init-ref' : undefined,
        flatArity: orig.flatArity,
      };
    }
    const recVars: string[] = [];
    for (let j = 0; j < k; j++) {
      recVars.push(`$rec_${groupId}_${j}`);
    }
    const recSlots: EnvSlot[] = recVars.map((rv) => ({
      sym: rv,
      isSelfTarget: k === 1,
    }));
    const innerUnits: string[] = [];
    for (let j = 0; j < k; j++) {
      const selfTarget: SelfTarget | undefined =
        k === 1 ? { kind: 'self-bvar', sym: recVars[0], arity: sigs[0].params.length } : undefined;
      const freeSelf = new Set<number>();
      if (k === 1) {
        collectFreeBvars(bodies[0], sigs[0].params.length, adts, freeSelf);
      }
      const isNonRecSingle = k === 1 && !freeSelf.has(0);
      const unit = buildFunctionUnit(
        recVars[j],
        sigs[j].params.length,
        bodies[j],
        [...recSlots, ...mappedOuter],
        { allowFlat: isNonRecSingle, selfTarget: isNonRecSingle ? undefined : selfTarget }
      );
      innerUnits.push(unit.code);
      const dispName = cleanFnName(sigs[j].name);
      if (dispName !== undefined) {
        innerUnits.push(`${recVars[j]}.$name = ${escapeJsString(dispName)};`);
      }
    }
    const factoryName = `$mk_rec${groupId}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${innerUnits.join('\n')}\nreturn [${recVars.join(', ')}];\n}`
    );
    return `${factoryName}(${capArgs.join(', ')})`;
  }

  function compileClosedValueExpr(
    e: Expr,
    defIdx: number,
    allowSelfAndFlat: boolean = false
  ): { rhs: string; flatArity?: number } {
    const u = unwrapErased(e);
    if (u.tag === 'lam') {
      const nonRec = allowSelfAndFlat && !referencesGvarFrom(u.body, defIdx);
      const selfTarget: SelfTarget | undefined =
        allowSelfAndFlat && !nonRec ? { kind: 'gvar', defIdx, arity: u.params.length } : undefined;
      const unit = buildFunctionUnit(`$def${defIdx}`, u.params.length, u.body, [], {
        allowFlat: nonRec,
        selfTarget,
      });
      hoistedDecls.push(unit.code);
      return { rhs: unit.entryName, flatArity: unit.isFlat ? u.params.length : undefined };
    }
    if (u.tag === 'meth-val') {
      const unit = buildFunctionUnit(`$def_m${defIdx}`, u.params.length + 1, u.body, [], {
        allowFlat: allowSelfAndFlat && !referencesGvarFrom(u.body, defIdx),
      });
      hoistedDecls.push(unit.code);
      return { rhs: `$rt.mkMeth(${unit.entryName}, ${u.params.length})` };
    }
    if (u.tag === 'rec-lam') {
      const groupExpr = compileRecGroupFactory(u.sigs, u.bodies, []);
      return { rhs: `${groupExpr}[${u.idx}]` };
    }
    if (u.tag === 'adt-ctor' && u.args.length === 0) {
      return { rhs: `$singletons[${u.adtId}][${u.varIdx}]` };
    }
    if (u.tag === 'lit') {
      switch (u.lit.tag) {
        case 'nothing':
          return { rhs: '$NOTHING' };
        case 'bool':
          return { rhs: u.lit.val ? 'true' : 'false' };
        case 'str':
          return { rhs: escapeJsString(u.lit.val) };
        case 'num':
          return { rhs: internNumLit(u.lit.val) };
      }
    }
    const wrapperUnit = buildFunctionUnit(`$def_thunk${defIdx}`, 0, e, []);
    hoistedDecls.push(wrapperUnit.code);
    return { rhs: `${wrapperUnit.entryName}()` };
  }

  return {
    hoistedDecls,
    litInits,
    localFunGvars,
    buildFunctionUnit,
    compileClosedValueExpr,
  };
}

export function compileProgramToJS(program: CoreProgram, _opts?: CodegenOptions): string {
  const adts = program.adts;
  const knownFlatGvars = new Map<number, number>();
  const ctx = createCodegenContext(adts, knownFlatGvars);

  for (let i = 0; i < program.defs.length; i++) {
    const uDef = unwrapErased(program.defs[i].body);
    if (uDef.tag === 'lam') {
      ctx.localFunGvars.set(i, { fnName: `$def${i}`, arity: uDef.params.length });
    }
  }

  const adtMetaJson = adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({
      name: v.name,
      isSingleton: v.isSingleton,
      fields: v.fields.map((f) => f.name),
    })),
  }));

  const defAssigns: string[] = [];
  for (let i = 0; i < program.defs.length; i++) {
    const res = ctx.compileClosedValueExpr(program.defs[i].body, i, true);
    if (res.flatArity !== undefined) {
      knownFlatGvars.set(i, res.flatArity);
    }
    defAssigns.push(`$defs[${i}] = ${res.rhs};`);
    const dispName = cleanFnName(program.defs[i].name);
    if (dispName !== undefined) {
      defAssigns.push(`if (typeof $defs[${i}] === "function" && !$defs[${i}].$name) { $defs[${i}].$name = ${escapeJsString(dispName)}; }`);
    }
  }

  const mainUnit = ctx.buildFunctionUnit('$main', 0, program.main, []);

  const out: string[] = [];
  out.push('(function($rt) {');
  out.push('const $isP = $rt.isPromise;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  out.push('const $trace = $rt.trace;');
  out.push(`const $adts = ${JSON.stringify(adtMetaJson)};`);
  out.push('const $singletons = $rt.initAdtSingletons($adts);');
  if (ctx.litInits.length > 0) {
    out.push(ctx.litInits.join('\n'));
  }
  out.push(`const $defs = new Array(${program.defs.length});`);
  if (ctx.hoistedDecls.length > 0) {
    out.push(ctx.hoistedDecls.join('\n'));
  }
  out.push(mainUnit.code);
  if (defAssigns.length > 0) {
    out.push(defAssigns.join('\n'));
  }
  out.push(`return ${mainUnit.entryName};`);
  out.push('})');

  return out.join('\n');
}

export function compileModuleUnitToJS(
  unit: CoreModuleUnit,
  priorAdts: readonly AdtDecl[] = [],
  sharedFlatGvars?: Map<number, number>
): string {
  const allAdts = priorAdts.length > 0 ? [...priorAdts, ...unit.adts] : unit.adts;
  const knownFlatGvars = sharedFlatGvars ?? new Map<number, number>();
  const ctx = createCodegenContext(allAdts, knownFlatGvars);

  const unitAdtMetaJson = unit.adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({
      name: v.name,
      isSingleton: v.isSingleton,
      fields: v.fields.map((f) => f.name),
    })),
  }));

  if (unit.jsFfi !== undefined) {
    const out: string[] = [];
    out.push('(function($rt) {');
    out.push(`const $modAdts = ${JSON.stringify(unitAdtMetaJson)};`);
    out.push(`const $jsUri = ${JSON.stringify(unit.jsFfi.uri)};`);
    out.push(`const $jsSrc = ${JSON.stringify(unit.jsFfi.source)};`);
    out.push(`const $jsDeps = ${JSON.stringify(unit.jsFfi.deps)};`);
    out.push(`const $jsExports = ${JSON.stringify(unit.jsFfi.exports)};`);
    out.push('let $inited = false;');
    out.push('function $mod_entry() {');
    out.push('  if ($inited) return $rt.NOTHING;');
    out.push('  $inited = true;');
    out.push(`  $rt.registerAdts(${unit.baseAdts}, $modAdts);`);
    out.push('  return $rt.initJsFfiModule($jsUri, $jsSrc, $jsDeps, $jsExports);');
    out.push('}');
    out.push('return $mod_entry;');
    out.push('})');
    return out.join('\n');
  }

  const funAssigns: string[] = [];
  const valSlots: number[] = [];
  const valFnNames: string[] = [];
  let scanDefIdx = unit.baseDefs;
  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const defIdx = scanDefIdx++;
        const uBody = unwrapErased(d.body);
        if (uBody.tag === 'lam') {
          ctx.localFunGvars.set(defIdx, { fnName: `$def${defIdx}`, arity: uBody.params.length });
        }
      }
    } else {
      const defIdx = scanDefIdx++;
      const uInit = unwrapErased(decl.init);
      if (uInit.tag === 'lam' && !referencesGvarFrom(uInit.body, defIdx)) {
        ctx.localFunGvars.set(defIdx, { fnName: `$def${defIdx}`, arity: uInit.params.length });
      }
    }
  }
  let curDefIdx = unit.baseDefs;

  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const defIdx = curDefIdx++;
        const res = ctx.compileClosedValueExpr(d.body, defIdx, true);
        if (res.flatArity !== undefined) {
          knownFlatGvars.set(defIdx, res.flatArity);
        }
        funAssigns.push(`$defs[${defIdx}] = ${res.rhs};`);
        const dispName = cleanFnName(d.name);
        if (dispName !== undefined) {
          funAssigns.push(`if (typeof $defs[${defIdx}] === "function" && !$defs[${defIdx}].$name) { $defs[${defIdx}].$name = ${escapeJsString(dispName)}; }`);
        }
      }
    } else {
      const defIdx = curDefIdx++;
      const uInit = unwrapErased(decl.init);
      if (uInit.tag === 'lam' && !referencesGvarFrom(uInit.body, defIdx)) {
        const res = ctx.compileClosedValueExpr(decl.init, defIdx, true);
        if (res.flatArity !== undefined) {
          knownFlatGvars.set(defIdx, res.flatArity);
        }
        const dispName = cleanFnName(decl.name);
        if (dispName !== undefined) {
          ctx.hoistedDecls.push(
            `if (typeof ${res.rhs} === "function" && !${res.rhs}.$name) { ${res.rhs}.$name = ${escapeJsString(dispName)}; }`
          );
        }
        const valName = `$val_${defIdx}`;
        ctx.hoistedDecls.push(`function ${valName}() { return ${res.rhs}; }`);
        valSlots.push(defIdx);
        valFnNames.push(valName);
      } else {
        const unitFn = ctx.buildFunctionUnit(`$val_${defIdx}`, 0, decl.init, []);
        ctx.hoistedDecls.push(unitFn.code);
        valSlots.push(defIdx);
        valFnNames.push(unitFn.entryName);
      }
    }
  }

  let mainEntryName: string | undefined = undefined;
  if (unit.main !== undefined) {
    const mainUnit = ctx.buildFunctionUnit('$main', 0, unit.main, []);
    ctx.hoistedDecls.push(mainUnit.code);
    mainEntryName = mainUnit.entryName;
  }

  const out: string[] = [];
  out.push('(function($rt) {');
  out.push('const $isP = $rt.isPromise;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  out.push('const $trace = $rt.trace;');
  out.push('const $adts = $rt.adts;');
  out.push('const $singletons = $rt.singletons;');
  out.push('const $defs = $rt.g;');
  out.push(`const $modAdts = ${JSON.stringify(unitAdtMetaJson)};`);
  if (ctx.litInits.length > 0) {
    out.push(ctx.litInits.join('\n'));
  }
  if (ctx.hoistedDecls.length > 0) {
    out.push(ctx.hoistedDecls.join('\n'));
  }
  if (valFnNames.length > 0) {
    out.push(`const $valSlots = [${valSlots.join(', ')}];`);
    out.push(`const $valFns = [${valFnNames.join(', ')}];`);
  }
  out.push('let $inited = false;');
  out.push('function $mod_entry() {');
  out.push('  if (!$inited) {');
  out.push('    $inited = true;');
  out.push(`    $rt.registerAdts(${unit.baseAdts}, $modAdts);`);
  for (const fa of funAssigns) {
    out.push(`    ${fa}`);
  }
  out.push('  }');
  if (valFnNames.length > 0) {
    out.push(`  return $rt.runModInit($valSlots, $valFns, $defs, ${mainEntryName ?? 'null'});`);
  } else if (mainEntryName !== undefined) {
    out.push(`  return ${mainEntryName}();`);
  } else {
    out.push('  return $NOTHING;');
  }
  out.push('}');
  out.push('return $mod_entry;');
  out.push('})');

  return out.join('\n');
}

export function compileModuleDAGToJS(dag: CoreModuleDAG): {
  readonly jsModules: readonly string[];
  readonly leafJs: string;
} {
  const accAdts: AdtDecl[] = [];
  const accFlatGvars = new Map<number, number>();
  const jsModules: string[] = [];
  for (const m of dag.modules) {
    jsModules.push(compileModuleUnitToJS(m, accAdts, accFlatGvars));
    for (const a of m.adts) accAdts.push(a);
  }
  const leafJs = compileModuleUnitToJS(dag.leaf, accAdts, accFlatGvars);
  return { jsModules, leafJs };
}

export function compileStandaloneDAGBundleJs(jsModules: readonly string[], leafJs: string): string {
  if (jsModules.length === 0) {
    return leafJs;
  }
  const parts: string[] = [];
  parts.push('(function($rt) {');
  parts.push('const $steps = [');
  for (const jm of jsModules) {
    parts.push(`(${jm})($rt),`);
  }
  parts.push(`(${leafJs})($rt)`);
  parts.push('];');
  parts.push('return function $dag_entry() { return $rt.runSteps($steps); };');
  parts.push('})');
  return parts.join('\n');
}

export function compileProgramFactory(jsCode: string): (rt: any) => any {
  return new Function('return ' + jsCode)();
}

export function instantiateProgram(jsCode: string, rt: any): any {
  const factory = compileProgramFactory(jsCode);
  return factory(rt);
}
