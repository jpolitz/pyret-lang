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
  readonly noGas?: boolean;
}

export interface JsUnitLinkMeta {
  readonly defaultUri: string;
  readonly baseDefs: number;
  readonly numDefs: number;
  readonly baseAdts: number;
  readonly numAdts: number;
  readonly importGvars: readonly number[];
  readonly importAdts: readonly number[];
}

export interface CompiledJsModuleUnit {
  readonly code: string;
  readonly meta: JsUnitLinkMeta;
}

export interface JsModuleLinkInput {
  readonly uri?: string;
  readonly imps?: readonly (readonly [any[], number])[];
  readonly impAdts?: readonly number[];
  readonly cal?: [any];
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
  | { readonly tag: 'loc'; readonly locExpr: string }
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string; readonly pure?: boolean; readonly flatCallLoc?: string }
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

function locExprToSpanIdx(locExpr: string): number {
  return locExpr === '$L' ? 0 : Number(locExpr.slice(3));
}

function extractInlineSpanIndices(code: string): number[] {
  const out: number[] = [];
  const re = /\$L(?:\+(\d+))?\b/g;
  let m: RegExpExecArray | null;
  while ((m = re.exec(code)) !== null) {
    const idx = m[1] !== undefined ? Number(m[1]) : 0;
    if (!out.includes(idx)) out.push(idx);
  }
  return out;
}

function tagStmtLineWithSpans(line: string, primarySpan: number | undefined, fallbackActiveSpan: number | undefined): string {
  const inlineSpans = extractInlineSpanIndices(line);
  if (primarySpan !== undefined) {
    if (!inlineSpans.includes(primarySpan)) inlineSpans.unshift(primarySpan);
    return `\0@${inlineSpans.join(',')}\0${line}`;
  }
  if (inlineSpans.length > 0) {
    return `\0@${inlineSpans.join(',')}\0${line}`;
  }
  if (fallbackActiveSpan !== undefined) {
    return `\0@${fallbackActiveSpan}\0${line}`;
  }
  return line;
}

const REG_LOCS_PLACEHOLDER = '__REG_LOCS_CALIBRATION__';

function finalizeCodeWithLineMap(rawCode: string): string {
  const lines = rawCode.split('\n');
  let anchorLine = 0;
  let anchorIdx = -1;
  const mapEntries: string[] = [];
  for (let i = 0; i < lines.length; i++) {
    let ln = lines[i];
    if (ln.startsWith('\0@')) {
      const end = ln.indexOf('\0', 2);
      if (end > 2) {
        const spans = ln.slice(2, end);
        ln = ln.slice(end + 1);
        lines[i] = ln;
        mapEntries.push(`${i + 1}:${spans}`);
      }
    }
    if (anchorIdx < 0 && ln.includes(REG_LOCS_PLACEHOLDER)) {
      anchorIdx = i;
      anchorLine = i + 1;
    }
  }
  if (anchorIdx >= 0) {
    lines[anchorIdx] = lines[anchorIdx].replace(
      REG_LOCS_PLACEHOLDER,
      `${anchorLine}, ${lines.length}, ${escapeJsString(mapEntries.join(';'))}, $cal`
    );
  }
  return lines.join('\n');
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
  initTailPos: boolean = false,
  selfBvarFromEnd?: number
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
          e.args.length === selfTarget.arity &&
          ((selfTarget.kind === 'gvar' && uFn.tag === 'gvar' && uFn.idx === selfTarget.defIdx) ||
            (selfTarget.kind === 'self-bvar' &&
              uFn.tag === 'bvar' &&
              selfBvarFromEnd !== undefined &&
              uFn.idx === envFlat.length - selfBvarFromEnd))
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

function wrapSlowLoc(locExpr: string | undefined, callCode: string): string {
  return locExpr !== undefined ? `($rt.curLoc = ${locExpr}, ${callCode})` : callCode;
}

const LAZY_LOC_NUM_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'num-add',
  'num-sub',
  'num-mul',
  'num-equal',
]);

function renderGroundTagTest(
  g: GroundTag,
  atom: string,
  resolveAdtId: (adtId: number) => string = String
): string {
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
      return `$rt.isAdt(${atom}, ${resolveAdtId(g.adtId)})`;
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
    case 'num-equal': {
      const slow = wrapSlowLoc(locStr, `$rt.numEqual(${a}, ${b})`);
      if (isSmallIntAtom(b)) return `(typeof ${a} === "number" ? ${a} === ${b} : ${slow})`;
      if (isSmallIntAtom(a)) return `(typeof ${b} === "number" ? ${a} === ${b} : ${slow})`;
      return `(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} === ${b} : ${slow})`;
    }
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

type DecodedLiveOp =
  | { readonly tag: 'nop' }
  | { readonly tag: 'assign'; readonly def: number; readonly uses: readonly number[] }
  | { readonly tag: 'use'; readonly uses: readonly number[] }
  | { readonly tag: 'letrec'; readonly defs: readonly number[]; readonly uses: readonly number[] }
  | { readonly tag: 'call'; readonly def: number; readonly uses: readonly number[]; readonly resumePc: number }
  | { readonly tag: 'tail'; readonly uses: readonly number[] }
  | { readonly tag: 'branch'; readonly uses: readonly number[]; readonly thenPc: number; readonly elsePc: number }
  | { readonly tag: 'switch'; readonly uses: readonly number[]; readonly pcs: readonly number[] }
  | { readonly tag: 'jump'; readonly pc: number }
  | { readonly tag: 'if'; readonly uses: readonly number[]; readonly thenOps: readonly DecodedLiveOp[]; readonly elseOps: readonly DecodedLiveOp[] }
  | { readonly tag: 'cases'; readonly uses: readonly number[]; readonly branchOps: readonly (readonly DecodedLiveOp[])[] }
  | { readonly tag: 'exit'; readonly uses: readonly number[] };

function computeResumeSavedLocals(
  blocks: readonly (readonly Stmt[])[],
  localCount: number,
  paramCount: number
): Map<number, readonly string[]> {
  const out = new Map<number, readonly string[]>();
  if (localCount === 0 || blocks.length <= 1) return out;

  function parseLocalIdx(sym: string): number {
    if (sym.length < 2 || sym.charCodeAt(0) !== 108) return -1;
    let acc = 0;
    for (let i = 1; i < sym.length; i++) {
      const c = sym.charCodeAt(i);
      if (c < 48 || c > 57) return -1;
      acc = acc * 10 + (c - 48);
    }
    return acc >= 0 && acc < localCount ? acc : -1;
  }

  function extractUses(jsText: string): number[] {
    const cleaned = jsText.indexOf('"') >= 0 ? jsText.replace(/"(?:\\.|[^"\\])*"/g, '""') : jsText;
    const re = /\bl(\d+)\b/g;
    const res: number[] = [];
    let m: RegExpExecArray | null;
    while ((m = re.exec(cleaned)) !== null) {
      const idx = Number(m[1]);
      if (idx >= 0 && idx < localCount && !res.includes(idx)) {
        res.push(idx);
      }
    }
    return res;
  }

  function decodeStmts(stmts: readonly Stmt[]): DecodedLiveOp[] {
    return stmts.map((s): DecodedLiveOp => {
      switch (s.tag) {
        case 'loc':
          return { tag: 'nop' };
        case 'assign':
          return { tag: 'assign', def: parseLocalIdx(s.lhs), uses: extractUses(s.rhs) };
        case 'expr':
          return { tag: 'use', uses: extractUses(s.code) };
        case 'letrec-init':
          return {
            tag: 'letrec',
            defs: s.slots.map(parseLocalIdx).filter((x) => x >= 0),
            uses: extractUses(s.factoryCall),
          };
        case 'call':
          return {
            tag: 'call',
            def: parseLocalIdx(s.lhs),
            uses: extractUses(s.callExpr),
            resumePc: s.resumePc,
          };
        case 'tail-self-call': {
          const uses: number[] = [];
          for (const tv of s.tmpVars) {
            for (const u of extractUses(tv)) {
              if (!uses.includes(u)) uses.push(u);
            }
          }
          return { tag: 'tail', uses };
        }
        case 'branch':
          return { tag: 'branch', uses: extractUses(s.cond), thenPc: s.thenPc, elsePc: s.elsePc };
        case 'cases-switch':
          return {
            tag: 'switch',
            uses: extractUses(s.scrutVar),
            pcs: [...s.cases.map((c) => c.pc), s.defaultPc],
          };
        case 'jump':
          return { tag: 'jump', pc: s.pc };
        case 'inline-if':
          return {
            tag: 'if',
            uses: extractUses(s.cond),
            thenOps: decodeStmts(s.thenStmts),
            elseOps: decodeStmts(s.elseStmts),
          };
        case 'inline-cases':
          return {
            tag: 'cases',
            uses: extractUses(s.scrutVar),
            branchOps: [...s.cases.map((c) => decodeStmts(c.stmts)), decodeStmts(s.defaultStmts)],
          };
        case 'raise':
          return { tag: 'exit', uses: extractUses(s.valAtom) };
        case 'ret':
          return { tag: 'exit', uses: extractUses(s.expr) };
      }
    });
  }

  const words = (localCount + 31) >>> 5;
  const setBit = (bits: Uint32Array, idx: number): void => {
    bits[idx >>> 5] |= 1 << (idx & 31);
  };
  const clearBit = (bits: Uint32Array, idx: number): void => {
    bits[idx >>> 5] &= ~(1 << (idx & 31));
  };
  const addIdxs = (bits: Uint32Array, idxs: readonly number[]): void => {
    for (let i = 0; i < idxs.length; i++) {
      const idx = idxs[i];
      bits[idx >>> 5] |= 1 << (idx & 31);
    }
  };
  const orInto = (dst: Uint32Array, src: Uint32Array): void => {
    for (let w = 0; w < words; w++) {
      dst[w] |= src[w];
    }
  };

  const decodedBlocks = blocks.map(decodeStmts);
  const liveIn: Uint32Array[] = blocks.map(() => new Uint32Array(words));
  const emptyBits = new Uint32Array(words);

  function evalBackward(ops: readonly DecodedLiveOp[], liveAfter: Uint32Array): Uint32Array {
    let live: Uint32Array = new Uint32Array(liveAfter);
    for (let i = ops.length - 1; i >= 0; i--) {
      const op = ops[i];
      switch (op.tag) {
        case 'nop':
          break;
        case 'assign':
          if (op.def >= 0) clearBit(live, op.def);
          addIdxs(live, op.uses);
          break;
        case 'use':
          addIdxs(live, op.uses);
          break;
        case 'letrec':
          for (let j = 0; j < op.defs.length; j++) clearBit(live, op.defs[j]);
          addIdxs(live, op.uses);
          break;
        case 'call':
          live = new Uint32Array(liveIn[op.resumePc]);
          if (op.def >= 0) clearBit(live, op.def);
          addIdxs(live, op.uses);
          break;
        case 'tail':
          live = new Uint32Array(liveIn[0]);
          for (let p = 0; p < paramCount; p++) clearBit(live, p);
          addIdxs(live, op.uses);
          break;
        case 'branch':
          live = new Uint32Array(words);
          orInto(live, liveIn[op.thenPc]);
          orInto(live, liveIn[op.elsePc]);
          addIdxs(live, op.uses);
          break;
        case 'switch':
          live = new Uint32Array(words);
          for (let j = 0; j < op.pcs.length; j++) orInto(live, liveIn[op.pcs[j]]);
          addIdxs(live, op.uses);
          break;
        case 'jump':
          live = new Uint32Array(liveIn[op.pc]);
          break;
        case 'if': {
          const tLive = evalBackward(op.thenOps, live);
          const eLive = evalBackward(op.elseOps, live);
          orInto(tLive, eLive);
          addIdxs(tLive, op.uses);
          live = tLive;
          break;
        }
        case 'cases': {
          const acc = new Uint32Array(words);
          for (let j = 0; j < op.branchOps.length; j++) {
            orInto(acc, evalBackward(op.branchOps[j], live));
          }
          addIdxs(acc, op.uses);
          live = acc;
          break;
        }
        case 'exit':
          live = new Uint32Array(words);
          addIdxs(live, op.uses);
          break;
      }
    }
    return live;
  }

  let changed = true;
  while (changed) {
    changed = false;
    for (let b = blocks.length - 1; b >= 0; b--) {
      const next = evalBackward(decodedBlocks[b], emptyBits);
      const dst = liveIn[b];
      let diff = 0;
      for (let w = 0; w < words; w++) {
        diff |= dst[w] ^ next[w];
        dst[w] = next[w];
      }
      if (diff !== 0) changed = true;
    }
  }

  for (let b = 0; b < decodedBlocks.length; b++) {
    for (const op of decodedBlocks[b]) {
      if (op.tag === 'call') {
        const bits = new Uint32Array(liveIn[op.resumePc]);
        if (op.def >= 0) clearBit(bits, op.def);
        const vars: string[] = [];
        for (let idx = 0; idx < localCount; idx++) {
          if ((bits[idx >>> 5] & (1 << (idx & 31))) !== 0) {
            vars.push(`l${idx}`);
          }
        }
        out.set(op.resumePc, vars);
      }
    }
  }
  return out;
}

const LOCAL_SCAN_RE = /"(?:\\.|[^"\\])*"|\.[A-Za-z_$][A-Za-z0-9_$]*|\bl(\d+)\b/g;

function hasBalancedClosingParenAtEnd(s: string, openIdx: number): boolean {
  if (openIdx < 0 || openIdx >= s.length || s.charCodeAt(openIdx) !== 40 || s.charCodeAt(s.length - 1) !== 41) {
    return false;
  }
  let depth = 0;
  let inStr = false;
  for (let i = openIdx; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (inStr) {
      if (c === 92) {
        i++;
      } else if (c === 34) {
        inStr = false;
      }
      continue;
    }
    if (c === 34) {
      inStr = true;
    } else if (c === 40) {
      depth++;
    } else if (c === 41) {
      depth--;
      if (depth === 0 && i < s.length - 1) return false;
    }
  }
  return depth === 0;
}

function isAtomicJsExpr(s: string): boolean {
  if (/^[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*|\[\d+\])*$/.test(s)) return true;
  if (/^\d+$/.test(s)) return true;
  if (s.length >= 2 && s.charCodeAt(0) === 34 && s.charCodeAt(s.length - 1) === 34) {
    return /^"(?:\\.|[^"\\])*"$/.test(s);
  }
  if (hasBalancedClosingParenAtEnd(s, 0)) return true;
  const callPrefix = /^[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*|\[\d+\]|\["[A-Za-z0-9_-]+"\])*\(/.exec(s);
  if (callPrefix !== null && hasBalancedClosingParenAtEnd(s, callPrefix[0].length - 1)) {
    return true;
  }
  return false;
}

function wrapInlineRhs(s: string): string {
  return isAtomicJsExpr(s) ? s : `(${s})`;
}

function optimizeFunctionBlocks(
  blocks: Stmt[][],
  localCount: number,
  paramCount: number,
  isFlat: boolean
): string[] {
  function parseLocalIdx(sym: string): number {
    if (sym.length < 2 || sym.charCodeAt(0) !== 108) return -1;
    let acc = 0;
    for (let i = 1; i < sym.length; i++) {
      const c = sym.charCodeAt(i);
      if (c < 48 || c > 57) return -1;
      acc = acc * 10 + (c - 48);
    }
    return acc >= 0 && acc < localCount ? acc : -1;
  }

  function forEachLocalUse(jsText: string, fn: (idx: number) => void): void {
    if (jsText.indexOf('l') < 0) return;
    LOCAL_SCAN_RE.lastIndex = 0;
    let m: RegExpExecArray | null;
    while ((m = LOCAL_SCAN_RE.exec(jsText)) !== null) {
      if (m[1] !== undefined) {
        const idx = Number(m[1]);
        if (idx >= 0 && idx < localCount) fn(idx);
      }
    }
  }

  function countVarInJs(jsText: string, targetIdx: number): number {
    let cnt = 0;
    forEachLocalUse(jsText, (idx) => {
      if (idx === targetIdx) cnt++;
    });
    return cnt;
  }

  function replaceVarInJs(targetExpr: string, varName: string, rawRhs: string): string {
    if (targetExpr === varName) return rawRhs;
    const wrapped = wrapInlineRhs(rawRhs);
    return targetExpr.replace(LOCAL_SCAN_RE, (m, g1) => (g1 !== undefined && m === varName ? wrapped : m));
  }

  const defCounts = new Int32Array(localCount);
  const useCounts = new Int32Array(localCount);
  for (let p = 0; p < paramCount; p++) {
    defCounts[p] = 1;
  }

  function countStmtList(stmts: readonly Stmt[]): void {
    for (const s of stmts) {
      switch (s.tag) {
        case 'loc':
        case 'jump':
          break;
        case 'assign': {
          const d = parseLocalIdx(s.lhs);
          if (d >= 0) defCounts[d]++;
          forEachLocalUse(s.rhs, (u) => {
            useCounts[u]++;
          });
          break;
        }
        case 'expr':
          forEachLocalUse(s.code, (u) => {
            useCounts[u]++;
          });
          break;
        case 'letrec-init':
          for (const sl of s.slots) {
            const d = parseLocalIdx(sl);
            if (d >= 0) defCounts[d]++;
          }
          forEachLocalUse(s.factoryCall, (u) => {
            useCounts[u]++;
          });
          break;
        case 'call': {
          const d = parseLocalIdx(s.lhs);
          if (d >= 0) defCounts[d]++;
          forEachLocalUse(s.callExpr, (u) => {
            useCounts[u]++;
          });
          break;
        }
        case 'tail-self-call':
          for (let p = 0; p < paramCount; p++) defCounts[p]++;
          for (const tv of s.tmpVars) {
            forEachLocalUse(tv, (u) => {
              useCounts[u]++;
            });
          }
          break;
        case 'branch':
          forEachLocalUse(s.cond, (u) => {
            useCounts[u]++;
          });
          break;
        case 'cases-switch':
          forEachLocalUse(s.scrutVar, (u) => {
            useCounts[u]++;
          });
          break;
        case 'inline-if':
          forEachLocalUse(s.cond, (u) => {
            useCounts[u]++;
          });
          countStmtList(s.thenStmts);
          countStmtList(s.elseStmts);
          break;
        case 'inline-cases':
          forEachLocalUse(s.scrutVar, (u) => {
            useCounts[u]++;
          });
          for (const c of s.cases) countStmtList(c.stmts);
          countStmtList(s.defaultStmts);
          break;
        case 'raise':
          forEachLocalUse(s.valAtom, (u) => {
            useCounts[u]++;
          });
          break;
        case 'ret':
          forEachLocalUse(s.expr, (u) => {
            useCounts[u]++;
          });
          break;
      }
    }
  }

  for (const blk of blocks) {
    countStmtList(blk);
  }

  function pruneDeadPureList(stmts: readonly Stmt[]): { list: Stmt[]; changed: boolean } {
    let changed = false;
    const rev: Stmt[] = [];
    for (let i = stmts.length - 1; i >= 0; i--) {
      const s = stmts[i];
      if (s.tag === 'inline-if') {
        const eRes = pruneDeadPureList(s.elseStmts);
        const tRes = pruneDeadPureList(s.thenStmts);
        if (tRes.changed || eRes.changed) {
          changed = true;
          rev.push({ tag: 'inline-if', cond: s.cond, thenStmts: tRes.list, elseStmts: eRes.list });
        } else {
          rev.push(s);
        }
        continue;
      }
      if (s.tag === 'inline-cases') {
        const dRes = pruneDeadPureList(s.defaultStmts);
        let cChanged = dRes.changed;
        const nextCases: { varIdx: number; stmts: Stmt[] }[] = new Array(s.cases.length);
        for (let ci = s.cases.length - 1; ci >= 0; ci--) {
          const brRes = pruneDeadPureList(s.cases[ci].stmts);
          if (brRes.changed) cChanged = true;
          nextCases[ci] = { varIdx: s.cases[ci].varIdx, stmts: brRes.list };
        }
        if (cChanged) {
          changed = true;
          rev.push({ tag: 'inline-cases', scrutVar: s.scrutVar, cases: nextCases, defaultStmts: dRes.list });
        } else {
          rev.push(s);
        }
        continue;
      }
      if (s.tag === 'assign' && s.pure) {
        const d = parseLocalIdx(s.lhs);
        if (d >= paramCount && defCounts[d] === 1 && useCounts[d] === 0) {
          defCounts[d] = 0;
          forEachLocalUse(s.rhs, (u) => {
            useCounts[u]--;
          });
          changed = true;
          continue;
        }
      }
      rev.push(s);
    }
    rev.reverse();
    return { list: rev, changed };
  }

  let prunedAny = true;
  let pruneRounds = 0;
  while (prunedAny && pruneRounds < 4) {
    prunedAny = false;
    pruneRounds++;
    for (let b = blocks.length - 1; b >= 0; b--) {
      const res = pruneDeadPureList(blocks[b]);
      if (res.changed) {
        blocks[b] = res.list;
        prunedAny = true;
      }
    }
  }

  function allRefsSingleDef(jsText: string, allowParamFromPi: number): boolean {
    let ok = true;
    forEachLocalUse(jsText, (u) => {
      if (!ok) return;
      if (allowParamFromPi >= 0 && u < paramCount) {
        if (u < allowParamFromPi) ok = false;
      } else if (defCounts[u] > 1) {
        ok = false;
      }
    });
    return ok;
  }

  function isZeroCostAtomCopy(rhs: string): boolean {
    return /^(?:l\d+|\$NOTHING|true|false|\d+)$/.test(rhs);
  }

  function inlineStmtList(stmts: readonly Stmt[]): Stmt[] {
    const out: Stmt[] = [];
    let windowStart = 0;
    let activeLoc: string | undefined = undefined;

    const tryInlineWindowIntoExpr = (headExpr: string): string => {
      if (headExpr.length > 320 || headExpr.indexOf('l') < 0) return headExpr;
      let curExpr = headExpr;
      const minP = Math.max(windowStart, out.length - 12);
      for (let p = out.length - 1; p >= minP; p--) {
        const st = out[p];
        if (st.tag !== 'assign' || !st.pure) continue;
        if (p < out.length - 1 && (st.rhs.includes('$defs[') || st.rhs.includes('$imp'))) continue;
        const pk = parseLocalIdx(st.lhs);
        if (pk < paramCount || defCounts[pk] !== 1) continue;
        const totalUses = useCounts[pk];
        if (totalUses <= 0) continue;
        const isCopy = isZeroCostAtomCopy(st.rhs);
        if (totalUses > 1 && !isCopy) continue;
        if (!isCopy && (st.rhs.length > 140 || curExpr.length + st.rhs.length > 240)) continue;
        if (!allRefsSingleDef(st.rhs, -1)) continue;
        const occHere = countVarInJs(curExpr, pk);
        if (occHere !== totalUses) continue;
        curExpr = replaceVarInJs(curExpr, st.lhs, st.rhs);
        out.splice(p, 1);
        defCounts[pk] = 0;
        useCounts[pk] = 0;
        if (curExpr.length > 320 || curExpr.indexOf('l') < 0) break;
      }
      return curExpr;
    };

    for (let idx = 0; idx < stmts.length; idx++) {
      let cur: Stmt = stmts[idx];

      if (cur.tag === 'inline-if') {
        const tList = inlineStmtList(cur.thenStmts);
        const eList = inlineStmtList(cur.elseStmts);
        if (
          tList.length === 1 &&
          eList.length === 1 &&
          tList[0].tag === 'assign' &&
          eList[0].tag === 'assign' &&
          !tList[0].flatCallLoc &&
          !eList[0].flatCallLoc &&
          tList[0].lhs === eList[0].lhs &&
          tList[0].rhs.length + eList[0].rhs.length + cur.cond.length <= 160
        ) {
          const tA = tList[0];
          const eA = eList[0];
          const lhsIdx = parseLocalIdx(tA.lhs);
          if (lhsIdx >= 0) defCounts[lhsIdx]--;
          cur = {
            tag: 'assign',
            lhs: tA.lhs,
            rhs: `(${cur.cond} ? ${wrapInlineRhs(tA.rhs)} : ${wrapInlineRhs(eA.rhs)})`,
            pure: Boolean(tA.pure && eA.pure),
          };
        } else {
          cur = { tag: 'inline-if', cond: cur.cond, thenStmts: tList, elseStmts: eList };
        }
      } else if (cur.tag === 'inline-cases') {
        const nextCases = cur.cases.map((c) => ({ varIdx: c.varIdx, stmts: inlineStmtList(c.stmts) }));
        const nextDef = inlineStmtList(cur.defaultStmts);
        cur = { tag: 'inline-cases', scrutVar: cur.scrutVar, cases: nextCases, defaultStmts: nextDef };
      }

      if (cur.tag === 'loc') {
        if (out.length > 0 && out[out.length - 1].tag === 'loc') {
          out.pop();
        }
        if (activeLoc === cur.locExpr) {
          continue;
        }
        out.push(cur);
        activeLoc = cur.locExpr;
        continue;
      }

      if (
        out.length > 0 &&
        out[out.length - 1].tag === 'loc' &&
        ((cur.tag === 'call' && cur.callLoc !== undefined) ||
          (cur.tag === 'assign' && cur.flatCallLoc !== undefined) ||
          (cur.tag === 'raise' && cur.raiseLoc !== undefined))
      ) {
        out.pop();
      }

      if (out.length > 0) {
        const prev = out[out.length - 1];
        if (prev.tag === 'assign') {
          const pk = parseLocalIdx(prev.lhs);
          if (pk >= paramCount && defCounts[pk] === 1 && useCounts[pk] === 1 && prev.rhs.length <= 180) {
            if (cur.tag === 'assign' && cur.rhs === prev.lhs && !cur.flatCallLoc) {
              out.pop();
              defCounts[pk] = 0;
              useCounts[pk] = 0;
              cur = {
                tag: 'assign',
                lhs: cur.lhs,
                rhs: prev.rhs,
                pure: Boolean(cur.pure && prev.pure),
                flatCallLoc: prev.flatCallLoc,
              };
            } else if (cur.tag === 'ret' && cur.expr === prev.lhs && (isFlat || Boolean(prev.pure)) && !prev.flatCallLoc) {
              out.pop();
              defCounts[pk] = 0;
              useCounts[pk] = 0;
              cur = { tag: 'ret', expr: prev.rhs };
            } else if (cur.tag === 'inline-if' && cur.cond === prev.lhs && !prev.flatCallLoc) {
              out.pop();
              defCounts[pk] = 0;
              useCounts[pk] = 0;
              cur = { tag: 'inline-if', cond: prev.rhs, thenStmts: cur.thenStmts, elseStmts: cur.elseStmts };
            } else if (cur.tag === 'branch' && cur.cond === prev.lhs && !prev.flatCallLoc) {
              out.pop();
              defCounts[pk] = 0;
              useCounts[pk] = 0;
              cur = { tag: 'branch', cond: prev.rhs, thenPc: cur.thenPc, elsePc: cur.elsePc, joinPc: cur.joinPc };
            }
          }
        }
      }

      switch (cur.tag) {
        case 'assign': {
          const nextRhs = tryInlineWindowIntoExpr(cur.rhs);
          if (nextRhs !== cur.rhs) {
            cur = { tag: 'assign', lhs: cur.lhs, rhs: nextRhs, pure: cur.pure, flatCallLoc: cur.flatCallLoc };
          }
          break;
        }
        case 'expr': {
          const nextCode = tryInlineWindowIntoExpr(cur.code);
          if (nextCode !== cur.code) {
            cur = { tag: 'expr', code: nextCode };
          }
          break;
        }
        case 'letrec-init': {
          const nextCall = tryInlineWindowIntoExpr(cur.factoryCall);
          if (nextCall !== cur.factoryCall) {
            cur = { tag: 'letrec-init', slots: cur.slots, factoryCall: nextCall };
          }
          break;
        }
        case 'call': {
          const nextCall = tryInlineWindowIntoExpr(cur.callExpr);
          if (nextCall !== cur.callExpr) {
            cur = {
              tag: 'call',
              lhs: cur.lhs,
              callExpr: nextCall,
              resumePc: cur.resumePc,
              callLoc: cur.callLoc,
            };
          }
          break;
        }
        case 'tail-self-call': {
          let nextTmp: string[] | null = null;
          const minP = Math.max(windowStart, out.length - 16);
          for (let p = out.length - 1; p >= minP; p--) {
            const st = out[p];
            if (st.tag !== 'assign' || !st.pure) continue;
            if (p < out.length - 1 && (st.rhs.includes('$defs[') || st.rhs.includes('$imp'))) continue;
            const pk = parseLocalIdx(st.lhs);
            if (pk < paramCount || defCounts[pk] !== 1 || useCounts[pk] !== 1 || st.rhs.length > 140) continue;
            const curArr = nextTmp ?? cur.tmpVars;
            let hitPi = -1;
            for (let pi = 0; pi < curArr.length; pi++) {
              if (countVarInJs(curArr[pi], pk) === 1) {
                hitPi = pi;
                break;
              }
            }
            if (hitPi < 0) continue;
            if (curArr[hitPi].length + st.rhs.length > 220) continue;
            if (!allRefsSingleDef(st.rhs, hitPi)) continue;
            if (nextTmp === null) nextTmp = [...cur.tmpVars];
            nextTmp[hitPi] = replaceVarInJs(nextTmp[hitPi], st.lhs, st.rhs);
            out.splice(p, 1);
            defCounts[pk] = 0;
            useCounts[pk] = 0;
          }
          if (nextTmp !== null) {
            cur = { tag: 'tail-self-call', tmpVars: nextTmp, callLoc: cur.callLoc };
          }
          break;
        }
        case 'branch': {
          const nextCond = tryInlineWindowIntoExpr(cur.cond);
          if (nextCond !== cur.cond) {
            cur = { tag: 'branch', cond: nextCond, thenPc: cur.thenPc, elsePc: cur.elsePc, joinPc: cur.joinPc };
          }
          break;
        }
        case 'cases-switch': {
          const nextScrut = tryInlineWindowIntoExpr(cur.scrutVar);
          if (nextScrut !== cur.scrutVar) {
            cur = {
              tag: 'cases-switch',
              scrutVar: nextScrut,
              cases: cur.cases,
              defaultPc: cur.defaultPc,
              joinPc: cur.joinPc,
            };
          }
          break;
        }
        case 'inline-if': {
          const nextCond = tryInlineWindowIntoExpr(cur.cond);
          if (nextCond !== cur.cond) {
            cur = { tag: 'inline-if', cond: nextCond, thenStmts: cur.thenStmts, elseStmts: cur.elseStmts };
          }
          break;
        }
        case 'inline-cases': {
          const nextScrut = tryInlineWindowIntoExpr(cur.scrutVar);
          if (nextScrut !== cur.scrutVar) {
            cur = {
              tag: 'inline-cases',
              scrutVar: nextScrut,
              cases: cur.cases,
              defaultStmts: cur.defaultStmts,
            };
          }
          break;
        }
        case 'raise': {
          const nextVal = tryInlineWindowIntoExpr(cur.valAtom);
          if (nextVal !== cur.valAtom) {
            cur = { tag: 'raise', valAtom: nextVal, raiseLoc: cur.raiseLoc };
          }
          break;
        }
        case 'ret': {
          const nextExpr = tryInlineWindowIntoExpr(cur.expr);
          if (nextExpr !== cur.expr) {
            cur = { tag: 'ret', expr: nextExpr };
          }
          break;
        }
        case 'jump':
          break;
      }

      out.push(cur);
      if (cur.tag === 'assign') {
        if (!cur.pure) {
          activeLoc = undefined;
        }
      } else {
        activeLoc = undefined;
        windowStart = out.length;
      }
    }

    return out;
  }

  for (let b = 0; b < blocks.length; b++) {
    blocks[b] = inlineStmtList(blocks[b]);
  }

  const liveExtraLocals: string[] = [];
  for (let i = paramCount; i < localCount; i++) {
    if (defCounts[i] > 0 || useCounts[i] > 0) {
      liveExtraLocals.push(`l${i}`);
    }
  }
  return liveExtraLocals;
}

interface RelocatableUnitContext {
  readonly ownUri: string;
  readonly baseDefs: number;
  readonly baseAdts: number;
  readonly importGvars: number[];
  readonly importGvarMap: Map<number, number>;
  readonly importAdts: number[];
  readonly importAdtMap: Map<number, number>;
  usesOwnAdtBase: boolean;
  usesAdtsTable: boolean;
  usesSingletons: boolean;
}

function createCodegenContext(
  adts: readonly AdtDecl[],
  knownFlatGvars: Map<number, number>,
  cgOpts?: CodegenOptions,
  relocCtx?: RelocatableUnitContext
) {
  const noGas = Boolean(cgOpts?.noGas);
  const hoistedDecls: string[] = [];
  const litInits: string[] = [];
  const litMap = new Map<string, string>();
  const localFunGvars = new Map<number, { readonly fnName: string; readonly arity: number }>();
  const locFiles: string[] = [];
  const locFileMap = new Map<string, number>();
  if (relocCtx !== undefined) {
    locFiles.push('$__OWN_URI__');
    locFileMap.set(relocCtx.ownUri, 0);
  }
  const locSpans: string[] = [];
  const locSpanMap = new Map<string, number>();
  let nextFnId = 0;
  let nextLitId = 0;

  function resolveGvarSlotExpr(gvarIdx: number): string {
    if (!relocCtx) return `$defs[${gvarIdx}]`;
    if (gvarIdx >= relocCtx.baseDefs) {
      return `$defs[${gvarIdx - relocCtx.baseDefs}]`;
    }
    let impIdx = relocCtx.importGvarMap.get(gvarIdx);
    if (impIdx === undefined) {
      impIdx = relocCtx.importGvars.length;
      relocCtx.importGvars.push(gvarIdx);
      relocCtx.importGvarMap.set(gvarIdx, impIdx);
    }
    return `$imp${impIdx}`;
  }

  function resolveAdtIdExpr(adtId: number): string {
    if (!relocCtx) return String(adtId);
    if (adtId >= relocCtx.baseAdts) {
      relocCtx.usesOwnAdtBase = true;
      const off = adtId - relocCtx.baseAdts;
      return off === 0 ? '$adtBase' : `($adtBase + ${off})`;
    }
    let impIdx = relocCtx.importAdtMap.get(adtId);
    if (impIdx === undefined) {
      impIdx = relocCtx.importAdts.length;
      relocCtx.importAdts.push(adtId);
      relocCtx.importAdtMap.set(adtId, impIdx);
    }
    return `$impAdt${impIdx}`;
  }

  function internLoc(loc?: Expr['loc']): string | undefined {
    if (!loc || loc.$name !== 'srcloc') return undefined;
    let fIdx = locFileMap.get(loc.source);
    if (fIdx === undefined) {
      fIdx = locFiles.length;
      locFiles.push(loc.source);
      locFileMap.set(loc.source, fIdx);
    }
    const span = `${fIdx === 0 ? '' : fIdx + '@'}${loc.startLine}:${loc.startColumn}-${loc.endLine}:${loc.endColumn}`;
    let sIdx = locSpanMap.get(span);
    if (sIdx === undefined) {
      sIdx = locSpans.length;
      locSpans.push(span);
      locSpanMap.set(span, sIdx);
    }
    return sIdx === 0 ? '$L' : `$L+${sIdx}`;
  }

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
    const selfBvarFromEnd = selfTarget?.kind === 'self-bvar' ? baseEnv.length : undefined;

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
        const le = internLoc(loc);
        if (le !== undefined) {
          push({ tag: 'loc', locExpr: le });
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
          return resolveGvarSlotExpr(e.idx);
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
          push({ tag: 'assign', lhs: slot, rhs: factoryRes.expr, pure: true });
          return slot;
        }
        case 'meth-val': {
          const factoryExpr = compileMethFactory(e.params.length, e.body, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: factoryExpr, pure: true });
          return slot;
        }
        case 'rec-lam': {
          const groupRes = compileRecGroupFactory(e.sigs, e.bodies, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${groupRes.expr}[${e.idx}]`, pure: true });
          return slot;
        }
        case 'letrec': {
          const k = e.sigs.length;
          const groupRes = compileRecGroupFactory(e.sigs, e.bodies, env);
          const fnVars: string[] = [];
          const fnSlots: EnvSlot[] = [];
          for (let j = 0; j < k; j++) {
            const v = allocLocal();
            fnVars.push(v);
            fnSlots.push({ sym: v, flatArity: groupRes.flatArities[j] });
          }
          push({ tag: 'letrec-init', slots: fnVars, factoryCall: groupRes.expr });
          return lowerInto(e.body, [...fnSlots, ...env], inlineBuf, inTailPos);
        }
        case 'tuple': {
          let isRelocAdtHook = false;
          let relocHookAdtId = -1;
          if (relocCtx && e.elems.length === 4) {
            const u0 = unwrapErased(e.elems[0]);
            const u1 = unwrapErased(e.elems[1]);
            if (
              u0.tag === 'lit' &&
              u0.lit.tag === 'str' &&
              u0.lit.val === '__pyret_adt_hook__' &&
              u1.tag === 'lit' &&
              u1.lit.tag === 'num' &&
              u1.lit.val.tag === 'exact' &&
              u1.lit.val.den === 1n
            ) {
              isRelocAdtHook = true;
              relocHookAdtId = Number(u1.lit.val.num);
            }
          }
          const elemAtoms = e.elems.map((el, idx) =>
            isRelocAdtHook && idx === 1 ? resolveAdtIdExpr(relocHookAdtId) : lowerInto(el, env, inlineBuf)
          );
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTuple([${elemAtoms.join(', ')}])`, pure: true });
          return slot;
        }
        case 'tuple-get': {
          const tupAtom = lowerInto(e.tup, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${tupAtom}.elems[${e.idx}]`, pure: true });
          return slot;
        }
        case 'record': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRecord([${fieldPairs.join(', ')}])`, pure: true });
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
          const adtIdJs = resolveAdtIdExpr(e.adtId);
          if (e.args.length === 0 && adts[e.adtId]?.variants[e.varIdx]?.isSingleton) {
            if (relocCtx) relocCtx.usesSingletons = true;
            return `$singletons[${adtIdJs}][${e.varIdx}]`;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const slot = allocLocal();
          const ar = argAtoms.length;
          if (ar >= 1 && ar <= 4) {
            const vName = escapeJsString(adts[e.adtId]?.variants[e.varIdx]?.name ?? `variant_${e.varIdx}`);
            push({
              tag: 'assign',
              lhs: slot,
              rhs: `$rt.mkAdt${ar}(${adtIdJs}, ${e.varIdx}, ${vName}, ${argAtoms.join(', ')})`,
              pure: true,
            });
          } else {
            if (relocCtx) relocCtx.usesAdtsTable = true;
            push({
              tag: 'assign',
              lhs: slot,
              rhs: `$rt.mkAdt(${adtIdJs}, ${e.varIdx}, [${argAtoms.join(', ')}], $adts)`,
              pure: true,
            });
          }
          return slot;
        }
        case 'is-adt': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isAdt(${valAtom}, ${resolveAdtIdExpr(e.adtId)})`, pure: true });
          return slot;
        }
        case 'is-variant': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isVariant(${valAtom}, ${resolveAdtIdExpr(e.adtId)}, ${e.varIdx})`, pure: true });
          return slot;
        }
        case 'as-tag': {
          const scrutAtom = lowerInto(e.scrut, env, inlineBuf, false);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom, pure: true });
          const resSlot = allocLocal();
          const condExpr = renderGroundTagTest(e.groundTag, scrutSlot, resolveAdtIdExpr);
          const curFlats = envFlatFlags();
          if (
            inlineBuf !== undefined ||
            (!canSuspendExpr(e.elseBranch, curFlats, adts, knownFlatGvars, selfTarget, inTailPos, selfBvarFromEnd) &&
              !hasDeepInlineControl(e.elseBranch, 64))
          ) {
            const thenStmts: Stmt[] = [{ tag: 'assign', lhs: resSlot, rhs: scrutSlot, pure: true }];
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts, inTailPos);
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom, pure: true });
            push({ tag: 'inline-if', cond: condExpr, thenStmts, elseStmts });
            return resSlot;
          }
          hasJumps = true;
          const thenPc = newBlock();
          const elsePc = newBlock();
          const joinPc = newBlock();
          blocks[curBlock].push({ tag: 'branch', cond: condExpr, thenPc, elsePc, joinPc });
          curBlock = thenPc;
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: scrutSlot, pure: true });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          curBlock = elsePc;
          const elseAtom = lowerInto(e.elseBranch, env, undefined, inTailPos);
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: elseAtom, pure: true });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          curBlock = joinPc;
          return resSlot;
        }
        case 'cases': {
          const scrutAtom = lowerInto(e.scrut, env, inlineBuf);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom, pure: true });
          const resSlot = allocLocal();
          const curFlats = envFlatFlags();
          const branchesCanSuspend =
            e.branches.some((b) => {
              const fCount = adts[e.adtId].variants[b.varIdx].fields.length;
              const bFlats = fCount > 0 ? [...new Array<number | undefined>(fCount).fill(undefined), ...curFlats] : curFlats;
              return canSuspendExpr(b.body, bFlats, adts, knownFlatGvars, selfTarget, inTailPos, selfBvarFromEnd);
            }) ||
            (e.elseBranch !== undefined &&
              canSuspendExpr(e.elseBranch, curFlats, adts, knownFlatGvars, selfTarget, inTailPos, selfBvarFromEnd));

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
                brStmts.push({ tag: 'assign', lhs: fs, rhs: proj, pure: true });
              }
              const bAtom = lowerInto(br.body, [...fSlots, ...env], brStmts, inTailPos);
              brStmts.push({ tag: 'assign', lhs: resSlot, rhs: bAtom, pure: true });
              inlineCases.push({ varIdx: br.varIdx, stmts: brStmts });
            }
            const defStmts: Stmt[] = [];
            if (e.elseBranch !== undefined) {
              const eAtom = lowerInto(e.elseBranch, env, defStmts, inTailPos);
              defStmts.push({ tag: 'assign', lhs: resSlot, rhs: eAtom, pure: true });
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
              blocks[curBlock].push({ tag: 'assign', lhs: fs, rhs: proj, pure: true });
            }
            const bAtom = lowerInto(br.body, [...fSlots, ...env], undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: bAtom, pure: true });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          }

          const defPc = newBlock();
          curBlock = defPc;
          if (e.elseBranch !== undefined) {
            const eAtom = lowerInto(e.elseBranch, env, undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: eAtom, pure: true });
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
              push({ tag: 'assign', lhs: slot, rhs: lamRes.expr, pure: true });
              curEnv = [{ sym: slot, flatArity: lamRes.isFlat ? uVal.params.length : undefined }, ...curEnv];
              cur = cur.body;
              continue;
            }
            const curFlats = curEnv.map((x) => x.flatArity);
            const aliasFlat = inferExprFlatLamArity(cur.val, curFlats, knownFlatGvars);
            const valAtom = lowerInto(cur.val, curEnv, inlineBuf, false);
            const slot = allocLocal();
            push({ tag: 'assign', lhs: slot, rhs: valAtom, pure: true });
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
            (!canSuspendExpr(e, curFlats, adts, knownFlatGvars, selfTarget, inTailPos, selfBvarFromEnd) &&
              !hasDeepInlineControl(e, 64))
          ) {
            const condAtom = lowerInto(e.cond, env, inlineBuf, false);
            const thenStmts: Stmt[] = [];
            const thenAtom = lowerInto(e.thenBranch, env, thenStmts, inTailPos);
            thenStmts.push({ tag: 'assign', lhs: resSlot, rhs: thenAtom, pure: true });
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts, inTailPos);
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom, pure: true });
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
              blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: finalAtom, pure: true });
              blocks[curBlock].push({ tag: 'jump', pc: joinPc });
              break;
            }
            const condAtom = lowerInto(uIf.cond, env, undefined, false);
            const thenPc = newBlock();
            const elsePc = newBlock();
            blocks[curBlock].push({ tag: 'branch', cond: condAtom, thenPc, elsePc, joinPc });

            curBlock = thenPc;
            const thenAtom = lowerInto(uIf.thenBranch, env, undefined, inTailPos);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: thenAtom, pure: true });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });

            curBlock = elsePc;
            curIf = uIf.elseBranch;
          }
          curBlock = joinPc;
          return resSlot;
        }
        case 'prim': {
          const pLoc = internLoc(e.loc);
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
          const isPureNoLoc = PURE_NO_LOC_PRIMS.has(e.prim);
          if (!lazyLoc && !isPureNoLoc) {
            pushLoc(e.loc);
          }
          push({
            tag: 'assign',
            lhs: resSlot,
            rhs: renderPrimRhs(e.prim, argAtoms, lazyLoc ? pLoc : undefined),
            pure: isPureNoLoc,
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
                push({ tag: 'assign', lhs: sl, rhs: lamRes.expr, pure: true });
                argSlots.push({ sym: sl, flatArity: lamRes.isFlat ? ua.params.length : undefined });
              } else {
                const aFlat = inferExprFlatLamArity(a, curFlats, knownFlatGvars);
                const aAtom = lowerInto(a, env, inlineBuf, false);
                const sl = allocLocal();
                push({ tag: 'assign', lhs: sl, rhs: aAtom, pure: true });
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
              push({ tag: 'assign', lhs: tv, rhs: aAtom, pure: true });
              tmpVars.push(tv);
            }
            push({ tag: 'tail-self-call', tmpVars, callLoc: internLoc(e.loc) });
            return '$NOTHING';
          }
          if (uFn.tag === 'gvar' && knownFlatGvars.get(uFn.idx) === e.args.length) {
            const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf, false));
            const resSlot = allocLocal();
            const directFlat = localFunGvars.get(uFn.idx);
            const calleeJs = directFlat && directFlat.arity === e.args.length ? directFlat.fnName : resolveGvarSlotExpr(uFn.idx);
            const fLoc = internLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${calleeJs}(${argAtoms.join(', ')})`, flatCallLoc: fLoc });
            return resSlot;
          }
          if (uFn.tag === 'bvar' && env[uFn.idx]?.flatArity === e.args.length) {
            const fnSym = env[uFn.idx].sym;
            const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf, false));
            const resSlot = allocLocal();
            const fLoc = internLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${fnSym}(${argAtoms.join(', ')})`, flatCallLoc: fLoc });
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
            callLoc: internLoc(e.loc),
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'try-catch': {
          hasCalls = true;
          const bodyThunkExpr = compileLamFactory(0, e.body, env).expr;
          const bodySlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: bodySlot, rhs: bodyThunkExpr, pure: true });
          const handlerFnExpr = compileTryHandlerExpr(e.handler, env);
          const handlerSlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: handlerSlot, rhs: handlerFnExpr, pure: true });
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
          push({ tag: 'raise', valAtom, raiseLoc: internLoc(e.loc) });
          return resSlot;
        }
      }
    }

    const resultAtom = lowerInto(body, fullEnv, undefined, true);
    blocks[curBlock].push({ tag: 'ret', expr: resultAtom });

    const isFlat = Boolean(unitOpts?.allowFlat && !hasCalls && (!hasTailSelfCall || noGas));
    const extraLocals = optimizeFunctionBlocks(blocks, localCount, paramCount, isFlat);
    const usesPcMachine = hasCalls || hasJumps;
    const resumeSavedMap = hasCalls
      ? computeResumeSavedLocals(blocks, localCount, paramCount)
      : new Map<number, readonly string[]>();
    const yieldParamsJs = paramVars.length > 0 ? `[${paramVars.join(', ')}]` : 'null';

    function renderStmtList(stmts: readonly Stmt[], inheritedSpan?: number): string {
      const lines: string[] = [];
      let activeSpan: number | undefined = inheritedSpan;
      for (const s of stmts) {
        switch (s.tag) {
          case 'loc':
            activeSpan = locExprToSpanIdx(s.locExpr);
            lines.push(`$rt.curLoc = ${s.locExpr};`);
            break;
          case 'assign': {
            const fSpan = s.flatCallLoc !== undefined ? locExprToSpanIdx(s.flatCallLoc) : undefined;
            if (fSpan !== undefined) activeSpan = undefined;
            lines.push(tagStmtLineWithSpans(`${s.lhs} = ${s.rhs};`, fSpan, activeSpan));
            break;
          }
          case 'expr':
            lines.push(tagStmtLineWithSpans(s.code, undefined, activeSpan));
            break;
          case 'letrec-init': {
            lines.push(`{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
            break;
          }
          case 'call': {
            const cSpan = s.callLoc !== undefined ? locExprToSpanIdx(s.callLoc) : undefined;
            activeSpan = undefined;
            lines.push(tagStmtLineWithSpans(`${s.lhs} = ${s.callExpr};`, cSpan, undefined));
            const savedVars = resumeSavedMap.get(s.resumePc) ?? [];
            const savedJs = savedVars.length > 0 ? `[${savedVars.join(', ')}]` : 'null';
            lines.push(`if ($isP(${s.lhs})) { $rt.depth--; return $rt.awaitThen(${s.lhs}, ${resumeName}, ${s.resumePc}, ${savedJs}, ${s.callLoc ?? '0'}); }`);
            lines.push(`$ans = ${s.lhs};`);
            if (hasJumps || hasTailSelfCall) {
              lines.push(`$pc = ${s.resumePc}; break;`);
            }
            break;
          }
          case 'tail-self-call': {
            for (let pi = 0; pi < paramVars.length; pi++) {
              if (paramVars[pi] !== s.tmpVars[pi]) {
                lines.push(`${paramVars[pi]} = ${s.tmpVars[pi]};`);
              }
            }
            if (!noGas) {
              lines.push(`if (--$rt.gas <= 0) { $rt.depth--; return $rt.yieldThen(${resumeName}, 0, ${yieldParamsJs}, ${s.callLoc ?? '0'}); }`);
            }
            if (usesPcMachine) {
              lines.push(`$pc = 0;`);
            }
            lines.push(`continue $loop;`);
            break;
          }
          case 'branch':
            lines.push(`if (${s.cond}) { $pc = ${s.thenPc}; break; } else { $pc = ${s.elsePc}; break; }`);
            break;
          case 'cases-switch': {
            lines.push(`switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`case ${c.varIdx}: $pc = ${c.pc}; break;`);
            }
            lines.push(`default: $pc = ${s.defaultPc}; break;`);
            lines.push(`}`);
            lines.push(`break;`);
            break;
          }
          case 'jump':
            lines.push(`$pc = ${s.pc}; break;`);
            break;
          case 'inline-if': {
            lines.push(`if (${s.cond}) {`);
            const tBody = renderStmtList(s.thenStmts, activeSpan);
            if (tBody.length > 0) lines.push(tBody);
            lines.push(`} else {`);
            const eBody = renderStmtList(s.elseStmts, activeSpan);
            if (eBody.length > 0) lines.push(eBody);
            lines.push(`}`);
            break;
          }
          case 'inline-cases': {
            lines.push(`switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`case ${c.varIdx}: {`);
              const cBody = renderStmtList(c.stmts, activeSpan);
              if (cBody.length > 0) lines.push(cBody);
              lines.push(`break; }`);
            }
            lines.push(`default: {`);
            const dBody = renderStmtList(s.defaultStmts, activeSpan);
            if (dBody.length > 0) lines.push(dBody);
            lines.push(`break; }`);
            lines.push(`}`);
            break;
          }
          case 'raise': {
            const rSpan = s.raiseLoc !== undefined ? locExprToSpanIdx(s.raiseLoc) : undefined;
            if (s.raiseLoc !== undefined) {
              lines.push(`$rt.curLoc = ${s.raiseLoc};`);
            }
            lines.push(tagStmtLineWithSpans(`return $rt.raiseUser(${s.valAtom});`, rSpan, activeSpan));
            activeSpan = undefined;
            break;
          }
          case 'ret':
            if (!isFlat) {
              lines.push(`$rt.depth--;`);
            }
            lines.push(tagStmtLineWithSpans(`return ${s.expr};`, undefined, activeSpan));
            break;
        }
      }
      return lines.join('\n');
    }

    function tryRenderStructuredFastPath(
      startPc: number,
      stopPc: number | null,
      depth: number
    ): string | null {
      if (depth > 32) return null;
      const fastLines: string[] = [];
      let cur: number | null = startPc;
      let steps = 0;
      let activeSpan: number | undefined = undefined;
      while (cur !== null && cur !== stopPc) {
        if (++steps > 96) return null;
        const stmts = blocks[cur];
        let nextPc: number | null = null;
        let terminated = false;
        for (const s of stmts) {
          switch (s.tag) {
            case 'loc':
              activeSpan = locExprToSpanIdx(s.locExpr);
              fastLines.push(`$rt.curLoc = ${s.locExpr};`);
              break;
            case 'assign': {
              const fSpan = s.flatCallLoc !== undefined ? locExprToSpanIdx(s.flatCallLoc) : undefined;
              if (fSpan !== undefined) activeSpan = undefined;
              fastLines.push(tagStmtLineWithSpans(`${s.lhs} = ${s.rhs};`, fSpan, activeSpan));
              break;
            }
            case 'expr':
              fastLines.push(tagStmtLineWithSpans(s.code, undefined, activeSpan));
              break;
            case 'letrec-init':
              fastLines.push(`{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
              break;
            case 'call': {
              const cSpan = s.callLoc !== undefined ? locExprToSpanIdx(s.callLoc) : undefined;
              activeSpan = undefined;
              fastLines.push(tagStmtLineWithSpans(`${s.lhs} = ${s.callExpr};`, cSpan, undefined));
              const savedVars = resumeSavedMap.get(s.resumePc) ?? [];
              const savedJs = savedVars.length > 0 ? `[${savedVars.join(', ')}]` : 'null';
              fastLines.push(`if ($isP(${s.lhs})) { $rt.depth--; return $rt.awaitThen(${s.lhs}, ${resumeName}, ${s.resumePc}, ${savedJs}, ${s.callLoc ?? '0'}); }`);
              nextPc = s.resumePc;
              terminated = true;
              break;
            }
            case 'tail-self-call': {
              for (let pi = 0; pi < paramVars.length; pi++) {
                if (paramVars[pi] !== s.tmpVars[pi]) {
                  fastLines.push(`${paramVars[pi]} = ${s.tmpVars[pi]};`);
                }
              }
              if (!noGas) {
                fastLines.push(`if (--$rt.gas <= 0) { $rt.depth--; return $rt.yieldThen(${resumeName}, 0, ${yieldParamsJs}, ${s.callLoc ?? '0'}); }`);
              }
              fastLines.push(`continue $loop;`);
              nextPc = null;
              terminated = true;
              break;
            }
            case 'branch': {
              const thenBody = tryRenderStructuredFastPath(s.thenPc, s.joinPc, depth + 1);
              if (thenBody === null) return null;
              const elseBody = tryRenderStructuredFastPath(s.elsePc, s.joinPc, depth + 1);
              if (elseBody === null) return null;
              fastLines.push(`if (${s.cond}) {`);
              if (thenBody.length > 0) fastLines.push(thenBody);
              fastLines.push(`} else {`);
              if (elseBody.length > 0) fastLines.push(elseBody);
              fastLines.push(`}`);
              nextPc = s.joinPc;
              terminated = true;
              break;
            }
            case 'cases-switch': {
              fastLines.push(`switch (${s.scrutVar}.$var) {`);
              for (const c of s.cases) {
                const cBody = tryRenderStructuredFastPath(c.pc, s.joinPc, depth + 1);
                if (cBody === null) return null;
                fastLines.push(`case ${c.varIdx}: {`);
                if (cBody.length > 0) fastLines.push(cBody);
                fastLines.push(`break; }`);
              }
              const dBody = tryRenderStructuredFastPath(s.defaultPc, s.joinPc, depth + 1);
              if (dBody === null) return null;
              fastLines.push(`default: {`);
              if (dBody.length > 0) fastLines.push(dBody);
              fastLines.push(`break; }`);
              fastLines.push(`}`);
              nextPc = s.joinPc;
              terminated = true;
              break;
            }
            case 'jump':
              if (s.pc !== stopPc) return null;
              nextPc = null;
              terminated = true;
              break;
            case 'inline-if': {
              fastLines.push(`if (${s.cond}) {`);
              const tBody = renderStmtList(s.thenStmts, activeSpan);
              if (tBody.length > 0) fastLines.push(tBody);
              fastLines.push(`} else {`);
              const eBody = renderStmtList(s.elseStmts, activeSpan);
              if (eBody.length > 0) fastLines.push(eBody);
              fastLines.push(`}`);
              break;
            }
            case 'inline-cases': {
              fastLines.push(`switch (${s.scrutVar}.$var) {`);
              for (const c of s.cases) {
                fastLines.push(`case ${c.varIdx}: {`);
                const cBody = renderStmtList(c.stmts, activeSpan);
                if (cBody.length > 0) fastLines.push(cBody);
                fastLines.push(`break; }`);
              }
              fastLines.push(`default: {`);
              const dBody = renderStmtList(s.defaultStmts, activeSpan);
              if (dBody.length > 0) fastLines.push(dBody);
              fastLines.push(`break; }`);
              fastLines.push(`}`);
              break;
            }
            case 'raise': {
              const rSpan = s.raiseLoc !== undefined ? locExprToSpanIdx(s.raiseLoc) : undefined;
              if (s.raiseLoc !== undefined) {
                fastLines.push(`$rt.curLoc = ${s.raiseLoc};`);
              }
              fastLines.push(tagStmtLineWithSpans(`return $rt.raiseUser(${s.valAtom});`, rSpan, activeSpan));
              activeSpan = undefined;
              nextPc = null;
              terminated = true;
              break;
            }
            case 'ret':
              fastLines.push(`$rt.depth--;`);
              fastLines.push(tagStmtLineWithSpans(`return ${s.expr};`, undefined, activeSpan));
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
        flatLines.push(`let ${extraLocals.join(', ')};`);
      }
      if (hasJumps) {
        flatLines.push(`let $pc = 0;`);
        flatLines.push(`${hasTailSelfCall ? '$loop: ' : ''}for (;;) { switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          flatLines.push(`case ${bIdx}: {`);
          const bBody = renderStmtList(blocks[bIdx]);
          if (bBody.length > 0) flatLines.push(bBody);
          flatLines.push(`}`);
        }
        flatLines.push(`} }`);
      } else if (hasTailSelfCall) {
        flatLines.push(`$loop: for (;;) {`);
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) flatLines.push(bBody);
        flatLines.push(`}`);
      } else {
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) flatLines.push(bBody);
      }
      flatLines.push(`}`);
      return { entryName, resumeName: entryName, code: flatLines.join('\n'), isFlat: true };
    }

    const structuredFastBody =
      usesPcMachine && blocks.length <= 48
        ? tryRenderStructuredFastPath(0, null, 0)
        : null;

    const lines: string[] = [];
    lines.push(`function ${entryName}(${paramVars.join(', ')}) {`);
    lines.push(`if (${noGas ? '$rt.depth >= $rt.maxDepth' : '--$rt.gas <= 0 || $rt.depth >= $rt.maxDepth'}) { return $rt.yieldThen(${resumeName}, 0, ${yieldParamsJs}, 0); }`);
    lines.push(`$rt.depth++;`);
    if (!usesPcMachine) {
      if (extraLocals.length > 0) {
        lines.push(`let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`$loop: for (;;) {`);
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) lines.push(bBody);
        lines.push(`}`);
      } else {
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) lines.push(bBody);
      }
    } else if (structuredFastBody !== null) {
      if (extraLocals.length > 0) {
        lines.push(`let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`$loop: for (;;) {`);
        if (structuredFastBody.length > 0) lines.push(structuredFastBody);
        lines.push(`}`);
      } else if (structuredFastBody.length > 0) {
        lines.push(structuredFastBody);
      }
    } else {
      lines.push(`return ${execName}(0, undefined, null${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''});`);
    }
    lines.push(`}`);

    if (!usesPcMachine) {
      lines.push(`function ${resumeName}(_pc, _ans, $l) {`);
      if (paramCount > 0) {
        lines.push(`return ${execName}(${paramVars.map((_, i) => `$l[${i}]`).join(', ')});`);
      } else {
        lines.push(`return ${execName}();`);
      }
      lines.push(`}`);

      lines.push(`function ${execName}(${paramVars.join(', ')}) {`);
      if (extraLocals.length > 0) {
        lines.push(`let ${extraLocals.join(', ')};`);
      }
      if (hasTailSelfCall) {
        lines.push(`$loop: for (;;) {`);
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) lines.push(bBody);
        lines.push(`}`);
      } else {
        const bBody = renderStmtList(blocks[0]);
        if (bBody.length > 0) lines.push(bBody);
      }
      lines.push(`}`);
    } else {
      lines.push(`function ${resumeName}($pc, $ans, $l) { return ${execName}($pc, $ans, $l); }`);

      lines.push(`function ${execName}($pc, $ans, $saved${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''}) {`);
      if (extraLocals.length > 0) {
        lines.push(`let ${extraLocals.join(', ')};`);
      }
      const resumeTargets = new Map<number, string>();
      for (const blk of blocks) {
        for (const st of blk) {
          if (st.tag === 'call') {
            resumeTargets.set(st.resumePc, st.lhs);
          }
        }
      }
      const renderResumeRestore = (dst: string[], bIdx: number): void => {
        if (bIdx === 0) {
          if (paramVars.length > 0) {
            dst.push(`if ($saved !== null) { ${paramVars.map((v, i) => `${v} = $saved[${i}];`).join(' ')} $saved = null; }`);
          }
          return;
        }
        const targetVar = resumeTargets.get(bIdx);
        if (targetVar !== undefined) {
          const savedVars = resumeSavedMap.get(bIdx) ?? [];
          if (savedVars.length > 0) {
            dst.push(`if ($saved !== null) { ${savedVars.map((v, i) => `${v} = $saved[${i}];`).join(' ')} $saved = null; }`);
          }
          dst.push(`${targetVar} = $ans;`);
        }
      };
      if (hasJumps || hasTailSelfCall) {
        lines.push(`${hasTailSelfCall ? '$loop: ' : ''}for (;;) { switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`case ${bIdx}: {`);
          renderResumeRestore(lines, bIdx);
          const bBody = renderStmtList(blocks[bIdx]);
          if (bBody.length > 0) lines.push(bBody);
          lines.push(`}`);
        }
        lines.push(`} }`);
      } else {
        lines.push(`switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`case ${bIdx}:`);
          renderResumeRestore(lines, bIdx);
          const bBody = renderStmtList(blocks[bIdx]);
          if (bBody.length > 0) lines.push(bBody);
        }
        lines.push(`}`);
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
  ): { expr: string; flatArities: readonly (number | undefined)[] } {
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
    const flatArities: (number | undefined)[] = [];
    for (let j = 0; j < k; j++) {
      const selfTarget: SelfTarget | undefined =
        k === 1 ? { kind: 'self-bvar', sym: recVars[0], arity: sigs[0].params.length } : undefined;
      const freeSelf = new Set<number>();
      if (k === 1) {
        collectFreeBvars(bodies[0], sigs[0].params.length, adts, freeSelf);
      }
      const isNonRecSingle = k === 1 && !freeSelf.has(0);
      const canAllowFlat = k === 1 && (noGas || !freeSelf.has(0));
      const unit = buildFunctionUnit(
        recVars[j],
        sigs[j].params.length,
        bodies[j],
        [...recSlots, ...mappedOuter],
        { allowFlat: canAllowFlat, selfTarget: isNonRecSingle ? undefined : selfTarget }
      );
      flatArities.push(unit.isFlat ? sigs[j].params.length : undefined);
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
    return { expr: `${factoryName}(${capArgs.join(', ')})`, flatArities };
  }

  function compileClosedValueExpr(
    e: Expr,
    defIdx: number,
    allowSelfAndFlat: boolean = false
  ): { rhs: string; flatArity?: number } {
    const localIdx = relocCtx ? defIdx - relocCtx.baseDefs : defIdx;
    const u = unwrapErased(e);
    if (u.tag === 'lam') {
      const nonRec = allowSelfAndFlat && !referencesGvarFrom(u.body, defIdx);
      const selfTarget: SelfTarget | undefined =
        allowSelfAndFlat && !nonRec ? { kind: 'gvar', defIdx, arity: u.params.length } : undefined;
      const unit = buildFunctionUnit(`$def${localIdx}`, u.params.length, u.body, [], {
        allowFlat: allowSelfAndFlat && (noGas || nonRec),
        selfTarget,
      });
      hoistedDecls.push(unit.code);
      return { rhs: unit.entryName, flatArity: unit.isFlat ? u.params.length : undefined };
    }
    if (u.tag === 'meth-val') {
      const unit = buildFunctionUnit(`$def_m${localIdx}`, u.params.length + 1, u.body, [], {
        allowFlat: allowSelfAndFlat && !referencesGvarFrom(u.body, defIdx),
      });
      hoistedDecls.push(unit.code);
      return { rhs: `$rt.mkMeth(${unit.entryName}, ${u.params.length})` };
    }
    if (u.tag === 'rec-lam') {
      const groupRes = compileRecGroupFactory(u.sigs, u.bodies, []);
      return { rhs: `${groupRes.expr}[${u.idx}]`, flatArity: groupRes.flatArities[u.idx] };
    }
    if (u.tag === 'adt-ctor' && u.args.length === 0) {
      if (relocCtx) relocCtx.usesSingletons = true;
      return { rhs: `$singletons[${resolveAdtIdExpr(u.adtId)}][${u.varIdx}]` };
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
    const wrapperUnit = buildFunctionUnit(`$def_thunk${localIdx}`, 0, e, []);
    hoistedDecls.push(wrapperUnit.code);
    return { rhs: `${wrapperUnit.entryName}()` };
  }

  return {
    hoistedDecls,
    litInits,
    localFunGvars,
    locFiles,
    locSpans,
    buildFunctionUnit,
    compileClosedValueExpr,
  };
}

export function compileProgramToJS(program: CoreProgram, opts?: CodegenOptions): string {
  const adts = program.adts;
  const knownFlatGvars = new Map<number, number>();
  const ctx = createCodegenContext(adts, knownFlatGvars, opts);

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
  out.push('(function($rt, $link) {');
  out.push('const $cal = $link && $link.cal;');
  out.push('const $isP = $rt.isPromise;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  if (ctx.locSpans.length > 0) {
    out.push(`const $L = $rt.regLocs([${ctx.locFiles.map(escapeJsString).join(', ')}], ${escapeJsString(ctx.locSpans.join(';'))}, ${REG_LOCS_PLACEHOLDER});`);
  }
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

  return finalizeCodeWithLineMap(out.join('\n'));
}

export function compileModuleUnitWithMeta(
  unit: CoreModuleUnit,
  priorAdts: readonly AdtDecl[] = [],
  sharedFlatGvars?: Map<number, number>,
  opts?: CodegenOptions
): CompiledJsModuleUnit {
  const allAdts = priorAdts.length > 0 ? [...priorAdts, ...unit.adts] : unit.adts;
  const knownFlatGvars = sharedFlatGvars ?? new Map<number, number>();
  const relocCtx: RelocatableUnitContext = {
    ownUri: unit.name,
    baseDefs: unit.baseDefs,
    baseAdts: unit.baseAdts,
    importGvars: [],
    importGvarMap: new Map<number, number>(),
    importAdts: [],
    importAdtMap: new Map<number, number>(),
    usesOwnAdtBase: false,
    usesAdtsTable: false,
    usesSingletons: false,
  };
  const ctx = createCodegenContext(allAdts, knownFlatGvars, opts, relocCtx);

  const unitAdtMetaJson = unit.adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({
      name: v.name,
      isSingleton: v.isSingleton,
      fields: v.fields.map((f) => f.name),
    })),
  }));

  if (unit.jsFfi !== undefined) {
    const relocDeps = unit.jsFfi.deps.map((d) => ({
      key: d.key,
      values: d.values.map((vs) => {
        let impIdx = relocCtx.importGvarMap.get(vs.defIdx);
        if (impIdx === undefined) {
          impIdx = relocCtx.importGvars.length;
          relocCtx.importGvars.push(vs.defIdx);
          relocCtx.importGvarMap.set(vs.defIdx, impIdx);
        }
        return { name: vs.name, impIdx, derefRef: vs.derefRef };
      }),
    }));
    const expNames = unit.jsFfi.exports.map((ex) => ex.name);
    const numOwnDefs = expNames.length;
    const out: string[] = [];
    out.push('(function($rt, $link) {');
    out.push('const $uri = ($link && $link.uri) || "";');
    out.push('const $imps = ($link && $link.imps) || [];');
    if (unit.adts.length > 0) {
      out.push(`const $modAdts = ${JSON.stringify(unitAdtMetaJson)};`);
      out.push('const $adtBase = $rt.allocAdts($modAdts);');
    } else {
      out.push('const $adtBase = $rt.adts.length;');
    }
    out.push(`const $defs = new Array(${numOwnDefs});`);
    out.push(`const $jsSrc = ${JSON.stringify(unit.jsFfi.source)};`);
    out.push(`const $jsDeps = ${JSON.stringify(relocDeps)};`);
    out.push(`const $jsExports = ${JSON.stringify(expNames)};`);
    out.push('let $inited = false;');
    out.push('function $mod_entry() {');
    out.push('  if ($inited) return $rt.NOTHING;');
    out.push('  $inited = true;');
    out.push('  return $rt.initJsFfiModule($uri, $jsSrc, $jsDeps, $jsExports, $imps, $defs);');
    out.push('}');
    out.push('$mod_entry.$defs = $defs;');
    out.push('$mod_entry.$adtBase = $adtBase;');
    out.push('return $mod_entry;');
    out.push('})');
    return {
      code: out.join('\n'),
      meta: {
        defaultUri: unit.jsFfi.uri,
        baseDefs: unit.baseDefs,
        numDefs: numOwnDefs,
        baseAdts: unit.baseAdts,
        numAdts: unit.adts.length,
        importGvars: relocCtx.importGvars,
        importAdts: relocCtx.importAdts,
      },
    };
  }

  const funAssigns: string[] = [];
  const valSlots: number[] = [];
  const valFnNames: string[] = [];
  let scanDefIdx = unit.baseDefs;
  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const defIdx = scanDefIdx++;
        const localIdx = defIdx - unit.baseDefs;
        const uBody = unwrapErased(d.body);
        if (uBody.tag === 'lam') {
          ctx.localFunGvars.set(defIdx, { fnName: `$def${localIdx}`, arity: uBody.params.length });
        }
      }
    } else {
      const defIdx = scanDefIdx++;
      const localIdx = defIdx - unit.baseDefs;
      const uInit = unwrapErased(decl.init);
      if (uInit.tag === 'lam' && !referencesGvarFrom(uInit.body, defIdx)) {
        ctx.localFunGvars.set(defIdx, { fnName: `$def${localIdx}`, arity: uInit.params.length });
      }
    }
  }
  const numOwnDefs = scanDefIdx - unit.baseDefs;
  let curDefIdx = unit.baseDefs;

  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const defIdx = curDefIdx++;
        const localIdx = defIdx - unit.baseDefs;
        const res = ctx.compileClosedValueExpr(d.body, defIdx, true);
        if (res.flatArity !== undefined) {
          knownFlatGvars.set(defIdx, res.flatArity);
        }
        funAssigns.push(`$defs[${localIdx}] = ${res.rhs};`);
        const dispName = cleanFnName(d.name);
        if (dispName !== undefined) {
          funAssigns.push(`if (typeof $defs[${localIdx}] === "function" && !$defs[${localIdx}].$name) { $defs[${localIdx}].$name = ${escapeJsString(dispName)}; }`);
        }
      }
    } else {
      const defIdx = curDefIdx++;
      const localIdx = defIdx - unit.baseDefs;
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
        const valName = `$val_${localIdx}`;
        ctx.hoistedDecls.push(`function ${valName}() { return ${res.rhs}; }`);
        valSlots.push(localIdx);
        valFnNames.push(valName);
      } else {
        const unitFn = ctx.buildFunctionUnit(`$val_${localIdx}`, 0, decl.init, []);
        ctx.hoistedDecls.push(unitFn.code);
        valSlots.push(localIdx);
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

  const hasOwnAdts = unit.adts.length > 0 || relocCtx.usesOwnAdtBase;
  const out: string[] = [];
  out.push('(function($rt, $link) {');
  out.push('const $isP = $rt.isPromise;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  if (ctx.locSpans.length > 0) {
    out.push('const $uri = ($link && $link.uri) || "";');
    out.push('const $cal = $link && $link.cal;');
    const locFileExprs = ctx.locFiles.map((f, idx) => (idx === 0 && f === '$__OWN_URI__' ? '$uri' : escapeJsString(f)));
    out.push(`const $L = $rt.regLocs([${locFileExprs.join(', ')}], ${escapeJsString(ctx.locSpans.join(';'))}, ${REG_LOCS_PLACEHOLDER});`);
  }
  if (relocCtx.usesAdtsTable) {
    out.push('const $adts = $rt.adts;');
  }
  if (relocCtx.usesSingletons) {
    out.push('const $singletons = $rt.singletons;');
  }
  if (hasOwnAdts) {
    out.push(`const $modAdts = ${JSON.stringify(unitAdtMetaJson)};`);
    out.push('const $adtBase = $rt.allocAdts($modAdts);');
  } else {
    out.push('const $adtBase = $rt.adts.length;');
  }
  if (relocCtx.importAdts.length > 0) {
    out.push('const $impAdts = $link.impAdts;');
    out.push(`const ${relocCtx.importAdts.map((_, i) => `$impAdt${i} = $impAdts[${i}]`).join(', ')};`);
  }
  if (relocCtx.importGvars.length > 0) {
    out.push('const $imps = $link.imps;');
    out.push(`let ${relocCtx.importGvars.map((_, i) => `$imp${i}`).join(', ')};`);
  }
  out.push(`const $defs = new Array(${numOwnDefs});`);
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
  for (let i = 0; i < relocCtx.importGvars.length; i++) {
    out.push(`    $imp${i} = $imps[${i}][0][$imps[${i}][1]];`);
  }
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
  out.push('$mod_entry.$defs = $defs;');
  out.push('$mod_entry.$adtBase = $adtBase;');
  out.push('return $mod_entry;');
  out.push('})');

  return {
    code: finalizeCodeWithLineMap(out.join('\n')),
    meta: {
      defaultUri: unit.name,
      baseDefs: unit.baseDefs,
      numDefs: numOwnDefs,
      baseAdts: unit.baseAdts,
      numAdts: unit.adts.length,
      importGvars: relocCtx.importGvars,
      importAdts: relocCtx.importAdts,
    },
  };
}

export function compileModuleUnitToJS(
  unit: CoreModuleUnit,
  priorAdts: readonly AdtDecl[] = [],
  sharedFlatGvars?: Map<number, number>,
  opts?: CodegenOptions
): string {
  return compileModuleUnitWithMeta(unit, priorAdts, sharedFlatGvars, opts).code;
}

function findOwnerModuleForDef(metas: readonly JsUnitLinkMeta[], gvarIdx: number): { modIdx: number; slotIdx: number } {
  for (let i = metas.length - 1; i >= 0; i--) {
    const m = metas[i];
    if (gvarIdx >= m.baseDefs && gvarIdx < m.baseDefs + m.numDefs) {
      return { modIdx: i, slotIdx: gvarIdx - m.baseDefs };
    }
  }
  throw new Error(`Unresolved imported gvar ${gvarIdx} during JS module linking`);
}

function findOwnerModuleForAdt(metas: readonly JsUnitLinkMeta[], adtId: number): { modIdx: number; adtOffset: number } {
  for (let i = metas.length - 1; i >= 0; i--) {
    const m = metas[i];
    if (adtId >= m.baseAdts && adtId < m.baseAdts + m.numAdts) {
      return { modIdx: i, adtOffset: adtId - m.baseAdts };
    }
  }
  throw new Error(`Unresolved imported adtId ${adtId} during JS module linking`);
}

export function compileModuleDAGToJS(dag: CoreModuleDAG, opts?: CodegenOptions): {
  readonly jsModules: readonly string[];
  readonly leafJs: string;
  readonly moduleMetas: readonly JsUnitLinkMeta[];
  readonly leafMeta: JsUnitLinkMeta;
} {
  const accAdts: AdtDecl[] = [];
  const accFlatGvars = new Map<number, number>();
  const jsModules: string[] = [];
  const moduleMetas: JsUnitLinkMeta[] = [];
  for (const m of dag.modules) {
    const res = compileModuleUnitWithMeta(m, accAdts, accFlatGvars, opts);
    jsModules.push(res.code);
    moduleMetas.push(res.meta);
    for (const a of m.adts) accAdts.push(a);
  }
  const leafRes = compileModuleUnitWithMeta(dag.leaf, accAdts, accFlatGvars, opts);
  return { jsModules, leafJs: leafRes.code, moduleMetas, leafMeta: leafRes.meta };
}

export function compileStandaloneDAGBundleJs(
  jsModules: readonly string[],
  leafJs: string,
  moduleMetas?: readonly JsUnitLinkMeta[],
  leafMeta?: JsUnitLinkMeta
): string {
  if (!moduleMetas || !leafMeta) {
    if (jsModules.length === 0) {
      return leafJs;
    }
    const fallbackParts: string[] = ['(function($rt) {', 'const $steps = ['];
    for (const jm of jsModules) fallbackParts.push(`(${jm})($rt),`);
    fallbackParts.push(`(${leafJs})($rt)`, '];', 'return function $dag_entry() { return $rt.runSteps($steps); };', '})');
    return fallbackParts.join('\n');
  }

  const allCodes = [...jsModules, leafJs];
  const allMetas = [...moduleMetas, leafMeta];
  const parts: string[] = ['(function($rt) {'];
  const stepVars: string[] = [];
  for (let k = 0; k < allCodes.length; k++) {
    const m = allMetas[k];
    const priorMetas = allMetas.slice(0, k);
    const linkFields: string[] = [`uri: ${escapeJsString(m.defaultUri)}`];
    if (m.importAdts.length > 0) {
      const adtItems = m.importAdts.map((aId) => {
        const owner = findOwnerModuleForAdt(priorMetas, aId);
        return owner.adtOffset === 0
          ? `$m${owner.modIdx}.$adtBase`
          : `($m${owner.modIdx}.$adtBase + ${owner.adtOffset})`;
      });
      linkFields.push(`impAdts: [${adtItems.join(', ')}]`);
    }
    if (m.importGvars.length > 0) {
      const impItems = m.importGvars.map((gIdx) => {
        const owner = findOwnerModuleForDef(priorMetas, gIdx);
        return `[$m${owner.modIdx}.$defs, ${owner.slotIdx}]`;
      });
      linkFields.push(`imps: [${impItems.join(', ')}]`);
    }
    const varName = `$m${k}`;
    stepVars.push(varName);
    parts.push(`const ${varName} = (${allCodes[k]})($rt, { ${linkFields.join(', ')} });`);
  }
  if (stepVars.length === 1) {
    parts.push('return $m0;');
  } else {
    parts.push(`const $steps = [${stepVars.join(', ')}];`);
    parts.push('return function $dag_entry() { return $rt.runSteps($steps); };');
  }
  parts.push('})');
  return parts.join('\n');
}

export function instantiateLinkedFactories(
  factories: readonly ((rt: any, link?: JsModuleLinkInput) => any)[],
  rt: any,
  uriOverrides?: readonly (string | undefined)[],
  priorInstances?: { readonly inst: any; readonly meta: JsUnitLinkMeta }[]
): any[] {
  const placed: { inst: any; meta: JsUnitLinkMeta }[] = priorInstances ? [...priorInstances] : [];
  const entries: any[] = [];
  for (let i = 0; i < factories.length; i++) {
    const fn: any = factories[i];
    const meta: JsUnitLinkMeta | undefined = fn && fn.$linkMeta;
    if (!meta) {
      entries.push(fn(rt));
      continue;
    }
    const priorMetas = placed.map((p) => p.meta);
    const impAdts = meta.importAdts.map((aId) => {
      const owner = findOwnerModuleForAdt(priorMetas, aId);
      return placed[owner.modIdx].inst.$adtBase + owner.adtOffset;
    });
    const imps = meta.importGvars.map((gIdx) => {
      const owner = findOwnerModuleForDef(priorMetas, gIdx);
      return [placed[owner.modIdx].inst.$defs, owner.slotIdx] as const;
    });
    const inst = fn(rt, {
      uri: uriOverrides?.[i] ?? meta.defaultUri,
      impAdts,
      imps,
    });
    placed.push({ inst, meta });
    entries.push(inst);
  }
  if (priorInstances) {
    priorInstances.length = 0;
    priorInstances.push(...placed);
  }
  return entries;
}

let nextCompiledUnitSeq = 0;

export function compileProgramFactory(
  jsCode: string,
  label?: string,
  linkMeta?: JsUnitLinkMeta
): (rt: any, link?: JsModuleLinkInput) => any {
  const seq = ++nextCompiledUnitSeq;
  const cleanLabel = label ? label.replace(/[^a-zA-Z0-9._/-]/g, '_') : 'unit';
  const scriptName = `pyret-static://${seq}/${cleanLabel}`;
  const calBox: [any] = [null];
  const attachMeta = <T extends (...args: any[]) => any>(fn: T): T => {
    if (linkMeta !== undefined) {
      (fn as any).$linkMeta = linkMeta;
    }
    return fn;
  };

  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const vmMod = require('vm');
    const rawFn = vmMod.runInThisContext('(' + jsCode + ')', { filename: scriptName });
    return attachMeta(function $unitFactory(rt: any, link?: JsModuleLinkInput) {
      return rawFn(rt, link ? { ...link, cal: calBox } : { cal: calBox });
    });
  }

  const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
  if (
    g &&
    typeof g.importScripts === 'function' &&
    typeof Blob === 'function' &&
    typeof URL !== 'undefined' &&
    typeof URL.createObjectURL === 'function'
  ) {
    const regKey = `__sp_unit_${seq}`;
    const blob = new Blob([`globalThis[${JSON.stringify(regKey)}] = (${jsCode});\n//# sourceURL=${scriptName}`], {
      type: 'text/javascript',
    });
    const url = URL.createObjectURL(blob);
    try {
      g.importScripts(url);
      const rawFn = g[regKey];
      delete g[regKey];
      return attachMeta(function $unitFactory(rt: any, link?: JsModuleLinkInput) {
        return rawFn(rt, link ? { ...link, cal: calBox } : { cal: calBox });
      });
    } finally {
      URL.revokeObjectURL(url);
    }
  }

  const evalFn = (0, eval)(`(${jsCode})\n//# sourceURL=${scriptName}`);
  const doc = g && g.document;
  if (
    doc &&
    doc.head &&
    typeof Blob === 'function' &&
    typeof URL !== 'undefined' &&
    typeof URL.createObjectURL === 'function'
  ) {
    let blobFn: any = undefined;
    const blobCalBox: [any] = [null];
    const regKey = `__sp_unit_${seq}`;
    const blob = new Blob([`globalThis[${JSON.stringify(regKey)}] = (${jsCode});\n//# sourceURL=${scriptName}`], {
      type: 'text/javascript',
    });
    const url = URL.createObjectURL(blob);
    const scriptEl = doc.createElement('script');
    const ready = new Promise<void>((resolve) => {
      scriptEl.onload = () => {
        blobFn = g[regKey];
        delete g[regKey];
        URL.revokeObjectURL(url);
        scriptEl.remove();
        resolve();
      };
      scriptEl.onerror = () => {
        URL.revokeObjectURL(url);
        scriptEl.remove();
        resolve();
      };
    });
    scriptEl.src = url;
    doc.head.appendChild(scriptEl);
    const wrapper: any = function $unitFactory(rt: any, link?: JsModuleLinkInput) {
      if (blobFn !== undefined) {
        return blobFn(rt, link ? { ...link, cal: blobCalBox } : { cal: blobCalBox });
      }
      return evalFn(rt, link ? { ...link, cal: calBox } : { cal: calBox });
    };
    wrapper.$blobReady = ready;
    return attachMeta(wrapper);
  }

  return attachMeta(function $unitFactory(rt: any, link?: JsModuleLinkInput) {
    return evalFn(rt, link ? { ...link, cal: calBox } : { cal: calBox });
  });
}

export function instantiateProgram(jsCode: string, rt: any): any {
  const factory = compileProgramFactory(jsCode);
  return factory(rt);
}
