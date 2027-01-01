import { PRIM_TYPES } from './builtins';
import { AdtDecl, CoreModuleDAG, CoreModuleUnit, CoreProgram, Expr, FixSig, GroundTag, NumVal, PrimName } from './ir';
import { surfaceScopeName } from './scope-names';

export type DisableableTier = 'flat' | 'tail-flat' | 'few-suspend' | 'hybrid';

export function normalizeDisabledTiersKey(disabled?: readonly DisableableTier[]): string {
  if (!disabled || disabled.length === 0) return '';
  const uniq = Array.from(new Set(disabled)).sort();
  return uniq.join(',');
}

interface DisabledTierFlags {
  readonly flat: boolean;
  readonly tailFlat: boolean;
  readonly fewSuspend: boolean;
  readonly hybrid: boolean;
}

const NO_DISABLED_TIERS: DisabledTierFlags = {
  flat: false,
  tailFlat: false,
  fewSuspend: false,
  hybrid: false,
};

function parseDisabledTiers(disabled?: readonly DisableableTier[]): DisabledTierFlags {
  if (!disabled || disabled.length === 0) return NO_DISABLED_TIERS;
  let flat = false;
  let tailFlat = false;
  let fewSuspend = false;
  let hybrid = false;
  for (const t of disabled) {
    if (t === 'flat') flat = true;
    else if (t === 'tail-flat') tailFlat = true;
    else if (t === 'few-suspend') fewSuspend = true;
    else if (t === 'hybrid') hybrid = true;
  }
  return { flat, tailFlat, fewSuspend, hybrid };
}

export interface CodegenOptions {
  readonly exportVar?: string;
  readonly noGas?: boolean;
  readonly disabledTiers?: readonly DisableableTier[];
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

type FunctionTier = 'flat' | 'tail-flat' | 'few-suspend' | 'hybrid' | 'async';

type RenderMode = 'flat' | 'sync-loop' | 'few-resume' | 'async-body' | 'async-iife';

type Stmt =
  | { readonly tag: 'loc'; readonly locExpr: string }
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string; readonly pure?: boolean; readonly flatCallLoc?: string }
  | { readonly tag: 'expr'; readonly code: string }
  | { readonly tag: 'letrec-init'; readonly slots: readonly string[]; readonly factoryCall: string }
  | { readonly tag: 'call'; readonly lhs: string; readonly callExpr: string; readonly callLoc?: string }
  | { readonly tag: 'tail-call'; readonly callExpr: string; readonly callLoc?: string }
  | { readonly tag: 'tail-self-call'; readonly tmpVars: readonly string[]; readonly callLoc?: string }
  | { readonly tag: 'inline-if'; readonly cond: string; readonly thenStmts: readonly Stmt[]; readonly elseStmts: readonly Stmt[] }
  | { readonly tag: 'inline-cases'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly stmts: readonly Stmt[] }[]; readonly defaultStmts: readonly Stmt[] }
  | { readonly tag: 'raise'; readonly valAtom: string; readonly raiseLoc?: string }
  | { readonly tag: 'ret'; readonly expr: string };

function isStmtTerminator(s: Stmt): boolean {
  switch (s.tag) {
    case 'raise':
    case 'ret':
    case 'tail-call':
    case 'tail-self-call':
      return true;
    case 'inline-if': {
      let cur: Stmt = s;
      while (cur.tag === 'inline-if') {
        if (!isListTerminated(cur.thenStmts)) return false;
        if (cur.elseStmts.length === 0) return false;
        cur = cur.elseStmts[cur.elseStmts.length - 1];
      }
      return isStmtTerminator(cur);
    }
    case 'inline-cases':
      return isListTerminated(s.defaultStmts) && s.cases.every((c) => isListTerminated(c.stmts));
    default:
      return false;
  }
}

function isListTerminated(stmts: readonly Stmt[]): boolean {
  return stmts.length > 0 && isStmtTerminator(stmts[stmts.length - 1]);
}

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
  if (!raw || raw.startsWith('$')) return undefined;
  return surfaceScopeName(raw);
}

function unwrapErased(e0: Expr): Expr {
  let cur = e0;
  for (;;) {
    if (
      cur.tag === 'sub' ||
      cur.tag === 'inst-fields' ||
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
    if (cur.tag === 'skipped-cast') {
      cur = cur.val;
      continue;
    }
    return cur;
  }
}

function unwrapMethValFn(fnBody: Expr): Extract<Expr, { tag: 'lam' }> {
  const inner = unwrapErased(fnBody);
  if (inner.tag !== 'lam') {
    throw new Error(`Expected lam inside meth-val, got ${inner.tag}`);
  }
  return inner;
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
        stack.push(e.body);
        break;
      case 'meth-val':
        stack.push(e.fnBody);
        break;
      case 'rec-lam':
        for (const b of e.bodies) stack.push(b);
        break;
      case 'letrec':
        for (const b of e.bodies) stack.push(b);
        stack.push(e.body);
        break;
      case 'sub':
      case 'inst-fields':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'get-field-direct':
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
      case 'eq-step':
      case 'prim':
        for (const a of e.args) stack.push(a);
        break;
      case 'try-catch':
        stack.push(e.body, e.handler);
        break;
      case 'checked-cast':
        stack.push(e.val, e.cond);
        break;
      case 'skipped-cast':
        stack.push(e.val);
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
      case 'inst-fields':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'get-field-direct':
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
      case 'eq-step':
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
      case 'checked-cast':
        stack.push({ e: e.val, depth }, { e: e.cond, depth: depth + 1 });
        break;
      case 'skipped-cast':
        stack.push({ e: e.val, depth });
        break;
      case 'lam':
        stack.push({ e: e.body, depth: depth + e.params.length });
        break;
      case 'meth-val':
        stack.push({ e: e.fnBody, depth: depth + 1 });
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
        collectFreeBvars(e.fnBody, 1, adts, free);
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
      case 'inst-fields':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'get-field':
      case 'get-field-direct':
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
      case 'eq-step':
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
      case 'checked-cast':
        stack.push({ e: e.val, depth }, { e: e.cond, depth: depth + 1 });
        break;
      case 'skipped-cast':
        stack.push({ e: e.val, depth });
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

function renderPrimRhs(
  prim: PrimName,
  argAtoms: readonly string[],
  locStr?: string
): { readonly rhs: string; readonly inlineLoc: boolean } {
  const a = argAtoms[0];
  const b = argAtoms[1];
  const plain = (rhs: string) => ({ rhs, inlineLoc: false });
  const lazy = (rhs: string) => ({ rhs, inlineLoc: true });
  switch (prim) {
    case 'num-add': {
      const slow = wrapSlowLoc(locStr, `$rt.numAdd(${a}, ${b})`);
      if (isSmallIntAtom(b)) {
        return lazy(`(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} + ${b}) || 0 : ${slow})`);
      }
      if (isSmallIntAtom(a)) {
        return lazy(`(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} + ${b}) || 0 : ${slow})`);
      }
      return lazy(`(typeof ${a} === "number" && typeof ${b} === "number" && (${a} | 0) === ${a} && (${b} | 0) === ${b} ? (${a} + ${b}) || 0 : ${slow})`);
    }
    case 'num-sub': {
      const slow = wrapSlowLoc(locStr, `$rt.numSub(${a}, ${b})`);
      if (isSmallIntAtom(b)) {
        return lazy(`(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} - ${b}) || 0 : ${slow})`);
      }
      if (isSmallIntAtom(a)) {
        return lazy(`(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} - ${b}) || 0 : ${slow})`);
      }
      return lazy(`(typeof ${a} === "number" && typeof ${b} === "number" && (${a} | 0) === ${a} && (${b} | 0) === ${b} ? (${a} - ${b}) || 0 : ${slow})`);
    }
    case 'num-mul': {
      const slow = wrapSlowLoc(locStr, `$rt.numMul(${a}, ${b})`);
      if (isSmallIntAtom(b, 1000000)) {
        return lazy(`(typeof ${a} === "number" && (${a} | 0) === ${a} ? (${a} * ${b}) || 0 : ${slow})`);
      }
      if (isSmallIntAtom(a, 1000000)) {
        return lazy(`(typeof ${b} === "number" && (${b} | 0) === ${b} ? (${a} * ${b}) || 0 : ${slow})`);
      }
      return plain(`$rt.numMul(${a}, ${b})`);
    }
    case 'num-div':
      return plain(`$rt.numDiv(${a}, ${b})`);
    case 'num-lt':
      if (isSmallIntAtom(b)) return plain(`(typeof ${a} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`);
      if (isSmallIntAtom(a)) return plain(`(typeof ${b} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`);
      return plain(`(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} < ${b} : $rt.numLt(${a}, ${b}))`);
    case 'num-le':
      if (isSmallIntAtom(b)) return plain(`(typeof ${a} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`);
      if (isSmallIntAtom(a)) return plain(`(typeof ${b} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`);
      return plain(`(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} <= ${b} : $rt.numLe(${a}, ${b}))`);
    case 'num-gt':
      if (isSmallIntAtom(b)) return plain(`(typeof ${a} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`);
      if (isSmallIntAtom(a)) return plain(`(typeof ${b} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`);
      return plain(`(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} > ${b} : $rt.numGt(${a}, ${b}))`);
    case 'num-ge':
      if (isSmallIntAtom(b)) return plain(`(typeof ${a} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`);
      if (isSmallIntAtom(a)) return plain(`(typeof ${b} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`);
      return plain(`(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} >= ${b} : $rt.numGe(${a}, ${b}))`);
    case 'num-equal': {
      const slow = wrapSlowLoc(locStr, `$rt.numEqual(${a}, ${b})`);
      if (isSmallIntAtom(b)) return lazy(`(typeof ${a} === "number" ? ${a} === ${b} : ${slow})`);
      if (isSmallIntAtom(a)) return lazy(`(typeof ${b} === "number" ? ${a} === ${b} : ${slow})`);
      return lazy(`(typeof ${a} === "number" && typeof ${b} === "number" ? ${a} === ${b} : ${slow})`);
    }
    case 'str-equal':
      return plain(`(${a} === ${b})`);
    case 'str-append':
      return plain(`(${a} + ${b})`);
    case 'str-length':
      return plain(`${a}.length`);
    case 'bool-not':
      return plain(`(!${a})`);
    case 'is-boolean':
      return plain(`(typeof ${a} === "boolean")`);
    case 'is-string':
      return plain(`(typeof ${a} === "string")`);
    case 'is-nothing':
      return plain(`(${a} === $NOTHING)`);
    default:
      return plain(`$prims[${escapeJsString(prim)}](${argAtoms.join(', ')})`);
  }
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

function truncateAfterTerminator(stmts: readonly Stmt[]): Stmt[] {
  const out: Stmt[] = [];
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (s.tag === 'inline-if') {
      const chain: { cond: string; thenStmts: Stmt[] }[] = [];
      let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = s;
      let tailElse: readonly Stmt[] = [];
      while (curIf !== null) {
        chain.push({ cond: curIf.cond, thenStmts: truncateAfterTerminator(curIf.thenStmts) });
        if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
          curIf = curIf.elseStmts[0];
        } else {
          tailElse = truncateAfterTerminator(curIf.elseStmts);
          curIf = null;
        }
      }
      let accElse: Stmt[] = [...tailElse];
      for (let k = chain.length - 1; k >= 0; k--) {
        accElse = [{ tag: 'inline-if', cond: chain[k].cond, thenStmts: chain[k].thenStmts, elseStmts: accElse }];
      }
      const nextIf = accElse[0];
      out.push(nextIf);
      if (isStmtTerminator(nextIf)) break;
      continue;
    }
    if (s.tag === 'inline-cases') {
      const nextCases: Stmt = {
        tag: 'inline-cases',
        scrutVar: s.scrutVar,
        cases: s.cases.map((c) => ({ varIdx: c.varIdx, stmts: truncateAfterTerminator(c.stmts) })),
        defaultStmts: truncateAfterTerminator(s.defaultStmts),
      };
      out.push(nextCases);
      if (isStmtTerminator(nextCases)) break;
      continue;
    }
    out.push(s);
    if (isStmtTerminator(s)) break;
  }
  return out;
}

function countStmtTreeInfo(stmts: readonly Stmt[]): {
  capturingCalls: number;
  tailCalls: number;
  hasTailSelfCall: boolean;
  totalNodes: number;
} {
  let capturingCalls = 0;
  let tailCalls = 0;
  let hasTailSelfCall = false;
  let totalNodes = 0;
  const worklist: (readonly Stmt[])[] = [stmts];
  while (worklist.length > 0) {
    const list = worklist.pop()!;
    for (const s of list) {
      totalNodes++;
      switch (s.tag) {
        case 'call':
          capturingCalls++;
          break;
        case 'tail-call':
          tailCalls++;
          break;
        case 'tail-self-call':
          hasTailSelfCall = true;
          break;
        case 'inline-if':
          worklist.push(s.elseStmts, s.thenStmts);
          break;
        case 'inline-cases':
          worklist.push(s.defaultStmts);
          for (let ci = s.cases.length - 1; ci >= 0; ci--) worklist.push(s.cases[ci].stmts);
          break;
        default:
          break;
      }
    }
  }
  return { capturingCalls, tailCalls, hasTailSelfCall, totalNodes };
}

function evalFewSuspendCost(stmts: readonly Stmt[]): {
  readonly ok: boolean;
  readonly maxPathCalls: number;
  readonly emittedNodes: number;
} {
  let emittedNodes = 0;
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (s.tag === 'call') {
      const r = evalFewSuspendCost(stmts.slice(i + 1));
      const maxRestNodes = r.maxPathCalls === 0 ? 32 : r.maxPathCalls === 1 ? 26 : 18;
      if (!r.ok || 1 + r.maxPathCalls > 3 || r.emittedNodes > maxRestNodes) {
        return { ok: false, maxPathCalls: 99, emittedNodes: 999 };
      }
      return {
        ok: true,
        maxPathCalls: 1 + r.maxPathCalls,
        emittedNodes: emittedNodes + 2 + 2 * r.emittedNodes,
      };
    }
    if (s.tag === 'inline-if') {
      let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = s;
      let chainNodes = 0;
      let maxBranchCalls = 0;
      while (curIf !== null) {
        chainNodes++;
        const t = evalFewSuspendCost(curIf.thenStmts);
        if (!t.ok) return t;
        chainNodes += t.emittedNodes;
        if (t.maxPathCalls > maxBranchCalls) maxBranchCalls = t.maxPathCalls;
        if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
          curIf = curIf.elseStmts[0];
        } else {
          const e = evalFewSuspendCost(curIf.elseStmts);
          if (!e.ok) return e;
          chainNodes += e.emittedNodes;
          if (e.maxPathCalls > maxBranchCalls) maxBranchCalls = e.maxPathCalls;
          curIf = null;
        }
      }
      if (maxBranchCalls > 0 && i !== stmts.length - 1) {
        return { ok: false, maxPathCalls: 99, emittedNodes: 999 };
      }
      emittedNodes += chainNodes;
      if (maxBranchCalls > 0) {
        return { ok: true, maxPathCalls: maxBranchCalls, emittedNodes };
      }
      continue;
    }
    if (s.tag === 'inline-cases') {
      let maxArmCalls = 0;
      let casesNodes = 1;
      for (const c of s.cases) {
        const cr = evalFewSuspendCost(c.stmts);
        if (!cr.ok) return cr;
        if (cr.maxPathCalls > maxArmCalls) maxArmCalls = cr.maxPathCalls;
        casesNodes += cr.emittedNodes;
      }
      const dr = evalFewSuspendCost(s.defaultStmts);
      if (!dr.ok) return dr;
      if (dr.maxPathCalls > maxArmCalls) maxArmCalls = dr.maxPathCalls;
      casesNodes += dr.emittedNodes;
      if (maxArmCalls > 0 && i !== stmts.length - 1) {
        return { ok: false, maxPathCalls: 99, emittedNodes: 999 };
      }
      emittedNodes += casesNodes;
      if (maxArmCalls > 0) {
        return { ok: true, maxPathCalls: maxArmCalls, emittedNodes };
      }
      continue;
    }
    emittedNodes++;
  }
  return { ok: true, maxPathCalls: 0, emittedNodes };
}

function canRenderHybridSync(stmts: readonly Stmt[], disableFewSuspend: boolean = false): boolean {
  if (stmts.length === 0) return false;
  for (let i = 0; i < stmts.length - 1; i++) {
    const s = stmts[i];
    if (s.tag === 'call' || s.tag === 'tail-call' || s.tag === 'tail-self-call') return false;
    if ((s.tag === 'inline-if' || s.tag === 'inline-cases') && countStmtTreeInfo([s]).capturingCalls > 0) {
      return false;
    }
  }
  const last = stmts[stmts.length - 1];
  if (!isStmtTerminator(last)) return false;
  const branchIsSyncable = (br: readonly Stmt[]): boolean =>
    countStmtTreeInfo(br).capturingCalls === 0 ||
    (!disableFewSuspend && evalFewSuspendCost(br).ok) ||
    canRenderHybridSync(br, disableFewSuspend);
  if (last.tag === 'inline-if') {
    return branchIsSyncable(last.thenStmts) || branchIsSyncable(last.elseStmts);
  }
  if (last.tag === 'inline-cases') {
    return branchIsSyncable(last.defaultStmts) || last.cases.some((c) => branchIsSyncable(c.stmts));
  }
  return false;
}

function distributeShortTails(stmts: readonly Stmt[]): Stmt[] {
  const mapped: Stmt[] = stmts.map((s) => {
    if (s.tag === 'inline-if') {
      const chain: { cond: string; thenStmts: Stmt[] }[] = [];
      let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = s;
      let tailElse: Stmt[] = [];
      while (curIf !== null) {
        chain.push({ cond: curIf.cond, thenStmts: distributeShortTails(curIf.thenStmts) });
        if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
          curIf = curIf.elseStmts[0];
        } else {
          tailElse = distributeShortTails(curIf.elseStmts);
          curIf = null;
        }
      }
      let accElse = tailElse;
      for (let k = chain.length - 1; k >= 0; k--) {
        accElse = [{ tag: 'inline-if', cond: chain[k].cond, thenStmts: chain[k].thenStmts, elseStmts: accElse }];
      }
      return accElse[0];
    }
    if (s.tag === 'inline-cases') {
      return {
        tag: 'inline-cases',
        scrutVar: s.scrutVar,
        cases: s.cases.map((c) => ({ varIdx: c.varIdx, stmts: distributeShortTails(c.stmts) })),
        defaultStmts: distributeShortTails(s.defaultStmts),
      };
    }
    return s;
  });

  for (let i = Math.max(0, mapped.length - 3); i <= mapped.length - 2; i++) {
    const s = mapped[i];
    if (s.tag !== 'inline-if' && s.tag !== 'inline-cases') continue;
    if (isStmtTerminator(s)) continue;
    if (countStmtTreeInfo([s]).capturingCalls === 0) continue;
    const tail = mapped.slice(i + 1);
    if (!isListTerminated(tail)) continue;
    const tailInfo = countStmtTreeInfo(tail);
    if (tailInfo.capturingCalls > 0 || tailInfo.totalNodes > 3) continue;
    if (s.tag === 'inline-if') {
      const nextIf: Stmt = {
        tag: 'inline-if',
        cond: s.cond,
        thenStmts: isListTerminated(s.thenStmts) ? s.thenStmts : distributeShortTails([...s.thenStmts, ...tail]),
        elseStmts: isListTerminated(s.elseStmts) ? s.elseStmts : distributeShortTails([...s.elseStmts, ...tail]),
      };
      return [...mapped.slice(0, i), nextIf];
    }
    let openArms = isListTerminated(s.defaultStmts) ? 0 : 1;
    for (const c of s.cases) {
      if (!isListTerminated(c.stmts)) openArms++;
    }
    const maxOpenArms = tailInfo.totalNodes === 1 ? 64 : 6;
    if (openArms > maxOpenArms) continue;
    const nextCases: Stmt = {
      tag: 'inline-cases',
      scrutVar: s.scrutVar,
      cases: s.cases.map((c) => ({
        varIdx: c.varIdx,
        stmts: isListTerminated(c.stmts) ? c.stmts : distributeShortTails([...c.stmts, ...tail]),
      })),
      defaultStmts: isListTerminated(s.defaultStmts) ? s.defaultStmts : distributeShortTails([...s.defaultStmts, ...tail]),
    };
    return [...mapped.slice(0, i), nextCases];
  }
  return mapped;
}

function classifyFunctionTier(
  stmts: readonly Stmt[],
  allowFlat: boolean,
  noGas: boolean,
  disabled: DisabledTierFlags = NO_DISABLED_TIERS
): { readonly tier: FunctionTier; readonly hasTailSelfCall: boolean } {
  const info = countStmtTreeInfo(stmts);
  if (info.capturingCalls === 0) {
    if (!disabled.flat && allowFlat && info.tailCalls === 0 && (!info.hasTailSelfCall || noGas)) {
      return { tier: 'flat', hasTailSelfCall: info.hasTailSelfCall };
    }
    if (!disabled.tailFlat) {
      return { tier: 'tail-flat', hasTailSelfCall: info.hasTailSelfCall };
    }
    return { tier: 'async', hasTailSelfCall: info.hasTailSelfCall };
  }
  if (!disabled.fewSuspend && evalFewSuspendCost(stmts).ok) {
    return { tier: 'few-suspend', hasTailSelfCall: info.hasTailSelfCall };
  }
  if (!disabled.hybrid && canRenderHybridSync(stmts, disabled.fewSuspend)) {
    return { tier: 'hybrid', hasTailSelfCall: info.hasTailSelfCall };
  }
  return { tier: 'async', hasTailSelfCall: info.hasTailSelfCall };
}

function optimizeFunctionStmts(
  rawStmts: readonly Stmt[],
  localCount: number,
  paramCount: number,
  allowFlat: boolean,
  noGas: boolean,
  disabled: DisabledTierFlags = NO_DISABLED_TIERS
): { readonly stmts: Stmt[]; readonly extraLocals: string[]; readonly tier: FunctionTier; readonly hasTailSelfCall: boolean } {
  let root = truncateAfterTerminator(rawStmts);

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
        case 'tail-call':
          forEachLocalUse(s.callExpr, (u) => {
            useCounts[u]++;
          });
          break;
        case 'tail-self-call':
          for (let p = 0; p < paramCount; p++) defCounts[p]++;
          for (const tv of s.tmpVars) {
            forEachLocalUse(tv, (u) => {
              useCounts[u]++;
            });
          }
          break;
        case 'inline-if': {
          let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = s;
          while (curIf !== null) {
            forEachLocalUse(curIf.cond, (u) => {
              useCounts[u]++;
            });
            countStmtList(curIf.thenStmts);
            if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
              curIf = curIf.elseStmts[0];
            } else {
              countStmtList(curIf.elseStmts);
              curIf = null;
            }
          }
          break;
        }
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

  countStmtList(root);

  function pruneDeadPureList(stmts: readonly Stmt[]): { list: Stmt[]; changed: boolean } {
    let changed = false;
    const rev: Stmt[] = [];
    for (let i = stmts.length - 1; i >= 0; i--) {
      const s = stmts[i];
      if (s.tag === 'inline-if') {
        const chain: Extract<Stmt, { tag: 'inline-if' }>[] = [];
        let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = s;
        let tailElseRaw: readonly Stmt[] = [];
        while (curIf !== null) {
          chain.push(curIf);
          if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
            curIf = curIf.elseStmts[0];
          } else {
            tailElseRaw = curIf.elseStmts;
            curIf = null;
          }
        }
        const tailRes = pruneDeadPureList(tailElseRaw);
        let chainChanged = tailRes.changed;
        let accElse: readonly Stmt[] = tailRes.list;
        for (let k = chain.length - 1; k >= 0; k--) {
          const arm = chain[k];
          const tRes = pruneDeadPureList(arm.thenStmts);
          if (tRes.changed || chainChanged) {
            chainChanged = true;
            accElse = [{ tag: 'inline-if', cond: arm.cond, thenStmts: tRes.list, elseStmts: accElse }];
          } else {
            accElse = [arm];
          }
        }
        if (chainChanged) changed = true;
        rev.push(accElse[0]);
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
    const res = pruneDeadPureList(root);
    if (res.changed) {
      root = res.list;
      prunedAny = true;
    }
  }

  const preTier = classifyFunctionTier(root, allowFlat, noGas, disabled);
  const isFlat = preTier.tier === 'flat';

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
        const chain: { cond: string; thenStmts: Stmt[] }[] = [];
        let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = cur;
        let tailElse: Stmt[] = [];
        while (curIf !== null) {
          chain.push({ cond: curIf.cond, thenStmts: inlineStmtList(curIf.thenStmts) });
          if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
            curIf = curIf.elseStmts[0];
          } else {
            tailElse = inlineStmtList(curIf.elseStmts);
            curIf = null;
          }
        }
        let accElse = tailElse;
        for (let k = chain.length - 1; k >= 0; k--) {
          const tList = chain[k].thenStmts;
          const eList = accElse;
          const armCond = chain[k].cond;
          if (
            tList.length === 1 &&
            eList.length === 1 &&
            tList[0].tag === 'assign' &&
            eList[0].tag === 'assign' &&
            !tList[0].flatCallLoc &&
            !eList[0].flatCallLoc &&
            tList[0].lhs === eList[0].lhs &&
            tList[0].rhs.length + eList[0].rhs.length + armCond.length <= 160
          ) {
            const tA = tList[0];
            const eA = eList[0];
            const lhsIdx = parseLocalIdx(tA.lhs);
            if (lhsIdx >= 0) defCounts[lhsIdx]--;
            accElse = [
              {
                tag: 'assign',
                lhs: tA.lhs,
                rhs: `(${armCond} ? ${wrapInlineRhs(tA.rhs)} : ${wrapInlineRhs(eA.rhs)})`,
                pure: Boolean(tA.pure && eA.pure),
              },
            ];
          } else {
            accElse = [{ tag: 'inline-if', cond: armCond, thenStmts: tList, elseStmts: eList }];
          }
        }
        cur = accElse[0];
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
          (cur.tag === 'tail-call' && cur.callLoc !== undefined) ||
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
              callLoc: cur.callLoc,
            };
          }
          break;
        }
        case 'tail-call': {
          const nextCall = tryInlineWindowIntoExpr(cur.callExpr);
          if (nextCall !== cur.callExpr) {
            cur = {
              tag: 'tail-call',
              callExpr: nextCall,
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

  root = inlineStmtList(root);
  if (countStmtTreeInfo(root).capturingCalls > 0) {
    root = distributeShortTails(root);
  }
  const finalTier = classifyFunctionTier(root, allowFlat, noGas, disabled);

  const liveExtraLocals: string[] = [];
  for (let i = paramCount; i < localCount; i++) {
    if (defCounts[i] > 0 || useCounts[i] > 0) {
      liveExtraLocals.push(`l${i}`);
    }
  }
  return {
    stmts: root,
    extraLocals: liveExtraLocals,
    tier: finalTier.tier,
    hasTailSelfCall: finalTier.hasTailSelfCall,
  };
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
  rawKnownFlatGvars: Map<number, number>,
  cgOpts?: CodegenOptions,
  relocCtx?: RelocatableUnitContext
) {
  const noGas = Boolean(cgOpts?.noGas);
  const disabledTiers = parseDisabledTiers(cgOpts?.disabledTiers);
  const knownFlatGvars = disabledTiers.flat ? new Map<number, number>() : rawKnownFlatGvars;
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
  ): { entryName: string; code: string; isFlat: boolean } {
    const entryName = baseName;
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
    const rootStmts: Stmt[] = [];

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
      buf: Stmt[],
      inTailPos: boolean = false
    ): string {
      const push = (s: Stmt): void => {
        buf.push(s);
      };

      const pushLoc = (loc?: Expr['loc']): void => {
        const le = internLoc(loc);
        if (le !== undefined) {
          buf.push({ tag: 'loc', locExpr: le });
        }
      };

      const envFlatFlags = (): (number | undefined)[] => env.map((x) => x.flatArity);

      switch (e.tag) {
        case 'sub':
        case 'inst-fields':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
          return lowerInto(e.expr, env, buf, inTailPos);
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          return lowerInto(e.body, env, buf, inTailPos);
        case 'skipped-cast':
          return lowerInto(e.val, env, buf, inTailPos);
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
          const inner = unwrapMethValFn(e.fnBody);
          const factoryExpr = compileMethFactory(inner.params.length, inner.body, env);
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
          return lowerInto(e.body, [...fnSlots, ...env], buf, inTailPos);
        }
        case 'tuple': {
          const elemAtoms = e.elems.map((el) => lowerInto(el, env, buf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTuple([${elemAtoms.join(', ')}])`, pure: true });
          return slot;
        }
        case 'tuple-get': {
          const tupAtom = lowerInto(e.tup, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${tupAtom}.elems[${e.idx}]`, pure: true });
          return slot;
        }
        case 'record': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, buf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRecord([${fieldPairs.join(', ')}])`, pure: true });
          return slot;
        }
        case 'rec-extend': {
          const baseAtom = lowerInto(e.base, env, buf);
          const updatePairs = e.updates.map((f) => {
            const fAtom = lowerInto(f.expr, env, buf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.recExtend(${baseAtom}, [${updatePairs.join(', ')}])` });
          return slot;
        }
        case 'get-field': {
          const objAtom = lowerInto(e.expr, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getField(${objAtom}, ${escapeJsString(e.field)})` });
          return slot;
        }
        case 'get-field-direct': {
          const objAtom = lowerInto(e.expr, env, buf);
          const slot = allocLocal();
          const prop =
            /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(e.field) && e.field !== '__proto__'
              ? `.${e.field}`
              : `[${escapeJsString(e.field)}]`;
          push({ tag: 'assign', lhs: slot, rhs: `${objAtom}.dict${prop}`, pure: true });
          return slot;
        }
        case 'row-lit': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, buf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow([${fieldPairs.join(', ')}])` });
          return slot;
        }
        case 'row-lit1': {
          const colAtom = lowerInto(e.col, env, buf);
          const valAtom = lowerInto(e.val, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow1(${colAtom}, ${valAtom})` });
          return slot;
        }
        case 'row-get': {
          const rowAtom = lowerInto(e.row, env, buf);
          const colAtom = lowerInto(e.col, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowGet(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-has': {
          const rowAtom = lowerInto(e.row, env, buf);
          const colAtom = lowerInto(e.col, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowHas(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-col-count': {
          const rowAtom = lowerInto(e.row, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColCount(${rowAtom})` });
          return slot;
        }
        case 'row-col-name-n': {
          const rowAtom = lowerInto(e.row, env, buf);
          const idxAtom = lowerInto(e.idx, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColNameN(${rowAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-lit': {
          const colJs = `[${e.cols.map(escapeJsString).join(', ')}]`;
          const rowArrays = e.rows.map((r) => {
            const cellAtoms = r.map((c) => lowerInto(c, env, buf));
            return `[${cellAtoms.join(', ')}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTable(${colJs}, [${rowArrays.join(', ')}])` });
          return slot;
        }
        case 'table-empty1': {
          const colAtom = lowerInto(e.col, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty1(${colAtom})` });
          return slot;
        }
        case 'table-empty-from-row': {
          const rowAtom = lowerInto(e.row, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmptyFromRow(${rowAtom})` });
          return slot;
        }
        case 'table-len': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableLen(${tblAtom})` });
          return slot;
        }
        case 'table-col-count': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColCount(${tblAtom})` });
          return slot;
        }
        case 'table-col-name-n': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const idxAtom = lowerInto(e.idx, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColNameN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-row-n': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const idxAtom = lowerInto(e.idx, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRowN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-cell': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const rIdxAtom = lowerInto(e.rowIdx, env, buf);
          const colAtom = lowerInto(e.col, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCell(${tblAtom}, ${rIdxAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-cell-index': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const rIdxAtom = lowerInto(e.rowIdx, env, buf);
          const cIdxAtom = lowerInto(e.colIdx, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCellIndex(${tblAtom}, ${rIdxAtom}, ${cIdxAtom})` });
          return slot;
        }
        case 'table-row': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const argAtoms = e.args.map((a) => lowerInto(a, env, buf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRow(${tblAtom}, [${argAtoms.join(', ')}])` });
          return slot;
        }
        case 'table-empty': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty(${tblAtom})` });
          return slot;
        }
        case 'table-add-row': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const rowAtom = lowerInto(e.row, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableAddRow(${tblAtom}, ${rowAtom})` });
          return slot;
        }
        case 'table-stack': {
          const t1Atom = lowerInto(e.t1, env, buf);
          const t2Atom = lowerInto(e.t2, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableStack(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-hconcat': {
          const t1Atom = lowerInto(e.t1, env, buf);
          const t2Atom = lowerInto(e.t2, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableHConcat(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-replace-col': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const colAtom = lowerInto(e.col, env, buf);
          const vtAtom = lowerInto(e.valsTbl, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableReplaceCol(${tblAtom}, ${colAtom}, ${vtAtom})` });
          return slot;
        }
        case 'table-drop': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const colAtom = lowerInto(e.col, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableDrop(${tblAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-rename': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const oldAtom = lowerInto(e.oldCol, env, buf);
          const newAtom = lowerInto(e.newCol, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRename(${tblAtom}, ${oldAtom}, ${newAtom})` });
          return slot;
        }
        case 'table-select': {
          const tblAtom = lowerInto(e.tbl, env, buf);
          const colAtoms = e.cols.map((c) => lowerInto(c, env, buf));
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
          const initAtom = lowerInto(e.init, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocRef(${initAtom})` });
          return slot;
        }
        case 'alloc-uninit': {
          const slot = allocLocal();
          const arg = e.name !== undefined ? JSON.stringify(e.name) : '';
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocUninit(${arg})` });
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
          const rAtom = lowerInto(e.refExpr, env, buf);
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
              const vAtom = lowerInto(e.val, env, buf);
              push({ tag: 'assign', lhs: sl.sym, rhs: vAtom });
              return '$NOTHING';
            }
            if (sl.refKind === 'init-ref') {
              const vAtom = lowerInto(e.val, env, buf);
              push({ tag: 'expr', code: `${sl.sym}.val = ${vAtom};` });
              return '$NOTHING';
            }
          }
          const rAtom = lowerInto(e.refExpr, env, buf);
          const vAtom = lowerInto(e.val, env, buf);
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
          const elAtoms = e.elems.map((el) => lowerInto(el, env, buf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRawArray([${elAtoms.join(', ')}])` });
          return slot;
        }
        case 'raw-array-of': {
          const initAtom = lowerInto(e.init, env, buf);
          const cntAtom = lowerInto(e.count, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayOf(${initAtom}, ${cntAtom})` });
          return slot;
        }
        case 'raw-array-get': {
          const arrAtom = lowerInto(e.arr, env, buf);
          const idxAtom = lowerInto(e.idx, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayGet(${arrAtom}, ${idxAtom})` });
          return slot;
        }
        case 'raw-array-set': {
          const arrAtom = lowerInto(e.arr, env, buf);
          const idxAtom = lowerInto(e.idx, env, buf);
          const valAtom = lowerInto(e.val, env, buf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArraySet(${arrAtom}, ${idxAtom}, ${valAtom})` });
          return slot;
        }
        case 'raw-array-len': {
          const arrAtom = lowerInto(e.arr, env, buf);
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
          const argAtoms = e.args.map((a) => lowerInto(a, env, buf));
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
          const valAtom = lowerInto(e.expr, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isAdt(${valAtom}, ${resolveAdtIdExpr(e.adtId)})`, pure: true });
          return slot;
        }
        case 'is-variant': {
          const valAtom = lowerInto(e.expr, env, buf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isVariant(${valAtom}, ${resolveAdtIdExpr(e.adtId)}, ${e.varIdx})`, pure: true });
          return slot;
        }
        case 'as-tag': {
          const scrutAtom = lowerInto(e.scrut, env, buf, false);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom, pure: true });
          const condExpr = renderGroundTagTest(e.groundTag, scrutSlot, resolveAdtIdExpr);
          if (inTailPos) {
            const thenStmts: Stmt[] = [{ tag: 'ret', expr: scrutSlot }];
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts, true);
            if (!isListTerminated(elseStmts)) {
              elseStmts.push({ tag: 'ret', expr: elseAtom });
            }
            push({ tag: 'inline-if', cond: condExpr, thenStmts, elseStmts });
            return '$NOTHING';
          }
          const resSlot = allocLocal();
          const thenStmts: Stmt[] = [{ tag: 'assign', lhs: resSlot, rhs: scrutSlot, pure: true }];
          const elseStmts: Stmt[] = [];
          const elseAtom = lowerInto(e.elseBranch, env, elseStmts, false);
          if (!isListTerminated(elseStmts)) {
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom, pure: true });
          }
          push({ tag: 'inline-if', cond: condExpr, thenStmts, elseStmts });
          return resSlot;
        }
        case 'cases': {
          const scrutAtom = lowerInto(e.scrut, env, buf, false);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom, pure: true });
          const resSlot = inTailPos ? '' : allocLocal();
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
            if (!isListTerminated(brStmts)) {
              if (inTailPos) {
                brStmts.push({ tag: 'ret', expr: bAtom });
              } else {
                brStmts.push({ tag: 'assign', lhs: resSlot, rhs: bAtom, pure: true });
              }
            }
            inlineCases.push({ varIdx: br.varIdx, stmts: brStmts });
          }
          const defStmts: Stmt[] = [];
          if (e.elseBranch !== undefined) {
            const eAtom = lowerInto(e.elseBranch, env, defStmts, inTailPos);
            if (!isListTerminated(defStmts)) {
              if (inTailPos) {
                defStmts.push({ tag: 'ret', expr: eAtom });
              } else {
                defStmts.push({ tag: 'assign', lhs: resSlot, rhs: eAtom, pure: true });
              }
            }
          } else {
            defStmts.push({ tag: 'raise', valAtom: escapeJsString('cases: unmatched variant'), raiseLoc: internLoc(e.loc) });
          }
          push({ tag: 'inline-cases', scrutVar: scrutSlot, cases: inlineCases, defaultStmts: defStmts });
          return inTailPos ? '$NOTHING' : resSlot;
        }
        case 'let': {
          let cur: Expr = e;
          let curEnv = env;
          while (cur.tag === 'let') {
            const uVal = unwrapErased(cur.val);
            if (uVal.tag === 'alloc-ref') {
              const refClass = classifyLocalRef(cur.body, adts);
              const initAtom = lowerInto(uVal.init, curEnv, buf, false);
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
            const valAtom = lowerInto(cur.val, curEnv, buf, false);
            const slot = allocLocal();
            push({ tag: 'assign', lhs: slot, rhs: valAtom, pure: true });
            curEnv = [{ sym: slot, flatArity: aliasFlat }, ...curEnv];
            cur = cur.body;
          }
          return lowerInto(cur, curEnv, buf, inTailPos);
        }
        case 'seq': {
          let cur: Expr = e;
          while (cur.tag === 'seq') {
            lowerInto(cur.first, env, buf, false);
            cur = cur.second;
          }
          return lowerInto(cur, env, buf, inTailPos);
        }
        case 'if': {
          const resSlot = inTailPos ? '$NOTHING' : allocLocal();
          const arms: { condAtom: string; thenStmts: Stmt[]; elsePrefixBuf: Stmt[] }[] = [];
          let cur: Expr = e;
          let condTargetBuf: Stmt[] = buf;
          while (cur.tag === 'if') {
            const condAtom = lowerInto(cur.cond, env, condTargetBuf, false);
            const uThen = unwrapErased(cur.thenBranch);
            const uElse = unwrapErased(cur.elseBranch);
            if (uThen.tag === 'if' && uElse.tag !== 'if') {
              const elseStmts: Stmt[] = [];
              const elseAtom = lowerInto(cur.elseBranch, env, elseStmts, inTailPos);
              if (!isListTerminated(elseStmts)) {
                if (inTailPos) {
                  elseStmts.push({ tag: 'ret', expr: elseAtom });
                } else {
                  elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom, pure: true });
                }
              }
              const nextThenAsElseBuf: Stmt[] = [];
              arms.push({ condAtom: `!${wrapInlineRhs(condAtom)}`, thenStmts: elseStmts, elsePrefixBuf: nextThenAsElseBuf });
              condTargetBuf = nextThenAsElseBuf;
              cur = uThen;
              continue;
            }
            const thenStmts: Stmt[] = [];
            const thenAtom = lowerInto(cur.thenBranch, env, thenStmts, inTailPos);
            if (!isListTerminated(thenStmts)) {
              if (inTailPos) {
                thenStmts.push({ tag: 'ret', expr: thenAtom });
              } else {
                thenStmts.push({ tag: 'assign', lhs: resSlot, rhs: thenAtom, pure: true });
              }
            }
            const nextElseBuf: Stmt[] = [];
            arms.push({ condAtom, thenStmts, elsePrefixBuf: nextElseBuf });
            condTargetBuf = nextElseBuf;
            cur = unwrapErased(cur.elseBranch);
          }
          const finalAtom = lowerInto(cur, env, condTargetBuf, inTailPos);
          if (!isListTerminated(condTargetBuf)) {
            if (inTailPos) {
              condTargetBuf.push({ tag: 'ret', expr: finalAtom });
            } else {
              condTargetBuf.push({ tag: 'assign', lhs: resSlot, rhs: finalAtom, pure: true });
            }
          }
          for (let k = arms.length - 1; k >= 1; k--) {
            arms[k - 1].elsePrefixBuf.push({
              tag: 'inline-if',
              cond: arms[k].condAtom,
              thenStmts: arms[k].thenStmts,
              elseStmts: arms[k].elsePrefixBuf,
            });
          }
          push({
            tag: 'inline-if',
            cond: arms[0].condAtom,
            thenStmts: arms[0].thenStmts,
            elseStmts: arms[0].elsePrefixBuf,
          });
          return resSlot;
        }
        case 'prim': {
          if (
            e.args.length === 2 &&
            PRIM_TYPES[e.prim].exec !== 'pausable' &&
            e.args[0].tag === 'prim' &&
            PRIM_TYPES[e.args[0].prim].exec !== 'pausable'
          ) {
            const chain: Extract<Expr, { tag: 'prim' }>[] = [];
            let cur: Expr = e;
            while (
              cur.tag === 'prim' &&
              cur.args.length === 2 &&
              PRIM_TYPES[cur.prim].exec !== 'pausable'
            ) {
              chain.push(cur);
              cur = cur.args[0];
            }
            let accAtom = lowerInto(cur, env, buf, false);
            for (let k = chain.length - 1; k >= 0; k--) {
              const arm = chain[k];
              const rAtom = lowerInto(arm.args[1], env, buf, false);
              const armExec = PRIM_TYPES[arm.prim].exec;
              const armLoc = internLoc(arm.loc);
              const armSlot = allocLocal();
              const needsLoc = armExec === 'sync-fallible';
              const rendered = renderPrimRhs(arm.prim, [accAtom, rAtom], needsLoc ? armLoc : undefined);
              if (needsLoc && !rendered.inlineLoc) {
                if (armLoc !== undefined) buf.push({ tag: 'loc', locExpr: armLoc });
              }
              buf.push({
                tag: 'assign',
                lhs: armSlot,
                rhs: rendered.rhs,
                pure: armExec === 'pure-total',
              });
              accAtom = armSlot;
            }
            return accAtom;
          }
          const pLoc = internLoc(e.loc);
          const exec = PRIM_TYPES[e.prim].exec;
          if (exec === 'pausable') {
            const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
            const callExpr = `$prims[${escapeJsString(e.prim)}](${argAtoms.join(', ')})`;
            if (inTailPos) {
              push({ tag: 'tail-call', callExpr, callLoc: pLoc });
              return '$NOTHING';
            }
            const resSlot = allocLocal();
            push({ tag: 'call', lhs: resSlot, callExpr, callLoc: pLoc });
            return resSlot;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
          const resSlot = allocLocal();
          const isPureTotal = exec === 'pure-total';
          const needsLoc = exec === 'sync-fallible';
          const rendered = renderPrimRhs(e.prim, argAtoms, needsLoc ? pLoc : undefined);
          if (needsLoc && !rendered.inlineLoc) {
            pushLoc(e.loc);
          }
          push({
            tag: 'assign',
            lhs: resSlot,
            rhs: rendered.rhs,
            pure: isPureTotal,
          });
          return resSlot;
        }
        case 'eq-step': {
          const sIdJs = resolveAdtIdExpr(e.eqStepAdtId);
          const rIdJs = resolveAdtIdExpr(e.eqResAdtId);
          const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
          const resSlot = allocLocal();
          pushLoc(e.loc);
          push({
            tag: 'assign',
            lhs: resSlot,
            rhs: `$rt.eqStep(${sIdJs}, ${rIdJs}, ${argAtoms.join(', ')})`,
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
                const aAtom = lowerInto(a, env, buf, false);
                const sl = allocLocal();
                push({ tag: 'assign', lhs: sl, rhs: aAtom, pure: true });
                argSlots.push({ sym: sl, flatArity: aFlat });
              }
            }
            return lowerInto(uFn.body, [...argSlots, ...env], buf, inTailPos);
          }
          if (inTailPos && matchesSelfCall(e.fn, e.args.length, env)) {
            const tmpVars: string[] = [];
            for (const a of e.args) {
              const aAtom = lowerInto(a, env, buf, false);
              const tv = allocLocal();
              push({ tag: 'assign', lhs: tv, rhs: aAtom, pure: true });
              tmpVars.push(tv);
            }
            push({ tag: 'tail-self-call', tmpVars, callLoc: internLoc(e.loc) });
            return '$NOTHING';
          }
          if (uFn.tag === 'gvar' && knownFlatGvars.get(uFn.idx) === e.args.length) {
            const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
            const resSlot = allocLocal();
            const directFlat = localFunGvars.get(uFn.idx);
            const calleeJs = directFlat && directFlat.arity === e.args.length ? directFlat.fnName : resolveGvarSlotExpr(uFn.idx);
            const fLoc = internLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${calleeJs}(${argAtoms.join(', ')})`, flatCallLoc: fLoc });
            return resSlot;
          }
          if (uFn.tag === 'bvar' && env[uFn.idx]?.flatArity === e.args.length) {
            const fnSym = env[uFn.idx].sym;
            const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
            const resSlot = allocLocal();
            const fLoc = internLoc(e.loc);
            push({ tag: 'assign', lhs: resSlot, rhs: `${fnSym}(${argAtoms.join(', ')})`, flatCallLoc: fLoc });
            return resSlot;
          }
          const directNonFlat = uFn.tag === 'gvar' ? localFunGvars.get(uFn.idx) : undefined;
          const fnAtom =
            directNonFlat && directNonFlat.arity === e.args.length
              ? directNonFlat.fnName
              : lowerInto(e.fn, env, buf, false);
          const argAtoms = e.args.map((a) => lowerInto(a, env, buf, false));
          const callExpr = `${fnAtom}(${argAtoms.join(', ')})`;
          const cLoc = internLoc(e.loc);
          if (inTailPos) {
            push({ tag: 'tail-call', callExpr, callLoc: cLoc });
            return '$NOTHING';
          }
          const resSlot = allocLocal();
          push({ tag: 'call', lhs: resSlot, callExpr, callLoc: cLoc });
          return resSlot;
        }
        case 'try-catch': {
          const bodyThunkExpr = compileLamFactory(0, e.body, env).expr;
          const bodySlot = allocLocal();
          push({ tag: 'assign', lhs: bodySlot, rhs: bodyThunkExpr, pure: true });
          const handlerFnExpr = compileTryHandlerExpr(e.handler, env);
          const handlerSlot = allocLocal();
          push({ tag: 'assign', lhs: handlerSlot, rhs: handlerFnExpr, pure: true });
          const callExpr = `$rt.runTryCatch(${bodySlot}, ${handlerSlot})`;
          if (inTailPos) {
            push({ tag: 'tail-call', callExpr });
            return '$NOTHING';
          }
          const resSlot = allocLocal();
          push({ tag: 'call', lhs: resSlot, callExpr });
          return resSlot;
        }
        case 'raise': {
          const valAtom = lowerInto(e.expr, env, buf, false);
          push({ tag: 'raise', valAtom, raiseLoc: internLoc(e.loc) });
          return '$NOTHING';
        }
        case 'checked-cast': {
          if (e.cond.tag === 'lit' && e.cond.lit.tag === 'bool' && e.cond.lit.val === true) {
            return lowerInto(e.val, env, buf, inTailPos);
          }
          const curFlats = env.map((x) => x.flatArity);
          const aliasFlat = inferExprFlatLamArity(e.val, curFlats, knownFlatGvars);
          const valAtom = lowerInto(e.val, env, buf, false);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: valAtom, pure: true });
          const castEnv: EnvSlot[] = [{ sym: slot, flatArity: aliasFlat }, ...env];
          const condAtom = lowerInto(e.cond, castEnv, buf, false);
          const failStmts: Stmt[] = [];
          const cLoc = internLoc(e.loc);
          if (cLoc) failStmts.push({ tag: 'expr', code: `$rt.curLoc = ${cLoc};` });
          failStmts.push({ tag: 'expr', code: `$rt.raisePredicateFailure(${escapeJsString(e.label)}, ${slot});` });
          push({ tag: 'inline-if', cond: `!${wrapInlineRhs(condAtom)}`, thenStmts: failStmts, elseStmts: [] });
          return slot;
        }
      }
    }

    const resultAtom = lowerInto(body, fullEnv, rootStmts, true);
    if (!isListTerminated(rootStmts)) {
      rootStmts.push({ tag: 'ret', expr: resultAtom });
    }

    const opt = optimizeFunctionStmts(rootStmts, localCount, paramCount, Boolean(unitOpts?.allowFlat), noGas, disabledTiers);
    const { stmts, extraLocals, tier, hasTailSelfCall } = opt;
    const isFlat = tier === 'flat';
    const isAsync = tier === 'async';
    const reenterThunkJs =
      paramVars.length === 0
        ? entryName
        : `function() { return ${entryName}(${paramVars.join(', ')}); }`;

    function renderInlineIfChain(
      headIf: Extract<Stmt, { tag: 'inline-if' }>,
      lines: string[],
      activeSpan: number | undefined,
      mode: RenderMode
    ): void {
      let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = headIf;
      let prefix = 'if';
      while (curIf !== null) {
        lines.push(`${prefix} (${curIf.cond}) {`);
        const tBody = renderStmtList(curIf.thenStmts, activeSpan, mode);
        if (tBody.length > 0) lines.push(tBody);
        if (curIf.elseStmts.length === 1 && curIf.elseStmts[0].tag === 'inline-if') {
          curIf = curIf.elseStmts[0];
          prefix = '} else if';
        } else {
          const eBody = renderStmtList(curIf.elseStmts, activeSpan, mode);
          if (eBody.length > 0) {
            lines.push(`} else {`);
            lines.push(eBody);
          }
          lines.push(`}`);
          curIf = null;
        }
      }
    }

    function renderStmtList(list: readonly Stmt[], inheritedSpan: number | undefined, mode: RenderMode): string {
      const lines: string[] = [];
      let activeSpan: number | undefined = inheritedSpan;
      const inAsync = mode === 'async-body' || mode === 'async-iife';
      for (let i = 0; i < list.length; i++) {
        const s = list[i];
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
          case 'letrec-init':
            lines.push(`{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
            break;
          case 'call': {
            const cSpan = s.callLoc !== undefined ? locExprToSpanIdx(s.callLoc) : undefined;
            activeSpan = undefined;
            lines.push(tagStmtLineWithSpans(`${s.lhs} = ${s.callExpr};`, cSpan, undefined));
            if (!inAsync) {
              const asyncRest = renderStmtList(list.slice(i + 1), undefined, 'few-resume');
              const syncRest =
                hasTailSelfCall && mode === 'sync-loop'
                  ? renderStmtList(list.slice(i + 1), undefined, 'sync-loop')
                  : asyncRest;
              lines.push(`if ($isP(${s.lhs})) {`);
              lines.push(`$rt.depth--;`);
              lines.push(`return $rt.thenLoc(${s.lhs}, ${s.callLoc ?? '0'}, function($v) {`);
              lines.push(`${s.lhs} = $v;`);
              if (asyncRest.length > 0) lines.push(asyncRest);
              lines.push(`});`);
              lines.push(`}`);
              if (syncRest.length > 0) lines.push(syncRest);
              return lines.join('\n');
            }
            lines.push(`if ($isP(${s.lhs})) { ${s.lhs} = await $rt.awaitLoc(${s.lhs}, ${s.callLoc ?? '0'}); }`);
            break;
          }
          case 'tail-call': {
            const cSpan = s.callLoc !== undefined ? locExprToSpanIdx(s.callLoc) : undefined;
            activeSpan = undefined;
            lines.push(`{`);
            lines.push(tagStmtLineWithSpans(`const $r = ${s.callExpr};`, cSpan, undefined));
            if (inAsync) {
              lines.push(`return $isP($r) ? await $rt.awaitLoc($r, ${s.callLoc ?? '0'}) : $r;`);
            } else {
              if (mode !== 'flat') lines.push(`$rt.depth--;`);
              lines.push(`return $isP($r) ? $rt.awaitLoc($r, ${s.callLoc ?? '0'}) : $r;`);
            }
            lines.push(`}`);
            break;
          }
          case 'tail-self-call': {
            if (mode === 'few-resume' || mode === 'async-iife') {
              const cSpan = s.callLoc !== undefined ? locExprToSpanIdx(s.callLoc) : undefined;
              if (mode === 'few-resume') lines.push(`$rt.depth--;`);
              lines.push(
                tagStmtLineWithSpans(
                  `return ${entryName}(${s.tmpVars.map(wrapInlineRhs).join(', ')});`,
                  cSpan,
                  activeSpan
                )
              );
              break;
            }
            for (let pi = 0; pi < paramVars.length; pi++) {
              if (paramVars[pi] !== s.tmpVars[pi]) {
                lines.push(`${paramVars[pi]} = ${s.tmpVars[pi]};`);
              }
            }
            if (!noGas) {
              if (mode === 'async-body') {
                lines.push(`if (--$rt.gas <= 0) { await $rt.yieldAsync(); }`);
              } else if (mode !== 'flat') {
                lines.push(`if (--$rt.gas <= 0) { $rt.depth--; return $rt.yieldReenter(${reenterThunkJs}); }`);
              }
            }
            lines.push(`continue $loop;`);
            break;
          }
          case 'inline-if':
            renderInlineIfChain(s, lines, activeSpan, mode);
            break;
          case 'inline-cases': {
            lines.push(`switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`case ${c.varIdx}: {`);
              const cBody = renderStmtList(c.stmts, activeSpan, mode);
              if (cBody.length > 0) lines.push(cBody);
              if (!isListTerminated(c.stmts)) lines.push(`break;`);
              lines.push(`}`);
            }
            lines.push(`default: {`);
            const dBody = renderStmtList(s.defaultStmts, activeSpan, mode);
            if (dBody.length > 0) lines.push(dBody);
            if (!isListTerminated(s.defaultStmts)) lines.push(`break;`);
            lines.push(`}`);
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
            if (mode === 'sync-loop' || mode === 'few-resume') {
              lines.push(`$rt.depth--;`);
            }
            lines.push(tagStmtLineWithSpans(`return ${s.expr};`, undefined, activeSpan));
            break;
        }
      }
      return lines.join('\n');
    }

    function renderHybridStmtList(list: readonly Stmt[], inheritedSpan?: number): string {
      const info = countStmtTreeInfo(list);
      if (info.capturingCalls === 0 || (!disabledTiers.fewSuspend && evalFewSuspendCost(list).ok)) {
        return renderStmtList(list, inheritedSpan, 'sync-loop');
      }
      if (canRenderHybridSync(list, disabledTiers.fewSuspend)) {
        const lines: string[] = [];
        let activeSpan: number | undefined = inheritedSpan;
        if (list.length > 1) {
          const prefixList = list.slice(0, list.length - 1);
          for (const ps of prefixList) {
            if (ps.tag === 'loc') {
              activeSpan = locExprToSpanIdx(ps.locExpr);
            } else if (ps.tag === 'assign' && ps.flatCallLoc !== undefined) {
              activeSpan = undefined;
            }
          }
          const prefixJs = renderStmtList(prefixList, inheritedSpan, 'sync-loop');
          if (prefixJs.length > 0) lines.push(prefixJs);
        }
        const last = list[list.length - 1];
        if (last.tag === 'inline-if') {
          let curIf: Extract<Stmt, { tag: 'inline-if' }> | null = last;
          let prefix = 'if';
          while (curIf !== null) {
            lines.push(`${prefix} (${curIf.cond}) {`);
            const tBody = renderHybridStmtList(curIf.thenStmts, activeSpan);
            if (tBody.length > 0) lines.push(tBody);
            if (
              curIf.elseStmts.length === 1 &&
              curIf.elseStmts[0].tag === 'inline-if' &&
              canRenderHybridSync(curIf.elseStmts, disabledTiers.fewSuspend)
            ) {
              curIf = curIf.elseStmts[0];
              prefix = '} else if';
            } else {
              const eBody = renderHybridStmtList(curIf.elseStmts, activeSpan);
              if (eBody.length > 0) {
                lines.push(`} else {`);
                lines.push(eBody);
              }
              lines.push(`}`);
              curIf = null;
            }
          }
          return lines.join('\n');
        }
        if (last.tag === 'inline-cases') {
          lines.push(`switch (${last.scrutVar}.$var) {`);
          for (const c of last.cases) {
            lines.push(`case ${c.varIdx}: {`);
            const cBody = renderHybridStmtList(c.stmts, activeSpan);
            if (cBody.length > 0) lines.push(cBody);
            lines.push(`}`);
          }
          lines.push(`default: {`);
          const dBody = renderHybridStmtList(last.defaultStmts, activeSpan);
          if (dBody.length > 0) lines.push(dBody);
          lines.push(`}`);
          lines.push(`}`);
          return lines.join('\n');
        }
      }
      const asyncArmBody = renderStmtList(list, inheritedSpan, 'async-iife');
      return [
        `$rt.depth--;`,
        `return (async function() {`,
        `if ((++$rt.asyncCalls & 127) === 0) { await $rt.yieldMicro(); }`,
        asyncArmBody,
        `})();`,
      ].join('\n');
    }

    const fnLines: string[] = [];
    fnLines.push(`${isAsync ? 'async ' : ''}function ${entryName}(${paramVars.join(', ')}) {`);
    if (isAsync) {
      if (noGas) {
        fnLines.push(`if ((++$rt.asyncCalls & 127) === 0) { await $rt.yieldMicro(); }`);
      } else {
        fnLines.push(`if (--$rt.gas <= 0) { await $rt.yieldAsync(); } else if ((++$rt.asyncCalls & 127) === 0) { await $rt.yieldMicro(); }`);
      }
    } else if (!isFlat) {
      fnLines.push(
        `if (${noGas ? '$rt.depth >= $rt.maxDepth' : '--$rt.gas <= 0 || $rt.depth >= $rt.maxDepth'}) { return $rt.yieldReenter(${reenterThunkJs}); }`
      );
      fnLines.push(`$rt.depth++;`);
    }
    if (extraLocals.length > 0) {
      fnLines.push(`let ${extraLocals.join(', ')};`);
    }
    const bodyJs =
      tier === 'hybrid'
        ? renderHybridStmtList(stmts)
        : renderStmtList(stmts, undefined, isFlat ? 'flat' : isAsync ? 'async-body' : 'sync-loop');
    if (hasTailSelfCall && (isAsync || bodyJs.includes('continue $loop;'))) {
      fnLines.push(`$loop: for (;;) {`);
      if (bodyJs.length > 0) fnLines.push(bodyJs);
      fnLines.push(`}`);
    } else if (bodyJs.length > 0) {
      fnLines.push(bodyJs);
    }
    fnLines.push(`}`);

    return { entryName, code: fnLines.join('\n'), isFlat };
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
      const inner = unwrapMethValFn(u.fnBody);
      const unit = buildFunctionUnit(`$def_m${localIdx}`, inner.params.length + 1, inner.body, [], {
        allowFlat: allowSelfAndFlat && !referencesGvarFrom(inner.body, defIdx),
      });
      hoistedDecls.push(unit.code);
      return { rhs: `$rt.mkMeth(${unit.entryName}, ${inner.params.length})` };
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
    resolveGvarSlotExpr,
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
  for (let i = 0; i < program.adts.length; i++) {
    const h = program.adts[i].equalsHook;
    if (h !== undefined) {
      out.push(`$rt.regAdtEqualsHook(${i}, $defs[${h.defIdx}]);`);
    }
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
    arity: a.variances.length,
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

  const eqHookRegs: string[] = [];
  for (let i = 0; i < unit.adts.length; i++) {
    const h = unit.adts[i].equalsHook;
    if (h !== undefined) {
      relocCtx.usesOwnAdtBase = true;
      const adtIdJs = i === 0 ? '$adtBase' : `$adtBase + ${i}`;
      const fnSlotJs = ctx.resolveGvarSlotExpr(h.defIdx);
      eqHookRegs.push(`    $rt.regAdtEqualsHook(${adtIdJs}, ${fnSlotJs});`);
    }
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
  for (const regLine of eqHookRegs) {
    out.push(regLine);
  }
  if (unit.jsAdtHooks !== undefined) {
    for (const h of unit.jsAdtHooks) {
      const adtIdJs = h.adtOffset === 0 ? '$adtBase' : `$adtBase + ${h.adtOffset}`;
      out.push(`    $rt.regAdtHook(${adtIdJs}, ${escapeJsString(h.hook)}, $defs[${h.defOffset}]);`);
    }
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
