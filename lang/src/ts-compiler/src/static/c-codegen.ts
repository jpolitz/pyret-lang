import {
  AdtDecl,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  DefEntry,
  Expr,
  FixSig,
  GroundTag,
  NumVal,
  PrimName,
  TopDecl,
  Ty,
  tyNothing,
} from './ir';
import { compileStatic, compileStaticFile, CompileStaticOptions, CompileStaticResult } from './runner';

export interface CCodegenOptions {
  readonly treeShake?: boolean;
}

export interface NativeBuildOptions extends CompileStaticOptions, CCodegenOptions {
  readonly optLevel?: '0' | '1' | '2' | '3';
  readonly emitCPath?: string;
  readonly keepTempC?: boolean;
}

export interface NativeBuildResult {
  readonly binaryPath: string;
  readonly cPath: string;
  readonly cSourceBytes: number;
  readonly compileResult: CompileStaticResult;
  readonly clangMs: number;
}

export interface NativeRunResult {
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly runMs: number;
}

interface NativeFfiEntry {
  readonly cSym: string;
  readonly arity: number;
}

const IMAGE_LIB_FFI: Readonly<Record<string, NativeFfiEntry>> = {
  'image-url': { cSym: 'sp_ffi_image_url', arity: 1 },
  'image-file': { cSym: 'sp_ffi_image_file', arity: 1 },
  'save-image': { cSym: 'sp_ffi_save_image', arity: 2 },
  'measure-text': { cSym: 'sp_ffi_measure_text', arity: 7 },
  rasterize: { cSym: 'sp_ffi_rasterize', arity: 1 },
  'color-at': { cSym: 'sp_ffi_color_at', arity: 3 },
  'images-difference': { cSym: 'sp_ffi_images_difference', arity: 2 },
  'images-equal': { cSym: 'sp_ffi_images_equal', arity: 2 },
};

const STRING_DICT_LIB_FFI: Readonly<Record<string, NativeFfiEntry>> = {
  'imm-empty': { cSym: 'sp_ffi_sdict_imm_empty', arity: 0 },
  'imm-from-raw-pairs': { cSym: 'sp_ffi_sdict_imm_from_raw_pairs', arity: 1 },
  'imm-from-list-pairs': { cSym: 'sp_ffi_sdict_imm_from_list_pairs', arity: 1 },
  'imm-from-keys-val': { cSym: 'sp_ffi_sdict_imm_from_keys_val', arity: 2 },
  'imm-get': { cSym: 'sp_ffi_sdict_imm_get', arity: 2 },
  'imm-get-value': { cSym: 'sp_ffi_sdict_imm_get_value', arity: 2 },
  'imm-has-key': { cSym: 'sp_ffi_sdict_imm_has_key', arity: 2 },
  'imm-count': { cSym: 'sp_ffi_sdict_imm_count', arity: 1 },
  'imm-set': { cSym: 'sp_ffi_sdict_imm_set', arity: 3 },
  'imm-remove': { cSym: 'sp_ffi_sdict_imm_remove', arity: 2 },
  'imm-merge-imm': { cSym: 'sp_ffi_sdict_imm_merge_imm', arity: 2 },
  'imm-merge-mut': { cSym: 'sp_ffi_sdict_imm_merge_mut', arity: 2 },
  'imm-keys-list': { cSym: 'sp_ffi_sdict_imm_keys_list', arity: 1 },
  'imm-keys-raw': { cSym: 'sp_ffi_sdict_imm_keys_raw', arity: 1 },
  'imm-items': { cSym: 'sp_ffi_sdict_imm_items', arity: 1 },
  'imm-to-mut': { cSym: 'sp_ffi_sdict_imm_to_mut', arity: 1 },
  'imm-same-keys': { cSym: 'sp_ffi_sdict_imm_same_keys', arity: 2 },
  'imm-each': { cSym: 'sp_ffi_sdict_imm_each', arity: 2 },
  'imm-each-key': { cSym: 'sp_ffi_sdict_imm_each_key', arity: 2 },
  'imm-map-keys': { cSym: 'sp_ffi_sdict_imm_map_keys', arity: 2 },
  'imm-fold-keys-method': { cSym: 'sp_ffi_sdict_imm_fold_keys_method', arity: 3 },
  'mut-empty': { cSym: 'sp_ffi_sdict_mut_empty', arity: 0 },
  'mut-from-raw-pairs': { cSym: 'sp_ffi_sdict_mut_from_raw_pairs', arity: 1 },
  'mut-from-list-pairs': { cSym: 'sp_ffi_sdict_mut_from_list_pairs', arity: 1 },
  'mut-get': { cSym: 'sp_ffi_sdict_mut_get', arity: 2 },
  'mut-get-value': { cSym: 'sp_ffi_sdict_mut_get_value', arity: 2 },
  'mut-has-key': { cSym: 'sp_ffi_sdict_mut_has_key', arity: 2 },
  'mut-count': { cSym: 'sp_ffi_sdict_mut_count', arity: 1 },
  'mut-set': { cSym: 'sp_ffi_sdict_mut_set', arity: 3 },
  'mut-remove': { cSym: 'sp_ffi_sdict_mut_remove', arity: 2 },
  'mut-merge-mut': { cSym: 'sp_ffi_sdict_mut_merge_mut', arity: 2 },
  'mut-merge-imm': { cSym: 'sp_ffi_sdict_mut_merge_imm', arity: 2 },
  'mut-clone': { cSym: 'sp_ffi_sdict_mut_clone', arity: 1 },
  'mut-to-imm': { cSym: 'sp_ffi_sdict_mut_to_imm', arity: 1 },
  'mut-keys-list': { cSym: 'sp_ffi_sdict_mut_keys_list', arity: 1 },
  'mut-keys-raw': { cSym: 'sp_ffi_sdict_mut_keys_raw', arity: 1 },
  'mut-items': { cSym: 'sp_ffi_sdict_mut_items', arity: 1 },
  'mut-same-keys': { cSym: 'sp_ffi_sdict_mut_same_keys', arity: 2 },
  'mut-each': { cSym: 'sp_ffi_sdict_mut_each', arity: 2 },
  'mut-each-key': { cSym: 'sp_ffi_sdict_mut_each_key', arity: 2 },
  'mut-map-keys': { cSym: 'sp_ffi_sdict_mut_map_keys', arity: 2 },
  'mut-fold-keys-method': { cSym: 'sp_ffi_sdict_mut_fold_keys_method', arity: 3 },
};

const CSV_LIB_FFI: Readonly<Record<string, NativeFfiEntry>> = {
  'parse-string': { cSym: 'sp_ffi_csv_parse_string', arity: 2 },
  'read-options': { cSym: 'sp_ffi_csv_read_options', arity: 1 },
  'fetch-url': { cSym: 'sp_ffi_csv_fetch_url', arity: 1 },
};

function matchNativeFfiTable(uri: string): Readonly<Record<string, NativeFfiEntry>> | undefined {
  if (uri === 'trove-js://image-lib' || /(?:^|\/)image-lib(?:\.js)?$/.test(uri)) {
    return IMAGE_LIB_FFI;
  }
  if (uri === 'trove-js://string-dict-lib' || /(?:^|\/)string-dict-lib(?:\.js)?$/.test(uri)) {
    return STRING_DICT_LIB_FFI;
  }
  if (uri === 'trove-js://csv-lib' || /(?:^|\/)csv-lib(?:\.js)?$/.test(uri)) {
    return CSV_LIB_FFI;
  }
  return undefined;
}

function escapeCStringBytes(s: string): { readonly cLit: string; readonly byteLen: number } {
  const buf = Buffer.from(s, 'utf8');
  let out = '"';
  let prevWasHex = false;
  for (let i = 0; i < buf.length; i++) {
    const b = buf[i];
    if (b === 0x22) {
      out += '\\"';
      prevWasHex = false;
    } else if (b === 0x5c) {
      out += '\\\\';
      prevWasHex = false;
    } else if (b === 0x0a) {
      out += '\\n';
      prevWasHex = false;
    } else if (b === 0x0d) {
      out += '\\r';
      prevWasHex = false;
    } else if (b === 0x09) {
      out += '\\t';
      prevWasHex = false;
    } else if (b >= 0x20 && b <= 0x7e) {
      const ch = String.fromCharCode(b);
      if (prevWasHex && /^[0-9a-fA-F]$/.test(ch)) {
        out += '""';
      }
      out += ch;
      prevWasHex = false;
    } else {
      out += '\\x' + b.toString(16).padStart(2, '0');
      prevWasHex = true;
    }
  }
  out += '"';
  return { cLit: out, byteLen: buf.length };
}

function escapeCString(s: string): string {
  return escapeCStringBytes(s).cLit;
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

function extractArrowArityFromTy(ty0: Ty): number | undefined {
  let cur = ty0;
  while (cur.tag === 'forall' || cur.tag === 'forall-key' || cur.tag === 'forall-row') {
    cur = cur.body;
  }
  if (cur.tag === 'arrow') return cur.params.length;
  return undefined;
}

function isPureInitExpr(e0: Expr, depth: number = 0): boolean {
  if (depth > 16) return false;
  const e = unwrapErased(e0);
  switch (e.tag) {
    case 'lit':
    case 'lam':
    case 'meth-val':
    case 'rec-lam':
    case 'gvar':
    case 'bvar':
      return true;
    case 'adt-ctor':
      return e.args.every((a) => isPureInitExpr(a, depth + 1));
    case 'tuple':
      return e.elems.every((a) => isPureInitExpr(a, depth + 1));
    case 'record':
      return e.fields.every((f) => isPureInitExpr(f.expr, depth + 1));
    default:
      return false;
  }
}

function detectAdtHookTarget(e0: Expr): number | undefined {
  const e = unwrapErased(e0);
  if (e.tag !== 'alloc-ref') return undefined;
  const inner = unwrapErased(e.init);
  if (inner.tag !== 'tuple' || inner.elems.length !== 4) return undefined;
  const tagEl = unwrapErased(inner.elems[0]);
  const idEl = unwrapErased(inner.elems[1]);
  if (
    tagEl.tag === 'lit' &&
    tagEl.lit.tag === 'str' &&
    tagEl.lit.val === '__pyret_adt_hook__' &&
    idEl.tag === 'lit' &&
    idEl.lit.tag === 'num' &&
    idEl.lit.val.tag === 'exact' &&
    idEl.lit.val.den === 1n
  ) {
    return Number(idEl.lit.val.num);
  }
  return undefined;
}

function collectExprRefs(root: Expr, outGvars: Set<number>, outAdts: Set<number>): void {
  const stack: Expr[] = [root];
  while (stack.length > 0) {
    const e = stack.pop()!;
    switch (e.tag) {
      case 'gvar':
        outGvars.add(e.idx);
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
      case 'raise':
        stack.push(e.expr);
        break;
      case 'is-adt':
      case 'is-variant':
        outAdts.add(e.adtId);
        stack.push(e.expr);
        break;
      case 'as-tag':
        if (e.groundTag.kind === 'adt0') outAdts.add(e.groundTag.adtId);
        stack.push(e.scrut, e.elseBranch);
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
        outAdts.add(e.adtId);
        for (const a of e.args) stack.push(a);
        break;
      case 'cases':
        outAdts.add(e.adtId);
        stack.push(e.scrut);
        for (const br of e.branches) stack.push(br.body);
        if (e.elseBranch) stack.push(e.elseBranch);
        break;
      case 'app':
        stack.push(e.fn);
        for (const a of e.args) stack.push(a);
        break;
      case 'prim':
        for (const a of e.args) stack.push(a);
        break;
      case 'let':
        stack.push(e.val, e.body);
        break;
      case 'if':
        stack.push(e.cond, e.thenBranch, e.elseBranch);
        break;
      case 'seq':
        stack.push(e.first, e.second);
        break;
      case 'try-catch':
        stack.push(e.body, e.handler);
        break;
      default: {
        const _ex: never = e;
        void _ex;
      }
    }
  }
}

function collectFreeBvars(root: Expr, initDepth: number, adts: readonly AdtDecl[], out: Set<number>): void {
  const stack: { e: Expr; depth: number }[] = [{ e: root, depth: initDepth }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
    switch (e.tag) {
      case 'bvar':
        if (e.idx >= depth) out.add(e.idx - depth);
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
          const fCount = adts[e.adtId]?.variants[br.varIdx]?.fields.length ?? 0;
          stack.push({ e: br.body, depth: depth + fCount });
        }
        if (e.elseBranch) stack.push({ e: e.elseBranch, depth });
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
      default: {
        const _ex: never = e;
        void _ex;
      }
    }
  }
}

function classifyLocalRef(body: Expr, adts: readonly AdtDecl[]): 'unboxed' | 'boxed' {
  const stack: { e: Expr; depth: number }[] = [{ e: body, depth: 0 }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
    switch (e.tag) {
      case 'bvar':
        if (e.idx === depth) return 'boxed';
        break;
      case 'gvar':
      case 'lit':
      case 'ref-val':
      case 'arr-val':
      case 'alloc-uninit':
        break;
      case 'deref': {
        const uRef = unwrapErased(e.refExpr);
        if (uRef.tag === 'bvar' && uRef.idx === depth) break;
        stack.push({ e: e.refExpr, depth });
        break;
      }
      case 'set-ref': {
        stack.push({ e: e.val, depth });
        const uRef = unwrapErased(e.refExpr);
        if (uRef.tag === 'bvar' && uRef.idx === depth) break;
        stack.push({ e: e.refExpr, depth });
        break;
      }
      case 'lam': {
        const free = new Set<number>();
        collectFreeBvars(e.body, e.params.length, adts, free);
        if (free.has(depth)) return 'boxed';
        break;
      }
      case 'meth-val': {
        const free = new Set<number>();
        collectFreeBvars(e.body, e.params.length + 1, adts, free);
        if (free.has(depth)) return 'boxed';
        break;
      }
      case 'rec-lam': {
        const k = e.sigs.length;
        const free = new Set<number>();
        for (let j = 0; j < k; j++) collectFreeBvars(e.bodies[j], e.sigs[j].params.length + k, adts, free);
        if (free.has(depth)) return 'boxed';
        break;
      }
      case 'letrec': {
        const k = e.sigs.length;
        const free = new Set<number>();
        for (let j = 0; j < k; j++) collectFreeBvars(e.bodies[j], e.sigs[j].params.length + k, adts, free);
        if (free.has(depth)) return 'boxed';
        stack.push({ e: e.body, depth: depth + k });
        break;
      }
      case 'try-catch': {
        const free = new Set<number>();
        collectFreeBvars(e.body, 0, adts, free);
        collectFreeBvars(e.handler, 0, adts, free);
        if (free.has(depth)) return 'boxed';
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
          const fCount = adts[e.adtId]?.variants[br.varIdx]?.fields.length ?? 0;
          stack.push({ e: br.body, depth: depth + fCount });
        }
        if (e.elseBranch) stack.push({ e: e.elseBranch, depth });
        break;
      case 'seq':
        stack.push({ e: e.first, depth }, { e: e.second, depth });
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
      default: {
        const _ex: never = e;
        void _ex;
      }
    }
  }
  return 'unboxed';
}

function referencesGvarFrom(root: Expr, minIdx: number): boolean {
  const gvars = new Set<number>();
  const adts = new Set<number>();
  collectExprRefs(root, gvars, adts);
  for (const g of gvars) {
    if (g >= minIdx) return true;
  }
  return false;
}

interface CEnvSlot {
  readonly expr: string;
  readonly unboxedVar?: string;
  readonly isSelfBvar?: boolean;
  readonly directFn?: DirectTarget;
}

interface DirectTarget {
  readonly cSym: string;
  readonly cloExpr: string;
  readonly arity: number;
}

type CSelfTarget =
  | { readonly kind: 'gvar'; readonly defIdx: number; readonly arity: number; readonly cSym: string; readonly cloExpr: string }
  | { readonly kind: 'bvar'; readonly arity: number; readonly cSym: string; readonly cloExpr: string };

type FlatDefSlot =
  | { readonly kind: 'fun'; readonly defIdx: number; readonly entry: DefEntry }
  | { readonly kind: 'val'; readonly defIdx: number; readonly name?: string; readonly ty: Ty; readonly init: Expr }
  | { readonly kind: 'native-ffi'; readonly defIdx: number; readonly name: string; readonly ffi: NativeFfiEntry }
  | { readonly kind: 'unmodeled-ffi'; readonly defIdx: number; readonly name: string; readonly arity?: number };

function renderDirectCall(target: DirectTarget, args: readonly string[], stmts: string[], allocTmp: () => string): string {
  if (target.arity <= 6) {
    const allArgs = [target.cloExpr, ...args];
    return `${target.cSym}(${allArgs.join(', ')})`;
  }
  const argvVar = allocTmp();
  stmts.push(`const sp_val ${argvVar}[${args.length}] = {${args.join(', ')}};`);
  return `${target.cSym}(${target.cloExpr}, ${argvVar})`;
}

function renderDynamicCall(fnAtom: string, args: readonly string[], stmts: string[], allocTmp: () => string): string {
  const n = args.length;
  if (n <= 6) {
    const callArgs = [fnAtom, ...args];
    return `sp_call${n}(${callArgs.join(', ')})`;
  }
  const argvVar = allocTmp();
  stmts.push(`const sp_val ${argvVar}[${n}] = {${args.join(', ')}};`);
  return `sp_apply(${fnAtom}, ${n}, ${argvVar})`;
}

function renderPrimCall(prim: PrimName, a: readonly string[]): string {
  switch (prim) {
    case 'num-add': return `sp_num_add(${a[0]}, ${a[1]})`;
    case 'num-sub': return `sp_num_sub(${a[0]}, ${a[1]})`;
    case 'num-mul': return `sp_num_mul(${a[0]}, ${a[1]})`;
    case 'num-div': return `sp_num_div(${a[0]}, ${a[1]})`;
    case 'num-lt': return `sp_num_lt(${a[0]}, ${a[1]})`;
    case 'num-le': return `sp_num_le(${a[0]}, ${a[1]})`;
    case 'num-gt': return `sp_num_gt(${a[0]}, ${a[1]})`;
    case 'num-ge': return `sp_num_ge(${a[0]}, ${a[1]})`;
    case 'num-equal': return `sp_num_equal(${a[0]}, ${a[1]})`;
    case 'num-max': return `sp_prim_num_max(${a[0]}, ${a[1]})`;
    case 'num-min': return `sp_prim_num_min(${a[0]}, ${a[1]})`;
    case 'num-abs': return `sp_prim_num_abs(${a[0]})`;
    case 'num-sqr': return `sp_prim_num_sqr(${a[0]})`;
    case 'num-sqrt': return `sp_prim_num_sqrt(${a[0]})`;
    case 'num-sin': return `sp_prim_num_sin(${a[0]})`;
    case 'num-cos': return `sp_prim_num_cos(${a[0]})`;
    case 'num-tan': return `sp_prim_num_tan(${a[0]})`;
    case 'num-asin': return `sp_prim_num_asin(${a[0]})`;
    case 'num-acos': return `sp_prim_num_acos(${a[0]})`;
    case 'num-atan': return `sp_prim_num_atan(${a[0]})`;
    case 'num-atan2': return `sp_prim_num_atan2(${a[0]}, ${a[1]})`;
    case 'num-exp': return `sp_prim_num_exp(${a[0]})`;
    case 'num-log': return `sp_prim_num_log(${a[0]})`;
    case 'num-expt': return `sp_prim_num_expt(${a[0]}, ${a[1]})`;
    case 'num-modulo': return `sp_prim_num_modulo(${a[0]}, ${a[1]})`;
    case 'num-remainder': return `sp_prim_num_remainder(${a[0]}, ${a[1]})`;
    case 'num-floor': return `sp_prim_num_floor(${a[0]})`;
    case 'num-ceiling': return `sp_prim_num_ceiling(${a[0]})`;
    case 'num-truncate': return `sp_prim_num_truncate(${a[0]})`;
    case 'num-round': return `sp_prim_num_round(${a[0]})`;
    case 'num-round-even': return `sp_prim_num_round_even(${a[0]})`;
    case 'num-floor-digits': return `sp_prim_num_floor_digits(${a[0]}, ${a[1]})`;
    case 'num-ceiling-digits': return `sp_prim_num_ceiling_digits(${a[0]}, ${a[1]})`;
    case 'num-truncate-digits': return `sp_prim_num_truncate_digits(${a[0]}, ${a[1]})`;
    case 'num-round-digits': return `sp_prim_num_round_digits(${a[0]}, ${a[1]})`;
    case 'num-round-even-digits': return `sp_prim_num_round_even_digits(${a[0]}, ${a[1]})`;
    case 'num-floor-place': return `sp_prim_num_floor_place(${a[0]}, ${a[1]})`;
    case 'num-ceiling-place': return `sp_prim_num_ceiling_place(${a[0]}, ${a[1]})`;
    case 'num-truncate-place': return `sp_prim_num_truncate_place(${a[0]}, ${a[1]})`;
    case 'num-round-place': return `sp_prim_num_round_place(${a[0]}, ${a[1]})`;
    case 'num-round-even-place': return `sp_prim_num_round_even_place(${a[0]}, ${a[1]})`;
    case 'num-exact': return `sp_prim_num_exact(${a[0]})`;
    case 'num-to-roughnum': return `sp_prim_num_to_roughnum(${a[0]})`;
    case 'num-to-fixnum': return `sp_prim_num_to_fixnum(${a[0]})`;
    case 'num-is-integer': return `sp_prim_num_is_integer(${a[0]})`;
    case 'num-is-rational': return `sp_prim_num_is_rational(${a[0]})`;
    case 'num-is-roughnum': return `sp_prim_num_is_roughnum(${a[0]})`;
    case 'num-is-fixnum': return `sp_prim_num_is_fixnum(${a[0]})`;
    case 'num-is-positive': return `sp_prim_num_is_positive(${a[0]})`;
    case 'num-is-negative': return `sp_prim_num_is_negative(${a[0]})`;
    case 'num-is-non-positive': return `sp_prim_num_is_non_positive(${a[0]})`;
    case 'num-is-non-negative': return `sp_prim_num_is_non_negative(${a[0]})`;
    case 'check-non-neg-tol': return `sp_prim_check_non_neg_tol(${a[0]})`;
    case 'num-within3': return `sp_prim_num_within3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'num-within-abs3': return `sp_prim_num_within_abs3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'num-within-rel3': return `sp_prim_num_within_rel3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'num-to-string': return `sp_prim_num_to_string(${a[0]})`;
    case 'num-to-string-digits': return `sp_prim_num_to_string_digits(${a[0]}, ${a[1]})`;
    case 'str-append': return `sp_prim_str_append(${a[0]}, ${a[1]})`;
    case 'str-equal': return `sp_prim_str_equal(${a[0]}, ${a[1]})`;
    case 'str-lt': return `sp_prim_str_lt(${a[0]}, ${a[1]})`;
    case 'str-le': return `sp_prim_str_le(${a[0]}, ${a[1]})`;
    case 'str-gt': return `sp_prim_str_gt(${a[0]}, ${a[1]})`;
    case 'str-ge': return `sp_prim_str_ge(${a[0]}, ${a[1]})`;
    case 'str-length': return `sp_prim_str_length(${a[0]})`;
    case 'str-repeat': return `sp_prim_str_repeat(${a[0]}, ${a[1]})`;
    case 'str-substring': return `sp_prim_str_substring(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'str-char-at': return `sp_prim_str_char_at(${a[0]}, ${a[1]})`;
    case 'str-replace': return `sp_prim_str_replace(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'str-contains': return `sp_prim_str_contains(${a[0]}, ${a[1]})`;
    case 'str-starts-with': return `sp_prim_str_starts_with(${a[0]}, ${a[1]})`;
    case 'str-ends-with': return `sp_prim_str_ends_with(${a[0]}, ${a[1]})`;
    case 'str-index-of': return `sp_prim_str_index_of(${a[0]}, ${a[1]})`;
    case 'str-find': return `sp_prim_str_find(${a[0]}, ${a[1]})`;
    case 'str-to-upper': return `sp_prim_str_to_upper(${a[0]})`;
    case 'str-to-lower': return `sp_prim_str_to_lower(${a[0]})`;
    case 'str-is-number': return `sp_prim_str_is_number(${a[0]})`;
    case 'str-parse-num': return `sp_prim_str_parse_num(${a[0]})`;
    case 'str-to-code-point': return `sp_prim_str_to_code_point(${a[0]})`;
    case 'str-from-code-point': return `sp_prim_str_from_code_point(${a[0]})`;
    case 'bool-not': return `sp_prim_bool_not(${a[0]})`;
    case 'equal-always': return `sp_prim_equal_always(${a[0]}, ${a[1]})`;
    case 'not-equal-always': return `sp_prim_not_equal_always(${a[0]}, ${a[1]})`;
    case 'equal-now': return `sp_prim_equal_now(${a[0]}, ${a[1]})`;
    case 'identical': return `sp_prim_identical(${a[0]}, ${a[1]})`;
    case 'roughly-equal': return `sp_prim_roughly_equal(${a[0]}, ${a[1]})`;
    case 'roughly-equal-now': return `sp_prim_roughly_equal_now(${a[0]}, ${a[1]})`;
    case 'within3': return `sp_prim_within3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'within-abs3': return `sp_prim_within_abs3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'within-rel3': return `sp_prim_within_rel3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'within-now3': return `sp_prim_within_now3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'within-abs-now3': return `sp_prim_within_abs_now3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'within-rel-now3': return `sp_prim_within_rel_now3(${a[0]}, ${a[1]}, ${a[2]})`;
    case 'to-string': return `sp_prim_to_string(${a[0]})`;
    case 'to-repr': return `sp_prim_to_repr(${a[0]})`;
    case 'is-boolean': return `sp_prim_is_boolean(${a[0]})`;
    case 'is-number': return `sp_prim_is_number(${a[0]})`;
    case 'is-string': return `sp_prim_is_string(${a[0]})`;
    case 'is-nothing': return `sp_prim_is_nothing(${a[0]})`;
    case 'is-function': return `sp_prim_is_function(${a[0]})`;
    case 'is-tuple': return `sp_prim_is_tuple(${a[0]})`;
    case 'is-object': return `sp_prim_is_object(${a[0]})`;
    case 'is-table': return `sp_prim_is_table(${a[0]})`;
    case 'is-row': return `sp_prim_is_row(${a[0]})`;
    case 'is-raw-array': return `sp_prim_is_raw_array(${a[0]})`;
    case 'is-ref': return `sp_prim_is_ref(${a[0]})`;
    case 'has-field': return `sp_prim_has_field(${a[0]}, ${a[1]})`;
    case 'print-val': return `sp_prim_print_val(${a[0]})`;
    case 'time-now': return `sp_prim_time_now()`;
    case 'io-input': return `sp_prim_io_input()`;
    case 'io-prompt': return `sp_prim_io_prompt(${a[0]})`;
    case 'fs-read-file': return `sp_prim_fs_read_file(${a[0]})`;
    case 'fs-write-file': return `sp_prim_fs_write_file(${a[0]}, ${a[1]})`;
    case 'fs-append-file': return `sp_prim_fs_append_file(${a[0]}, ${a[1]})`;
    case 'fs-exists': return `sp_prim_fs_exists(${a[0]})`;
    case 'fs-is-file': return `sp_prim_fs_is_file(${a[0]})`;
    case 'fs-is-dir': return `sp_prim_fs_is_dir(${a[0]})`;
    case 'fs-create-dir': return `sp_prim_fs_create_dir(${a[0]})`;
    case 'fs-list-files': return `sp_prim_fs_list_files(${a[0]})`;
    case 'fs-stat-times': return `sp_prim_fs_stat_times(${a[0]})`;
    case 'fs-real-path': return `sp_prim_fs_real_path(${a[0]})`;
    case 'path-join': return `sp_prim_path_join(${a[0]}, ${a[1]})`;
    case 'path-resolve': return `sp_prim_path_resolve(${a[0]})`;
    case 'path-relative': return `sp_prim_path_relative(${a[0]}, ${a[1]})`;
    case 'path-normalize': return `sp_prim_path_normalize(${a[0]})`;
    case 'path-dirname': return `sp_prim_path_dirname(${a[0]})`;
    case 'path-basename': return `sp_prim_path_basename(${a[0]}, ${a[1]})`;
    case 'path-extname': return `sp_prim_path_extname(${a[0]})`;
    case 'path-is-absolute': return `sp_prim_path_is_absolute(${a[0]})`;
    case 'path-sep': return `sp_prim_path_sep()`;
    case 'sys-exit': return `sp_prim_sys_exit(${a[0]}, ${a[1]})`;
    case 'sys-get-cli-args': return `sp_prim_sys_get_cli_args()`;
    case 'unmodeled-host': return `sp_prim_unmodeled_host()`;
    default: {
      const _ex: never = prim;
      return String(_ex);
    }
  }
}

function renderGroundTagCond(g: GroundTag, atom: string): string {
  switch (g.kind) {
    case 'num': return `SP_IS_TRUE(sp_prim_is_number(${atom}))`;
    case 'str': return `sp_has_tag(${atom}, SP_TAG_STR)`;
    case 'bool': return `SP_IS_BOOL(${atom})`;
    case 'nothing': return `(${atom} == SP_NOTHING)`;
    case 'adt0': return `sp_is_adt_raw(${atom}, ${g.adtId})`;
  }
}

export function compileDAGToC(dag: CoreModuleDAG, opts?: CCodegenOptions): string {
  const enableTreeShake = opts?.treeShake !== false;
  const allUnits: CoreModuleUnit[] = [...dag.modules, dag.leaf];
  const allAdts: AdtDecl[] = [];
  for (const u of allUnits) {
    for (const a of u.adts) allAdts.push(a);
  }

  const slots: FlatDefSlot[] = [];
  const unitRanges: { readonly unit: CoreModuleUnit; readonly startDef: number; readonly endDef: number }[] = [];

  for (const unit of allUnits) {
    let curIdx = unit.baseDefs;
    const startDef = curIdx;
    if (unit.jsFfi !== undefined) {
      const nativeTbl = matchNativeFfiTable(unit.jsFfi.uri);
      const declTys: Ty[] = [];
      for (const decl of unit.decls) {
        if (decl.tag === 'fun-group') {
          for (const d of decl.defs) declTys.push(d.ty);
        } else {
          declTys.push(decl.ty);
        }
      }
      for (let i = 0; i < unit.jsFfi.exports.length; i++) {
        const ex = unit.jsFfi.exports[i];
        const defIdx = ex.defIdx;
        curIdx = Math.max(curIdx, defIdx + 1);
        const hit = nativeTbl ? nativeTbl[ex.name] : undefined;
        if (hit !== undefined) {
          slots[defIdx] = { kind: 'native-ffi', defIdx, name: ex.name, ffi: hit };
        } else {
          const arity = i < declTys.length ? extractArrowArityFromTy(declTys[i]) : undefined;
          slots[defIdx] = { kind: 'unmodeled-ffi', defIdx, name: `${unit.jsFfi.uri}:${ex.name}`, arity };
        }
      }
      unitRanges.push({ unit, startDef, endDef: curIdx });
      continue;
    }

    for (const decl of unit.decls) {
      if (decl.tag === 'fun-group') {
        for (const d of decl.defs) {
          const defIdx = curIdx++;
          slots[defIdx] = { kind: 'fun', defIdx, entry: d };
        }
      } else {
        const defIdx = curIdx++;
        slots[defIdx] = { kind: 'val', defIdx, name: decl.name, ty: decl.ty, init: decl.init };
      }
    }
    unitRanges.push({ unit, startDef, endDef: curIdx });
  }

  const totalDefs = slots.length;
  const liveDefs = new Set<number>();
  const liveAdts = new Set<number>();
  const pendingHookByAdt = new Map<number, number[]>();

  if (!enableTreeShake) {
    for (let i = 0; i < totalDefs; i++) {
      if (slots[i] !== undefined) liveDefs.add(i);
    }
  } else {
    const workDefs: number[] = [];
    const enqueueDef = (idx: number): void => {
      if (idx < 0 || idx >= totalDefs || liveDefs.has(idx) || slots[idx] === undefined) return;
      liveDefs.add(idx);
      workDefs.push(idx);
    };
    const markAdtLive = (adtId: number): void => {
      if (liveAdts.has(adtId)) return;
      liveAdts.add(adtId);
      const hooks = pendingHookByAdt.get(adtId);
      if (hooks) {
        for (const hIdx of hooks) enqueueDef(hIdx);
      }
    };
    const scanRootExpr = (expr: Expr): void => {
      const gs = new Set<number>();
      const as = new Set<number>();
      collectExprRefs(expr, gs, as);
      for (const g of gs) enqueueDef(g);
      for (const a of as) markAdtLive(a);
    };

    for (let aId = 0; aId < allAdts.length; aId++) {
      const nm = allAdts[aId].name;
      if (nm === 'List' || nm === 'Option' || nm === 'EqualityResult' || nm === 'ValueSkeleton' || nm === 'Image' || nm === 'Color') {
        liveAdts.add(aId);
      }
    }

    for (let i = 0; i < totalDefs; i++) {
      const sl = slots[i];
      if (!sl || sl.kind !== 'val') continue;
      const hookAdt = detectAdtHookTarget(sl.init);
      if (hookAdt !== undefined) {
        if (liveAdts.has(hookAdt)) {
          enqueueDef(i);
        } else {
          let arr = pendingHookByAdt.get(hookAdt);
          if (!arr) {
            arr = [];
            pendingHookByAdt.set(hookAdt, arr);
          }
          arr.push(i);
        }
        continue;
      }
      if (!isPureInitExpr(sl.init)) {
        enqueueDef(i);
      }
    }

    for (const ur of unitRanges) {
      if (ur.unit.main !== undefined) {
        const uMain = unwrapErased(ur.unit.main);
        if (!(ur.unit !== dag.leaf && uMain.tag === 'lit' && uMain.lit.tag === 'nothing')) {
          scanRootExpr(ur.unit.main);
        }
      }
    }

    while (workDefs.length > 0) {
      const idx = workDefs.pop()!;
      const sl = slots[idx];
      if (!sl) continue;
      if (sl.kind === 'fun') {
        scanRootExpr(sl.entry.body);
      } else if (sl.kind === 'val') {
        scanRootExpr(sl.init);
      }
    }
  }

  const litDecls: string[] = [];
  const litInits: string[] = [];
  const litMap = new Map<string, string>();
  let nextLitId = 0;

  const fnPrototypes: string[] = [];
  const fnDefs: string[] = [];
  const cLabelStack: string[] = [];
  let cDefLabel: string | undefined;
  let cDefUnit: string | undefined;
  const shortUnit = (n: string | undefined): string => {
    if (!n) return '?';
    const tail = n.split(/[\/:]/).filter((x) => x.length > 0).pop() ?? n;
    return tail.replace(/\.arr$/, '');
  };
  let nextFnId = 0;

  const directGvars = new Map<number, DirectTarget>();

  function internStrLit(val: string): string {
    const key = `S:${val}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const sym = `g_lit_${nextLitId++}`;
    litMap.set(key, sym);
    const { cLit, byteLen } = escapeCStringBytes(val);
    litDecls.push(`static sp_val ${sym};`);
    litInits.push(`  ${sym} = sp_str_lit(${cLit}, ${byteLen}U);`);
    return sym;
  }

  function internNumLit(nv: NumVal): string {
    if (nv.tag === 'exact' && nv.den === 1n && nv.num >= -(1n << 61n) && nv.num <= (1n << 61n) - 1n) {
      return `SP_FIX(${nv.num.toString(10)}LL)`;
    }
    const key = nv.tag === 'exact' ? `E:${nv.num}:${nv.den}` : `R:${nv.bits}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const sym = `g_lit_${nextLitId++}`;
    litMap.set(key, sym);
    litDecls.push(`static sp_val ${sym};`);
    if (nv.tag === 'exact') {
      litInits.push(`  ${sym} = sp_exact_lit(${escapeCString(nv.num.toString(10))}, ${escapeCString(nv.den.toString(10))});`);
    } else {
      litInits.push(`  ${sym} = sp_rough_bits(${nv.bits.toString(10)}ULL);`);
    }
    return sym;
  }

  function internStaticClosure(cSym: string, arity: number, dispName?: string): string {
    const key = `C:${cSym}:${arity}:${dispName ?? ''}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const sym = `g_lit_${nextLitId++}`;
    litMap.set(key, sym);
    litDecls.push(`static sp_val ${sym};`);
    const nameLit = dispName ? escapeCString(dispName) : 'NULL';
    litInits.push(`  ${sym} = sp_mk_closure((void *)${cSym}, ${arity}, 0, ${nameLit}, NULL);`);
    return sym;
  }

  function internStaticMeth(cSym: string, nonSelfArity: number): string {
    const key = `M:${cSym}:${nonSelfArity}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const sym = `g_lit_${nextLitId++}`;
    litMap.set(key, sym);
    litDecls.push(`static sp_val ${sym};`);
    litInits.push(`  ${sym} = sp_mk_meth((void *)${cSym}, ${nonSelfArity}, 0, NULL);`);
    return sym;
  }

  for (let i = 0; i < totalDefs; i++) {
    if (!liveDefs.has(i)) continue;
    const sl = slots[i];
    if (!sl) continue;
    if (sl.kind === 'native-ffi') {
      directGvars.set(i, { cSym: sl.ffi.cSym, cloExpr: 'NULL', arity: sl.ffi.arity });
    } else if (sl.kind === 'fun') {
      const u = unwrapErased(sl.entry.body);
      if (u.tag === 'lam') {
        directGvars.set(i, { cSym: `sp_def_fn_${i}`, cloExpr: 'NULL', arity: u.params.length });
      } else if (u.tag === 'rec-lam' && u.sigs.length === 1) {
        directGvars.set(i, {
          cSym: `sp_def_fn_${i}`,
          cloExpr: `(sp_closure *)sp_as_obj(g_defs[${i}])`,
          arity: u.sigs[0].params.length,
        });
      }
    } else if (sl.kind === 'val') {
      const u = unwrapErased(sl.init);
      if (u.tag === 'lam' && !referencesGvarFrom(u.body, i)) {
        directGvars.set(i, { cSym: `sp_def_fn_${i}`, cloExpr: 'NULL', arity: u.params.length });
      }
    }
  }

  function inferDirectFnTarget(e0: Expr, env: readonly CEnvSlot[]): DirectTarget | undefined {
    const u = unwrapErased(e0);
    if (u.tag === 'gvar') return directGvars.get(u.idx);
    if (u.tag === 'bvar') return env[u.idx]?.directFn;
    return undefined;
  }

  function emitCFunction(
    fnName: string,
    paramCount: number,
    body: Expr,
    baseEnv: readonly CEnvSlot[],
    selfTarget?: CSelfTarget
  ): void {
    let sigParams: string;
    const prolog: string[] = [];
    const paramNames: string[] = [];
    const paramSlots: CEnvSlot[] = [];

    for (let i = 0; i < paramCount; i++) {
      const pn = `p${i}`;
      paramNames.push(pn);
      paramSlots.push({ expr: pn });
    }

    if (paramCount === 0) {
      sigParams = 'sp_closure *__self';
    } else if (paramCount <= 6) {
      sigParams = ['sp_closure *__self', ...paramNames.map((p) => `sp_val ${p}`)].join(', ');
    } else {
      sigParams = 'sp_closure *__self, const sp_val *__argv';
      for (let i = 0; i < paramCount; i++) {
        prolog.push(`sp_val p${i} = __argv[${i}];`);
      }
    }
    prolog.push('(void)__self;');

    const proto = `static sp_val ${fnName}(${sigParams})`;
    fnPrototypes.push(`${proto};`);
    const myLabel =
      cLabelStack.length > 0 ? cLabelStack[cLabelStack.length - 1] + '.lam' : (cDefLabel ?? fnName);
    const myUnit = cDefUnit;

    let nextTmp = 0;
    const allocTmp = (): string => `t${nextTmp++}`;
    let hasTailLoop = false;

    function matchesTailSelf(fnExpr: Expr, arity: number, env: readonly CEnvSlot[]): boolean {
      if (!selfTarget || arity !== selfTarget.arity) return false;
      const u = unwrapErased(fnExpr);
      if (selfTarget.kind === 'gvar') {
        return u.tag === 'gvar' && u.idx === selfTarget.defIdx;
      }
      if (u.tag === 'bvar') {
        return Boolean(env[u.idx]?.isSelfBvar);
      }
      return false;
    }

    function lower(e0: Expr, env: readonly CEnvSlot[], stmts: string[], tail: boolean): string {
      const e = unwrapErased(e0);
      switch (e.tag) {
        case 'sub':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
          return lower(e.expr, env, stmts, tail);
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          return lower(e.body, env, stmts, tail);
        case 'bvar':
          return env[e.idx].expr;
        case 'gvar':
          return `g_defs[${e.idx}]`;
        case 'lit':
          switch (e.lit.tag) {
            case 'nothing': return 'SP_NOTHING';
            case 'bool': return e.lit.val ? 'SP_TRUE' : 'SP_FALSE';
            case 'str': return internStrLit(e.lit.val);
            case 'num': return internNumLit(e.lit.val);
          }
          break;
        case 'lam': {
          const res = liftLambda(e.params.length, e.body, env, stmts);
          return res.cloAtom;
        }
        case 'meth-val':
          return liftMethod(e.params.length, e.body, env, stmts);
        case 'rec-lam': {
          const grp = liftRecGroup(e.sigs, e.bodies, env, stmts);
          return grp.vars[e.idx];
        }
        case 'letrec': {
          const grp = liftRecGroup(e.sigs, e.bodies, env, stmts);
          const recSlots: CEnvSlot[] = grp.vars.map((v, idx) => ({
            expr: v,
            directFn: grp.directs[idx],
          }));
          return lower(e.body, [...recSlots, ...env], stmts, tail);
        }
        case 'tuple': {
          const n = e.elems.length;
          if (n === 0) {
            const dst = allocTmp();
            stmts.push(`sp_val ${dst} = sp_mk_tuple(0, NULL);`);
            return dst;
          }
          const elAtoms = e.elems.map((el) => lower(el, env, stmts, false));
          const arrVar = allocTmp();
          const dst = allocTmp();
          stmts.push(`const sp_val ${arrVar}[${n}] = {${elAtoms.join(', ')}};`);
          stmts.push(`sp_val ${dst} = sp_mk_tuple(${n}, ${arrVar});`);
          return dst;
        }
        case 'tuple-get': {
          const tup = lower(e.tup, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_tuple_get(${tup}, ${e.idx});`);
          return dst;
        }
        case 'record': {
          const n = e.fields.length;
          if (n === 0) {
            const dst = allocTmp();
            stmts.push(`sp_val ${dst} = sp_mk_record(0, NULL);`);
            return dst;
          }
          const entries = e.fields.map((f) => `{${escapeCString(f.name)}, ${lower(f.expr, env, stmts, false)}}`);
          const arrVar = allocTmp();
          const dst = allocTmp();
          stmts.push(`const sp_field_entry ${arrVar}[${n}] = {${entries.join(', ')}};`);
          stmts.push(`sp_val ${dst} = sp_mk_record(${n}, ${arrVar});`);
          return dst;
        }
        case 'rec-extend': {
          const baseAtom = lower(e.base, env, stmts, false);
          const nu = e.updates.length;
          let updArg = 'NULL';
          if (nu > 0) {
            const entries = e.updates.map((f) => `{${escapeCString(f.name)}, ${lower(f.expr, env, stmts, false)}}`);
            const uVar = allocTmp();
            stmts.push(`const sp_field_entry ${uVar}[${nu}] = {${entries.join(', ')}};`);
            updArg = uVar;
          }
          const nl = e.lateMeths.length;
          let lateArg = 'NULL';
          if (nl > 0) {
            const lVar = allocTmp();
            stmts.push(`const char *const ${lVar}[${nl}] = {${e.lateMeths.map(escapeCString).join(', ')}};`);
            lateArg = lVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_rec_extend(${baseAtom}, ${nu}, ${updArg}, ${nl}, ${lateArg});`);
          return dst;
        }
        case 'get-field': {
          const objAtom = lower(e.expr, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_get_field(${objAtom}, ${escapeCString(e.field)});`);
          return dst;
        }
        case 'row-lit': {
          const n = e.fields.length;
          let fArg = 'NULL';
          if (n > 0) {
            const entries = e.fields.map((f) => `{${escapeCString(f.name)}, ${lower(f.expr, env, stmts, false)}}`);
            const fVar = allocTmp();
            stmts.push(`const sp_field_entry ${fVar}[${n}] = {${entries.join(', ')}};`);
            fArg = fVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_mk_row(${n}, ${fArg});`);
          return dst;
        }
        case 'row-lit1': {
          const cAtom = lower(e.col, env, stmts, false);
          const vAtom = lower(e.val, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_mk_row1(${cAtom}, ${vAtom});`);
          return dst;
        }
        case 'row-get': {
          const rAtom = lower(e.row, env, stmts, false);
          const cAtom = lower(e.col, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_row_get(${rAtom}, ${cAtom});`);
          return dst;
        }
        case 'row-has': {
          const rAtom = lower(e.row, env, stmts, false);
          const cAtom = lower(e.col, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_row_has(${rAtom}, ${cAtom});`);
          return dst;
        }
        case 'row-col-count': {
          const rAtom = lower(e.row, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_row_col_count(${rAtom});`);
          return dst;
        }
        case 'row-col-name-n': {
          const rAtom = lower(e.row, env, stmts, false);
          const iAtom = lower(e.idx, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_row_col_name_n(${rAtom}, ${iAtom});`);
          return dst;
        }
        case 'table-lit': {
          const nc = e.cols.length;
          const nr = e.rows.length;
          let colsArg = 'NULL';
          if (nc > 0) {
            const cVar = allocTmp();
            stmts.push(`const char *const ${cVar}[${nc}] = {${e.cols.map(escapeCString).join(', ')}};`);
            colsArg = cVar;
          }
          let cellsArg = 'NULL';
          if (nc * nr > 0) {
            const flatAtoms: string[] = [];
            for (const r of e.rows) {
              for (const cell of r) flatAtoms.push(lower(cell, env, stmts, false));
            }
            const cellVar = allocTmp();
            stmts.push(`const sp_val ${cellVar}[${flatAtoms.length}] = {${flatAtoms.join(', ')}};`);
            cellsArg = cellVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_mk_table(${nc}, ${colsArg}, ${nr}, ${cellsArg});`);
          return dst;
        }
        case 'table-empty1': {
          const cAtom = lower(e.col, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_empty1(${cAtom});`);
          return dst;
        }
        case 'table-empty-from-row': {
          const rAtom = lower(e.row, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_empty_from_row(${rAtom});`);
          return dst;
        }
        case 'table-len': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_len(${tAtom});`);
          return dst;
        }
        case 'table-col-count': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_col_count(${tAtom});`);
          return dst;
        }
        case 'table-col-name-n': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const iAtom = lower(e.idx, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_col_name_n(${tAtom}, ${iAtom});`);
          return dst;
        }
        case 'table-row-n': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const iAtom = lower(e.idx, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_row_n(${tAtom}, ${iAtom});`);
          return dst;
        }
        case 'table-cell': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const rAtom = lower(e.rowIdx, env, stmts, false);
          const cAtom = lower(e.col, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_cell(${tAtom}, ${rAtom}, ${cAtom});`);
          return dst;
        }
        case 'table-cell-index': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const rAtom = lower(e.rowIdx, env, stmts, false);
          const cAtom = lower(e.colIdx, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_cell_index(${tAtom}, ${rAtom}, ${cAtom});`);
          return dst;
        }
        case 'table-row': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const na = e.args.length;
          let aArg = 'NULL';
          if (na > 0) {
            const aAtoms = e.args.map((a) => lower(a, env, stmts, false));
            const aVar = allocTmp();
            stmts.push(`const sp_val ${aVar}[${na}] = {${aAtoms.join(', ')}};`);
            aArg = aVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_row(${tAtom}, ${na}, ${aArg});`);
          return dst;
        }
        case 'table-empty': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_empty(${tAtom});`);
          return dst;
        }
        case 'table-add-row': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const rAtom = lower(e.row, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_add_row(${tAtom}, ${rAtom});`);
          return dst;
        }
        case 'table-stack': {
          const a1 = lower(e.t1, env, stmts, false);
          const a2 = lower(e.t2, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_stack(${a1}, ${a2});`);
          return dst;
        }
        case 'table-hconcat': {
          const a1 = lower(e.t1, env, stmts, false);
          const a2 = lower(e.t2, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_hconcat(${a1}, ${a2});`);
          return dst;
        }
        case 'table-replace-col': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const cAtom = lower(e.col, env, stmts, false);
          const vAtom = lower(e.valsTbl, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_replace_col(${tAtom}, ${cAtom}, ${vAtom});`);
          return dst;
        }
        case 'table-drop': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const cAtom = lower(e.col, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_drop(${tAtom}, ${cAtom});`);
          return dst;
        }
        case 'table-rename': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const oAtom = lower(e.oldCol, env, stmts, false);
          const nAtom = lower(e.newCol, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_rename(${tAtom}, ${oAtom}, ${nAtom});`);
          return dst;
        }
        case 'table-select': {
          const tAtom = lower(e.tbl, env, stmts, false);
          const nc = e.cols.length;
          let cArg = 'NULL';
          if (nc > 0) {
            const cAtoms = e.cols.map((c) => lower(c, env, stmts, false));
            const cVar = allocTmp();
            stmts.push(`const sp_val ${cVar}[${nc}] = {${cAtoms.join(', ')}};`);
            cArg = cVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_table_select(${tAtom}, ${nc}, ${cArg});`);
          return dst;
        }
        case 'ref-val': {
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_get_store_ref(${e.locIdx});`);
          return dst;
        }
        case 'alloc-ref': {
          const iAtom = lower(e.init, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_alloc_ref(${iAtom});`);
          return dst;
        }
        case 'alloc-uninit': {
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_alloc_uninit();`);
          return dst;
        }
        case 'deref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar' && env[uRef.idx]?.unboxedVar !== undefined) {
            return env[uRef.idx].unboxedVar!;
          }
          const rAtom = lower(e.refExpr, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_deref(${rAtom});`);
          return dst;
        }
        case 'set-ref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar' && env[uRef.idx]?.unboxedVar !== undefined) {
            const vAtom = lower(e.val, env, stmts, false);
            stmts.push(`${env[uRef.idx].unboxedVar!} = ${vAtom};`);
            return 'SP_NOTHING';
          }
          const rAtom = lower(e.refExpr, env, stmts, false);
          const vAtom = lower(e.val, env, stmts, false);
          stmts.push(`sp_set_ref(${rAtom}, ${vAtom});`);
          return 'SP_NOTHING';
        }
        case 'arr-val': {
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_get_store_arr(${e.locIdx});`);
          return dst;
        }
        case 'raw-array-lit': {
          const n = e.elems.length;
          let eArg = 'NULL';
          if (n > 0) {
            const eAtoms = e.elems.map((el) => lower(el, env, stmts, false));
            const eVar = allocTmp();
            stmts.push(`const sp_val ${eVar}[${n}] = {${eAtoms.join(', ')}};`);
            eArg = eVar;
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_mk_raw_array(${n}U, ${eArg});`);
          return dst;
        }
        case 'raw-array-of': {
          const iAtom = lower(e.init, env, stmts, false);
          const cAtom = lower(e.count, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_raw_array_of(${iAtom}, ${cAtom});`);
          return dst;
        }
        case 'raw-array-get': {
          const aAtom = lower(e.arr, env, stmts, false);
          const iAtom = lower(e.idx, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_raw_array_get(${aAtom}, ${iAtom});`);
          return dst;
        }
        case 'raw-array-set': {
          const aAtom = lower(e.arr, env, stmts, false);
          const iAtom = lower(e.idx, env, stmts, false);
          const vAtom = lower(e.val, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_raw_array_set(${aAtom}, ${iAtom}, ${vAtom});`);
          return dst;
        }
        case 'raw-array-len': {
          const aAtom = lower(e.arr, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_raw_array_len(${aAtom});`);
          return dst;
        }
        case 'adt-ctor': {
          if (e.args.length === 0 && allAdts[e.adtId]?.variants[e.varIdx]?.isSingleton) {
            return `sp_get_singleton(${e.adtId}, ${e.varIdx})`;
          }
          const argAtoms = e.args.map((a) => lower(a, env, stmts, false));
          const dst = allocTmp();
          const ar = argAtoms.length;
          if (ar >= 1 && ar <= 4) {
            stmts.push(`sp_val ${dst} = sp_mk_adt${ar}(${e.adtId}, ${e.varIdx}, ${argAtoms.join(', ')});`);
          } else if (ar === 0) {
            stmts.push(`sp_val ${dst} = sp_mk_adt(${e.adtId}, ${e.varIdx}, 0, NULL);`);
          } else {
            const aVar = allocTmp();
            stmts.push(`const sp_val ${aVar}[${ar}] = {${argAtoms.join(', ')}};`);
            stmts.push(`sp_val ${dst} = sp_mk_adt(${e.adtId}, ${e.varIdx}, ${ar}, ${aVar});`);
          }
          return dst;
        }
        case 'is-adt': {
          const vAtom = lower(e.expr, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = SP_BOOL(sp_is_adt_raw(${vAtom}, ${e.adtId}));`);
          return dst;
        }
        case 'is-variant': {
          const vAtom = lower(e.expr, env, stmts, false);
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = SP_BOOL(sp_is_variant_raw(${vAtom}, ${e.adtId}, ${e.varIdx}));`);
          return dst;
        }
        case 'as-tag': {
          const scrutAtom = lower(e.scrut, env, stmts, false);
          const scrutVar = allocTmp();
          const resVar = allocTmp();
          stmts.push(`sp_val ${scrutVar} = ${scrutAtom};`);
          stmts.push(`sp_val ${resVar};`);
          const elseStmts: string[] = [];
          const elseAtom = lower(e.elseBranch, env, elseStmts, tail);
          elseStmts.push(`${resVar} = ${elseAtom};`);
          stmts.push(`if (${renderGroundTagCond(e.groundTag, scrutVar)}) { ${resVar} = ${scrutVar}; } else {`);
          for (const s of elseStmts) stmts.push(`  ${s}`);
          stmts.push(`}`);
          return resVar;
        }
        case 'cases': {
          const scrutAtom = lower(e.scrut, env, stmts, false);
          const scrutVar = allocTmp();
          const resVar = allocTmp();
          stmts.push(`sp_val ${scrutVar} = ${scrutAtom};`);
          stmts.push(`sp_val ${resVar} = SP_NOTHING;`);
          stmts.push(`switch (sp_adt_var(${scrutVar})) {`);
          for (const br of e.branches) {
            const fCount = allAdts[e.adtId]?.variants[br.varIdx]?.fields.length ?? 0;
            const brStmts: string[] = [];
            const fSlots: CEnvSlot[] = [];
            for (let fi = 0; fi < fCount; fi++) {
              const fv = allocTmp();
              brStmts.push(`sp_val ${fv} = sp_adt_field(${scrutVar}, ${fi});`);
              fSlots.push({ expr: fv });
            }
            const bAtom = lower(br.body, [...fSlots, ...env], brStmts, tail);
            brStmts.push(`${resVar} = ${bAtom};`);
            stmts.push(`  case ${br.varIdx}: {`);
            for (const s of brStmts) stmts.push(`    ${s}`);
            stmts.push(`    break;`);
            stmts.push(`  }`);
          }
          stmts.push(`  default: {`);
          if (e.elseBranch !== undefined) {
            const dStmts: string[] = [];
            const dAtom = lower(e.elseBranch, env, dStmts, tail);
            dStmts.push(`${resVar} = ${dAtom};`);
            for (const s of dStmts) stmts.push(`    ${s}`);
          } else {
            stmts.push(`    sp_raise_user(${internStrLit('cases: unmatched variant')});`);
          }
          stmts.push(`    break;`);
          stmts.push(`  }`);
          stmts.push(`}`);
          return resVar;
        }
        case 'let': {
          let cur: Expr = e;
          let curEnv = env;
          while (cur.tag === 'let') {
            const uVal = unwrapErased(cur.val);
            if (uVal.tag === 'alloc-ref' && classifyLocalRef(cur.body, allAdts) === 'unboxed') {
              const iAtom = lower(uVal.init, curEnv, stmts, false);
              const uVar = allocTmp();
              stmts.push(`sp_val ${uVar} = ${iAtom};`);
              curEnv = [{ expr: uVar, unboxedVar: uVar }, ...curEnv];
              cur = unwrapErased(cur.body);
              continue;
            }
            if (uVal.tag === 'lam') {
              const lamRes = liftLambda(uVal.params.length, uVal.body, curEnv, stmts);
              const lVar = allocTmp();
              stmts.push(`sp_val ${lVar} = ${lamRes.cloAtom};`);
              curEnv = [
                {
                  expr: lVar,
                  directFn: {
                    cSym: lamRes.cSym,
                    cloExpr: lamRes.hasEnv ? `(sp_closure *)sp_as_obj(${lVar})` : 'NULL',
                    arity: uVal.params.length,
                  },
                },
                ...curEnv,
              ];
              cur = unwrapErased(cur.body);
              continue;
            }
            const aliasDirect = inferDirectFnTarget(cur.val, curEnv);
            const vAtom = lower(cur.val, curEnv, stmts, false);
            const lVar = allocTmp();
            stmts.push(`sp_val ${lVar} = ${vAtom};`);
            curEnv = [{ expr: lVar, directFn: aliasDirect }, ...curEnv];
            cur = unwrapErased(cur.body);
          }
          return lower(cur, curEnv, stmts, tail);
        }
        case 'seq': {
          let cur: Expr = e;
          while (cur.tag === 'seq') {
            lower(cur.first, env, stmts, false);
            cur = unwrapErased(cur.second);
          }
          return lower(cur, env, stmts, tail);
        }
        case 'if': {
          const condAtom = lower(e.cond, env, stmts, false);
          const resVar = allocTmp();
          stmts.push(`sp_val ${resVar};`);
          const tStmts: string[] = [];
          const tAtom = lower(e.thenBranch, env, tStmts, tail);
          tStmts.push(`${resVar} = ${tAtom};`);
          const fStmts: string[] = [];
          const fAtom = lower(e.elseBranch, env, fStmts, tail);
          fStmts.push(`${resVar} = ${fAtom};`);
          stmts.push(`if (${condAtom} == SP_TRUE) {`);
          for (const s of tStmts) stmts.push(`  ${s}`);
          stmts.push(`} else {`);
          for (const s of fStmts) stmts.push(`  ${s}`);
          stmts.push(`}`);
          return resVar;
        }
        case 'prim': {
          const argAtoms = e.args.map((a) => lower(a, env, stmts, false));
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = ${renderPrimCall(e.prim, argAtoms)};`);
          return dst;
        }
        case 'app': {
          const uFn = unwrapErased(e.fn);
          if (uFn.tag === 'lam' && uFn.params.length === e.args.length) {
            const argSlots: CEnvSlot[] = [];
            for (const a of e.args) {
              const ua = unwrapErased(a);
              if (ua.tag === 'lam') {
                const lr = liftLambda(ua.params.length, ua.body, env, stmts);
                const sv = allocTmp();
                stmts.push(`sp_val ${sv} = ${lr.cloAtom};`);
                argSlots.push({
                  expr: sv,
                  directFn: {
                    cSym: lr.cSym,
                    cloExpr: lr.hasEnv ? `(sp_closure *)sp_as_obj(${sv})` : 'NULL',
                    arity: ua.params.length,
                  },
                });
              } else {
                const d = inferDirectFnTarget(a, env);
                const aAtom = lower(a, env, stmts, false);
                const sv = allocTmp();
                stmts.push(`sp_val ${sv} = ${aAtom};`);
                argSlots.push({ expr: sv, directFn: d });
              }
            }
            return lower(uFn.body, [...argSlots, ...env], stmts, tail);
          }

          if (matchesTailSelf(e.fn, e.args.length, env)) {
            if (tail) {
              hasTailLoop = true;
              const tmpArgs = e.args.map((a) => {
                const atom = lower(a, env, stmts, false);
                const tv = allocTmp();
                stmts.push(`sp_val ${tv} = ${atom};`);
                return tv;
              });
              for (let pi = 0; pi < paramNames.length; pi++) {
                stmts.push(`${paramNames[pi]} = ${tmpArgs[pi]};`);
              }
              stmts.push(`continue;`);
              return 'SP_NOTHING';
            }
            const argAtoms = e.args.map((a) => lower(a, env, stmts, false));
            const dst = allocTmp();
            const callCode = renderDirectCall(
              { cSym: selfTarget!.cSym, cloExpr: selfTarget!.cloExpr, arity: selfTarget!.arity },
              argAtoms,
              stmts,
              allocTmp
            );
            stmts.push(`sp_val ${dst} = ${callCode};`);
            return dst;
          }

          const direct = inferDirectFnTarget(e.fn, env);
          if (direct !== undefined && direct.arity === e.args.length) {
            const argAtoms = e.args.map((a) => lower(a, env, stmts, false));
            const dst = allocTmp();
            const callCode = renderDirectCall(direct, argAtoms, stmts, allocTmp);
            stmts.push(`sp_val ${dst} = ${callCode};`);
            return dst;
          }

          const fnAtom = lower(e.fn, env, stmts, false);
          const argAtoms = e.args.map((a) => lower(a, env, stmts, false));
          const dst = allocTmp();
          const callCode = renderDynamicCall(fnAtom, argAtoms, stmts, allocTmp);
          stmts.push(`sp_val ${dst} = ${callCode};`);
          return dst;
        }
        case 'try-catch': {
          const bodyRes = liftLambda(0, e.body, env, stmts);
          const uHandler = unwrapErased(e.handler);
          let handlerAtom: string;
          if (uHandler.tag === 'lam' && uHandler.params.length === 2) {
            handlerAtom = liftLambda(2, uHandler.body, env, stmts).cloAtom;
          } else {
            handlerAtom = lower(e.handler, env, stmts, false);
          }
          const dst = allocTmp();
          stmts.push(`sp_val ${dst} = sp_run_try_catch(${bodyRes.cloAtom}, ${handlerAtom});`);
          return dst;
        }
        case 'raise': {
          const vAtom = lower(e.expr, env, stmts, false);
          stmts.push(`sp_raise_user(${vAtom});`);
          return 'SP_NOTHING';
        }
        default: {
          const _ex: never = e;
          return String(_ex);
        }
      }
    }

    const bodyStmts: string[] = [];
    cLabelStack.push(myLabel);
    let retAtom: string;
    try {
      retAtom = lower(body, [...paramSlots, ...baseEnv], bodyStmts, true);
    } finally {
      cLabelStack.pop();
    }
    bodyStmts.push(`return ${retAtom};`);

    const lines: string[] = [`/* @pyret ${myUnit ?? '-'} :: ${myLabel} */`, `${proto} {`];
    for (const p of prolog) lines.push(`  ${p}`);
    if (hasTailLoop) {
      lines.push(`  for (;;) {`);
      for (const s of bodyStmts) lines.push(`    ${s}`);
      lines.push(`  }`);
    } else {
      for (const s of bodyStmts) lines.push(`  ${s}`);
    }
    lines.push(`}`);
    fnDefs.push(lines.join('\n'));
  }

  function liftLambda(
    paramCount: number,
    body: Expr,
    outerEnv: readonly CEnvSlot[],
    stmts: string[],
    dispName?: string
  ): { readonly cloAtom: string; readonly cSym: string; readonly hasEnv: boolean } {
    const freeSet = new Set<number>();
    collectFreeBvars(body, paramCount, allAdts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const fnSym = `sp_lam_${nextFnId++}`;
    if (sortedFree.length === 0) {
      emitCFunction(fnSym, paramCount, body, []);
      return { cloAtom: internStaticClosure(fnSym, paramCount, dispName), cSym: fnSym, hasEnv: false };
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mapped: CEnvSlot[] = new Array(maxFree + 1).fill({ expr: 'SP_NOTHING' });
    const capAtoms: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      capAtoms.push(outerEnv[u].expr);
      mapped[u] = { expr: `__self->env[${r}]` };
    }
    emitCFunction(fnSym, paramCount, body, mapped);
    const envArr = `cenv_${nextFnId++}`;
    const cloVar = `clo_${nextFnId++}`;
    const nameLit = dispName ? escapeCString(dispName) : 'NULL';
    stmts.push(`const sp_val ${envArr}[${capAtoms.length}] = {${capAtoms.join(', ')}};`);
    stmts.push(`sp_val ${cloVar} = sp_mk_closure((void *)${fnSym}, ${paramCount}, ${capAtoms.length}, ${nameLit}, ${envArr});`);
    return { cloAtom: cloVar, cSym: fnSym, hasEnv: true };
  }

  function liftMethod(
    nonSelfParamCount: number,
    body: Expr,
    outerEnv: readonly CEnvSlot[],
    stmts: string[]
  ): string {
    const totalParams = nonSelfParamCount + 1;
    const freeSet = new Set<number>();
    collectFreeBvars(body, totalParams, allAdts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const fnSym = `sp_mth_${nextFnId++}`;
    if (sortedFree.length === 0) {
      emitCFunction(fnSym, totalParams, body, []);
      return internStaticMeth(fnSym, nonSelfParamCount);
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mapped: CEnvSlot[] = new Array(maxFree + 1).fill({ expr: 'SP_NOTHING' });
    const capAtoms: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      capAtoms.push(outerEnv[u].expr);
      mapped[u] = { expr: `__self->env[${r}]` };
    }
    emitCFunction(fnSym, totalParams, body, mapped);
    const envArr = `menv_${nextFnId++}`;
    const mVar = `mth_${nextFnId++}`;
    stmts.push(`const sp_val ${envArr}[${capAtoms.length}] = {${capAtoms.join(', ')}};`);
    stmts.push(`sp_val ${mVar} = sp_mk_meth((void *)${fnSym}, ${nonSelfParamCount}, ${capAtoms.length}, ${envArr});`);
    return mVar;
  }

  function liftRecGroup(
    sigs: readonly FixSig[],
    bodies: readonly Expr[],
    outerEnv: readonly CEnvSlot[],
    stmts: string[],
    fixedFirstSym?: string
  ): { readonly vars: readonly string[]; readonly directs: readonly DirectTarget[] } {
    const k = sigs.length;
    const freeSet = new Set<number>();
    for (let j = 0; j < k; j++) {
      collectFreeBvars(bodies[j], sigs[j].params.length + k, allAdts, freeSet);
    }
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const maxFree = sortedFree.length > 0 ? sortedFree[sortedFree.length - 1] : -1;
    const mappedOuter: CEnvSlot[] = maxFree >= 0 ? new Array(maxFree + 1).fill({ expr: 'SP_NOTHING' }) : [];
    const capAtoms: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      capAtoms.push(outerEnv[u].expr);
      mappedOuter[u] = { expr: `__self->env[${k + r}]` };
    }

    const fnSyms: string[] = [];
    for (let j = 0; j < k; j++) {
      fnSyms.push(j === 0 && fixedFirstSym ? fixedFirstSym : `sp_rec_${nextFnId++}_${j}`);
    }

    const recEnvSlots: CEnvSlot[] = [];
    for (let j = 0; j < k; j++) {
      recEnvSlots.push({
        expr: `__self->env[${j}]`,
        isSelfBvar: k === 1,
        directFn: {
          cSym: fnSyms[j],
          cloExpr: `(sp_closure *)sp_as_obj(__self->env[${j}])`,
          arity: sigs[j].params.length,
        },
      });
    }

    for (let j = 0; j < k; j++) {
      const selfTgt: CSelfTarget | undefined =
        k === 1
          ? { kind: 'bvar', arity: sigs[0].params.length, cSym: fnSyms[0], cloExpr: '__self' }
          : undefined;
      emitCFunction(fnSyms[j], sigs[j].params.length, bodies[j], [...recEnvSlots, ...mappedOuter], selfTgt);
    }

    const totalEnv = k + capAtoms.length;
    const ptrVars: string[] = [];
    const valVars: string[] = [];
    const directs: DirectTarget[] = [];
    for (let j = 0; j < k; j++) {
      const pv = `rcp_${nextFnId++}`;
      const vv = `rcv_${nextFnId++}`;
      const nm = cleanFnName(sigs[j].name);
      const nmLit = nm ? escapeCString(nm) : 'NULL';
      stmts.push(`sp_closure *${pv} = sp_alloc_closure((void *)${fnSyms[j]}, ${sigs[j].params.length}, ${totalEnv}, ${nmLit});`);
      stmts.push(`sp_val ${vv} = (sp_val)(uintptr_t)${pv};`);
      ptrVars.push(pv);
      valVars.push(vv);
      directs.push({ cSym: fnSyms[j], cloExpr: pv, arity: sigs[j].params.length });
    }
    for (let j = 0; j < k; j++) {
      for (let m = 0; m < k; m++) {
        stmts.push(`${ptrVars[j]}->env[${m}] = ${valVars[m]};`);
      }
      for (let r = 0; r < capAtoms.length; r++) {
        stmts.push(`${ptrVars[j]}->env[${k + r}] = ${capAtoms[r]};`);
      }
    }
    return { vars: valVars, directs };
  }

  const initStmts: string[] = [];
  let leafMainSym: string | undefined;
  let modMainCounter = 0;

  for (const ur of unitRanges) {
    cDefUnit = ur.unit.name;
    for (let i = ur.startDef; i < ur.endDef; i++) {
      if (!liveDefs.has(i)) continue;
      const sl = slots[i];
      if (!sl) continue;
      cDefLabel = `${shortUnit(ur.unit.name)}.${(sl as any).kind === 'fun' ? (sl as any).entry.name : (sl as any).name}`;
      if (sl.kind === 'native-ffi') {
        initStmts.push(`g_defs[${i}] = ${internStaticClosure(sl.ffi.cSym, sl.ffi.arity, sl.name)};`);
      } else if (sl.kind === 'unmodeled-ffi') {
        if (sl.arity !== undefined) {
          initStmts.push(`g_defs[${i}] = sp_ffi_unmodeled_closure(${sl.arity}, ${escapeCString(sl.name)});`);
        } else {
          initStmts.push(`g_defs[${i}] = sp_prim_unmodeled_host();`);
        }
      } else if (sl.kind === 'fun') {
        const disp = cleanFnName(sl.entry.name);
        const u = unwrapErased(sl.entry.body);
        if (u.tag === 'lam') {
          const fnSym = `sp_def_fn_${i}`;
          const selfTgt: CSelfTarget = {
            kind: 'gvar',
            defIdx: i,
            arity: u.params.length,
            cSym: fnSym,
            cloExpr: 'NULL',
          };
          emitCFunction(fnSym, u.params.length, u.body, [], selfTgt);
          initStmts.push(`g_defs[${i}] = ${internStaticClosure(fnSym, u.params.length, disp)};`);
        } else if (u.tag === 'meth-val') {
          const fnSym = `sp_def_mth_${i}`;
          emitCFunction(fnSym, u.params.length + 1, u.body, []);
          initStmts.push(`g_defs[${i}] = ${internStaticMeth(fnSym, u.params.length)};`);
        } else if (u.tag === 'rec-lam') {
          const fixed = u.sigs.length === 1 ? `sp_def_fn_${i}` : undefined;
          const grp = liftRecGroup(u.sigs, u.bodies, [], initStmts, fixed);
          initStmts.push(`g_defs[${i}] = ${grp.vars[u.idx]};`);
        } else {
          const thunkSym = `sp_def_init_${i}`;
          emitCFunction(thunkSym, 0, sl.entry.body, []);
          initStmts.push(`g_defs[${i}] = ${thunkSym}(NULL);`);
        }
      }
    }

    for (let i = ur.startDef; i < ur.endDef; i++) {
      if (!liveDefs.has(i)) continue;
      const sl = slots[i];
      if (!sl || sl.kind !== 'val') continue;
      cDefLabel = `${shortUnit(ur.unit.name)}.${sl.name}`;
      const disp = cleanFnName(sl.name);
      const u = unwrapErased(sl.init);
      if (u.tag === 'lam' && !referencesGvarFrom(u.body, i)) {
        const fnSym = `sp_def_fn_${i}`;
        emitCFunction(fnSym, u.params.length, u.body, []);
        initStmts.push(`g_defs[${i}] = ${internStaticClosure(fnSym, u.params.length, disp)};`);
      } else {
        const initSym = `sp_val_init_${i}`;
        emitCFunction(initSym, 0, sl.init, []);
        initStmts.push(`g_defs[${i}] = ${initSym}(NULL);`);
      }
    }

    cDefLabel = `${shortUnit(ur.unit.name)}.$main`;
    if (ur.unit.main !== undefined && ur.unit.jsFfi === undefined) {
      const uMain = unwrapErased(ur.unit.main);
      if (ur.unit === dag.leaf) {
        const mSym = `sp_mod_main_${modMainCounter++}`;
        emitCFunction(mSym, 0, ur.unit.main, []);
        leafMainSym = mSym;
      } else if (!(uMain.tag === 'lit' && uMain.lit.tag === 'nothing')) {
        const mSym = `sp_mod_main_${modMainCounter++}`;
        emitCFunction(mSym, 0, ur.unit.main, []);
        initStmts.push(`(void)${mSym}(NULL);`);
      }
    }
  }

  cDefLabel = undefined;
  cDefUnit = undefined;
  const adtDecls: string[] = [];
  const adtMetaEntries: string[] = [];
  for (let i = 0; i < allAdts.length; i++) {
    const adt = allAdts[i];
    if (adt.variants.length === 0) {
      adtMetaEntries.push(`  {${escapeCString(adt.name)}, 0, NULL}`);
    } else {
      const vSym = `g_adt_vars_${i}`;
      const vItems = adt.variants.map(
        (v) => `{${escapeCString(v.name)}, ${v.isSingleton ? 1 : 0}, ${v.fields.length}}`
      );
      adtDecls.push(`static const sp_variant_meta ${vSym}[${adt.variants.length}] = {${vItems.join(', ')}};`);
      adtMetaEntries.push(`  {${escapeCString(adt.name)}, ${adt.variants.length}, ${vSym}}`);
    }
  }

  const out: string[] = [];
  out.push('#include "pyret_native_rt.h"');
  out.push('');
  out.push(`static sp_val g_defs[${Math.max(1, totalDefs)}];`);
  if (adtDecls.length > 0) {
    out.push(adtDecls.join('\n'));
  }
  if (allAdts.length > 0) {
    out.push(`static const sp_adt_meta g_adt_table[${allAdts.length}] = {\n${adtMetaEntries.join(',\n')}\n};`);
  }
  if (litDecls.length > 0) {
    out.push('');
    out.push(litDecls.join('\n'));
  }
  if (fnPrototypes.length > 0) {
    out.push('');
    out.push(fnPrototypes.join('\n'));
  }
  out.push('');
  out.push('static void sp_init_lits(void) {');
  if (litInits.length > 0) {
    out.push(litInits.join('\n'));
  }
  out.push('}');
  if (fnDefs.length > 0) {
    out.push('');
    out.push(fnDefs.join('\n\n'));
  }
  out.push('');
  out.push('static sp_val sp_program_entry(void) {');
  out.push('  sp_init_lits();');
  for (const st of initStmts) {
    out.push(`  ${st}`);
  }
  if (leafMainSym === undefined) {
    out.push('  return SP_NOTHING;');
  } else {
    out.push(`  return ${leafMainSym}(NULL);`);
  }
  out.push('}');
  out.push('');
  out.push('int main(int argc, char **argv) {');
  if (allAdts.length > 0) {
    out.push(`  sp_rt_init(argc, argv, ${allAdts.length}, g_adt_table);`);
  } else {
    out.push('  sp_rt_init(argc, argv, 0, NULL);');
  }
  out.push('  return sp_rt_run_main(sp_program_entry);');
  out.push('}');
  out.push('');
  return out.join('\n');
}

export function compileProgramToC(prog: CoreProgram, opts?: CCodegenOptions): string {
  const decls: TopDecl[] = prog.defs.map((d) => ({
    tag: 'val-decl',
    name: d.name,
    ty: d.ty,
    init: d.body,
  }));
  const leaf: CoreModuleUnit = {
    name: 'program://',
    baseAdts: 0,
    baseDefs: 0,
    adts: prog.adts,
    decls,
    main: prog.main,
    mainTy: prog.mainTy ?? tyNothing,
  };
  return compileDAGToC({ modules: [], leaf }, opts);
}

let cachedPkgFlags: { readonly cflags: string[]; readonly libs: string[] } | undefined;

function getNativeToolchainPaths() {
  const fsMod = require('fs');
  const pathMod = require('path');
  const cpMod = require('child_process');

  const candidates = [
    pathMod.resolve(__dirname, '..', '..', '..', 'src', 'c', 'static'),
    pathMod.resolve(__dirname, '..', '..', '..', '..', 'src', 'c', 'static'),
  ];
  let cSrcDir = '';
  for (const c of candidates) {
    if (fsMod.existsSync(pathMod.join(c, 'pyret_native_rt.h'))) {
      cSrcDir = c;
      break;
    }
  }
  if (!cSrcDir) {
    throw new Error('Could not locate lang/src/c/static/pyret_native_rt.h');
  }
  const langRoot = pathMod.resolve(cSrcDir, '..', '..', '..');
  const objDir = pathMod.join(langRoot, 'build', 'native-rt');
  fsMod.mkdirSync(objDir, { recursive: true });

  if (!cachedPkgFlags) {
    const rawCflags = String(
      cpMod.execFileSync('pkg-config', ['--cflags', 'cairo', 'pangocairo', 'glib-2.0'], { encoding: 'utf8' })
    ).trim();
    const rawLibs = String(
      cpMod.execFileSync('pkg-config', ['--libs', 'cairo', 'pangocairo', 'glib-2.0'], { encoding: 'utf8' })
    ).trim();
    cachedPkgFlags = {
      cflags: rawCflags ? rawCflags.split(/\s+/) : [],
      libs: [...(rawLibs ? rawLibs.split(/\s+/) : []), '-lgmp', '-lm'],
    };
  }

  const hdrPath = pathMod.join(cSrcDir, 'pyret_native_rt.h');
  const hdrMtime = fsMod.statSync(hdrPath).mtimeMs;
  const rtSources = ['pyret_native_rt.c', 'pyret_native_image.c', 'pyret_native_strdict.c'];
  const objPaths: string[] = [];

  for (const srcName of rtSources) {
    const srcPath = pathMod.join(cSrcDir, srcName);
    const objPath = pathMod.join(objDir, srcName.replace(/\.c$/, '.o'));
    const srcMtime = Math.max(hdrMtime, fsMod.statSync(srcPath).mtimeMs);
    let needBuild = !fsMod.existsSync(objPath);
    if (!needBuild) {
      const objMtime = fsMod.statSync(objPath).mtimeMs;
      if (objMtime < srcMtime) needBuild = true;
    }
    if (needBuild) {
      cpMod.execFileSync(
        'clang',
        ['-std=c11', '-O2', '-I', cSrcDir, ...cachedPkgFlags.cflags, '-c', srcPath, '-o', objPath],
        { stdio: 'pipe' }
      );
    }
    objPaths.push(objPath);
  }

  return { cSrcDir, objPaths, cflags: cachedPkgFlags.cflags, libs: cachedPkgFlags.libs };
}

function linkCSourceWithClang(cSource: string, outBinPath: string, opts?: NativeBuildOptions): {
  readonly binaryPath: string;
  readonly cPath: string;
  readonly clangMs: number;
} {
  const fsMod = require('fs');
  const osMod = require('os');
  const pathMod = require('path');
  const cpMod = require('child_process');

  const tc = getNativeToolchainPaths();
  const absOut = pathMod.resolve(outBinPath);
  fsMod.mkdirSync(pathMod.dirname(absOut), { recursive: true });

  const explicitC = opts?.emitCPath ? pathMod.resolve(opts.emitCPath) : undefined;
  const cPath =
    explicitC ??
    pathMod.join(
      osMod.tmpdir(),
      `pyret-native-${process.pid}-${Date.now()}-${Math.random().toString(36).slice(2)}.c`
    );
  if (explicitC) {
    fsMod.mkdirSync(pathMod.dirname(explicitC), { recursive: true });
  }
  fsMod.writeFileSync(cPath, cSource, 'utf8');

  const optFlag = `-O${opts?.optLevel ?? '2'}`;
  const t0 = Date.now();
  try {
    cpMod.execFileSync(
      'clang',
      ['-std=c11', optFlag, '-Wno-unused-variable', '-Wno-unused-function', '-I', tc.cSrcDir, ...tc.cflags, cPath, ...tc.objPaths, ...tc.libs, '-o', absOut],
      { stdio: 'pipe' }
    );
  } finally {
    if (!explicitC && !opts?.keepTempC) {
      try {
        fsMod.unlinkSync(cPath);
      } catch (_e) {}
    }
  }
  const clangMs = Date.now() - t0;
  return { binaryPath: absOut, cPath, clangMs };
}

export function buildNativeBinaryFromDAG(
  dag: CoreModuleDAG,
  outBinPath: string,
  opts?: NativeBuildOptions
): { readonly binaryPath: string; readonly cPath: string; readonly cSourceBytes: number; readonly clangMs: number } {
  const cSource = compileDAGToC(dag, opts);
  const linked = linkCSourceWithClang(cSource, outBinPath, opts);
  return {
    binaryPath: linked.binaryPath,
    cPath: linked.cPath,
    cSourceBytes: Buffer.byteLength(cSource, 'utf8'),
    clangMs: linked.clangMs,
  };
}

export function buildNativeBinaryFromSource(
  src: string,
  outBinPath: string,
  opts?: NativeBuildOptions
): NativeBuildResult {
  const compileResult = compileStatic(src, opts);
  const cSource = compileDAGToC(compileResult.dag, opts);
  const linked = linkCSourceWithClang(cSource, outBinPath, opts);
  return {
    binaryPath: linked.binaryPath,
    cPath: linked.cPath,
    cSourceBytes: Buffer.byteLength(cSource, 'utf8'),
    compileResult,
    clangMs: linked.clangMs,
  };
}

export async function buildNativeBinaryFromFile(
  filePath: string,
  outBinPath: string,
  opts?: NativeBuildOptions
): Promise<NativeBuildResult> {
  const compileResult = await compileStaticFile(filePath, opts);
  const cSource = compileDAGToC(compileResult.dag, opts);
  const linked = linkCSourceWithClang(cSource, outBinPath, opts);
  return {
    binaryPath: linked.binaryPath,
    cPath: linked.cPath,
    cSourceBytes: Buffer.byteLength(cSource, 'utf8'),
    compileResult,
    clangMs: linked.clangMs,
  };
}

export function runNativeBinarySync(
  binaryPath: string,
  args: readonly string[] = [],
  runOpts?: { readonly cwd?: string; readonly input?: string; readonly timeoutMs?: number }
): NativeRunResult {
  const cpMod = require('child_process');
  const t0 = Date.now();
  const res = cpMod.spawnSync(binaryPath, args, {
    cwd: runOpts?.cwd,
    input: runOpts?.input,
    encoding: 'utf8',
    timeout: runOpts?.timeoutMs ?? 30000,
    maxBuffer: 32 * 1024 * 1024,
  });
  const runMs = Date.now() - t0;
  if (res.error) {
    throw res.error;
  }
  return {
    exitCode: typeof res.status === 'number' ? res.status : 1,
    stdout: String(res.stdout ?? ''),
    stderr: String(res.stderr ?? ''),
    runMs,
  };
}
