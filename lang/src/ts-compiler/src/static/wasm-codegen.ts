import {
  AdtDecl,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  DefEntry,
  Expr,
  FixSig,
  GroundTag,
  JsFfiModuleBinding,
  NumVal,
  PrimName,
  TopDecl,
  Ty,
  tyNothing,
} from './ir';

export interface WasmCodegenOptions {
  readonly treeShake?: boolean;
  readonly wasmRtPath?: string;
}

export interface WasmJsFfiExportMeta {
  readonly name: string;
  readonly defIdx: number;
  readonly arity?: number;
}

export interface WasmJsFfiUnitMeta {
  readonly ffiUnitIdx: number;
  readonly binding: JsFfiModuleBinding;
  readonly exports: readonly WasmJsFfiExportMeta[];
}

export interface CompiledWasmArtifact {
  readonly wasmBytes: Uint8Array;
  readonly adts: readonly AdtDecl[];
  readonly jsFfiUnits: readonly WasmJsFfiUnitMeta[];
  readonly defsBaseAddr: number;
  readonly totalDefs: number;
  readonly codegenMs: number;
  /** Demo: index of the first function this codegen emitted (after the runtime's). */
  readonly firstGeneratedFnIdx?: number;
  /** Demo: one entry per generated function that has a label. */
  readonly funcLabels?: readonly { readonly fnIdx: number; readonly name: string; readonly unit?: string }[];
}

const SP_NAN_LIMIT = 0xfff8000000000000n;
const SP_TAG_FIX_BASE = 0xfff8000000000000n;
const SP_TAG_IMM_BASE = 0xfff9000000000000n;
const SP_HI_FIX = 0xfff80000;
const SP_HI_PTR = 0xfffa0000;
const SP_NOTHING = SP_TAG_IMM_BASE | 0n;
const SP_FALSE = SP_TAG_IMM_BASE | 1n;
const SP_TRUE = SP_TAG_IMM_BASE | 2n;
const SP_UNINIT = SP_TAG_IMM_BASE | 3n;
const SP_EXP_MASK = 0x7ff0000000000000n;

const VAL_I32 = 0x7f;
const VAL_I64 = 0x7e;
const VAL_F64 = 0x7c;
const BLOCK_VOID = 0x40;

function spFixConst(n: number | bigint): bigint {
  const bi = BigInt(n) & 0xffffffffn;
  return BigInt.asIntN(64, SP_TAG_FIX_BASE | bi);
}

function u64ToS64(u: bigint): bigint {
  return BigInt.asIntN(64, u);
}

class ByteBuf {
  buf: Uint8Array;
  len: number;

  constructor(cap: number = 1024) {
    this.buf = new Uint8Array(cap);
    this.len = 0;
  }

  private ensure(extra: number): void {
    if (this.len + extra <= this.buf.length) return;
    let next = this.buf.length * 2;
    while (next < this.len + extra) next *= 2;
    const nb = new Uint8Array(next);
    nb.set(this.buf.subarray(0, this.len), 0);
    this.buf = nb;
  }

  u8(b: number): void {
    this.ensure(1);
    this.buf[this.len++] = b & 0xff;
  }

  bytes(arr: Uint8Array): void {
    this.ensure(arr.length);
    this.buf.set(arr, this.len);
    this.len += arr.length;
  }

  u32(v0: number): void {
    let v = v0 >>> 0;
    this.ensure(5);
    do {
      let b = v & 0x7f;
      v >>>= 7;
      if (v !== 0) b |= 0x80;
      this.buf[this.len++] = b;
    } while (v !== 0);
  }

  s32(v0: number): void {
    let v = v0 | 0;
    this.ensure(5);
    let more = true;
    while (more) {
      let b = v & 0x7f;
      v >>= 7;
      if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) {
        more = false;
      } else {
        b |= 0x80;
      }
      this.buf[this.len++] = b;
    }
  }

  s64(v0: bigint): void {
    let v = BigInt.asIntN(64, v0);
    this.ensure(10);
    let more = true;
    while (more) {
      let b = Number(v & 0x7fn);
      v >>= 7n;
      if ((v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)) {
        more = false;
      } else {
        b |= 0x80;
      }
      this.buf[this.len++] = b;
    }
  }

  str(s: string): void {
    const enc = Buffer.from(s, 'utf8');
    this.u32(enc.length);
    this.bytes(enc);
  }

  i32Const(v: number): void {
    this.u8(0x41);
    this.s32(v);
  }

  i64Const(v: bigint): void {
    this.u8(0x42);
    this.s64(u64ToS64(v));
  }

  localGet(idx: number): void {
    this.u8(0x20);
    this.u32(idx);
  }

  localSet(idx: number): void {
    this.u8(0x21);
    this.u32(idx);
  }

  localTee(idx: number): void {
    this.u8(0x22);
    this.u32(idx);
  }

  globalGet(idx: number): void {
    this.u8(0x23);
    this.u32(idx);
  }

  globalSet(idx: number): void {
    this.u8(0x24);
    this.u32(idx);
  }

  call(fnIdx: number): void {
    this.u8(0x10);
    this.u32(fnIdx);
  }

  returnCall(fnIdx: number): void {
    this.u8(0x12);
    this.u32(fnIdx);
  }

  i32Load(alignLog2: number, offset: number): void {
    this.u8(0x28);
    this.u32(alignLog2);
    this.u32(offset);
  }

  i64Load(alignLog2: number, offset: number): void {
    this.u8(0x29);
    this.u32(alignLog2);
    this.u32(offset);
  }

  i32Store(alignLog2: number, offset: number): void {
    this.u8(0x36);
    this.u32(alignLog2);
    this.u32(offset);
  }

  i64Store(alignLog2: number, offset: number): void {
    this.u8(0x37);
    this.u32(alignLog2);
    this.u32(offset);
  }

  toUint8Array(): Uint8Array {
    return this.buf.subarray(0, this.len);
  }
}

interface FuncSig {
  readonly params: readonly number[];
  readonly results: readonly number[];
}

function sigKey(sig: FuncSig): string {
  return `${sig.params.join(',')}->${sig.results.join(',')}`;
}

interface ParsedRtWasm {
  readonly types: readonly FuncSig[];
  readonly importSecRaw: Uint8Array;
  readonly numFuncImports: number;
  readonly numGlobalImports: number;
  readonly funcTypeIdxs: readonly number[];
  readonly tableMin: number;
  readonly tableHasMax: boolean;
  readonly tableMax: number;
  readonly memorySecRaw: Uint8Array;
  readonly globalEntriesRaw: readonly Uint8Array[];
  readonly exportEntries: readonly { readonly name: string; readonly kind: number; readonly idx: number }[];
  readonly elemEntriesRaw: readonly Uint8Array[];
  readonly codeBodiesRaw: readonly Uint8Array[];
  readonly dataEntriesRaw: readonly Uint8Array[];
  readonly funcExports: ReadonlyMap<string, number>;
  readonly heapBaseAddr: number;
}

class BinReader {
  pos: number = 0;
  constructor(public readonly bytes: Uint8Array) {}

  u8(): number {
    return this.bytes[this.pos++];
  }

  u32(): number {
    let res = 0;
    let shift = 0;
    for (;;) {
      const b = this.bytes[this.pos++];
      res |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return res >>> 0;
      shift += 7;
    }
  }

  s32(): number {
    let res = 0;
    let shift = 0;
    let b = 0;
    do {
      b = this.bytes[this.pos++];
      res |= (b & 0x7f) << shift;
      shift += 7;
    } while ((b & 0x80) !== 0);
    if (shift < 32 && (b & 0x40) !== 0) {
      res |= ~0 << shift;
    }
    return res | 0;
  }

  str(): string {
    const len = this.u32();
    const s = Buffer.from(this.bytes.subarray(this.pos, this.pos + len)).toString('utf8');
    this.pos += len;
    return s;
  }

  slice(len: number): Uint8Array {
    const out = this.bytes.subarray(this.pos, this.pos + len);
    this.pos += len;
    return out;
  }

  skipInitExpr(): number | undefined {
    let constI32: number | undefined;
    for (;;) {
      const op = this.u8();
      if (op === 0x0b) return constI32;
      if (op === 0x41) {
        constI32 = this.s32();
      } else if (op === 0x42) {
        let b = 0;
        do {
          b = this.u8();
        } while ((b & 0x80) !== 0);
      } else if (op === 0x43) {
        this.pos += 4;
      } else if (op === 0x44) {
        this.pos += 8;
      } else if (op === 0x23 || op === 0xd2) {
        this.u32();
      } else if (op === 0xd0) {
        this.u8();
      } else {
        throw new Error(`Unsupported WASM constexpr opcode 0x${op.toString(16)}`);
      }
    }
  }
}

let cachedRtPath: string | undefined;
let cachedParsedRt: ParsedRtWasm | undefined;

function locateDefaultWasmRtPath(): string {
  const fsMod = require('fs');
  const pathMod = require('path');
  const candidates = [
    pathMod.resolve(__dirname, '..', '..', '..', 'build', 'wasm-rt', 'pyret_wasm_rt.wasm'),
    pathMod.resolve(__dirname, '..', '..', '..', '..', 'build', 'wasm-rt', 'pyret_wasm_rt.wasm'),
  ];
  for (const c of candidates) {
    if (fsMod.existsSync(c)) return c;
  }
  const buildScripts = [
    pathMod.resolve(__dirname, '..', '..', '..', 'src', 'wasm', 'static', 'build-wasm-rt.js'),
    pathMod.resolve(__dirname, '..', '..', '..', '..', 'src', 'wasm', 'static', 'build-wasm-rt.js'),
  ];
  for (const bs of buildScripts) {
    if (fsMod.existsSync(bs)) {
      const cpMod = require('child_process');
      cpMod.execFileSync(process.execPath, [bs], { stdio: 'pipe' });
      for (const c of candidates) {
        if (fsMod.existsSync(c)) return c;
      }
    }
  }
  throw new Error('Could not locate lang/build/wasm-rt/pyret_wasm_rt.wasm');
}

function parseRuntimeWasm(rtPath?: string): ParsedRtWasm {
  // Browser hook: a page with no filesystem supplies the runtime bytes as
  // globalThis.__STATIC_PYRET_WASM_RT_BYTES__ (a Uint8Array) before compiling.
  const g: any = typeof globalThis !== 'undefined' ? globalThis : undefined;
  const preloaded: Uint8Array | undefined = !rtPath && g ? g.__STATIC_PYRET_WASM_RT_BYTES__ : undefined;
  const resolved = preloaded ? '<preloaded>' : (rtPath ?? locateDefaultWasmRtPath());
  if (cachedParsedRt && cachedRtPath === resolved) return cachedParsedRt;
  const raw = preloaded ? new Uint8Array(preloaded) : new Uint8Array(require('fs').readFileSync(resolved));
  const r = new BinReader(raw);
  if (r.u8() !== 0x00 || r.u8() !== 0x61 || r.u8() !== 0x73 || r.u8() !== 0x6d) {
    throw new Error('Invalid WASM magic in pyret_wasm_rt.wasm');
  }
  r.slice(4);

  const types: FuncSig[] = [];
  let importSecRaw: Uint8Array = new Uint8Array([0]);
  let numFuncImports = 0;
  let numGlobalImports = 0;
  const funcTypeIdxs: number[] = [];
  let tableMin = 1;
  let tableHasMax = false;
  let tableMax = 0;
  let memorySecRaw: Uint8Array = new Uint8Array(0);
  const globalEntriesRaw: Uint8Array[] = [];
  const globalConstVals: (number | undefined)[] = [];
  const exportEntries: { readonly name: string; readonly kind: number; readonly idx: number }[] = [];
  const elemEntriesRaw: Uint8Array[] = [];
  const codeBodiesRaw: Uint8Array[] = [];
  const dataEntriesRaw: Uint8Array[] = [];

  while (r.pos < raw.length) {
    const secId = r.u8();
    const secLen = r.u32();
    const secBytes = r.slice(secLen);
    const sr = new BinReader(secBytes);

    switch (secId) {
      case 0:
        break;
      case 1: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const form = sr.u8();
          if (form !== 0x60) throw new Error(`Unexpected type form 0x${form.toString(16)}`);
          const plen = sr.u32();
          const params: number[] = [];
          for (let j = 0; j < plen; j++) params.push(sr.u8());
          const rlen = sr.u32();
          const results: number[] = [];
          for (let j = 0; j < rlen; j++) results.push(sr.u8());
          types.push({ params, results });
        }
        break;
      }
      case 2: {
        importSecRaw = secBytes;
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          sr.str();
          sr.str();
          const kind = sr.u8();
          if (kind === 0x00) {
            sr.u32();
            numFuncImports++;
          } else if (kind === 0x01) {
            sr.u8();
            const fl = sr.u8();
            sr.u32();
            if (fl & 1) sr.u32();
          } else if (kind === 0x02) {
            const fl = sr.u8();
            sr.u32();
            if (fl & 1) sr.u32();
          } else if (kind === 0x03) {
            sr.u8();
            sr.u8();
            numGlobalImports++;
          } else {
            throw new Error(`Unsupported import kind ${kind}`);
          }
        }
        break;
      }
      case 3: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) funcTypeIdxs.push(sr.u32());
        break;
      }
      case 4: {
        const cnt = sr.u32();
        if (cnt !== 1) throw new Error(`Expected 1 table in runtime WASM, got ${cnt}`);
        const elemTy = sr.u8();
        if (elemTy !== 0x70) throw new Error(`Expected funcref table (0x70), got 0x${elemTy.toString(16)}`);
        const flags = sr.u8();
        tableMin = sr.u32();
        if (flags & 1) {
          tableHasMax = true;
          tableMax = sr.u32();
        }
        break;
      }
      case 5: {
        memorySecRaw = secBytes;
        break;
      }
      case 6: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const start = sr.pos;
          sr.u8();
          sr.u8();
          const cval = sr.skipInitExpr();
          globalEntriesRaw.push(secBytes.subarray(start, sr.pos));
          globalConstVals.push(cval);
        }
        break;
      }
      case 7: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const name = sr.str();
          const kind = sr.u8();
          const idx = sr.u32();
          exportEntries.push({ name, kind, idx });
        }
        break;
      }
      case 9: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const start = sr.pos;
          const flags = sr.u32();
          if (flags === 0) {
            sr.skipInitExpr();
            const n = sr.u32();
            for (let j = 0; j < n; j++) sr.u32();
          } else {
            throw new Error(`Unsupported elem segment flags ${flags} in runtime WASM`);
          }
          elemEntriesRaw.push(secBytes.subarray(start, sr.pos));
        }
        break;
      }
      case 10: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const bodyLen = sr.u32();
          codeBodiesRaw.push(sr.slice(bodyLen));
        }
        break;
      }
      case 11: {
        const cnt = sr.u32();
        for (let i = 0; i < cnt; i++) {
          const start = sr.pos;
          const mode = sr.u32();
          if (mode === 0) {
            sr.skipInitExpr();
            const dlen = sr.u32();
            sr.slice(dlen);
          } else if (mode === 1) {
            const dlen = sr.u32();
            sr.slice(dlen);
          } else if (mode === 2) {
            sr.u32();
            sr.skipInitExpr();
            const dlen = sr.u32();
            sr.slice(dlen);
          } else {
            throw new Error(`Unsupported data segment mode ${mode}`);
          }
          dataEntriesRaw.push(secBytes.subarray(start, sr.pos));
        }
        break;
      }
      case 12:
        break;
      default:
        throw new Error(`Unexpected section ${secId} in runtime WASM`);
    }
  }

  const funcExports = new Map<string, number>();
  let heapBaseAddr = 131072;
  for (const ex of exportEntries) {
    if (ex.kind === 0x00) {
      funcExports.set(ex.name, ex.idx);
    } else if (ex.kind === 0x03 && ex.name === '__heap_base') {
      const localG = ex.idx - numGlobalImports;
      if (localG >= 0 && localG < globalConstVals.length && globalConstVals[localG] !== undefined) {
        heapBaseAddr = globalConstVals[localG]!;
      }
    }
  }

  const parsed: ParsedRtWasm = {
    types,
    importSecRaw,
    numFuncImports,
    numGlobalImports,
    funcTypeIdxs,
    tableMin,
    tableHasMax,
    tableMax,
    memorySecRaw,
    globalEntriesRaw,
    exportEntries,
    elemEntriesRaw,
    codeBodiesRaw,
    dataEntriesRaw,
    funcExports,
    heapBaseAddr,
  };
  cachedRtPath = resolved;
  cachedParsedRt = parsed;
  return parsed;
}

interface NativeFfiEntry {
  readonly rtExport: string;
  readonly arity: number;
  readonly modKind: number;
}

const STRING_DICT_LIB_FFI: Readonly<Record<string, NativeFfiEntry>> = {
  'imm-empty': { rtExport: 'sp_ffi_sdict_imm_empty', arity: 0, modKind: 1 },
  'imm-from-raw-pairs': { rtExport: 'sp_ffi_sdict_imm_from_raw_pairs', arity: 1, modKind: 1 },
  'imm-from-list-pairs': { rtExport: 'sp_ffi_sdict_imm_from_list_pairs', arity: 1, modKind: 1 },
  'imm-from-keys-val': { rtExport: 'sp_ffi_sdict_imm_from_keys_val', arity: 2, modKind: 1 },
  'imm-get': { rtExport: 'sp_ffi_sdict_imm_get', arity: 2, modKind: 1 },
  'imm-get-value': { rtExport: 'sp_ffi_sdict_imm_get_value', arity: 2, modKind: 1 },
  'imm-has-key': { rtExport: 'sp_ffi_sdict_imm_has_key', arity: 2, modKind: 1 },
  'imm-count': { rtExport: 'sp_ffi_sdict_imm_count', arity: 1, modKind: 1 },
  'imm-set': { rtExport: 'sp_ffi_sdict_imm_set', arity: 3, modKind: 1 },
  'imm-remove': { rtExport: 'sp_ffi_sdict_imm_remove', arity: 2, modKind: 1 },
  'imm-merge-imm': { rtExport: 'sp_ffi_sdict_imm_merge_imm', arity: 2, modKind: 1 },
  'imm-merge-mut': { rtExport: 'sp_ffi_sdict_imm_merge_mut', arity: 2, modKind: 1 },
  'imm-keys-list': { rtExport: 'sp_ffi_sdict_imm_keys_list', arity: 1, modKind: 1 },
  'imm-keys-raw': { rtExport: 'sp_ffi_sdict_imm_keys_raw', arity: 1, modKind: 1 },
  'imm-items': { rtExport: 'sp_ffi_sdict_imm_items', arity: 1, modKind: 1 },
  'imm-to-mut': { rtExport: 'sp_ffi_sdict_imm_to_mut', arity: 1, modKind: 1 },
  'imm-same-keys': { rtExport: 'sp_ffi_sdict_imm_same_keys', arity: 2, modKind: 1 },
  'imm-each': { rtExport: 'sp_ffi_sdict_imm_each', arity: 2, modKind: 1 },
  'imm-each-key': { rtExport: 'sp_ffi_sdict_imm_each_key', arity: 2, modKind: 1 },
  'imm-map-keys': { rtExport: 'sp_ffi_sdict_imm_map_keys', arity: 2, modKind: 1 },
  'imm-fold-keys-method': { rtExport: 'sp_ffi_sdict_imm_fold_keys_method', arity: 3, modKind: 1 },
  'mut-empty': { rtExport: 'sp_ffi_sdict_mut_empty', arity: 0, modKind: 1 },
  'mut-from-raw-pairs': { rtExport: 'sp_ffi_sdict_mut_from_raw_pairs', arity: 1, modKind: 1 },
  'mut-from-list-pairs': { rtExport: 'sp_ffi_sdict_mut_from_list_pairs', arity: 1, modKind: 1 },
  'mut-get': { rtExport: 'sp_ffi_sdict_mut_get', arity: 2, modKind: 1 },
  'mut-get-value': { rtExport: 'sp_ffi_sdict_mut_get_value', arity: 2, modKind: 1 },
  'mut-has-key': { rtExport: 'sp_ffi_sdict_mut_has_key', arity: 2, modKind: 1 },
  'mut-count': { rtExport: 'sp_ffi_sdict_mut_count', arity: 1, modKind: 1 },
  'mut-set': { rtExport: 'sp_ffi_sdict_mut_set', arity: 3, modKind: 1 },
  'mut-remove': { rtExport: 'sp_ffi_sdict_mut_remove', arity: 2, modKind: 1 },
  'mut-merge-mut': { rtExport: 'sp_ffi_sdict_mut_merge_mut', arity: 2, modKind: 1 },
  'mut-merge-imm': { rtExport: 'sp_ffi_sdict_mut_merge_imm', arity: 2, modKind: 1 },
  'mut-clone': { rtExport: 'sp_ffi_sdict_mut_clone', arity: 1, modKind: 1 },
  'mut-to-imm': { rtExport: 'sp_ffi_sdict_mut_to_imm', arity: 1, modKind: 1 },
  'mut-keys-list': { rtExport: 'sp_ffi_sdict_mut_keys_list', arity: 1, modKind: 1 },
  'mut-keys-raw': { rtExport: 'sp_ffi_sdict_mut_keys_raw', arity: 1, modKind: 1 },
  'mut-items': { rtExport: 'sp_ffi_sdict_mut_items', arity: 1, modKind: 1 },
  'mut-same-keys': { rtExport: 'sp_ffi_sdict_mut_same_keys', arity: 2, modKind: 1 },
  'mut-each': { rtExport: 'sp_ffi_sdict_mut_each', arity: 2, modKind: 1 },
  'mut-each-key': { rtExport: 'sp_ffi_sdict_mut_each_key', arity: 2, modKind: 1 },
  'mut-map-keys': { rtExport: 'sp_ffi_sdict_mut_map_keys', arity: 2, modKind: 1 },
  'mut-fold-keys-method': { rtExport: 'sp_ffi_sdict_mut_fold_keys_method', arity: 3, modKind: 1 },
};

const CSV_LIB_FFI: Readonly<Record<string, NativeFfiEntry>> = {
  'parse-string': { rtExport: 'sp_ffi_csv_parse_string', arity: 2, modKind: 2 },
  'read-options': { rtExport: 'sp_ffi_csv_read_options', arity: 1, modKind: 2 },
  'fetch-url': { rtExport: 'sp_ffi_csv_fetch_url', arity: 1, modKind: 2 },
};

function matchWasmBuiltinFfiTable(uri: string): Readonly<Record<string, NativeFfiEntry>> | undefined {
  if (uri === 'trove-js://string-dict-lib' || /(?:^|\/)string-dict-lib(?:\.js)?$/.test(uri)) {
    return STRING_DICT_LIB_FFI;
  }
  if (uri === 'trove-js://csv-lib' || /(?:^|\/)csv-lib(?:\.js)?$/.test(uri)) {
    return CSV_LIB_FFI;
  }
  return undefined;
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
        for (const r of e.rows) for (const c of r) stack.push(c);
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
        for (const r of e.rows) for (const c of r) stack.push({ e: c, depth });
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
        for (let j = 0; j < k; j++) stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
        break;
      }
      case 'letrec': {
        const k = e.sigs.length;
        for (let j = 0; j < k; j++) stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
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
        for (const r of e.rows) for (const c of r) stack.push({ e: c, depth });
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

function hasSelfTailCall(
  root: Expr,
  selfTarget: WasmSelfTarget | undefined,
  adts: readonly AdtDecl[],
  initSelfBvarIdx: number | undefined
): boolean {
  if (!selfTarget) return false;
  const stack: { e: Expr; tail: boolean; selfBvarIdx: number | undefined }[] = [
    { e: root, tail: true, selfBvarIdx: initSelfBvarIdx },
  ];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    const e = unwrapErased(cur.e);
    if (!cur.tail) continue;
    switch (e.tag) {
      case 'app': {
        const uFn = unwrapErased(e.fn);
        if (uFn.tag === 'lam' && uFn.params.length === e.args.length) {
          const nextIdx = cur.selfBvarIdx !== undefined ? cur.selfBvarIdx + e.args.length : undefined;
          stack.push({ e: uFn.body, tail: true, selfBvarIdx: nextIdx });
          break;
        }
        if (e.args.length === selfTarget.arity) {
          if (selfTarget.kind === 'gvar' && uFn.tag === 'gvar' && uFn.idx === selfTarget.defIdx) return true;
          if (selfTarget.kind === 'bvar' && uFn.tag === 'bvar' && uFn.idx === cur.selfBvarIdx) return true;
        }
        break;
      }
      case 'if':
        stack.push(
          { e: e.thenBranch, tail: true, selfBvarIdx: cur.selfBvarIdx },
          { e: e.elseBranch, tail: true, selfBvarIdx: cur.selfBvarIdx }
        );
        break;
      case 'seq':
        stack.push({ e: e.second, tail: true, selfBvarIdx: cur.selfBvarIdx });
        break;
      case 'let':
        stack.push({
          e: e.body,
          tail: true,
          selfBvarIdx: cur.selfBvarIdx !== undefined ? cur.selfBvarIdx + 1 : undefined,
        });
        break;
      case 'letrec': {
        const k = e.sigs.length;
        stack.push({
          e: e.body,
          tail: true,
          selfBvarIdx: cur.selfBvarIdx !== undefined ? cur.selfBvarIdx + k : undefined,
        });
        break;
      }
      case 'as-tag':
        stack.push({ e: e.elseBranch, tail: true, selfBvarIdx: cur.selfBvarIdx });
        break;
      case 'cases':
        for (const br of e.branches) {
          const fc = adts[e.adtId]?.variants[br.varIdx]?.fields.length ?? 0;
          stack.push({
            e: br.body,
            tail: true,
            selfBvarIdx: cur.selfBvarIdx !== undefined ? cur.selfBvarIdx + fc : undefined,
          });
        }
        if (e.elseBranch) {
          stack.push({ e: e.elseBranch, tail: true, selfBvarIdx: cur.selfBvarIdx });
        }
        break;
      default:
        break;
    }
  }
  return false;
}

type CloPtrSource =
  | { readonly kind: 'null' }
  | { readonly kind: 'local-val'; readonly localIdx: number }
  | { readonly kind: 'local-ptr'; readonly localIdx: number }
  | { readonly kind: 'def-val'; readonly defIdx: number }
  | { readonly kind: 'self-env-val'; readonly envIdx: number };

interface WasmDirectTarget {
  readonly fnIdx: number;
  readonly arity: number;
  readonly cloSrc: CloPtrSource;
}

type WasmEnvLoc =
  | { readonly kind: 'local'; readonly localIdx: number }
  | { readonly kind: 'self-env'; readonly envIdx: number }
  | { readonly kind: 'unused' };

interface WasmEnvSlot {
  readonly loc: WasmEnvLoc;
  readonly unboxedLocal?: number;
  readonly isSelfBvar?: boolean;
  readonly directFn?: WasmDirectTarget;
}

type WasmSelfTarget =
  | { readonly kind: 'gvar'; readonly defIdx: number; readonly arity: number; readonly fnIdx: number; readonly cloSrc: CloPtrSource }
  | { readonly kind: 'bvar'; readonly arity: number; readonly fnIdx: number };

type FlatDefSlot =
  | { readonly kind: 'fun'; readonly defIdx: number; readonly entry: DefEntry }
  | { readonly kind: 'val'; readonly defIdx: number; readonly name?: string; readonly ty: Ty; readonly init: Expr }
  | { readonly kind: 'builtin-ffi'; readonly defIdx: number; readonly name: string; readonly ffi: NativeFfiEntry }
  | { readonly kind: 'host-js-ffi'; readonly defIdx: number; readonly name: string; readonly arity?: number };

class StaticArena {
  private chunks: Uint8Array[] = [];
  private curPos: number;
  private cstrMap = new Map<string, { readonly ptr: number; readonly byteLen: number }>();

  constructor(public readonly baseAddr: number) {
    this.curPos = baseAddr;
  }

  get endAddr(): number {
    return this.curPos;
  }

  align(mult: number): void {
    const rem = this.curPos % mult;
    if (rem !== 0) {
      const pad = mult - rem;
      this.chunks.push(new Uint8Array(pad));
      this.curPos += pad;
    }
  }

  allocZero(byteLen: number, alignTo: number = 8): number {
    this.align(alignTo);
    const addr = this.curPos;
    if (byteLen > 0) {
      this.chunks.push(new Uint8Array(byteLen));
      this.curPos += byteLen;
    }
    return addr;
  }

  allocBytes(bytes: Uint8Array, alignTo: number = 4): number {
    this.align(alignTo);
    const addr = this.curPos;
    this.chunks.push(bytes);
    this.curPos += bytes.length;
    return addr;
  }

  internCStr(s: string): { readonly ptr: number; readonly byteLen: number } {
    const hit = this.cstrMap.get(s);
    if (hit !== undefined) return hit;
    const raw = Buffer.from(s, 'utf8');
    const nul = new Uint8Array(raw.length + 1);
    nul.set(raw, 0);
    nul[raw.length] = 0;
    const ptr = this.allocBytes(nul, 1);
    const res = { ptr, byteLen: raw.length };
    this.cstrMap.set(s, res);
    return res;
  }

  toUint8Array(): Uint8Array {
    const total = this.curPos - this.baseAddr;
    const out = new Uint8Array(total);
    let off = 0;
    for (const c of this.chunks) {
      out.set(c, off);
      off += c.length;
    }
    return out;
  }
}

class FuncBuilder {
  readonly code = new ByteBuf(256);
  readonly localTypes: number[] = [];
  readonly numParams: number;
  private freeI32: number[] = [];
  private freeI64: number[] = [];

  constructor(paramTypes: readonly number[]) {
    this.numParams = paramTypes.length;
  }

  allocLocal(valType: number): number {
    const idx = this.numParams + this.localTypes.length;
    this.localTypes.push(valType);
    return idx;
  }

  acquireI32(): number {
    return this.freeI32.length > 0 ? this.freeI32.pop()! : this.allocLocal(VAL_I32);
  }

  releaseI32(idx: number): void {
    this.freeI32.push(idx);
  }

  acquireI64(): number {
    return this.freeI64.length > 0 ? this.freeI64.pop()! : this.allocLocal(VAL_I64);
  }

  releaseI64(idx: number): void {
    this.freeI64.push(idx);
  }

  encodeBody(): Uint8Array {
    const out = new ByteBuf(this.code.len + 32);
    const groups: { count: number; ty: number }[] = [];
    for (const ty of this.localTypes) {
      if (groups.length > 0 && groups[groups.length - 1].ty === ty) {
        groups[groups.length - 1].count++;
      } else {
        groups.push({ count: 1, ty });
      }
    }
    out.u32(groups.length);
    for (const g of groups) {
      out.u32(g.count);
      out.u8(g.ty);
    }
    out.bytes(this.code.toUint8Array());
    out.u8(0x0b);
    return out.toUint8Array();
  }
}

const PRIM_TO_RT_EXPORT: Readonly<Record<Exclude<PrimName, 'bool-not'>, string>> = {
  'num-add': 'sp_num_add_slow',
  'num-sub': 'sp_num_sub_slow',
  'num-mul': 'sp_num_mul_slow',
  'num-div': 'sp_num_div',
  'num-lt': 'sp_num_lt_slow',
  'num-le': 'sp_num_le_slow',
  'num-gt': 'sp_num_gt_slow',
  'num-ge': 'sp_num_ge_slow',
  'num-equal': 'sp_num_equal_slow',
  'num-max': 'sp_prim_num_max',
  'num-min': 'sp_prim_num_min',
  'num-abs': 'sp_prim_num_abs',
  'num-sqr': 'sp_prim_num_sqr',
  'num-sqrt': 'sp_prim_num_sqrt',
  'num-sin': 'sp_prim_num_sin',
  'num-cos': 'sp_prim_num_cos',
  'num-tan': 'sp_prim_num_tan',
  'num-asin': 'sp_prim_num_asin',
  'num-acos': 'sp_prim_num_acos',
  'num-atan': 'sp_prim_num_atan',
  'num-atan2': 'sp_prim_num_atan2',
  'num-exp': 'sp_prim_num_exp',
  'num-log': 'sp_prim_num_log',
  'num-expt': 'sp_prim_num_expt',
  'num-modulo': 'sp_prim_num_modulo',
  'num-remainder': 'sp_prim_num_remainder',
  'num-floor': 'sp_prim_num_floor',
  'num-ceiling': 'sp_prim_num_ceiling',
  'num-truncate': 'sp_prim_num_truncate',
  'num-round': 'sp_prim_num_round',
  'num-round-even': 'sp_prim_num_round_even',
  'num-floor-digits': 'sp_prim_num_floor_digits',
  'num-ceiling-digits': 'sp_prim_num_ceiling_digits',
  'num-truncate-digits': 'sp_prim_num_truncate_digits',
  'num-round-digits': 'sp_prim_num_round_digits',
  'num-round-even-digits': 'sp_prim_num_round_even_digits',
  'num-floor-place': 'sp_prim_num_floor_place',
  'num-ceiling-place': 'sp_prim_num_ceiling_place',
  'num-truncate-place': 'sp_prim_num_truncate_place',
  'num-round-place': 'sp_prim_num_round_place',
  'num-round-even-place': 'sp_prim_num_round_even_place',
  'num-exact': 'sp_prim_num_exact',
  'num-to-roughnum': 'sp_prim_num_to_roughnum',
  'num-to-fixnum': 'sp_prim_num_to_fixnum',
  'num-is-integer': 'sp_prim_num_is_integer',
  'num-is-rational': 'sp_prim_num_is_rational',
  'num-is-roughnum': 'sp_prim_num_is_roughnum',
  'num-is-fixnum': 'sp_prim_num_is_fixnum',
  'num-is-positive': 'sp_prim_num_is_positive',
  'num-is-negative': 'sp_prim_num_is_negative',
  'num-is-non-positive': 'sp_prim_num_is_non_positive',
  'num-is-non-negative': 'sp_prim_num_is_non_negative',
  'check-non-neg-tol': 'sp_prim_check_non_neg_tol',
  'num-within3': 'sp_prim_num_within3',
  'num-within-abs3': 'sp_prim_num_within_abs3',
  'num-within-rel3': 'sp_prim_num_within_rel3',
  'num-to-string': 'sp_prim_num_to_string',
  'num-to-string-digits': 'sp_prim_num_to_string_digits',
  'str-append': 'sp_prim_str_append',
  'str-equal': 'sp_prim_str_equal',
  'str-lt': 'sp_prim_str_lt',
  'str-le': 'sp_prim_str_le',
  'str-gt': 'sp_prim_str_gt',
  'str-ge': 'sp_prim_str_ge',
  'str-length': 'sp_prim_str_length',
  'str-repeat': 'sp_prim_str_repeat',
  'str-substring': 'sp_prim_str_substring',
  'str-char-at': 'sp_prim_str_char_at',
  'str-replace': 'sp_prim_str_replace',
  'str-contains': 'sp_prim_str_contains',
  'str-starts-with': 'sp_prim_str_starts_with',
  'str-ends-with': 'sp_prim_str_ends_with',
  'str-index-of': 'sp_prim_str_index_of',
  'str-find': 'sp_prim_str_find',
  'str-to-upper': 'sp_prim_str_to_upper',
  'str-to-lower': 'sp_prim_str_to_lower',
  'str-is-number': 'sp_prim_str_is_number',
  'str-parse-num': 'sp_prim_str_parse_num',
  'str-to-code-point': 'sp_prim_str_to_code_point',
  'str-from-code-point': 'sp_prim_str_from_code_point',
  'equal-always': 'sp_prim_equal_always',
  'not-equal-always': 'sp_prim_not_equal_always',
  'equal-now': 'sp_prim_equal_now',
  identical: 'sp_prim_identical',
  'roughly-equal': 'sp_prim_roughly_equal',
  'roughly-equal-now': 'sp_prim_roughly_equal_now',
  within3: 'sp_prim_within3',
  'within-abs3': 'sp_prim_within_abs3',
  'within-rel3': 'sp_prim_within_rel3',
  'within-now3': 'sp_prim_within_now3',
  'within-abs-now3': 'sp_prim_within_abs_now3',
  'within-rel-now3': 'sp_prim_within_rel_now3',
  'to-string': 'sp_prim_to_string',
  'to-repr': 'sp_prim_to_repr',
  'is-boolean': 'sp_prim_is_boolean',
  'is-number': 'sp_prim_is_number',
  'is-string': 'sp_prim_is_string',
  'is-nothing': 'sp_prim_is_nothing',
  'is-function': 'sp_prim_is_function',
  'is-tuple': 'sp_prim_is_tuple',
  'is-object': 'sp_prim_is_object',
  'is-table': 'sp_prim_is_table',
  'is-row': 'sp_prim_is_row',
  'is-raw-array': 'sp_prim_is_raw_array',
  'is-ref': 'sp_prim_is_ref',
  'has-field': 'sp_prim_has_field',
  'print-val': 'sp_prim_print_val',
  'time-now': 'sp_prim_time_now',
  'io-input': 'sp_prim_io_input',
  'io-prompt': 'sp_prim_io_prompt',
  'fs-read-file': 'sp_prim_fs_read_file',
  'fs-write-file': 'sp_prim_fs_write_file',
  'fs-append-file': 'sp_prim_fs_append_file',
  'fs-exists': 'sp_prim_fs_exists',
  'fs-is-file': 'sp_prim_fs_is_file',
  'fs-is-dir': 'sp_prim_fs_is_dir',
  'fs-create-dir': 'sp_prim_fs_create_dir',
  'fs-list-files': 'sp_prim_fs_list_files',
  'fs-stat-times': 'sp_prim_fs_stat_times',
  'fs-real-path': 'sp_prim_fs_real_path',
  'path-join': 'sp_prim_path_join',
  'path-resolve': 'sp_prim_path_resolve',
  'path-relative': 'sp_prim_path_relative',
  'path-normalize': 'sp_prim_path_normalize',
  'path-dirname': 'sp_prim_path_dirname',
  'path-basename': 'sp_prim_path_basename',
  'path-extname': 'sp_prim_path_extname',
  'path-is-absolute': 'sp_prim_path_is_absolute',
  'path-sep': 'sp_prim_path_sep',
  'sys-exit': 'sp_prim_sys_exit',
  'sys-get-cli-args': 'sp_prim_sys_get_cli_args',
  'unmodeled-host': 'sp_prim_unmodeled_host',
};

export function compileDAGToWasm(dag: CoreModuleDAG, opts?: WasmCodegenOptions): CompiledWasmArtifact {
  const t0 = Date.now();
  const rt = parseRuntimeWasm(opts?.wasmRtPath);
  const rtFn = (name: string): number => {
    const idx = rt.funcExports.get(name);
    if (idx === undefined) throw new Error(`Missing runtime WASM export '${name}'`);
    return idx;
  };

  const enableTreeShake = opts?.treeShake !== false;
  const allUnits: CoreModuleUnit[] = [...dag.modules, dag.leaf];
  const allAdts: AdtDecl[] = [];
  for (const u of allUnits) {
    for (const a of u.adts) allAdts.push(a);
  }

  const slots: FlatDefSlot[] = [];
  const jsFfiUnits: WasmJsFfiUnitMeta[] = [];
  const unitRanges: {
    readonly unit: CoreModuleUnit;
    readonly startDef: number;
    readonly endDef: number;
    readonly jsFfiMeta?: WasmJsFfiUnitMeta;
  }[] = [];

  for (const unit of allUnits) {
    let curIdx = unit.baseDefs;
    const startDef = curIdx;
    if (unit.jsFfi !== undefined) {
      const builtinTbl = matchWasmBuiltinFfiTable(unit.jsFfi.uri);
      const declTys: Ty[] = [];
      for (const decl of unit.decls) {
        if (decl.tag === 'fun-group') {
          for (const d of decl.defs) declTys.push(d.ty);
        } else {
          declTys.push(decl.ty);
        }
      }
      if (builtinTbl !== undefined) {
        for (let i = 0; i < unit.jsFfi.exports.length; i++) {
          const ex = unit.jsFfi.exports[i];
          const defIdx = ex.defIdx;
          curIdx = Math.max(curIdx, defIdx + 1);
          const hit = builtinTbl[ex.name];
          if (hit !== undefined) {
            slots[defIdx] = { kind: 'builtin-ffi', defIdx, name: ex.name, ffi: hit };
          } else {
            const arity = i < declTys.length ? extractArrowArityFromTy(declTys[i]) : undefined;
            slots[defIdx] = { kind: 'host-js-ffi', defIdx, name: ex.name, arity };
          }
        }
        unitRanges.push({ unit, startDef, endDef: curIdx });
      } else {
        const expMetas: WasmJsFfiExportMeta[] = [];
        for (let i = 0; i < unit.jsFfi.exports.length; i++) {
          const ex = unit.jsFfi.exports[i];
          const defIdx = ex.defIdx;
          curIdx = Math.max(curIdx, defIdx + 1);
          const arity = i < declTys.length ? extractArrowArityFromTy(declTys[i]) : undefined;
          slots[defIdx] = { kind: 'host-js-ffi', defIdx, name: ex.name, arity };
          expMetas.push({ name: ex.name, defIdx, arity });
        }
        const meta: WasmJsFfiUnitMeta = {
          ffiUnitIdx: jsFfiUnits.length,
          binding: unit.jsFfi,
          exports: expMetas,
        };
        jsFfiUnits.push(meta);
        unitRanges.push({ unit, startDef, endDef: curIdx, jsFfiMeta: meta });
      }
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

  const defUnitName: (string | undefined)[] = [];
  for (const ur of unitRanges) {
    for (let d = ur.startDef; d < ur.endDef; d++) defUnitName[d] = ur.unit.name;
  }
  const shortUnit = (n: string | undefined): string => {
    if (!n) return '?';
    const tail = n.split(/[\/:]/).filter((x) => x.length > 0).pop() ?? n;
    return tail.replace(/\.arr$/, '');
  };
  const defLabel = (i: number): string => {
    const sl: any = slots[i];
    const nm = sl ? (sl.kind === 'fun' ? sl.entry.name : sl.name) : undefined;
    return `${shortUnit(defUnitName[i])}.${nm ?? 'def' + i}`;
  };

  const totalDefs = Math.max(1, slots.length);
  const liveDefs = new Set<number>();
  const liveAdts = new Set<number>();
  const pendingHookByAdt = new Map<number, number[]>();

  if (!enableTreeShake) {
    for (let i = 0; i < slots.length; i++) {
      if (slots[i] !== undefined) liveDefs.add(i);
    }
  } else {
    const workDefs: number[] = [];
    const enqueueDef = (idx: number): void => {
      if (idx < 0 || idx >= slots.length || liveDefs.has(idx) || slots[idx] === undefined) return;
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
      if (
        nm === 'List' ||
        nm === 'Option' ||
        nm === 'EqualityResult' ||
        nm === 'ValueSkeleton' ||
        nm === 'Image' ||
        nm === 'Color'
      ) {
        liveAdts.add(aId);
      }
    }

    for (let i = 0; i < slots.length; i++) {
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

    const depOwnerMap = new Map<number, WasmJsFfiUnitMeta>();
    for (const ur of unitRanges) {
      if (ur.jsFfiMeta) {
        for (const ex of ur.jsFfiMeta.exports) depOwnerMap.set(ex.defIdx, ur.jsFfiMeta);
      }
    }
    const activatedFfiUnits = new Set<number>();

    while (workDefs.length > 0) {
      const idx = workDefs.pop()!;
      const ffiOwner = depOwnerMap.get(idx);
      if (ffiOwner && !activatedFfiUnits.has(ffiOwner.ffiUnitIdx)) {
        activatedFfiUnits.add(ffiOwner.ffiUnitIdx);
        for (const dep of ffiOwner.binding.deps) {
          for (const dv of dep.values) enqueueDef(dv.defIdx);
        }
      }
      const sl = slots[idx];
      if (!sl) continue;
      if (sl.kind === 'fun') {
        scanRootExpr(sl.entry.body);
      } else if (sl.kind === 'val') {
        scanRootExpr(sl.init);
      }
    }
  }

  const allTypes: FuncSig[] = [...rt.types];
  const typeMap = new Map<string, number>();
  for (let i = 0; i < allTypes.length; i++) {
    typeMap.set(sigKey(allTypes[i]), i);
  }
  const internSig = (params: readonly number[], results: readonly number[]): number => {
    const sig: FuncSig = { params, results };
    const k = sigKey(sig);
    const hit = typeMap.get(k);
    if (hit !== undefined) return hit;
    const idx = allTypes.length;
    allTypes.push(sig);
    typeMap.set(k, idx);
    return idx;
  };
  const internClosureSig = (arity: number): number => {
    if (arity <= 6) {
      const ps = [VAL_I32];
      for (let i = 0; i < arity; i++) ps.push(VAL_I64);
      return internSig(ps, [VAL_I64]);
    }
    return internSig([VAL_I32, VAL_I32], [VAL_I64]);
  };

  const exnTagTypeIdx = internSig([VAL_I64], []);

  const baseNewFnIdx = rt.numFuncImports + rt.funcTypeIdxs.length;
  const newFuncTypeIdxs: number[] = [];
  const newFuncBodies: (Uint8Array | undefined)[] = [];
  const newFuncNames: (string | undefined)[] = [];
  const newFuncUnits: (string | undefined)[] = [];
  let currentFnLabel: string | undefined;
  let currentFnUnit: string | undefined;
  const reserveFunc = (
    typeIdx: number,
    label?: string,
    unitName?: string
  ): { readonly fnIdx: number; readonly slotIdx: number } => {
    const slotIdx = newFuncTypeIdxs.length;
    newFuncTypeIdxs.push(typeIdx);
    newFuncBodies.push(undefined);
    newFuncNames.push(label ?? (currentFnLabel !== undefined ? currentFnLabel + '.lam' : undefined));
    newFuncUnits.push(unitName ?? currentFnUnit);
    return { fnIdx: baseNewFnIdx + slotIdx, slotIdx };
  };

  const newTableFuncIdxs: number[] = [];
  const tableSlotMap = new Map<number, number>();
  const internTableSlot = (fnIdx: number): number => {
    const hit = tableSlotMap.get(fnIdx);
    if (hit !== undefined) return hit;
    const tblIdx = rt.tableMin + newTableFuncIdxs.length;
    newTableFuncIdxs.push(fnIdx);
    tableSlotMap.set(fnIdx, tblIdx);
    return tblIdx;
  };

  const arenaBase = (rt.heapBaseAddr + 15) & ~15;
  const arena = new StaticArena(arenaBase);
  const defsBaseAddr = arena.allocZero(totalDefs * 8, 8);
  const argStackBase = arena.allocZero(131072, 8);

  const argSpGlobalIdx = rt.numGlobalImports + rt.globalEntriesRaw.length;

  let adtTableAddr = 0;
  if (allAdts.length > 0) {
    const varAddrs: number[] = [];
    for (let i = 0; i < allAdts.length; i++) {
      const adt = allAdts[i];
      if (adt.variants.length === 0) {
        varAddrs.push(0);
      } else {
        const buf = new Uint8Array(adt.variants.length * 12);
        const dv = new DataView(buf.buffer);
        for (let j = 0; j < adt.variants.length; j++) {
          const v = adt.variants[j];
          const nm = arena.internCStr(v.name);
          const off = j * 12;
          dv.setUint32(off + 0, nm.ptr, true);
          buf[off + 4] = v.isSingleton ? 1 : 0;
          dv.setInt32(off + 8, v.fields.length, true);
        }
        varAddrs.push(arena.allocBytes(buf, 4));
      }
    }
    const metaBuf = new Uint8Array(allAdts.length * 12);
    const mdv = new DataView(metaBuf.buffer);
    for (let i = 0; i < allAdts.length; i++) {
      const nm = arena.internCStr(allAdts[i].name);
      const off = i * 12;
      mdv.setUint32(off + 0, nm.ptr, true);
      mdv.setInt32(off + 4, allAdts[i].variants.length, true);
      mdv.setUint32(off + 8, varAddrs[i], true);
    }
    adtTableAddr = arena.allocBytes(metaBuf, 4);
  }

  type LitInitEntry =
    | { readonly kind: 'str'; readonly litIdx: number; readonly ptr: number; readonly byteLen: number }
    | { readonly kind: 'exact'; readonly litIdx: number; readonly numPtr: number; readonly denPtr: number }
    | { readonly kind: 'rough'; readonly litIdx: number; readonly bits: bigint }
    | { readonly kind: 'clo'; readonly litIdx: number; readonly tblIdx: number; readonly arity: number; readonly namePtr: number }
    | { readonly kind: 'meth'; readonly litIdx: number; readonly tblIdx: number; readonly arity: number };

  const litMap = new Map<string, number>();
  const litInits: LitInitEntry[] = [];
  let numLits = 0;

  const internStrLit = (val: string): number => {
    const key = `S:${val}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const idx = numLits++;
    litMap.set(key, idx);
    const cs = arena.internCStr(val);
    litInits.push({ kind: 'str', litIdx: idx, ptr: cs.ptr, byteLen: cs.byteLen });
    return idx;
  };

  const internExactBigLit = (num: bigint, den: bigint): number => {
    const key = `E:${num}:${den}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const idx = numLits++;
    litMap.set(key, idx);
    const ncs = arena.internCStr(num.toString(10));
    const dcs = arena.internCStr(den.toString(10));
    litInits.push({ kind: 'exact', litIdx: idx, numPtr: ncs.ptr, denPtr: dcs.ptr });
    return idx;
  };

  const internRoughCheckedLit = (bits: bigint): number => {
    const key = `R:${bits}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const idx = numLits++;
    litMap.set(key, idx);
    litInits.push({ kind: 'rough', litIdx: idx, bits });
    return idx;
  };

  const internStaticClosure = (fnIdx: number, arity: number, dispName?: string): number => {
    const key = `C:${fnIdx}:${arity}:${dispName ?? ''}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const idx = numLits++;
    litMap.set(key, idx);
    const tblIdx = internTableSlot(fnIdx);
    const namePtr = dispName ? arena.internCStr(dispName).ptr : 0;
    litInits.push({ kind: 'clo', litIdx: idx, tblIdx, arity, namePtr });
    return idx;
  };

  const internStaticMeth = (fnIdx: number, nonSelfArity: number): number => {
    const key = `M:${fnIdx}:${nonSelfArity}`;
    const hit = litMap.get(key);
    if (hit !== undefined) return hit;
    const idx = numLits++;
    litMap.set(key, idx);
    const tblIdx = internTableSlot(fnIdx);
    litInits.push({ kind: 'meth', litIdx: idx, tblIdx, arity: nonSelfArity });
    return idx;
  };

  let litsBaseAddr = 0;
  const pendingLitLoadPatches: { readonly buf: ByteBuf; readonly litIdx: number }[] = [];
  void pendingLitLoadPatches;

  const directGvars = new Map<number, WasmDirectTarget>();
  const preallocatedDefFns = new Map<number, { readonly fnIdx: number; readonly slotIdx: number; readonly arity: number }>();

  for (let i = 0; i < slots.length; i++) {
    if (!liveDefs.has(i)) continue;
    const sl = slots[i];
    if (!sl) continue;
    if (sl.kind === 'builtin-ffi') {
      directGvars.set(i, {
        fnIdx: rtFn(sl.ffi.rtExport),
        arity: sl.ffi.arity,
        cloSrc: { kind: 'null' },
      });
    } else if (sl.kind === 'fun') {
      const u = unwrapErased(sl.entry.body);
      if (u.tag === 'lam') {
        const ar = u.params.length;
        const res = reserveFunc(internClosureSig(ar), defLabel(i), defUnitName[i]);
        preallocatedDefFns.set(i, { ...res, arity: ar });
        directGvars.set(i, { fnIdx: res.fnIdx, arity: ar, cloSrc: { kind: 'null' } });
      } else if (u.tag === 'rec-lam' && u.sigs.length === 1) {
        const ar = u.sigs[0].params.length;
        const res = reserveFunc(internClosureSig(ar), defLabel(i), defUnitName[i]);
        preallocatedDefFns.set(i, { ...res, arity: ar });
        directGvars.set(i, { fnIdx: res.fnIdx, arity: ar, cloSrc: { kind: 'def-val', defIdx: i } });
      }
    } else if (sl.kind === 'val') {
      const u = unwrapErased(sl.init);
      if (u.tag === 'lam' && !referencesGvarFrom(u.body, i)) {
        const ar = u.params.length;
        const res = reserveFunc(internClosureSig(ar), defLabel(i), defUnitName[i]);
        preallocatedDefFns.set(i, { ...res, arity: ar });
        directGvars.set(i, { fnIdx: res.fnIdx, arity: ar, cloSrc: { kind: 'null' } });
      }
    }
  }

  const deferredFns: {
    readonly slotIdx: number;
    readonly paramCount: number;
    readonly body: Expr;
    readonly baseEnv: readonly WasmEnvSlot[];
    readonly selfTarget?: WasmSelfTarget;
  }[] = [];

  let extraClosureEst = 0;
  const scanAllLits = (root: Expr): void => {
    const stack: Expr[] = [root];
    while (stack.length > 0) {
      const e = stack.pop()!;
      switch (e.tag) {
        case 'lit':
          if (e.lit.tag === 'str') {
            internStrLit(e.lit.val);
          } else if (e.lit.tag === 'num') {
            const nv = e.lit.val;
            if (nv.tag === 'exact') {
              if (!(nv.den === 1n && nv.num >= -2147483648n && nv.num <= 2147483647n)) {
                internExactBigLit(nv.num, nv.den);
              }
            } else if ((nv.bits & SP_EXP_MASK) === SP_EXP_MASK) {
              internRoughCheckedLit(nv.bits);
            }
          }
          break;
        case 'cases':
          if (!e.elseBranch) internStrLit('cases: unmatched variant');
          stack.push(e.scrut);
          for (const br of e.branches) stack.push(br.body);
          if (e.elseBranch) stack.push(e.elseBranch);
          break;
        case 'record':
        case 'row-lit':
          for (const f of e.fields) {
            arena.internCStr(f.name);
            stack.push(f.expr);
          }
          break;
        case 'rec-extend':
          stack.push(e.base);
          for (const f of e.updates) {
            arena.internCStr(f.name);
            stack.push(f.expr);
          }
          for (const m of e.lateMeths) arena.internCStr(m);
          break;
        case 'get-field':
          arena.internCStr(e.field);
          stack.push(e.expr);
          break;
        case 'table-lit':
          for (const col of e.cols) arena.internCStr(col);
          for (const r of e.rows) for (const c of r) stack.push(c);
          break;
        case 'bvar':
        case 'gvar':
        case 'ref-val':
        case 'arr-val':
        case 'alloc-uninit':
          break;
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          stack.push(e.body);
          break;
        case 'lam':
        case 'meth-val':
          extraClosureEst++;
          stack.push(e.body);
          break;
        case 'rec-lam':
          for (const s of e.sigs) {
            const nm = cleanFnName(s.name);
            if (nm) arena.internCStr(nm);
          }
          for (const b of e.bodies) stack.push(b);
          break;
        case 'letrec':
          for (const s of e.sigs) {
            const nm = cleanFnName(s.name);
            if (nm) arena.internCStr(nm);
          }
          for (const b of e.bodies) stack.push(b);
          stack.push(e.body);
          break;
        case 'sub':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
        case 'raise':
        case 'is-adt':
        case 'is-variant':
          stack.push(e.expr);
          break;
        case 'as-tag':
          stack.push(e.scrut, e.elseBranch);
          break;
        case 'tuple':
        case 'raw-array-lit':
          for (const el of e.elems) stack.push(el);
          break;
        case 'tuple-get':
          stack.push(e.tup);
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
  };

  for (let i = 0; i < slots.length; i++) {
    if (!liveDefs.has(i)) continue;
    const sl = slots[i];
    if (!sl) continue;
    if (sl.kind === 'fun') {
      const disp = cleanFnName(sl.entry.name);
      if (disp) arena.internCStr(disp);
      scanAllLits(sl.entry.body);
    } else if (sl.kind === 'val') {
      const disp = cleanFnName(sl.name);
      if (disp) arena.internCStr(disp);
      scanAllLits(sl.init);
    } else if (sl.kind === 'builtin-ffi' || sl.kind === 'host-js-ffi') {
      arena.internCStr(sl.name);
    }
  }
  for (const ur of unitRanges) {
    if (ur.unit.main !== undefined && ur.unit.jsFfi === undefined) {
      scanAllLits(ur.unit.main);
    }
  }

  const maxTotalLits = numLits + extraClosureEst + liveDefs.size * 4 + 1024;
  litsBaseAddr = defsBaseAddr + totalDefs * 8;
  const expectedLitsAddr = arena.allocZero(maxTotalLits * 8, 8);
  if (expectedLitsAddr !== litsBaseAddr) {
    litsBaseAddr = expectedLitsAddr;
  }

  const emitLoadDef = (b: ByteBuf, defIdx: number): void => {
    b.i32Const(0);
    b.i64Load(3, defsBaseAddr + defIdx * 8);
  };
  const emitStoreDef = (b: ByteBuf, defIdx: number, emitVal: () => void): void => {
    b.i32Const(0);
    emitVal();
    b.i64Store(3, defsBaseAddr + defIdx * 8);
  };
  const emitLoadLit = (b: ByteBuf, litIdx: number): void => {
    if (litIdx >= maxTotalLits) throw new Error(`Literal pool overflow (${litIdx} >= ${maxTotalLits})`);
    b.i32Const(0);
    b.i64Load(3, litsBaseAddr + litIdx * 8);
  };

  const inferDirectFnTarget = (e0: Expr, env: readonly WasmEnvSlot[]): WasmDirectTarget | undefined => {
    const u = unwrapErased(e0);
    if (u.tag === 'gvar') return directGvars.get(u.idx);
    if (u.tag === 'bvar') return env[u.idx]?.directFn;
    return undefined;
  };

  const emitCloPtrFromSource = (fb: FuncBuilder, src: CloPtrSource): void => {
    const b = fb.code;
    switch (src.kind) {
      case 'null':
        b.i32Const(0);
        break;
      case 'local-ptr':
        b.localGet(src.localIdx);
        break;
      case 'local-val':
        b.localGet(src.localIdx);
        b.u8(0xa7);
        break;
      case 'def-val':
        emitLoadDef(b, src.defIdx);
        b.u8(0xa7);
        break;
      case 'self-env-val':
        b.localGet(0);
        b.i64Load(3, 32 + src.envIdx * 8);
        b.u8(0xa7);
        break;
    }
  };

  const scheduleFunction = (
    paramCount: number,
    body: Expr,
    baseEnv: readonly WasmEnvSlot[],
    selfTarget?: WasmSelfTarget,
    existing?: { readonly fnIdx: number; readonly slotIdx: number },
    label?: string
  ): number => {
    const res = existing ?? reserveFunc(internClosureSig(paramCount), label);
    deferredFns.push({ slotIdx: res.slotIdx, paramCount, body, baseEnv, selfTarget });
    return res.fnIdx;
  };

  const liftLambda = (
    fb: FuncBuilder,
    paramCount: number,
    body: Expr,
    outerEnv: readonly WasmEnvSlot[],
    dispName?: string
  ): { readonly fnIdx: number; readonly hasEnv: boolean; readonly emitCloVal: () => void } => {
    const freeSet = new Set<number>();
    collectFreeBvars(body, paramCount, allAdts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    if (sortedFree.length === 0) {
      const fnIdx = scheduleFunction(paramCount, body, []);
      const litIdx = internStaticClosure(fnIdx, paramCount, dispName);
      return {
        fnIdx,
        hasEnv: false,
        emitCloVal: () => emitLoadLit(fb.code, litIdx),
      };
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mapped: WasmEnvSlot[] = new Array(maxFree + 1).fill({ loc: { kind: 'unused' } });
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      mapped[u] = { loc: { kind: 'self-env', envIdx: r } };
    }
    const fnIdx = scheduleFunction(paramCount, body, mapped);
    const tblIdx = internTableSlot(fnIdx);
    const namePtr = dispName ? arena.internCStr(dispName).ptr : 0;
    return {
      fnIdx,
      hasEnv: true,
      emitCloVal: () => {
        const b = fb.code;
        const n = sortedFree.length;
        const frameLoc = fb.acquireI32();
        b.globalGet(argSpGlobalIdx);
        b.localTee(frameLoc);
        b.i32Const(n * 8);
        b.u8(0x6a);
        b.globalSet(argSpGlobalIdx);
        for (let r = 0; r < n; r++) {
          b.localGet(frameLoc);
          emitEnvLoad(fb, outerEnv[sortedFree[r]]);
          b.i64Store(3, r * 8);
        }
        b.i32Const(tblIdx);
        b.i32Const(paramCount);
        b.i32Const(n);
        b.i32Const(namePtr);
        b.localGet(frameLoc);
        b.call(rtFn('sp_mk_closure'));
        b.localGet(frameLoc);
        b.globalSet(argSpGlobalIdx);
        fb.releaseI32(frameLoc);
      },
    };
  };

  const liftMethod = (
    fb: FuncBuilder,
    nonSelfParamCount: number,
    body: Expr,
    outerEnv: readonly WasmEnvSlot[]
  ): (() => void) => {
    const totalParams = nonSelfParamCount + 1;
    const freeSet = new Set<number>();
    collectFreeBvars(body, totalParams, allAdts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    if (sortedFree.length === 0) {
      const fnIdx = scheduleFunction(totalParams, body, []);
      const litIdx = internStaticMeth(fnIdx, nonSelfParamCount);
      return () => emitLoadLit(fb.code, litIdx);
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mapped: WasmEnvSlot[] = new Array(maxFree + 1).fill({ loc: { kind: 'unused' } });
    for (let r = 0; r < sortedFree.length; r++) {
      mapped[sortedFree[r]] = { loc: { kind: 'self-env', envIdx: r } };
    }
    const fnIdx = scheduleFunction(totalParams, body, mapped);
    const tblIdx = internTableSlot(fnIdx);
    return () => {
      const b = fb.code;
      const n = sortedFree.length;
      const frameLoc = fb.acquireI32();
      b.globalGet(argSpGlobalIdx);
      b.localTee(frameLoc);
      b.i32Const(n * 8);
      b.u8(0x6a);
      b.globalSet(argSpGlobalIdx);
      for (let r = 0; r < n; r++) {
        b.localGet(frameLoc);
        emitEnvLoad(fb, outerEnv[sortedFree[r]]);
        b.i64Store(3, r * 8);
      }
      b.i32Const(tblIdx);
      b.i32Const(nonSelfParamCount);
      b.i32Const(n);
      b.localGet(frameLoc);
      b.call(rtFn('sp_mk_meth'));
      b.localGet(frameLoc);
      b.globalSet(argSpGlobalIdx);
      fb.releaseI32(frameLoc);
    };
  };

  const liftRecGroup = (
    fb: FuncBuilder,
    sigs: readonly FixSig[],
    bodies: readonly Expr[],
    outerEnv: readonly WasmEnvSlot[],
    fixedFirst?: { readonly fnIdx: number; readonly slotIdx: number }
  ): { readonly valLocals: readonly number[]; readonly directs: readonly WasmDirectTarget[] } => {
    const k = sigs.length;
    const freeSet = new Set<number>();
    for (let j = 0; j < k; j++) {
      collectFreeBvars(bodies[j], sigs[j].params.length + k, allAdts, freeSet);
    }
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const maxFree = sortedFree.length > 0 ? sortedFree[sortedFree.length - 1] : -1;
    const mappedOuter: WasmEnvSlot[] =
      maxFree >= 0 ? new Array(maxFree + 1).fill({ loc: { kind: 'unused' } }) : [];
    for (let r = 0; r < sortedFree.length; r++) {
      mappedOuter[sortedFree[r]] = { loc: { kind: 'self-env', envIdx: k + r } };
    }

    const fnEntries: { readonly fnIdx: number; readonly slotIdx: number }[] = [];
    for (let j = 0; j < k; j++) {
      if (j === 0 && fixedFirst) {
        fnEntries.push(fixedFirst);
      } else {
        fnEntries.push(reserveFunc(internClosureSig(sigs[j].params.length)));
      }
    }

    const recEnvSlots: WasmEnvSlot[] = [];
    for (let j = 0; j < k; j++) {
      recEnvSlots.push({
        loc: { kind: 'self-env', envIdx: j },
        isSelfBvar: k === 1,
        directFn: {
          fnIdx: fnEntries[j].fnIdx,
          arity: sigs[j].params.length,
          cloSrc: { kind: 'self-env-val', envIdx: j },
        },
      });
    }

    for (let j = 0; j < k; j++) {
      const selfTgt: WasmSelfTarget | undefined =
        k === 1 ? { kind: 'bvar', arity: sigs[0].params.length, fnIdx: fnEntries[0].fnIdx } : undefined;
      scheduleFunction(sigs[j].params.length, bodies[j], [...recEnvSlots, ...mappedOuter], selfTgt, fnEntries[j]);
    }

    const b = fb.code;
    const totalEnv = k + sortedFree.length;
    const ptrLocals: number[] = [];
    const valLocals: number[] = [];
    const directs: WasmDirectTarget[] = [];

    for (let j = 0; j < k; j++) {
      const pLoc = fb.allocLocal(VAL_I32);
      const vLoc = fb.allocLocal(VAL_I64);
      const tblIdx = internTableSlot(fnEntries[j].fnIdx);
      const nm = cleanFnName(sigs[j].name);
      const nmPtr = nm ? arena.internCStr(nm).ptr : 0;
      b.i32Const(tblIdx);
      b.i32Const(sigs[j].params.length);
      b.i32Const(totalEnv);
      b.i32Const(nmPtr);
      b.call(rtFn('sp_alloc_closure'));
      b.localTee(pLoc);
      b.u8(0xad);
      b.i64Const(0xfffa000000000000n);
      b.u8(0x84);
      b.localSet(vLoc);
      ptrLocals.push(pLoc);
      valLocals.push(vLoc);
      directs.push({
        fnIdx: fnEntries[j].fnIdx,
        arity: sigs[j].params.length,
        cloSrc: { kind: 'local-ptr', localIdx: pLoc },
      });
    }

    for (let j = 0; j < k; j++) {
      for (let m = 0; m < k; m++) {
        b.localGet(ptrLocals[j]);
        b.localGet(valLocals[m]);
        b.i64Store(3, 32 + m * 8);
      }
      for (let r = 0; r < sortedFree.length; r++) {
        b.localGet(ptrLocals[j]);
        emitEnvLoad(fb, outerEnv[sortedFree[r]]);
        b.i64Store(3, 32 + (k + r) * 8);
      }
    }

    return { valLocals, directs };
  };

  function emitEnvLoad(fb: FuncBuilder, slot: WasmEnvSlot): void {
    const b = fb.code;
    if (slot.loc.kind === 'local') {
      b.localGet(slot.loc.localIdx);
    } else if (slot.loc.kind === 'self-env') {
      b.localGet(0);
      b.i64Load(3, 32 + slot.loc.envIdx * 8);
    } else {
      b.i64Const(SP_NOTHING);
    }
  }

  const compileFunctionBody = (
    paramCount: number,
    body: Expr,
    baseEnv: readonly WasmEnvSlot[],
    selfTarget?: WasmSelfTarget
  ): Uint8Array => {
    const paramTypes: number[] =
      paramCount <= 6
        ? [VAL_I32, ...new Array(paramCount).fill(VAL_I64)]
        : [VAL_I32, VAL_I32];
    const fb = new FuncBuilder(paramTypes);
    const b = fb.code;

    const paramLocals: number[] = [];
    const paramSlots: WasmEnvSlot[] = [];
    if (paramCount <= 6) {
      for (let i = 0; i < paramCount; i++) {
        paramLocals.push(1 + i);
        paramSlots.push({ loc: { kind: 'local', localIdx: 1 + i } });
      }
    } else {
      for (let i = 0; i < paramCount; i++) {
        const pLoc = fb.allocLocal(VAL_I64);
        b.localGet(1);
        b.i64Load(3, i * 8);
        b.localSet(pLoc);
        paramLocals.push(pLoc);
        paramSlots.push({ loc: { kind: 'local', localIdx: pLoc } });
      }
    }

    const initSelfBvarIdx = selfTarget?.kind === 'bvar' ? paramCount : undefined;
    const useTailLoop = hasSelfTailCall(body, selfTarget, allAdts, initSelfBvarIdx);

    const matchesTailSelf = (fnExpr: Expr, arity: number, env: readonly WasmEnvSlot[]): boolean => {
      if (!selfTarget || arity !== selfTarget.arity) return false;
      const u = unwrapErased(fnExpr);
      if (selfTarget.kind === 'gvar') {
        return u.tag === 'gvar' && u.idx === selfTarget.defIdx;
      }
      return u.tag === 'bvar' && Boolean(env[u.idx]?.isSelfBvar);
    };

    const emitDirectCall = (target: WasmDirectTarget, argLocs: readonly number[], allowReturnCall: boolean): void => {
      if (target.arity <= 6) {
        emitCloPtrFromSource(fb, target.cloSrc);
        for (const al of argLocs) b.localGet(al);
        if (allowReturnCall) {
          b.returnCall(target.fnIdx);
        } else {
          b.call(target.fnIdx);
        }
        return;
      }
      const frameLoc = fb.acquireI32();
      b.globalGet(argSpGlobalIdx);
      b.localTee(frameLoc);
      b.i32Const(argLocs.length * 8);
      b.u8(0x6a);
      b.globalSet(argSpGlobalIdx);
      for (let i = 0; i < argLocs.length; i++) {
        b.localGet(frameLoc);
        b.localGet(argLocs[i]);
        b.i64Store(3, i * 8);
      }
      emitCloPtrFromSource(fb, target.cloSrc);
      b.localGet(frameLoc);
      b.call(target.fnIdx);
      b.localGet(frameLoc);
      b.globalSet(argSpGlobalIdx);
      fb.releaseI32(frameLoc);
    };

    const emitDynamicCall = (fnLoc: number, argLocs: readonly number[]): void => {
      const n = argLocs.length;
      if (n <= 6) {
        b.localGet(fnLoc);
        for (const al of argLocs) b.localGet(al);
        b.call(rtFn(`sp_call${n}`));
        return;
      }
      const frameLoc = fb.acquireI32();
      b.globalGet(argSpGlobalIdx);
      b.localTee(frameLoc);
      b.i32Const(n * 8);
      b.u8(0x6a);
      b.globalSet(argSpGlobalIdx);
      for (let i = 0; i < n; i++) {
        b.localGet(frameLoc);
        b.localGet(argLocs[i]);
        b.i64Store(3, i * 8);
      }
      b.localGet(fnLoc);
      b.i32Const(n);
      b.localGet(frameLoc);
      b.call(rtFn('sp_apply'));
      b.localGet(frameLoc);
      b.globalSet(argSpGlobalIdx);
      fb.releaseI32(frameLoc);
    };

    const emitBothFixCond = (aLoc: number, bLoc: number): void => {
      b.localGet(aLoc);
      b.i64Const(SP_TAG_FIX_BASE);
      b.u8(0x85);
      b.localGet(bLoc);
      b.i64Const(SP_TAG_FIX_BASE);
      b.u8(0x85);
      b.u8(0x84);
      b.i64Const(32n);
      b.u8(0x88);
      b.u8(0x50);
    };

    const emitBothRoughCond = (aLoc: number, bLoc: number): void => {
      b.localGet(aLoc);
      b.i64Const(SP_NAN_LIMIT);
      b.u8(0x54);
      b.localGet(bLoc);
      b.i64Const(SP_NAN_LIMIT);
      b.u8(0x54);
      b.u8(0x71);
    };

    const emitPrim = (prim: PrimName, args: readonly Expr[], env: readonly WasmEnvSlot[], ctrlDepth: number, inTry: boolean): void => {
      if (prim === 'bool-not') {
        lower(args[0], env, false, ctrlDepth, inTry);
        b.i64Const(3n);
        b.u8(0x85);
        return;
      }

      if (prim === 'num-add' || prim === 'num-sub' || prim === 'num-mul') {
        lower(args[0], env, false, ctrlDepth, inTry);
        const la = fb.acquireI64();
        b.localSet(la);
        lower(args[1], env, false, ctrlDepth, inTry);
        const lb = fb.acquireI64();
        b.localSet(lb);
        const lr = fb.acquireI64();

        emitBothFixCond(la, lb);
        b.u8(0x04);
        b.u8(VAL_I64);
        {
          b.localGet(la);
          b.u8(0xa7);
          b.u8(0xac);
          b.localGet(lb);
          b.u8(0xa7);
          b.u8(0xac);
          b.u8(prim === 'num-add' ? 0x7c : prim === 'num-sub' ? 0x7d : 0x7e);
          b.localTee(lr);
          b.localGet(lr);
          b.u8(0xa7);
          b.u8(0xac);
          b.u8(0x51);
          b.u8(0x04);
          b.u8(VAL_I64);
          b.localGet(lr);
          b.i64Const(0xffffffffn);
          b.u8(0x83);
          b.i64Const(SP_TAG_FIX_BASE);
          b.u8(0x84);
          b.u8(0x05);
          b.localGet(la);
          b.localGet(lb);
          b.call(rtFn(PRIM_TO_RT_EXPORT[prim]));
          b.u8(0x0b);
        }
        b.u8(0x05);
        {
          emitBothRoughCond(la, lb);
          b.u8(0x04);
          b.u8(VAL_I64);
          b.localGet(la);
          b.u8(0xbf);
          b.localGet(lb);
          b.u8(0xbf);
          b.u8(prim === 'num-add' ? 0xa0 : prim === 'num-sub' ? 0xa1 : 0xa2);
          b.u8(0xbd);
          b.localTee(lr);
          b.i64Const(SP_EXP_MASK);
          b.u8(0x83);
          b.i64Const(SP_EXP_MASK);
          b.u8(0x52);
          b.u8(0x04);
          b.u8(VAL_I64);
          b.localGet(lr);
          b.u8(0x05);
          b.localGet(la);
          b.localGet(lb);
          b.call(rtFn(PRIM_TO_RT_EXPORT[prim]));
          b.u8(0x0b);
          b.u8(0x05);
          b.localGet(la);
          b.localGet(lb);
          b.call(rtFn(PRIM_TO_RT_EXPORT[prim]));
          b.u8(0x0b);
        }
        b.u8(0x0b);

        fb.releaseI64(lr);
        fb.releaseI64(lb);
        fb.releaseI64(la);
        return;
      }

      if (prim === 'num-div') {
        lower(args[0], env, false, ctrlDepth, inTry);
        const la = fb.acquireI64();
        b.localSet(la);
        lower(args[1], env, false, ctrlDepth, inTry);
        const lb = fb.acquireI64();
        b.localSet(lb);
        const lr = fb.acquireI64();

        emitBothRoughCond(la, lb);
        b.localGet(lb);
        b.u8(0xbf);
        b.u8(0x44);
        b.bytes(new Uint8Array(8));
        b.u8(0x62);
        b.u8(0x71);
        b.u8(0x04);
        b.u8(VAL_I64);
        b.localGet(la);
        b.u8(0xbf);
        b.localGet(lb);
        b.u8(0xbf);
        b.u8(0xa3);
        b.u8(0xbd);
        b.localTee(lr);
        b.i64Const(SP_EXP_MASK);
        b.u8(0x83);
        b.i64Const(SP_EXP_MASK);
        b.u8(0x52);
        b.u8(0x04);
        b.u8(VAL_I64);
        b.localGet(lr);
        b.u8(0x05);
        b.localGet(la);
        b.localGet(lb);
        b.call(rtFn('sp_num_div'));
        b.u8(0x0b);
        b.u8(0x05);
        b.localGet(la);
        b.localGet(lb);
        b.call(rtFn('sp_num_div'));
        b.u8(0x0b);

        fb.releaseI64(lr);
        fb.releaseI64(lb);
        fb.releaseI64(la);
        return;
      }

      if (prim === 'num-lt' || prim === 'num-le' || prim === 'num-gt' || prim === 'num-ge') {
        lower(args[0], env, false, ctrlDepth, inTry);
        const la = fb.acquireI64();
        b.localSet(la);
        lower(args[1], env, false, ctrlDepth, inTry);
        const lb = fb.acquireI64();
        b.localSet(lb);
        const i32Op = prim === 'num-lt' ? 0x48 : prim === 'num-le' ? 0x4c : prim === 'num-gt' ? 0x4a : 0x4e;
        const f64Op = prim === 'num-lt' ? 0x63 : prim === 'num-le' ? 0x65 : prim === 'num-gt' ? 0x64 : 0x66;

        emitBothFixCond(la, lb);
        b.u8(0x04);
        b.u8(VAL_I64);
        b.i64Const(SP_TRUE);
        b.i64Const(SP_FALSE);
        b.localGet(la);
        b.u8(0xa7);
        b.localGet(lb);
        b.u8(0xa7);
        b.u8(i32Op);
        b.u8(0x1b);
        b.u8(0x05);
        emitBothRoughCond(la, lb);
        b.u8(0x04);
        b.u8(VAL_I64);
        b.i64Const(SP_TRUE);
        b.i64Const(SP_FALSE);
        b.localGet(la);
        b.u8(0xbf);
        b.localGet(lb);
        b.u8(0xbf);
        b.u8(f64Op);
        b.u8(0x1b);
        b.u8(0x05);
        b.localGet(la);
        b.localGet(lb);
        b.call(rtFn(PRIM_TO_RT_EXPORT[prim]));
        b.u8(0x0b);
        b.u8(0x0b);

        fb.releaseI64(lb);
        fb.releaseI64(la);
        return;
      }

      if (prim === 'num-equal') {
        lower(args[0], env, false, ctrlDepth, inTry);
        const la = fb.acquireI64();
        b.localSet(la);
        lower(args[1], env, false, ctrlDepth, inTry);
        const lb = fb.acquireI64();
        b.localSet(lb);

        emitBothFixCond(la, lb);
        b.u8(0x04);
        b.u8(VAL_I64);
        b.i64Const(SP_TRUE);
        b.i64Const(SP_FALSE);
        b.localGet(la);
        b.localGet(lb);
        b.u8(0x51);
        b.u8(0x1b);
        b.u8(0x05);
        b.localGet(la);
        b.localGet(lb);
        b.call(rtFn('sp_num_equal_slow'));
        b.u8(0x0b);

        fb.releaseI64(lb);
        fb.releaseI64(la);
        return;
      }

      for (const a of args) lower(a, env, false, ctrlDepth, inTry);
      b.call(rtFn(PRIM_TO_RT_EXPORT[prim]));
    };

    const emitGroundTagI32 = (gt: GroundTag, scrutLoc: number): void => {
      switch (gt.kind) {
        case 'nothing':
          b.localGet(scrutLoc);
          b.i64Const(SP_NOTHING);
          b.u8(0x51);
          break;
        case 'bool':
          b.localGet(scrutLoc);
          b.i64Const(SP_FALSE);
          b.u8(0x51);
          b.localGet(scrutLoc);
          b.i64Const(SP_TRUE);
          b.u8(0x51);
          b.u8(0x72);
          break;
        case 'num':
          b.localGet(scrutLoc);
          b.call(rtFn('sp_prim_is_number'));
          b.i64Const(SP_TRUE);
          b.u8(0x51);
          break;
        case 'str':
          b.localGet(scrutLoc);
          b.call(rtFn('sp_prim_is_string'));
          b.i64Const(SP_TRUE);
          b.u8(0x51);
          break;
        case 'adt0':
          b.localGet(scrutLoc);
          b.i32Const(gt.adtId);
          b.call(rtFn('sp_is_adt'));
          break;
      }
    };

    function lower(
      e0: Expr,
      env: readonly WasmEnvSlot[],
      tail: boolean,
      ctrlDepth: number,
      inTry: boolean
    ): void {
      const e = unwrapErased(e0);
      switch (e.tag) {
        case 'sub':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
          lower(e.expr, env, tail, ctrlDepth, inTry);
          return;
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          lower(e.body, env, tail, ctrlDepth, inTry);
          return;
        case 'bvar':
          emitEnvLoad(fb, env[e.idx]);
          return;
        case 'gvar':
          emitLoadDef(b, e.idx);
          return;
        case 'lit':
          switch (e.lit.tag) {
            case 'nothing':
              b.i64Const(SP_NOTHING);
              return;
            case 'bool':
              b.i64Const(e.lit.val ? SP_TRUE : SP_FALSE);
              return;
            case 'str':
              emitLoadLit(b, internStrLit(e.lit.val));
              return;
            case 'num': {
              const nv: NumVal = e.lit.val;
              if (nv.tag === 'exact') {
                if (nv.den === 1n && nv.num >= -2147483648n && nv.num <= 2147483647n) {
                  b.i64Const(spFixConst(nv.num));
                } else {
                  emitLoadLit(b, internExactBigLit(nv.num, nv.den));
                }
              } else if ((nv.bits & SP_EXP_MASK) !== SP_EXP_MASK) {
                b.i64Const(nv.bits);
              } else {
                emitLoadLit(b, internRoughCheckedLit(nv.bits));
              }
              return;
            }
          }
          return;
        case 'lam': {
          const lr = liftLambda(fb, e.params.length, e.body, env);
          lr.emitCloVal();
          return;
        }
        case 'meth-val': {
          const emitMeth = liftMethod(fb, e.params.length, e.body, env);
          emitMeth();
          return;
        }
        case 'rec-lam': {
          const grp = liftRecGroup(fb, e.sigs, e.bodies, env);
          b.localGet(grp.valLocals[e.idx]);
          return;
        }
        case 'letrec': {
          const grp = liftRecGroup(fb, e.sigs, e.bodies, env);
          const recSlots: WasmEnvSlot[] = grp.valLocals.map((vl, idx) => ({
            loc: { kind: 'local', localIdx: vl },
            directFn: grp.directs[idx],
          }));
          lower(e.body, [...recSlots, ...env], tail, ctrlDepth, inTry);
          return;
        }
        case 'tuple': {
          const n = e.elems.length;
          if (n === 0) {
            b.i32Const(0);
            b.i32Const(0);
            b.call(rtFn('sp_mk_tuple'));
            return;
          }
          const elLocs: number[] = [];
          for (const el of e.elems) {
            const loc = fb.acquireI64();
            lower(el, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            elLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          b.i32Const(n * 8);
          b.u8(0x6a);
          b.globalSet(argSpGlobalIdx);
          for (let i = 0; i < n; i++) {
            b.localGet(frameLoc);
            b.localGet(elLocs[i]);
            b.i64Store(3, i * 8);
            fb.releaseI64(elLocs[i]);
          }
          b.i32Const(n);
          b.localGet(frameLoc);
          b.call(rtFn('sp_mk_tuple'));
          b.localGet(frameLoc);
          b.globalSet(argSpGlobalIdx);
          fb.releaseI32(frameLoc);
          return;
        }
        case 'tuple-get': {
          lower(e.tup, env, false, ctrlDepth, inTry);
          b.u8(0xa7);
          b.i64Load(3, 24 + e.idx * 8);
          return;
        }
        case 'record':
        case 'row-lit': {
          const n = e.fields.length;
          const fnName = e.tag === 'record' ? 'sp_mk_record' : 'sp_mk_row';
          if (n === 0) {
            b.i32Const(0);
            b.i32Const(0);
            b.call(rtFn(fnName));
            return;
          }
          const fLocs: number[] = [];
          const namePtrs: number[] = [];
          for (const f of e.fields) {
            namePtrs.push(arena.internCStr(f.name).ptr);
            const loc = fb.acquireI64();
            lower(f.expr, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            fLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          b.i32Const(n * 16);
          b.u8(0x6a);
          b.globalSet(argSpGlobalIdx);
          for (let i = 0; i < n; i++) {
            b.localGet(frameLoc);
            b.i32Const(namePtrs[i]);
            b.i32Store(2, i * 16);
            b.localGet(frameLoc);
            b.localGet(fLocs[i]);
            b.i64Store(3, i * 16 + 8);
            fb.releaseI64(fLocs[i]);
          }
          b.i32Const(n);
          b.localGet(frameLoc);
          b.call(rtFn(fnName));
          b.localGet(frameLoc);
          b.globalSet(argSpGlobalIdx);
          fb.releaseI32(frameLoc);
          return;
        }
        case 'rec-extend': {
          const baseLoc = fb.acquireI64();
          lower(e.base, env, false, ctrlDepth, inTry);
          b.localSet(baseLoc);
          const nu = e.updates.length;
          const nl = e.lateMeths.length;
          const uLocs: number[] = [];
          const uPtrs: number[] = [];
          for (const f of e.updates) {
            uPtrs.push(arena.internCStr(f.name).ptr);
            const loc = fb.acquireI64();
            lower(f.expr, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            uLocs.push(loc);
          }
          const lPtrs = e.lateMeths.map((m) => arena.internCStr(m).ptr);
          const uBytes = nu * 16;
          const lBytes = (nl * 4 + 7) & ~7;
          const totalBytes = uBytes + lBytes;
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          if (totalBytes > 0) {
            b.i32Const(totalBytes);
            b.u8(0x6a);
            b.globalSet(argSpGlobalIdx);
          } else {
            b.u8(0x1a);
          }
          for (let i = 0; i < nu; i++) {
            b.localGet(frameLoc);
            b.i32Const(uPtrs[i]);
            b.i32Store(2, i * 16);
            b.localGet(frameLoc);
            b.localGet(uLocs[i]);
            b.i64Store(3, i * 16 + 8);
            fb.releaseI64(uLocs[i]);
          }
          for (let i = 0; i < nl; i++) {
            b.localGet(frameLoc);
            b.i32Const(lPtrs[i]);
            b.i32Store(2, uBytes + i * 4);
          }
          b.localGet(baseLoc);
          b.i32Const(nu);
          if (nu > 0) b.localGet(frameLoc);
          else b.i32Const(0);
          b.i32Const(nl);
          if (nl > 0) {
            b.localGet(frameLoc);
            if (uBytes > 0) {
              b.i32Const(uBytes);
              b.u8(0x6a);
            }
          } else {
            b.i32Const(0);
          }
          b.call(rtFn('sp_rec_extend'));
          if (totalBytes > 0) {
            b.localGet(frameLoc);
            b.globalSet(argSpGlobalIdx);
          }
          fb.releaseI32(frameLoc);
          fb.releaseI64(baseLoc);
          return;
        }
        case 'get-field': {
          const fp = arena.internCStr(e.field).ptr;
          lower(e.expr, env, false, ctrlDepth, inTry);
          b.i32Const(fp);
          b.call(rtFn('sp_get_field'));
          return;
        }
        case 'row-lit1':
          lower(e.col, env, false, ctrlDepth, inTry);
          lower(e.val, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_mk_row1'));
          return;
        case 'row-get':
          lower(e.row, env, false, ctrlDepth, inTry);
          lower(e.col, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_row_get'));
          return;
        case 'row-has':
          lower(e.row, env, false, ctrlDepth, inTry);
          lower(e.col, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_row_has'));
          return;
        case 'row-col-count':
          lower(e.row, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_row_col_count'));
          return;
        case 'row-col-name-n':
          lower(e.row, env, false, ctrlDepth, inTry);
          lower(e.idx, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_row_col_name_n'));
          return;
        case 'table-lit': {
          const nc = e.cols.length;
          const nr = e.rows.length;
          const colPtrs = e.cols.map((c) => arena.internCStr(c).ptr);
          const cellLocs: number[] = [];
          for (const r of e.rows) {
            for (const cell of r) {
              const loc = fb.acquireI64();
              lower(cell, env, false, ctrlDepth, inTry);
              b.localSet(loc);
              cellLocs.push(loc);
            }
          }
          const colBytes = (nc * 4 + 7) & ~7;
          const cellBytes = cellLocs.length * 8;
          const totalBytes = colBytes + cellBytes;
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          if (totalBytes > 0) {
            b.i32Const(totalBytes);
            b.u8(0x6a);
            b.globalSet(argSpGlobalIdx);
          } else {
            b.u8(0x1a);
          }
          for (let i = 0; i < nc; i++) {
            b.localGet(frameLoc);
            b.i32Const(colPtrs[i]);
            b.i32Store(2, i * 4);
          }
          for (let i = 0; i < cellLocs.length; i++) {
            b.localGet(frameLoc);
            b.localGet(cellLocs[i]);
            b.i64Store(3, colBytes + i * 8);
            fb.releaseI64(cellLocs[i]);
          }
          b.i32Const(nc);
          if (nc > 0) b.localGet(frameLoc);
          else b.i32Const(0);
          b.i32Const(nr);
          if (cellLocs.length > 0) {
            b.localGet(frameLoc);
            if (colBytes > 0) {
              b.i32Const(colBytes);
              b.u8(0x6a);
            }
          } else {
            b.i32Const(0);
          }
          b.call(rtFn('sp_mk_table'));
          if (totalBytes > 0) {
            b.localGet(frameLoc);
            b.globalSet(argSpGlobalIdx);
          }
          fb.releaseI32(frameLoc);
          return;
        }
        case 'table-empty1':
          lower(e.col, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_empty1'));
          return;
        case 'table-empty-from-row':
          lower(e.row, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_empty_from_row'));
          return;
        case 'table-len':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_len'));
          return;
        case 'table-col-count':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_col_count'));
          return;
        case 'table-col-name-n':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.idx, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_col_name_n'));
          return;
        case 'table-row-n':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.idx, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_row_n'));
          return;
        case 'table-cell':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.rowIdx, env, false, ctrlDepth, inTry);
          lower(e.col, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_cell'));
          return;
        case 'table-cell-index':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.rowIdx, env, false, ctrlDepth, inTry);
          lower(e.colIdx, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_cell_index'));
          return;
        case 'table-row': {
          const tLoc = fb.acquireI64();
          lower(e.tbl, env, false, ctrlDepth, inTry);
          b.localSet(tLoc);
          const na = e.args.length;
          const aLocs: number[] = [];
          for (const a of e.args) {
            const loc = fb.acquireI64();
            lower(a, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            aLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          if (na > 0) {
            b.globalGet(argSpGlobalIdx);
            b.localTee(frameLoc);
            b.i32Const(na * 8);
            b.u8(0x6a);
            b.globalSet(argSpGlobalIdx);
            for (let i = 0; i < na; i++) {
              b.localGet(frameLoc);
              b.localGet(aLocs[i]);
              b.i64Store(3, i * 8);
              fb.releaseI64(aLocs[i]);
            }
          }
          b.localGet(tLoc);
          b.i32Const(na);
          if (na > 0) b.localGet(frameLoc);
          else b.i32Const(0);
          b.call(rtFn('sp_table_row'));
          if (na > 0) {
            b.localGet(frameLoc);
            b.globalSet(argSpGlobalIdx);
          }
          fb.releaseI32(frameLoc);
          fb.releaseI64(tLoc);
          return;
        }
        case 'table-empty':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_empty'));
          return;
        case 'table-add-row':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.row, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_add_row'));
          return;
        case 'table-stack':
          lower(e.t1, env, false, ctrlDepth, inTry);
          lower(e.t2, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_stack'));
          return;
        case 'table-hconcat':
          lower(e.t1, env, false, ctrlDepth, inTry);
          lower(e.t2, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_hconcat'));
          return;
        case 'table-replace-col':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.col, env, false, ctrlDepth, inTry);
          lower(e.valsTbl, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_replace_col'));
          return;
        case 'table-drop':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.col, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_drop'));
          return;
        case 'table-rename':
          lower(e.tbl, env, false, ctrlDepth, inTry);
          lower(e.oldCol, env, false, ctrlDepth, inTry);
          lower(e.newCol, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_table_rename'));
          return;
        case 'table-select': {
          const tLoc = fb.acquireI64();
          lower(e.tbl, env, false, ctrlDepth, inTry);
          b.localSet(tLoc);
          const nc = e.cols.length;
          const cLocs: number[] = [];
          for (const c of e.cols) {
            const loc = fb.acquireI64();
            lower(c, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            cLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          if (nc > 0) {
            b.globalGet(argSpGlobalIdx);
            b.localTee(frameLoc);
            b.i32Const(nc * 8);
            b.u8(0x6a);
            b.globalSet(argSpGlobalIdx);
            for (let i = 0; i < nc; i++) {
              b.localGet(frameLoc);
              b.localGet(cLocs[i]);
              b.i64Store(3, i * 8);
              fb.releaseI64(cLocs[i]);
            }
          }
          b.localGet(tLoc);
          b.i32Const(nc);
          if (nc > 0) b.localGet(frameLoc);
          else b.i32Const(0);
          b.call(rtFn('sp_table_select'));
          if (nc > 0) {
            b.localGet(frameLoc);
            b.globalSet(argSpGlobalIdx);
          }
          fb.releaseI32(frameLoc);
          fb.releaseI64(tLoc);
          return;
        }
        case 'ref-val':
          b.i32Const(e.locIdx);
          b.call(rtFn('sp_get_store_ref'));
          return;
        case 'alloc-ref':
          lower(e.init, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_alloc_ref'));
          return;
        case 'alloc-uninit':
          b.call(rtFn('sp_alloc_uninit'));
          return;
        case 'deref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar' && env[uRef.idx]?.unboxedLocal !== undefined) {
            b.localGet(env[uRef.idx].unboxedLocal!);
            return;
          }
          lower(e.refExpr, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_deref'));
          return;
        }
        case 'set-ref': {
          const uRef = unwrapErased(e.refExpr);
          if (uRef.tag === 'bvar' && env[uRef.idx]?.unboxedLocal !== undefined) {
            lower(e.val, env, false, ctrlDepth, inTry);
            b.localSet(env[uRef.idx].unboxedLocal!);
            b.i64Const(SP_NOTHING);
            return;
          }
          lower(e.refExpr, env, false, ctrlDepth, inTry);
          lower(e.val, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_set_ref'));
          return;
        }
        case 'arr-val':
          b.i32Const(e.locIdx);
          b.call(rtFn('sp_get_store_arr'));
          return;
        case 'raw-array-lit': {
          const n = e.elems.length;
          if (n === 0) {
            b.i32Const(0);
            b.i32Const(0);
            b.call(rtFn('sp_mk_raw_array'));
            return;
          }
          const eLocs: number[] = [];
          for (const el of e.elems) {
            const loc = fb.acquireI64();
            lower(el, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            eLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          b.i32Const(n * 8);
          b.u8(0x6a);
          b.globalSet(argSpGlobalIdx);
          for (let i = 0; i < n; i++) {
            b.localGet(frameLoc);
            b.localGet(eLocs[i]);
            b.i64Store(3, i * 8);
            fb.releaseI64(eLocs[i]);
          }
          b.i32Const(n);
          b.localGet(frameLoc);
          b.call(rtFn('sp_mk_raw_array'));
          b.localGet(frameLoc);
          b.globalSet(argSpGlobalIdx);
          fb.releaseI32(frameLoc);
          return;
        }
        case 'raw-array-of':
          lower(e.init, env, false, ctrlDepth, inTry);
          lower(e.count, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_raw_array_of'));
          return;
        case 'raw-array-get':
          lower(e.arr, env, false, ctrlDepth, inTry);
          lower(e.idx, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_raw_array_get'));
          return;
        case 'raw-array-set':
          lower(e.arr, env, false, ctrlDepth, inTry);
          lower(e.idx, env, false, ctrlDepth, inTry);
          lower(e.val, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_raw_array_set'));
          return;
        case 'raw-array-len':
          lower(e.arr, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_raw_array_len'));
          return;
        case 'adt-ctor': {
          if (e.args.length === 0 && allAdts[e.adtId]?.variants[e.varIdx]?.isSingleton) {
            b.i32Const(e.adtId);
            b.i32Const(e.varIdx);
            b.call(rtFn('sp_get_singleton'));
            return;
          }
          const ar = e.args.length;
          if (ar >= 1 && ar <= 4) {
            b.i32Const(e.adtId);
            b.i32Const(e.varIdx);
            for (const a of e.args) {
              lower(a, env, false, ctrlDepth, inTry);
            }
            b.call(rtFn(`sp_mk_adt${ar}`));
            return;
          }
          if (ar === 0) {
            b.i32Const(e.adtId);
            b.i32Const(e.varIdx);
            b.i32Const(0);
            b.i32Const(0);
            b.call(rtFn('sp_mk_adt'));
            return;
          }
          const aLocs: number[] = [];
          for (const a of e.args) {
            const loc = fb.acquireI64();
            lower(a, env, false, ctrlDepth, inTry);
            b.localSet(loc);
            aLocs.push(loc);
          }
          const frameLoc = fb.acquireI32();
          b.globalGet(argSpGlobalIdx);
          b.localTee(frameLoc);
          b.i32Const(ar * 8);
          b.u8(0x6a);
          b.globalSet(argSpGlobalIdx);
          for (let i = 0; i < ar; i++) {
            b.localGet(frameLoc);
            b.localGet(aLocs[i]);
            b.i64Store(3, i * 8);
            fb.releaseI64(aLocs[i]);
          }
          b.i32Const(e.adtId);
          b.i32Const(e.varIdx);
          b.i32Const(ar);
          b.localGet(frameLoc);
          b.call(rtFn('sp_mk_adt'));
          b.localGet(frameLoc);
          b.globalSet(argSpGlobalIdx);
          fb.releaseI32(frameLoc);
          return;
        }
        case 'is-adt': {
          lower(e.expr, env, false, ctrlDepth, inTry);
          const condLoc = fb.acquireI32();
          b.i32Const(e.adtId);
          b.call(rtFn('sp_is_adt'));
          b.localSet(condLoc);
          b.i64Const(SP_TRUE);
          b.i64Const(SP_FALSE);
          b.localGet(condLoc);
          b.u8(0x1b);
          fb.releaseI32(condLoc);
          return;
        }
        case 'is-variant': {
          lower(e.expr, env, false, ctrlDepth, inTry);
          const condLoc = fb.acquireI32();
          b.i32Const(e.adtId);
          b.i32Const(e.varIdx);
          b.call(rtFn('sp_is_variant'));
          b.localSet(condLoc);
          b.i64Const(SP_TRUE);
          b.i64Const(SP_FALSE);
          b.localGet(condLoc);
          b.u8(0x1b);
          fb.releaseI32(condLoc);
          return;
        }
        case 'as-tag': {
          lower(e.scrut, env, false, ctrlDepth, inTry);
          const scrutLoc = fb.acquireI64();
          b.localSet(scrutLoc);
          emitGroundTagI32(e.groundTag, scrutLoc);
          b.u8(0x04);
          b.u8(VAL_I64);
          b.localGet(scrutLoc);
          b.u8(0x05);
          fb.releaseI64(scrutLoc);
          lower(e.elseBranch, env, tail, ctrlDepth + 1, inTry);
          b.u8(0x0b);
          return;
        }
        case 'cases': {
          lower(e.scrut, env, false, ctrlDepth, inTry);
          const ptrLoc = fb.acquireI32();
          const varLoc = fb.acquireI32();
          b.u8(0xa7);
          b.localTee(ptrLoc);
          b.i32Load(2, 20);
          b.localSet(varLoc);

          const nb = e.branches.length;
          for (let i = 0; i < nb; i++) {
            const br = e.branches[i];
            b.localGet(varLoc);
            b.i32Const(br.varIdx);
            b.u8(0x46);
            b.u8(0x04);
            b.u8(VAL_I64);
            const fCount = allAdts[e.adtId]?.variants[br.varIdx]?.fields.length ?? 0;
            const fLocs: number[] = [];
            const fSlots: WasmEnvSlot[] = [];
            for (let fi = 0; fi < fCount; fi++) {
              const fl = fb.acquireI64();
              b.localGet(ptrLoc);
              b.i64Load(3, 48 + fi * 8);
              b.localSet(fl);
              fLocs.push(fl);
              fSlots.push({ loc: { kind: 'local', localIdx: fl } });
            }
            lower(br.body, [...fSlots, ...env], tail, ctrlDepth + i + 1, inTry);
            for (const fl of fLocs) fb.releaseI64(fl);
            b.u8(0x05);
          }
          fb.releaseI32(varLoc);
          fb.releaseI32(ptrLoc);
          if (e.elseBranch !== undefined) {
            lower(e.elseBranch, env, tail, ctrlDepth + nb, inTry);
          } else {
            emitLoadLit(b, internStrLit('cases: unmatched variant'));
            b.call(rtFn('sp_raise_user'));
            b.u8(0x00);
          }
          for (let i = 0; i < nb; i++) {
            b.u8(0x0b);
          }
          return;
        }
        case 'let': {
          let cur: Expr = e;
          let curEnv = env;
          const heldLocs: number[] = [];
          while (cur.tag === 'let') {
            const uVal = unwrapErased(cur.val);
            if (uVal.tag === 'alloc-ref' && classifyLocalRef(cur.body, allAdts) === 'unboxed') {
              const uLoc = fb.allocLocal(VAL_I64);
              lower(uVal.init, curEnv, false, ctrlDepth, inTry);
              b.localSet(uLoc);
              curEnv = [{ loc: { kind: 'local', localIdx: uLoc }, unboxedLocal: uLoc }, ...curEnv];
              cur = unwrapErased(cur.body);
              continue;
            }
            if (uVal.tag === 'lam') {
              const lr = liftLambda(fb, uVal.params.length, uVal.body, curEnv);
              lr.emitCloVal();
              const lLoc = fb.acquireI64();
              heldLocs.push(lLoc);
              b.localSet(lLoc);
              curEnv = [
                {
                  loc: { kind: 'local', localIdx: lLoc },
                  directFn: {
                    fnIdx: lr.fnIdx,
                    arity: uVal.params.length,
                    cloSrc: lr.hasEnv ? { kind: 'local-val', localIdx: lLoc } : { kind: 'null' },
                  },
                },
                ...curEnv,
              ];
              cur = unwrapErased(cur.body);
              continue;
            }
            const aliasDirect = inferDirectFnTarget(cur.val, curEnv);
            lower(cur.val, curEnv, false, ctrlDepth, inTry);
            const lLoc = fb.acquireI64();
            heldLocs.push(lLoc);
            b.localSet(lLoc);
            curEnv = [{ loc: { kind: 'local', localIdx: lLoc }, directFn: aliasDirect }, ...curEnv];
            cur = unwrapErased(cur.body);
          }
          lower(cur, curEnv, tail, ctrlDepth, inTry);
          for (const hl of heldLocs) fb.releaseI64(hl);
          return;
        }
        case 'seq': {
          let cur: Expr = e;
          while (cur.tag === 'seq') {
            lower(cur.first, env, false, ctrlDepth, inTry);
            b.u8(0x1a);
            cur = unwrapErased(cur.second);
          }
          lower(cur, env, tail, ctrlDepth, inTry);
          return;
        }
        case 'if': {
          lower(e.cond, env, false, ctrlDepth, inTry);
          b.i64Const(SP_TRUE);
          b.u8(0x51);
          b.u8(0x04);
          b.u8(VAL_I64);
          lower(e.thenBranch, env, tail, ctrlDepth + 1, inTry);
          b.u8(0x05);
          lower(e.elseBranch, env, tail, ctrlDepth + 1, inTry);
          b.u8(0x0b);
          return;
        }
        case 'prim': {
          emitPrim(e.prim, e.args, env, ctrlDepth, inTry);
          return;
        }
        case 'app': {
          const uFn = unwrapErased(e.fn);
          if (uFn.tag === 'lam' && uFn.params.length === e.args.length) {
            const argSlots: WasmEnvSlot[] = [];
            const held: number[] = [];
            for (const a of e.args) {
              const ua = unwrapErased(a);
              if (ua.tag === 'lam') {
                const lr = liftLambda(fb, ua.params.length, ua.body, env);
                const loc = fb.acquireI64();
                held.push(loc);
                lr.emitCloVal();
                b.localSet(loc);
                argSlots.push({
                  loc: { kind: 'local', localIdx: loc },
                  directFn: {
                    fnIdx: lr.fnIdx,
                    arity: ua.params.length,
                    cloSrc: lr.hasEnv ? { kind: 'local-val', localIdx: loc } : { kind: 'null' },
                  },
                });
              } else {
                const d = inferDirectFnTarget(a, env);
                const loc = fb.acquireI64();
                held.push(loc);
                lower(a, env, false, ctrlDepth, inTry);
                b.localSet(loc);
                argSlots.push({ loc: { kind: 'local', localIdx: loc }, directFn: d });
              }
            }
            lower(uFn.body, [...argSlots, ...env], tail, ctrlDepth, inTry);
            for (const hl of held) fb.releaseI64(hl);
            return;
          }

          if (matchesTailSelf(e.fn, e.args.length, env)) {
            if (tail && useTailLoop) {
              const tmpLocs: number[] = [];
              for (const a of e.args) {
                lower(a, env, false, ctrlDepth, inTry);
                const tl = fb.acquireI64();
                b.localSet(tl);
                tmpLocs.push(tl);
              }
              for (let pi = 0; pi < paramLocals.length; pi++) {
                b.localGet(tmpLocs[pi]);
                b.localSet(paramLocals[pi]);
                fb.releaseI64(tmpLocs[pi]);
              }
              b.u8(0x0c);
              b.u32(ctrlDepth);
              return;
            }
            const aLocs: number[] = [];
            for (const a of e.args) {
              lower(a, env, false, ctrlDepth, inTry);
              const al = fb.acquireI64();
              b.localSet(al);
              aLocs.push(al);
            }
            const cloSrc: CloPtrSource =
              selfTarget!.kind === 'gvar' ? selfTarget!.cloSrc : { kind: 'local-ptr', localIdx: 0 };
            emitDirectCall(
              { fnIdx: selfTarget!.fnIdx, arity: selfTarget!.arity, cloSrc },
              aLocs,
              tail && !inTry && selfTarget!.arity <= 6
            );
            for (const al of aLocs) fb.releaseI64(al);
            return;
          }

          const direct = inferDirectFnTarget(e.fn, env);
          if (direct !== undefined && direct.arity === e.args.length) {
            const aLocs: number[] = [];
            for (const a of e.args) {
              lower(a, env, false, ctrlDepth, inTry);
              const al = fb.acquireI64();
              b.localSet(al);
              aLocs.push(al);
            }
            emitDirectCall(direct, aLocs, tail && !inTry && direct.arity <= 6);
            for (const al of aLocs) fb.releaseI64(al);
            return;
          }

          lower(e.fn, env, false, ctrlDepth, inTry);
          const fnLoc = fb.acquireI64();
          b.localSet(fnLoc);
          const aLocs: number[] = [];
          for (const a of e.args) {
            lower(a, env, false, ctrlDepth, inTry);
            const al = fb.acquireI64();
            b.localSet(al);
            aLocs.push(al);
          }
          emitDynamicCall(fnLoc, aLocs);
          for (const al of aLocs) fb.releaseI64(al);
          fb.releaseI64(fnLoc);
          return;
        }
        case 'try-catch': {
          const savedSpLoc = fb.allocLocal(VAL_I32);
          const caughtLoc = fb.allocLocal(VAL_I64);
          const resLoc = fb.allocLocal(VAL_I64);

          b.globalGet(argSpGlobalIdx);
          b.localSet(savedSpLoc);

          b.u8(0x02);
          b.u8(BLOCK_VOID);
          {
            b.u8(0x02);
            b.u8(VAL_I64);
            {
              b.u8(0x1f);
              b.u8(VAL_I64);
              b.u32(1);
              b.u8(0x00);
              b.u32(0);
              b.u32(0);
              lower(e.body, env, false, ctrlDepth + 3, true);
              b.u8(0x0b);
              b.localSet(resLoc);
              b.u8(0x0c);
              b.u32(1);
            }
            b.u8(0x0b);
            b.localSet(caughtLoc);
            b.localGet(savedSpLoc);
            b.globalSet(argSpGlobalIdx);
            b.localGet(caughtLoc);
            const uHandler = unwrapErased(e.handler);
            if (uHandler.tag === 'lam' && uHandler.params.length === 2) {
              const hLr = liftLambda(fb, 2, uHandler.body, env);
              hLr.emitCloVal();
            } else {
              lower(e.handler, env, false, ctrlDepth + 1, inTry);
            }
            b.call(rtFn('sp_catch_unwrap'));
            b.localSet(resLoc);
          }
          b.u8(0x0b);
          b.localGet(resLoc);
          return;
        }
        case 'raise': {
          lower(e.expr, env, false, ctrlDepth, inTry);
          b.call(rtFn('sp_raise_user'));
          b.u8(0x00);
          return;
        }
        default: {
          const _ex: never = e;
          void _ex;
        }
      }
    }

    if (useTailLoop) {
      b.u8(0x03);
      b.u8(VAL_I64);
      lower(body, [...paramSlots, ...baseEnv], true, 0, false);
      b.u8(0x0b);
    } else {
      lower(body, [...paramSlots, ...baseEnv], true, 0, false);
    }

    return fb.encodeBody();
  };

  type InitAction =
    | { readonly kind: 'lit-copy'; readonly defIdx: number; readonly litIdx: number }
    | { readonly kind: 'builtin-ffi'; readonly defIdx: number; readonly modKind: number; readonly namePtr: number }
    | { readonly kind: 'call-thunk'; readonly defIdx: number; readonly fnIdx: number }
    | { readonly kind: 'rec-group'; readonly defIdx: number; readonly sigs: readonly FixSig[]; readonly bodies: readonly Expr[]; readonly pickIdx: number; readonly fixedFirst?: { readonly fnIdx: number; readonly slotIdx: number } }
    | { readonly kind: 'js-ffi-unit'; readonly ffiUnitIdx: number }
    | { readonly kind: 'mod-main'; readonly fnIdx: number };

  const initActions: InitAction[] = [];
  let leafMainFnIdx: number | undefined;

  for (const ur of unitRanges) {
    currentFnUnit = ur.unit.name;
    if (ur.jsFfiMeta !== undefined) {
      let anyLive = false;
      for (const ex of ur.jsFfiMeta.exports) {
        if (liveDefs.has(ex.defIdx)) {
          anyLive = true;
          break;
        }
      }
      if (anyLive) {
        initActions.push({ kind: 'js-ffi-unit', ffiUnitIdx: ur.jsFfiMeta.ffiUnitIdx });
      }
      continue;
    }

    for (let i = ur.startDef; i < ur.endDef; i++) {
      if (!liveDefs.has(i)) continue;
      const sl = slots[i];
      if (!sl) continue;
      if (sl.kind === 'builtin-ffi') {
        const namePtr = arena.internCStr(sl.name).ptr;
        initActions.push({ kind: 'builtin-ffi', defIdx: i, modKind: sl.ffi.modKind, namePtr });
      } else if (sl.kind === 'fun') {
        const disp = cleanFnName(sl.entry.name);
        const u = unwrapErased(sl.entry.body);
        if (u.tag === 'lam') {
          const pre = preallocatedDefFns.get(i)!;
          const selfTgt: WasmSelfTarget = {
            kind: 'gvar',
            defIdx: i,
            arity: u.params.length,
            fnIdx: pre.fnIdx,
            cloSrc: { kind: 'null' },
          };
          scheduleFunction(u.params.length, u.body, [], selfTgt, pre);
          const litIdx = internStaticClosure(pre.fnIdx, u.params.length, disp);
          initActions.push({ kind: 'lit-copy', defIdx: i, litIdx });
        } else if (u.tag === 'meth-val') {
          const fnIdx = scheduleFunction(u.params.length + 1, u.body, [], undefined, undefined, defLabel(i));
          const litIdx = internStaticMeth(fnIdx, u.params.length);
          initActions.push({ kind: 'lit-copy', defIdx: i, litIdx });
        } else if (u.tag === 'rec-lam') {
          const pre = u.sigs.length === 1 ? preallocatedDefFns.get(i) : undefined;
          initActions.push({
            kind: 'rec-group',
            defIdx: i,
            sigs: u.sigs,
            bodies: u.bodies,
            pickIdx: u.idx,
            fixedFirst: pre,
          });
        } else {
          const fnIdx = scheduleFunction(0, sl.entry.body, [], undefined, undefined, defLabel(i));
          initActions.push({ kind: 'call-thunk', defIdx: i, fnIdx });
        }
      }
    }

    for (let i = ur.startDef; i < ur.endDef; i++) {
      if (!liveDefs.has(i)) continue;
      const sl = slots[i];
      if (!sl || sl.kind !== 'val') continue;
      const disp = cleanFnName(sl.name);
      const u = unwrapErased(sl.init);
      if (u.tag === 'lam' && !referencesGvarFrom(u.body, i)) {
        const pre = preallocatedDefFns.get(i)!;
        scheduleFunction(u.params.length, u.body, [], undefined, pre);
        const litIdx = internStaticClosure(pre.fnIdx, u.params.length, disp);
        initActions.push({ kind: 'lit-copy', defIdx: i, litIdx });
      } else {
        const fnIdx = scheduleFunction(0, sl.init, [], undefined, undefined, defLabel(i));
        initActions.push({ kind: 'call-thunk', defIdx: i, fnIdx });
      }
    }

    if (ur.unit.main !== undefined && ur.unit.jsFfi === undefined) {
      const uMain = unwrapErased(ur.unit.main);
      if (ur.unit === dag.leaf) {
        leafMainFnIdx = scheduleFunction(0, ur.unit.main, [], undefined, undefined, shortUnit(ur.unit.name) + '.$main');
      } else if (!(uMain.tag === 'lit' && uMain.lit.tag === 'nothing')) {
        const mFnIdx = scheduleFunction(0, ur.unit.main, [], undefined, undefined, shortUnit(ur.unit.name) + '.$main');
        initActions.push({ kind: 'mod-main', fnIdx: mFnIdx });
      }
    }
  }

  let sysOpImportIdx = -1;
  {
    const sr = new BinReader(rt.importSecRaw);
    const cnt = sr.u32();
    let fIdx = 0;
    for (let i = 0; i < cnt; i++) {
      const mod = sr.str();
      const nm = sr.str();
      const kind = sr.u8();
      if (kind === 0x00) {
        sr.u32();
        if (mod === 'host' && nm === 'sys_op') sysOpImportIdx = fIdx;
        fIdx++;
      } else if (kind === 0x01 || kind === 0x02) {
        if (kind === 0x01) sr.u8();
        const fl = sr.u8();
        sr.u32();
        if (fl & 1) sr.u32();
      } else if (kind === 0x03) {
        sr.u8();
        sr.u8();
      }
    }
  }
  if (sysOpImportIdx < 0) throw new Error('Missing host.sys_op import in pyret_wasm_rt.wasm');

  currentFnUnit = undefined;
  const entryRes = reserveFunc(internSig([VAL_I32], [VAL_I32]), '$entry');
  const litInitRes = reserveFunc(internSig([], []), '$lit_init');
  const defsBaseFnRes = reserveFunc(internSig([], [VAL_I32]), '$defs_base');
  const defsCountFnRes = reserveFunc(internSig([], [VAL_I32]), '$defs_count');

  const entryFb = new FuncBuilder([VAL_I32]);
  {
    const eb = entryFb.code;

    eb.call(litInitRes.fnIdx);
    eb.localGet(0);
    eb.call(rtFn('sp_rt_set_canonical_mode'));

    for (const act of initActions) {
      switch (act.kind) {
        case 'lit-copy':
          emitStoreDef(eb, act.defIdx, () => emitLoadLit(eb, act.litIdx));
          break;
        case 'builtin-ffi':
          emitStoreDef(eb, act.defIdx, () => {
            eb.i32Const(act.modKind);
            eb.i32Const(act.namePtr);
            eb.call(rtFn('sp_wasm_builtin_ffi'));
          });
          break;
        case 'call-thunk':
          emitStoreDef(eb, act.defIdx, () => {
            eb.i32Const(0);
            eb.call(act.fnIdx);
          });
          break;
        case 'rec-group': {
          currentFnLabel = defLabel(act.defIdx);
          currentFnUnit = defUnitName[act.defIdx];
          const grp = liftRecGroup(entryFb, act.sigs, act.bodies, [], act.fixedFirst);
          currentFnLabel = undefined;
          emitStoreDef(eb, act.defIdx, () => eb.localGet(grp.valLocals[act.pickIdx]));
          break;
        }
        case 'js-ffi-unit':
          eb.i32Const(17);
          eb.i64Const(spFixConst(act.ffiUnitIdx));
          eb.i64Const(SP_NOTHING);
          eb.call(sysOpImportIdx);
          eb.u8(0x1a);
          break;
        case 'mod-main':
          eb.i32Const(0);
          eb.call(act.fnIdx);
          eb.u8(0x1a);
          break;
      }
    }

    if (leafMainFnIdx !== undefined) {
      eb.i32Const(0);
      eb.call(leafMainFnIdx);
    } else {
      eb.i64Const(SP_NOTHING);
    }
    eb.call(rtFn('sp_rt_finish'));
  }

  let dfIdx = 0;
  while (dfIdx < deferredFns.length) {
    const item = deferredFns[dfIdx++];
    currentFnLabel = newFuncNames[item.slotIdx];
    currentFnUnit = newFuncUnits[item.slotIdx];
    newFuncBodies[item.slotIdx] = compileFunctionBody(item.paramCount, item.body, item.baseEnv, item.selfTarget);
  }
  newFuncBodies[entryRes.slotIdx] = entryFb.encodeBody();

  {
    const litFb = new FuncBuilder([]);
    const lb = litFb.code;
    const staticEnd = (arena.endAddr + 15) & ~15;
    const totalRoots = totalDefs + numLits;

    lb.i32Const(staticEnd);
    lb.i32Const(allAdts.length);
    lb.i32Const(adtTableAddr);
    lb.i32Const(totalRoots);
    lb.i32Const(defsBaseAddr);
    lb.call(rtFn('sp_rt_init'));

    for (let i = 0; i < totalDefs; i++) {
      emitStoreDef(lb, i, () => lb.i64Const(SP_UNINIT));
    }

    for (const li of litInits) {
      lb.i32Const(0);
      switch (li.kind) {
        case 'str':
          lb.i32Const(li.ptr);
          lb.i32Const(li.byteLen);
          lb.call(rtFn('sp_str_lit'));
          break;
        case 'exact':
          lb.i32Const(li.numPtr);
          lb.i32Const(li.denPtr);
          lb.call(rtFn('sp_exact_lit'));
          break;
        case 'rough':
          lb.i64Const(li.bits);
          lb.call(rtFn('sp_rough_bits'));
          break;
        case 'clo':
          lb.i32Const(li.tblIdx);
          lb.i32Const(li.arity);
          lb.i32Const(0);
          lb.i32Const(li.namePtr);
          lb.i32Const(0);
          lb.call(rtFn('sp_mk_closure'));
          break;
        case 'meth':
          lb.i32Const(li.tblIdx);
          lb.i32Const(li.arity);
          lb.i32Const(0);
          lb.i32Const(0);
          lb.call(rtFn('sp_mk_meth'));
          break;
      }
      lb.i64Store(3, litsBaseAddr + li.litIdx * 8);
    }
    newFuncBodies[litInitRes.slotIdx] = litFb.encodeBody();
  }

  {
    const fbBase = new FuncBuilder([]);
    fbBase.code.i32Const(defsBaseAddr);
    newFuncBodies[defsBaseFnRes.slotIdx] = fbBase.encodeBody();

    const fbCnt = new FuncBuilder([]);
    fbCnt.code.i32Const(totalDefs);
    newFuncBodies[defsCountFnRes.slotIdx] = fbCnt.encodeBody();
  }

  for (let i = 0; i < newFuncBodies.length; i++) {
    if (!newFuncBodies[i]) {
      throw new Error(`Uncompiled WASM function slot ${i}`);
    }
  }

  const arenaBytes = arena.toUint8Array();
  const minRequiredBytes = (arenaBase + arenaBytes.length + 65536) >>> 0;
  const minRequiredPages = Math.max(32, Math.ceil(minRequiredBytes / 65536));

  const out = new ByteBuf(131072 + arenaBytes.length);
  out.bytes(new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]));

  const emitSection = (id: number, build: (sb: ByteBuf) => void): void => {
    const sb = new ByteBuf(1024);
    build(sb);
    out.u8(id);
    out.u32(sb.len);
    out.bytes(sb.toUint8Array());
  };

  emitSection(1, (sb) => {
    sb.u32(allTypes.length);
    for (const sig of allTypes) {
      sb.u8(0x60);
      sb.u32(sig.params.length);
      for (const p of sig.params) sb.u8(p);
      sb.u32(sig.results.length);
      for (const r of sig.results) sb.u8(r);
    }
  });

  out.u8(2);
  out.u32(rt.importSecRaw.length);
  out.bytes(rt.importSecRaw);

  emitSection(3, (sb) => {
    sb.u32(rt.funcTypeIdxs.length + newFuncTypeIdxs.length);
    for (const ti of rt.funcTypeIdxs) sb.u32(ti);
    for (const ti of newFuncTypeIdxs) sb.u32(ti);
  });

  emitSection(4, (sb) => {
    const finalTableSize = rt.tableMin + newTableFuncIdxs.length;
    sb.u32(1);
    sb.u8(0x70);
    if (rt.tableHasMax) {
      sb.u8(0x01);
      sb.u32(finalTableSize);
      sb.u32(Math.max(rt.tableMax, finalTableSize));
    } else {
      sb.u8(0x00);
      sb.u32(finalTableSize);
    }
  });

  emitSection(5, (sb) => {
    const mr = new BinReader(rt.memorySecRaw);
    const mcnt = mr.u32();
    if (mcnt !== 1) throw new Error(`Expected 1 memory in runtime WASM, got ${mcnt}`);
    const flags = mr.u8();
    const origMin = mr.u32();
    const newMin = Math.max(origMin, minRequiredPages);
    sb.u32(1);
    if (flags & 1) {
      const origMax = mr.u32();
      sb.u8(0x01);
      sb.u32(newMin);
      sb.u32(Math.max(origMax, newMin));
    } else {
      sb.u8(0x00);
      sb.u32(newMin);
    }
  });

  emitSection(13, (sb) => {
    sb.u32(1);
    sb.u8(0x00);
    sb.u32(exnTagTypeIdx);
  });

  emitSection(6, (sb) => {
    sb.u32(rt.globalEntriesRaw.length + 1);
    for (const ge of rt.globalEntriesRaw) sb.bytes(ge);
    sb.u8(VAL_I32);
    sb.u8(0x01);
    sb.i32Const(argStackBase);
    sb.u8(0x0b);
  });

  emitSection(7, (sb) => {
    const extraExports = [
      { name: '__pyret_exn', kind: 0x04, idx: 0 },
      { name: 'sp_program_run', kind: 0x00, idx: entryRes.fnIdx },
      { name: 'sp_defs_base', kind: 0x00, idx: defsBaseFnRes.fnIdx },
      { name: 'sp_defs_count', kind: 0x00, idx: defsCountFnRes.fnIdx },
    ];
    sb.u32(rt.exportEntries.length + extraExports.length);
    for (const ex of rt.exportEntries) {
      sb.str(ex.name);
      sb.u8(ex.kind);
      sb.u32(ex.idx);
    }
    for (const ex of extraExports) {
      sb.str(ex.name);
      sb.u8(ex.kind);
      sb.u32(ex.idx);
    }
  });

  if (rt.elemEntriesRaw.length > 0 || newTableFuncIdxs.length > 0) {
    emitSection(9, (sb) => {
      const extraElem = newTableFuncIdxs.length > 0 ? 1 : 0;
      sb.u32(rt.elemEntriesRaw.length + extraElem);
      for (const ee of rt.elemEntriesRaw) sb.bytes(ee);
      if (newTableFuncIdxs.length > 0) {
        sb.u32(0);
        sb.i32Const(rt.tableMin);
        sb.u8(0x0b);
        sb.u32(newTableFuncIdxs.length);
        for (const fi of newTableFuncIdxs) sb.u32(fi);
      }
    });
  }

  const totalDataSegments = rt.dataEntriesRaw.length + (arenaBytes.length > 0 ? 1 : 0);
  if (totalDataSegments > 0) {
    emitSection(12, (sb) => {
      sb.u32(totalDataSegments);
    });
  }

  const throwFnIdx = rtFn('sp_wasm_throw');
  const throwCodeIdx = throwFnIdx - rt.numFuncImports;
  const patchedThrowBody = new Uint8Array([0x00, 0x20, 0x00, 0x08, 0x00, 0x0b]);

  emitSection(10, (sb) => {
    sb.u32(rt.codeBodiesRaw.length + newFuncBodies.length);
    for (let i = 0; i < rt.codeBodiesRaw.length; i++) {
      const body = i === throwCodeIdx ? patchedThrowBody : rt.codeBodiesRaw[i];
      sb.u32(body.length);
      sb.bytes(body);
    }
    for (const body of newFuncBodies) {
      sb.u32(body!.length);
      sb.bytes(body!);
    }
  });

  if (totalDataSegments > 0) {
    emitSection(11, (sb) => {
      sb.u32(totalDataSegments);
      for (const de of rt.dataEntriesRaw) sb.bytes(de);
      if (arenaBytes.length > 0) {
        sb.u32(0);
        sb.i32Const(arenaBase);
        sb.u8(0x0b);
        sb.u32(arenaBytes.length);
        sb.bytes(arenaBytes);
      }
    });
  }

  const funcLabels: { fnIdx: number; name: string; unit?: string }[] = [];
  {
    const seen = new Map<string, number>();
    for (let k = 0; k < newFuncNames.length; k++) {
      const base = newFuncNames[k];
      if (base === undefined) continue;
      const n = seen.get(base) ?? 0;
      seen.set(base, n + 1);
      funcLabels.push({ fnIdx: baseNewFnIdx + k, name: n === 0 ? base : `${base}#${n}`, unit: newFuncUnits[k] });
    }
  }
  if (funcLabels.length > 0) {
    emitSection(0, (sb) => {
      sb.str('name');
      const sub1 = new ByteBuf(4096);
      sub1.u32(funcLabels.length);
      for (const fl of funcLabels) {
        sub1.u32(fl.fnIdx);
        sub1.str(fl.name);
      }
      sb.u8(1);
      sb.u32(sub1.len);
      sb.bytes(sub1.toUint8Array());
    });
  }

  return {
    firstGeneratedFnIdx: baseNewFnIdx,
    funcLabels,
    wasmBytes: out.toUint8Array(),
    adts: allAdts,
    jsFfiUnits,
    defsBaseAddr,
    totalDefs,
    codegenMs: Date.now() - t0,
  };
}

export function compileProgramToWasm(prog: CoreProgram, opts?: WasmCodegenOptions): CompiledWasmArtifact {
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
  return compileDAGToWasm({ modules: [], leaf }, opts);
}
