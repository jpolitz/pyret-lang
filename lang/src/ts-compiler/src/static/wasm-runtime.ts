import { jsnums } from '../interop/js-numbers';
import { CompiledWasmArtifact, compileDAGToWasm, WasmCodegenOptions } from './wasm-codegen';
import { CoreModuleDAG } from './ir';
import { compileStatic, compileStaticFile, CompileStaticOptions, CompileStaticResult } from './runner';

declare const WebAssembly: any;

let cachedStaticRtMod: any = undefined;
function getStaticRuntimeModule(): any {
  if (cachedStaticRtMod !== undefined) return cachedStaticRtMod;
  const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
  if (g && g.StaticPyretRuntime) {
    cachedStaticRtMod = g.StaticPyretRuntime;
    return cachedStaticRtMod;
  }
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    const candidates = [
      pathMod.join(__dirname, '..', '..', '..', 'src', 'js', 'static', 'static-runtime.js'),
      pathMod.join(__dirname, '..', '..', '..', '..', 'src', 'js', 'static', 'static-runtime.js'),
      pathMod.join(__dirname, '..', '..', '..', 'js', 'static', 'static-runtime.js'),
    ];
    for (const p of candidates) {
      if (fsMod.existsSync(p)) {
        cachedStaticRtMod = require(p);
        return cachedStaticRtMod;
      }
    }
  }
  throw new Error('Could not load static-runtime.js');
}

export interface WasmRunOptions extends WasmCodegenOptions {
  readonly cliArgs?: readonly string[];
  readonly cwd?: string;
  readonly baseDir?: string;
  readonly stdin?: readonly string[];
  readonly virtualFs?: Readonly<Record<string, string>>;
  readonly canonicalJson?: boolean;
  readonly runtimeOptions?: Record<string, any>;
}

export interface WasmRunResult {
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly compileMs: number;
  readonly codegenMs: number;
  readonly instantiateMs: number;
  readonly execMs: number;
  readonly wasmBytesLen: number;
}

const SP_NAN_LIMIT = 0xfff8000000000000n;
const SP_TAG_FIX_BASE = 0xfff8000000000000n;
const SP_TAG_IMM_BASE = 0xfff9000000000000n;
const SP_TAG_PTR_BASE = 0xfffa000000000000n;
const SP_TAG_HST_BASE = 0xfffb000000000000n;

const SP_HI_FIX = 0xfff80000;
const SP_HI_IMM = 0xfff90000;
const SP_HI_PTR = 0xfffa0000;
const SP_HI_HST = 0xfffb0000;

const SP_NOTHING = SP_TAG_IMM_BASE | 0n;
const SP_FALSE = SP_TAG_IMM_BASE | 1n;
const SP_TRUE = SP_TAG_IMM_BASE | 2n;
const SP_UNINIT = SP_TAG_IMM_BASE | 3n;

const SP_TAG_BIGINT = 1;
const SP_TAG_BIGRAT = 2;
const SP_TAG_STR = 3;
const SP_TAG_CLOSURE = 4;
const SP_TAG_METH = 5;
const SP_TAG_ADT = 6;
const SP_TAG_TUPLE = 7;
const SP_TAG_RECORD = 8;
const SP_TAG_ROW = 9;
const SP_TAG_TABLE = 10;
const SP_TAG_REF = 11;
const SP_TAG_ARRAY = 12;

const SP_SYS_TIME_NOW = 1;
const SP_SYS_IO_INPUT = 2;
const SP_SYS_IO_PROMPT = 3;
const SP_SYS_FS_READ_FILE = 4;
const SP_SYS_FS_WRITE_FILE = 5;
const SP_SYS_FS_APPEND_FILE = 6;
const SP_SYS_FS_EXISTS = 7;
const SP_SYS_FS_IS_FILE = 8;
const SP_SYS_FS_IS_DIR = 9;
const SP_SYS_FS_CREATE_DIR = 10;
const SP_SYS_FS_LIST_FILES = 11;
const SP_SYS_FS_STAT_TIMES = 12;
const SP_SYS_FS_REAL_PATH = 13;
const SP_SYS_PATH_RESOLVE = 14;
const SP_SYS_CLI_ARGS = 15;
const SP_SYS_CSV_FETCH_URL = 16;
const SP_SYS_INIT_JS_FFI = 17;

const utf8Decoder = new TextDecoder('utf-8');
const utf8Encoder = new TextEncoder();

const f64ConvBuf = new ArrayBuffer(8);
const f64ConvDV = new DataView(f64ConvBuf);

function bitsToF64(u: bigint): number {
  f64ConvDV.setBigUint64(0, u, true);
  return f64ConvDV.getFloat64(0, true);
}

function f64ToBits(d: number): bigint {
  f64ConvDV.setFloat64(0, d, true);
  return f64ConvDV.getBigUint64(0, true);
}

function asU64(v: bigint): bigint {
  return BigInt.asUintN(64, v);
}

function asS64(v: bigint): bigint {
  return BigInt.asIntN(64, v);
}

function isPromiseLike(v: any): v is Promise<any> {
  return Boolean(v !== null && (typeof v === 'object' || typeof v === 'function') && typeof v.then === 'function');
}

interface HostSlotEntry {
  readonly fn: (...args: any[]) => any;
  readonly name: string;
}

function createWasmHostEnvironment(
  artifact: CompiledWasmArtifact,
  runOpts: WasmRunOptions | undefined,
  asyncMode: boolean
) {
  const rtMod = getStaticRuntimeModule();
  const baseDir =
    runOpts?.baseDir ??
    runOpts?.cwd ??
    (typeof process !== 'undefined' && typeof process.cwd === 'function' ? process.cwd() : '/');
  const cliArgs = runOpts?.cliArgs ? [...runOpts.cliArgs] : ['program.arr'];
  let lazyJsRt: any = null;
  const ensureJsRt = (): any => {
    if (lazyJsRt !== null) return lazyJsRt;
    const jsRtOpts = Object.assign({}, runOpts?.runtimeOptions ?? {}, {
      baseDir,
      cliArgs,
      stdin: runOpts?.stdin ? [...runOpts.stdin] : undefined,
      virtualFs: runOpts?.virtualFs,
    });
    lazyJsRt = rtMod.createStaticRuntime(jsnums, jsRtOpts);
    lazyJsRt.inAsyncRun = asyncMode;
    lazyJsRt.registerAdts(0, artifact.adts);
    return lazyJsRt;
  };

  let exportsRef: any = null;
  let memRef: any = null;
  const stdoutChunks: string[] = [];
  const stderrChunks: string[] = [];

  const hostHandles: any[] = [undefined];
  const hostHandleMarks = new Set<number>();
  const freeHostIds: number[] = [];
  const jsObjToHostId = new WeakMap<object, number>();

  const ffiSlots: HostSlotEntry[] = [];

  const stdinQueue = Array.isArray(runOpts?.stdin) ? [...runOpts!.stdin!] : null;

  const hasVfs = Boolean(runOpts?.virtualFs && typeof runOpts.virtualFs === 'object');

  let cachedBuf: ArrayBuffer | null = null;
  let cachedU8: Uint8Array | null = null;
  let cachedDV: DataView | null = null;

  const getU8 = (): Uint8Array => {
    const buf = memRef!.buffer;
    if (buf !== cachedBuf) {
      cachedBuf = buf;
      cachedU8 = new Uint8Array(buf);
      cachedDV = new DataView(buf);
    }
    return cachedU8!;
  };

  const getDV = (): DataView => {
    const buf = memRef!.buffer;
    if (buf !== cachedBuf) {
      cachedBuf = buf;
      cachedU8 = new Uint8Array(buf);
      cachedDV = new DataView(buf);
    }
    return cachedDV!;
  };

  const readCStr = (ptr: number): string => {
    if (ptr === 0) return '';
    const u8 = getU8();
    let end = ptr;
    while (end < u8.length && u8[end] !== 0) end++;
    return utf8Decoder.decode(u8.subarray(ptr, end));
  };

  const readUtf8 = (ptr: number, len: number): string => {
    if (len === 0) return '';
    return utf8Decoder.decode(getU8().subarray(ptr, ptr + len));
  };

  const allocWasmStr = (s: string): bigint => {
    const bytes = utf8Encoder.encode(s);
    const outBoxPtr = exportsRef.sp_scratch_argv(2) >>> 0;
    const dstPtr = exportsRef.sp_str_alloc_uninit(bytes.length, outBoxPtr) >>> 0;
    if (bytes.length > 0) {
      getU8().set(bytes, dstPtr);
    }
    return getDV().getBigUint64(outBoxPtr, true);
  };

  const allocTempCStr = (s: string): number => {
    const strVal = asU64(allocWasmStr(s));
    const objPtr = Number(strVal & 0xffffffffn) >>> 0;
    return objPtr + 36;
  };

  const raiseInWasm = (tag: string, msg: string): never => {
    const tagPtr = allocTempCStr(tag);
    const msgPtr = allocTempCStr(msg);
    exportsRef.sp_raise_err(tagPtr, msgPtr);
    throw new Error(msg);
  };

  const raiseUserInWasm = (val: bigint): never => {
    exportsRef.sp_raise_user(asS64(val));
    throw new Error('User raise');
  };

  const pinHostObject = (obj: any): bigint => {
    if (obj !== null && (typeof obj === 'object' || typeof obj === 'function')) {
      const hit = jsObjToHostId.get(obj);
      if (hit !== undefined && hostHandles[hit] === obj) {
        return SP_TAG_HST_BASE | BigInt(hit);
      }
    }
    const id = freeHostIds.length > 0 ? freeHostIds.pop()! : hostHandles.length;
    if (id === hostHandles.length) hostHandles.push(obj);
    else hostHandles[id] = obj;
    if (obj !== null && (typeof obj === 'object' || typeof obj === 'function')) {
      jsObjToHostId.set(obj, id);
    }
    return SP_TAG_HST_BASE | BigInt(id);
  };

  const ASYNC_FFI_NAMES = new Set([
    'image-url',
    'reactor-step',
    'reactor-guard',
    'reactor-send-sink',
    'render-chart',
    'display-chart',
    'create-spreadsheet',
    'my-spreadsheet',
    'load-spreadsheet',
    'open-sheet',
    'open-sheet-by-index',
  ]);

  const registerFfiFn = (fn: (...args: any[]) => any, arity: number, name: string, forceAsync?: boolean): bigint => {
    const slot = ffiSlots.length;
    ffiSlots.push({ fn, name });
    const nmPtr = allocTempCStr(name);
    const useAsync = asyncMode && (forceAsync === true || ASYNC_FFI_NAMES.has(name));
    const encodedSlot = useAsync ? -(slot + 1) : slot;
    return asU64(exportsRef.sp_ffi_host_closure(encodedSlot, arity, nmPtr));
  };

  const tryReadSafeBi = (dv: DataView, bPtr: number): number | null => {
    const sign = dv.getInt32(bPtr + 16, true);
    const len = dv.getUint32(bPtr + 20, true);
    if (len === 0) return 0;
    if (len === 1) {
      const mag = dv.getUint32(bPtr + 24, true);
      return sign < 0 ? -mag : mag;
    }
    if (len === 2) {
      const lo = dv.getUint32(bPtr + 24, true);
      const hi = dv.getUint32(bPtr + 28, true);
      const mag = lo + hi * 4294967296;
      if (mag <= 9000000000000000) {
        return sign < 0 ? -mag : mag;
      }
    }
    return null;
  };

  const wasmToJs = (rawVal: bigint, memo?: Map<number, any>): any => {
    const u = asU64(rawVal);
    if (u < SP_NAN_LIMIT) {
      return jsnums.makeRoughnum(bitsToF64(u));
    }
    const hi = Number(u >> 32n) >>> 0;
    const lo = Number(u & 0xffffffffn) >>> 0;
    if (hi === SP_HI_FIX) {
      return lo | 0;
    }
    if (hi === SP_HI_IMM) {
      if (u === SP_TRUE) return true;
      if (u === SP_FALSE) return false;
      if (u === SP_NOTHING) return ensureJsRt().NOTHING;
      return undefined;
    }
    if (hi === SP_HI_HST) {
      return hostHandles[lo];
    }
    if (hi !== SP_HI_PTR) {
      return ensureJsRt().NOTHING;
    }

    const ptr = lo;
    if (memo !== undefined) {
      const cached = memo.get(ptr);
      if (cached !== undefined) return cached;
    }

    const dv = getDV();
    const tag = dv.getUint8(ptr);

    switch (tag) {
      case SP_TAG_STR: {
        const len = dv.getUint32(ptr + 16, true);
        const s = readUtf8(ptr + 36, len);
        if (memo !== undefined) memo.set(ptr, s);
        return s;
      }
      case SP_TAG_BIGINT: {
        const safe = tryReadSafeBi(dv, ptr);
        if (safe !== null) {
          if (memo !== undefined) memo.set(ptr, safe);
          return safe;
        }
        const numStrVal = asU64(exportsRef.sp_exact_num_str(asS64(u)));
        const sPtr = Number(numStrVal & 0xffffffffn) >>> 0;
        const sLen = getDV().getUint32(sPtr + 16, true);
        const dec = readUtf8(sPtr + 36, sLen);
        const n = ensureJsRt().exactLit(dec, '1');
        if (memo !== undefined) memo.set(ptr, n);
        return n;
      }
      case SP_TAG_BIGRAT: {
        const numObjPtr = dv.getUint32(ptr + 16, true);
        const denObjPtr = dv.getUint32(ptr + 20, true);
        const safeNum = tryReadSafeBi(dv, numObjPtr);
        const safeDen = tryReadSafeBi(dv, denObjPtr);
        if (safeNum !== null && safeDen !== null && safeDen > 0) {
          const qFast = jsnums.makeRational(safeNum, safeDen);
          if (memo !== undefined) memo.set(ptr, qFast);
          return qFast;
        }
        const numStrVal = asU64(exportsRef.sp_exact_num_str(asS64(u)));
        const denStrVal = asU64(exportsRef.sp_exact_den_str(asS64(u)));
        const nPtr = Number(numStrVal & 0xffffffffn) >>> 0;
        const dPtr = Number(denStrVal & 0xffffffffn) >>> 0;
        const nStr = readUtf8(nPtr + 36, getDV().getUint32(nPtr + 16, true));
        const dStr = readUtf8(dPtr + 36, getDV().getUint32(dPtr + 16, true));
        const q = ensureJsRt().exactLit(nStr, dStr);
        if (memo !== undefined) memo.set(ptr, q);
        return q;
      }
      case SP_TAG_TUPLE: {
        const jsRt = ensureJsRt();
        const m = memo ?? new Map<number, any>();
        const len = dv.getInt32(ptr + 16, true);
        const elems: any[] = new Array(len);
        const tup = jsRt.ffi.tuple(elems);
        m.set(ptr, tup);
        for (let i = 0; i < len; i++) {
          tup.elems[i] = wasmToJs(getDV().getBigUint64(ptr + 24 + i * 8, true), m);
        }
        return tup;
      }
      case SP_TAG_RECORD: {
        const jsRt = ensureJsRt();
        const m = memo ?? new Map<number, any>();
        const len = dv.getInt32(ptr + 16, true);
        const fields: Record<string, any> = Object.create(null);
        for (let i = 0; i < len; i++) {
          const base = ptr + 24 + i * 16;
          const nmPtr = getDV().getUint32(base, true);
          const fVal = getDV().getBigUint64(base + 8, true);
          fields[readCStr(nmPtr)] = wasmToJs(fVal, m);
        }
        const rec = jsRt.ffi.record(fields);
        m.set(ptr, rec);
        return rec;
      }
      case SP_TAG_ADT: {
        const jsRt = ensureJsRt();
        const m = memo ?? new Map<number, any>();
        const adtId = dv.getInt32(ptr + 16, true);
        const varIdx = dv.getInt32(ptr + 20, true);
        const isSing = dv.getInt32(ptr + 28, true) !== 0;
        const nargs = dv.getInt32(ptr + 32, true);
        if (isSing && nargs === 0) {
          const sing = jsRt.singletons[adtId]?.[varIdx] ?? jsRt.mkAdt(adtId, varIdx, [], artifact.adts);
          m.set(ptr, sing);
          return sing;
        }
        const args: any[] = new Array(nargs);
        for (let i = 0; i < nargs; i++) {
          args[i] = wasmToJs(getDV().getBigUint64(ptr + 48 + i * 8, true), m);
        }
        const adtVal = jsRt.mkAdt(adtId, varIdx, args, artifact.adts);
        m.set(ptr, adtVal);
        return adtVal;
      }
      case SP_TAG_ARRAY: {
        const jsRt = ensureJsRt();
        const m = memo ?? new Map<number, any>();
        const len = dv.getUint32(ptr + 16, true);
        const vecPtr = dv.getUint32(ptr + 20, true);
        const rawObj = jsRt.ffi.rawArray(new Array(len));
        (rawObj as any).__wasmPtr = ptr;
        m.set(ptr, rawObj);
        for (let i = 0; i < len; i++) {
          rawObj.arr[i] = wasmToJs(getDV().getBigUint64(vecPtr + 24 + i * 8, true), m);
        }
        return rawObj;
      }
      case SP_TAG_REF: {
        const m = memo ?? new Map<number, any>();
        const hasVal = dv.getUint8(ptr + 16) !== 0;
        const inner = hasVal ? wasmToJs(dv.getBigUint64(ptr + 24, true), m) : undefined;
        const refObj = { $ref: true, $id: Number(dv.getBigUint64(ptr + 8, true)), hasVal, val: inner, __wasmPtr: ptr };
        m.set(ptr, refObj);
        return refObj;
      }
      case SP_TAG_ROW: {
        const m = memo ?? new Map<number, any>();
        const ncols = dv.getInt32(ptr + 16, true);
        const colsVec = dv.getUint32(ptr + 20, true);
        const valsVec = dv.getUint32(ptr + 24, true);
        const cols: string[] = new Array(ncols);
        const vals: any[] = new Array(ncols);
        for (let i = 0; i < ncols; i++) {
          cols[i] = wasmToJs(getDV().getBigUint64(colsVec + 24 + i * 8, true), m);
          vals[i] = wasmToJs(getDV().getBigUint64(valsVec + 24 + i * 8, true), m);
        }
        const rowObj = { $row: true, $id: Number(getDV().getBigUint64(ptr + 8, true)), cols, vals };
        m.set(ptr, rowObj);
        return rowObj;
      }
      case SP_TAG_TABLE: {
        const jsRt = ensureJsRt();
        const m = memo ?? new Map<number, any>();
        const ncols = dv.getInt32(ptr + 16, true);
        const nrows = dv.getInt32(ptr + 20, true);
        const colsVec = dv.getUint32(ptr + 24, true);
        const rowsVec = dv.getUint32(ptr + 28, true);
        const cols: string[] = new Array(ncols);
        for (let c = 0; c < ncols; c++) {
          cols[c] = wasmToJs(getDV().getBigUint64(colsVec + 24 + c * 8, true), m);
        }
        const rows: any[][] = new Array(nrows);
        for (let r = 0; r < nrows; r++) {
          const rVec = getDV().getUint32(rowsVec + 24 + r * 4, true);
          const rowVals: any[] = new Array(ncols);
          for (let c = 0; c < ncols; c++) {
            rowVals[c] = wasmToJs(getDV().getBigUint64(rVec + 24 + c * 8, true), m);
          }
          rows[r] = rowVals;
        }
        const tbl = jsRt.ffi.table(cols, rows);
        m.set(ptr, tbl);
        return tbl;
      }
      case SP_TAG_CLOSURE: {
        const invokeSync = (jsArgs: any[]): any => {
          const wArgs = jsArgs.map((a) => jsToWasm(a));
          const n = wArgs.length;
          let resBits: bigint;
          if (n === 0) resBits = exportsRef.sp_call0(asS64(u));
          else if (n === 1) resBits = exportsRef.sp_call1(asS64(u), asS64(wArgs[0]));
          else if (n === 2) resBits = exportsRef.sp_call2(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]));
          else if (n === 3) resBits = exportsRef.sp_call3(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]), asS64(wArgs[2]));
          else if (n === 4) {
            resBits = exportsRef.sp_call4(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]), asS64(wArgs[2]), asS64(wArgs[3]));
          } else {
            const bufPtr = exportsRef.sp_scratch_argv(n) >>> 0;
            const bdv = getDV();
            for (let i = 0; i < n; i++) bdv.setBigUint64(bufPtr + i * 8, wArgs[i], true);
            resBits = exportsRef.sp_apply(asS64(u), n, bufPtr);
          }
          return wasmToJs(asU64(resBits));
        };
        const wrapped = (...jsArgs: any[]): any => invokeSync(jsArgs);
        if (asyncMode && typeof (WebAssembly as any).promising === 'function') {
          const prom = (fn: any) => (WebAssembly as any).promising(fn);
          const p0 = prom(exportsRef.sp_call0);
          const p1 = prom(exportsRef.sp_call1);
          const p2 = prom(exportsRef.sp_call2);
          const p3 = prom(exportsRef.sp_call3);
          const p4 = prom(exportsRef.sp_call4);
          const pN = prom(exportsRef.sp_apply);
          const promisingWrapped = (...jsArgs: any[]): Promise<any> => {
            const wArgs = jsArgs.map((a) => jsToWasm(a));
            const n = wArgs.length;
            let pRes: Promise<bigint>;
            if (n === 0) pRes = p0(asS64(u));
            else if (n === 1) pRes = p1(asS64(u), asS64(wArgs[0]));
            else if (n === 2) pRes = p2(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]));
            else if (n === 3) pRes = p3(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]), asS64(wArgs[2]));
            else if (n === 4) pRes = p4(asS64(u), asS64(wArgs[0]), asS64(wArgs[1]), asS64(wArgs[2]), asS64(wArgs[3]));
            else {
              const bufPtr = exportsRef.sp_scratch_argv(n) >>> 0;
              const bdv = getDV();
              for (let i = 0; i < n; i++) bdv.setBigUint64(bufPtr + i * 8, wArgs[i], true);
              pRes = pN(asS64(u), n, bufPtr);
            }
            return pRes.then(
              (bits: bigint) => wasmToJs(asU64(bits)),
              (err: any) => {
                if (
                  typeof WebAssembly !== 'undefined' &&
                  (WebAssembly as any).Exception &&
                  err instanceof (WebAssembly as any).Exception &&
                  exportsRef.__pyret_exn &&
                  err.is(exportsRef.__pyret_exn)
                ) {
                  const exnVal = asU64(err.getArg(exportsRef.__pyret_exn, 0));
                  const exnPtr = Number(exnVal & 0xffffffffn) >>> 0;
                  const tagStr = readCStr(getDV().getUint32(exnPtr + 16, true)) || 'user-raise';
                  const payloadVal = wasmToJs(getDV().getBigUint64(exnPtr + 24, true));
                  throw new rtMod.StaticPyretError(tagStr, String(payloadVal), payloadVal);
                }
                throw err;
              }
            );
          };
          (promisingWrapped as any).app = promisingWrapped;
          (promisingWrapped as any).__wasmVal = u;
          (wrapped as any).__promising = promisingWrapped;
        }
        (wrapped as any).app = wrapped;
        (wrapped as any).__wasmVal = u;
        if (memo !== undefined) memo.set(ptr, wrapped);
        return wrapped;
      }
      case SP_TAG_METH:
      default:
        return pinHostObject({ __wasmRawPtr: ptr });
    }
  };

  const jsToWasm = (val: any, memo?: Map<any, bigint>): bigint => {
    if (val === undefined || val === null || (lazyJsRt !== null && val === lazyJsRt.NOTHING) || (val && val.$staticNothing === true)) {
      return SP_NOTHING;
    }
    if (typeof val === 'boolean') {
      return val ? SP_TRUE : SP_FALSE;
    }
    if (typeof val === 'number') {
      if (Number.isInteger(val) && val >= -2147483648 && val <= 2147483647) {
        return SP_TAG_FIX_BASE | BigInt(val >>> 0);
      }
      if (Number.isInteger(val) && Math.abs(val) <= 9007199254740991) {
        return asU64(exportsRef.sp_exact_i64(BigInt(val)));
      }
      return asU64(exportsRef.sp_prim_str_parse_num(asS64(allocWasmStr(String(val)))));
    }
    if (typeof val === 'string') {
      return allocWasmStr(val);
    }
    if (typeof val === 'function') {
      if (typeof (val as any).__wasmVal === 'bigint') {
        return (val as any).__wasmVal;
      }
      const m = memo ?? new Map<any, bigint>();
      const hit = m.get(val);
      if (hit !== undefined) return hit;
      const wClos = registerFfiFn(val, val.length, val.$name || val.name || 'js-fn');
      m.set(val, wClos);
      return wClos;
    }
    if (typeof val === 'object') {
      if (jsnums.isPyretNumber(val)) {
        if (jsnums.isRoughnum(val)) {
          const d = jsnums.toFixnum(val);
          if (Number.isFinite(d)) {
            const bits = f64ToBits(d);
            if (bits < SP_NAN_LIMIT) return bits;
          }
          return asU64(exportsRef.sp_rough_double(d));
        }
        if (typeof val.n === 'number' && typeof val.d === 'number' && Number.isSafeInteger(val.n) && Number.isSafeInteger(val.d) && val.d > 0) {
          if (val.d === 1 && val.n >= -2147483648 && val.n <= 2147483647) {
            return SP_TAG_FIX_BASE | BigInt(val.n >>> 0);
          }
          const wn = exportsRef.sp_exact_i64(BigInt(val.n));
          if (val.d === 1) return asU64(wn);
          const wd = exportsRef.sp_exact_i64(BigInt(val.d));
          return asU64(exportsRef.sp_num_div(wn, wd));
        }
        const s = String(val);
        const slash = s.indexOf('/');
        if (slash >= 0) {
          const np = allocTempCStr(s.slice(0, slash));
          const dp = allocTempCStr(s.slice(slash + 1));
          return asU64(exportsRef.sp_exact_lit(np, dp));
        }
        return asU64(exportsRef.sp_prim_str_parse_num(asS64(allocWasmStr(s))));
      }

      const m = memo ?? new Map<any, bigint>();
      const hit = m.get(val);
      if (hit !== undefined) return hit;

      if (val.$tuple === true && Array.isArray(val.elems)) {
        const n = val.elems.length;
        const wElems = val.elems.map((e: any) => jsToWasm(e, m));
        const bufPtr = n > 0 ? exportsRef.sp_scratch_argv(n) >>> 0 : 0;
        const dv = getDV();
        for (let i = 0; i < n; i++) dv.setBigUint64(bufPtr + i * 8, wElems[i], true);
        const res = asU64(exportsRef.sp_mk_tuple(n, bufPtr));
        m.set(val, res);
        return res;
      }

      if (val.$rawArray === true && Array.isArray(val.arr)) {
        const arr = val.arr;
        const n = arr.length;
        if (typeof val.__wasmPtr === 'number') {
          const ptr = val.__wasmPtr >>> 0;
          const resPtr = SP_TAG_PTR_BASE | BigInt(ptr);
          m.set(val, resPtr);
          const oldLen = getDV().getUint32(ptr + 16, true);
          if (oldLen === n) {
            const wItems = new BigUint64Array(n);
            for (let i = 0; i < n; i++) {
              wItems[i] = jsToWasm(arr[i], m);
            }
            const vecPtr = getDV().getUint32(ptr + 20, true);
            const dv = getDV();
            for (let i = 0; i < n; i++) dv.setBigUint64(vecPtr + 24 + i * 8, wItems[i], true);
            return resPtr;
          }
        }
        const wItems = new BigUint64Array(n);
        for (let i = 0; i < n; i++) {
          const el = arr[i];
          if (typeof el === 'number' && Number.isInteger(el) && el >= -2147483648 && el <= 2147483647) {
            wItems[i] = SP_TAG_FIX_BASE | BigInt(el >>> 0);
          } else {
            wItems[i] = jsToWasm(el, m);
          }
        }
        const res = asU64(exportsRef.sp_mk_raw_array(n, 0));
        const arrPtr = Number(res & 0xffffffffn) >>> 0;
        if (n > 0) {
          const vecPtr = getDV().getUint32(arrPtr + 20, true);
          new BigUint64Array(memRef!.buffer, vecPtr + 24, n).set(wItems);
        }
        m.set(val, res);
        return res;
      }

      if (val.$ref === true) {
        if (typeof val.__wasmPtr === 'number') {
          const wPtr = SP_TAG_PTR_BASE | BigInt(val.__wasmPtr >>> 0);
          if (val.hasVal) {
            const inner = jsToWasm(val.val, m);
            exportsRef.sp_set_ref(asS64(wPtr), asS64(inner));
          }
          return wPtr;
        }
        if (!val.hasVal) {
          return asU64(exportsRef.sp_alloc_uninit());
        }
        const inner = jsToWasm(val.val, m);
        return asU64(exportsRef.sp_alloc_ref(asS64(inner)));
      }

      if (typeof val.$adt === 'number' && typeof val.$var === 'number') {
        if (val.$singleton) {
          return asU64(exportsRef.sp_get_singleton(val.$adt, val.$var));
        }
        const fields = Array.isArray(val.fields) ? val.fields : [];
        const n = fields.length;
        const wFields = fields.map((f: any) => jsToWasm(f, m));
        if (n === 1) return asU64(exportsRef.sp_mk_adt1(val.$adt, val.$var, asS64(wFields[0])));
        if (n === 2) return asU64(exportsRef.sp_mk_adt2(val.$adt, val.$var, asS64(wFields[0]), asS64(wFields[1])));
        if (n === 3) {
          return asU64(exportsRef.sp_mk_adt3(val.$adt, val.$var, asS64(wFields[0]), asS64(wFields[1]), asS64(wFields[2])));
        }
        if (n === 4) {
          return asU64(
            exportsRef.sp_mk_adt4(
              val.$adt,
              val.$var,
              asS64(wFields[0]),
              asS64(wFields[1]),
              asS64(wFields[2]),
              asS64(wFields[3])
            )
          );
        }
        const bufPtr = n > 0 ? exportsRef.sp_scratch_argv(n) >>> 0 : 0;
        const dv = getDV();
        for (let i = 0; i < n; i++) dv.setBigUint64(bufPtr + i * 8, wFields[i], true);
        const res = asU64(exportsRef.sp_mk_adt(val.$adt, val.$var, n, bufPtr));
        m.set(val, res);
        return res;
      }

      if (val.$record === true && Array.isArray(val.keys) && val.dict) {
        const keys: string[] = val.keys;
        const n = keys.length;
        const namePtrs = keys.map((k) => allocTempCStr(k));
        const wVals = keys.map((k) => jsToWasm(val.dict[k], m));
        const bufPtr = n > 0 ? exportsRef.sp_scratch_argv(n * 2) >>> 0 : 0;
        const dv = getDV();
        for (let i = 0; i < n; i++) {
          dv.setUint32(bufPtr + i * 16, namePtrs[i], true);
          dv.setBigUint64(bufPtr + i * 16 + 8, wVals[i], true);
        }
        const res = asU64(exportsRef.sp_mk_record(n, bufPtr));
        m.set(val, res);
        return res;
      }

      if (val.$row === true && Array.isArray(val.cols) && Array.isArray(val.vals)) {
        const n = val.cols.length;
        const namePtrs = val.cols.map((k: string) => allocTempCStr(k));
        const wVals = val.vals.map((v: any) => jsToWasm(v, m));
        const bufPtr = n > 0 ? exportsRef.sp_scratch_argv(n * 2) >>> 0 : 0;
        const dv = getDV();
        for (let i = 0; i < n; i++) {
          dv.setUint32(bufPtr + i * 16, namePtrs[i], true);
          dv.setBigUint64(bufPtr + i * 16 + 8, wVals[i], true);
        }
        const res = asU64(exportsRef.sp_mk_row(n, bufPtr));
        m.set(val, res);
        return res;
      }

      if (val.$table === true && Array.isArray(val.cols) && Array.isArray(val.rows)) {
        const nc = val.cols.length;
        const nr = val.rows.length;
        const colPtrs = val.cols.map((c: string) => allocTempCStr(c));
        const flatCells: bigint[] = [];
        for (let r = 0; r < nr; r++) {
          for (let c = 0; c < nc; c++) {
            flatCells.push(jsToWasm(val.rows[r][c], m));
          }
        }
        const colSlots = Math.ceil(nc / 2);
        const bufPtr = colSlots + flatCells.length > 0 ? exportsRef.sp_scratch_argv(colSlots + flatCells.length) >>> 0 : 0;
        const dv = getDV();
        for (let c = 0; c < nc; c++) dv.setUint32(bufPtr + c * 4, colPtrs[c], true);
        const cellsPtr = bufPtr + colSlots * 8;
        for (let i = 0; i < flatCells.length; i++) dv.setBigUint64(cellsPtr + i * 8, flatCells[i], true);
        const res = asU64(exportsRef.sp_mk_table(nc, nc > 0 ? bufPtr : 0, nr, flatCells.length > 0 ? cellsPtr : 0));
        m.set(val, res);
        return res;
      }

      return pinHostObject(val);
    }
    return pinHostObject(val);
  };

  const resolvePathHost = (p: string): string => {
    if (p.startsWith('/')) return p;
    const pathMod = require('path');
    return hasVfs ? pathMod.posix.resolve('/', p) : pathMod.resolve(baseDir, p);
  };

  const handleJsError = (err: any): never => {
    if (err && typeof err === 'object') {
      if (typeof WebAssembly !== 'undefined' && (WebAssembly as any).Exception && err instanceof (WebAssembly as any).Exception) {
        throw err;
      }
      if (err instanceof rtMod.StaticPyretError || (typeof err.tag === 'string' && typeof err.message === 'string')) {
        if (err.tag === 'user-raise') {
          const payload = err.payload !== undefined ? jsToWasm(err.payload) : allocWasmStr(err.message);
          return raiseUserInWasm(payload);
        }
        return raiseInWasm(err.tag, err.message);
      }
    }
    const msg = err && err.message ? String(err.message) : String(err);
    return raiseInWasm('host-io', msg);
  };

  const initSingleJsFfiUnit = (ffiUnitIdx: number): any => {
    const meta = artifact.jsFfiUnits[ffiUnitIdx];
    if (!meta) return SP_NOTHING;

    const defsView = () => new BigUint64Array(memRef!.buffer, artifact.defsBaseAddr, artifact.totalDefs);
    const imps: [any[], number][] = [];
    const mappedDepSpecs = meta.binding.deps.map((dep) => ({
      key: dep.key,
      values: dep.values.map((vs) => {
        const rawWasm = defsView()[vs.defIdx];
        const jsVal = wasmToJs(rawWasm);
        const box = [jsVal];
        const impIdx = imps.length;
        imps.push([box, 0]);
        return { name: vs.name, defIdx: vs.defIdx, derefRef: vs.derefRef, impIdx };
      }),
    }));

    const ownDefs: any[] = new Array(meta.exports.length);
    const finishExports = () => {
      for (let i = 0; i < meta.exports.length; i++) {
        const ex = meta.exports[i];
        const val = ownDefs[i];
        let wVal: bigint;
        if (typeof val === 'function') {
          wVal = registerFfiFn(val, ex.arity ?? val.length, ex.name);
        } else {
          wVal = jsToWasm(val);
        }
        defsView()[ex.defIdx] = wVal;
      }
      return asS64(SP_NOTHING);
    };

    try {
      const initRes = ensureJsRt().initJsFfiModule(
        meta.binding.uri,
        meta.binding.source,
        mappedDepSpecs,
        meta.exports,
        imps,
        ownDefs
      );
      if (isPromiseLike(initRes)) {
        if (!asyncMode) {
          raiseInWasm('host-io', `Async JS FFI initialization '${meta.binding.uri}' requires async WASM runner`);
        }
        return initRes.then(finishExports, handleJsError);
      }
      return finishExports();
    } catch (e) {
      return handleJsError(e);
    }
  };

  const sysOpImpl = (op: number, aRaw: bigint, bRaw: bigint): any => {
    const jsRt = ensureJsRt();
    const a = asU64(aRaw);
    const b = asU64(bRaw);
    try {
      switch (op) {
        case SP_SYS_INIT_JS_FFI: {
          const idx = Number(a & 0xffffffffn) | 0;
          return initSingleJsFfiUnit(idx);
        }
        case SP_SYS_TIME_NOW: {
          return asS64(jsToWasm(Date.now()));
        }
        case SP_SYS_CLI_ARGS: {
          let lst = asU64(exportsRef.sp_rt_list_empty());
          for (let i = cliArgs.length - 1; i >= 0; i--) {
            const s = allocWasmStr(cliArgs[i]);
            lst = asU64(exportsRef.sp_rt_list_link(asS64(s), asS64(lst)));
          }
          return asS64(lst);
        }
        case SP_SYS_IO_INPUT:
        case SP_SYS_IO_PROMPT: {
          if (op === SP_SYS_IO_PROMPT) {
            const msg = String(wasmToJs(a));
            stdoutChunks.push(msg);
          }
          if (stdinQueue && stdinQueue.length > 0) {
            return asS64(allocWasmStr(stdinQueue.shift()!));
          }
          raiseInWasm('host-io', 'No stdin input available');
          return asS64(SP_NOTHING);
        }
        case SP_SYS_PATH_RESOLVE: {
          const p = String(wasmToJs(a));
          return asS64(allocWasmStr(resolvePathHost(p)));
        }
        case SP_SYS_FS_READ_FILE: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (hasVfs) {
            const content = jsRt.ffi.host.readVirtualFile(p);
            if (content === undefined) raiseInWasm('host-io', `ENOENT: no such file '${p}'`);
            return asS64(allocWasmStr(content));
          }
          const fsMod = require('fs');
          return asS64(allocWasmStr(fsMod.readFileSync(p, 'utf8')));
        }
        case SP_SYS_FS_WRITE_FILE: {
          const p = resolvePathHost(String(wasmToJs(a)));
          const c = String(wasmToJs(b));
          if (hasVfs) {
            jsRt.ffi.host.writeVirtualFile(p, c);
            return asS64(SP_NOTHING);
          }
          const fsMod = require('fs');
          fsMod.writeFileSync(p, c, 'utf8');
          return asS64(SP_NOTHING);
        }
        case SP_SYS_FS_APPEND_FILE: {
          const p = resolvePathHost(String(wasmToJs(a)));
          const c = String(wasmToJs(b));
          if (hasVfs) {
            const prev = jsRt.ffi.host.readVirtualFile(p) ?? '';
            jsRt.ffi.host.writeVirtualFile(p, prev + c);
            return asS64(SP_NOTHING);
          }
          const fsMod = require('fs');
          fsMod.appendFileSync(p, c, 'utf8');
          return asS64(SP_NOTHING);
        }
        case SP_SYS_FS_EXISTS: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (hasVfs) {
            return asS64(jsRt.ffi.host.readVirtualFile(p) !== undefined ? SP_TRUE : SP_FALSE);
          }
          const fsMod = require('fs');
          return asS64(fsMod.existsSync(p) ? SP_TRUE : SP_FALSE);
        }
        case SP_SYS_FS_IS_FILE: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (hasVfs) {
            return asS64(jsRt.ffi.host.readVirtualFile(p) !== undefined ? SP_TRUE : SP_FALSE);
          }
          const fsMod = require('fs');
          try {
            return asS64(fsMod.statSync(p).isFile() ? SP_TRUE : SP_FALSE);
          } catch (_e) {
            return asS64(SP_FALSE);
          }
        }
        case SP_SYS_FS_IS_DIR: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (hasVfs) return asS64(p === '/' ? SP_TRUE : SP_FALSE);
          const fsMod = require('fs');
          try {
            return asS64(fsMod.statSync(p).isDirectory() ? SP_TRUE : SP_FALSE);
          } catch (_e) {
            return asS64(SP_FALSE);
          }
        }
        case SP_SYS_FS_CREATE_DIR: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (!hasVfs) {
            const fsMod = require('fs');
            fsMod.mkdirSync(p, { recursive: true });
          }
          return asS64(SP_NOTHING);
        }
        case SP_SYS_FS_LIST_FILES: {
          const p = resolvePathHost(String(wasmToJs(a)));
          const fsMod = require('fs');
          const names: string[] = hasVfs ? [] : fsMod.readdirSync(p);
          let lst = asU64(exportsRef.sp_rt_list_empty());
          for (let i = names.length - 1; i >= 0; i--) {
            const sv = allocWasmStr(names[i]);
            lst = asU64(exportsRef.sp_rt_list_link(asS64(sv), asS64(lst)));
          }
          return asS64(lst);
        }
        case SP_SYS_FS_STAT_TIMES: {
          const p = resolvePathHost(String(wasmToJs(a)));
          const fsMod = require('fs');
          const st = fsMod.statSync(p);
          const tup = jsRt.ffi.tuple([
            jsRt.exactLit(String(Math.trunc(st.ctimeMs)), '1'),
            jsRt.exactLit(String(Math.trunc(st.atimeMs)), '1'),
            jsRt.exactLit(String(Math.trunc(st.mtimeMs)), '1'),
          ]);
          return asS64(jsToWasm(tup));
        }
        case SP_SYS_FS_REAL_PATH: {
          const p = resolvePathHost(String(wasmToJs(a)));
          if (hasVfs) return asS64(allocWasmStr(p));
          const fsMod = require('fs');
          return asS64(allocWasmStr(fsMod.realpathSync(p)));
        }
        case SP_SYS_CSV_FETCH_URL: {
          const url = String(wasmToJs(a));
          const fetched = jsRt.ffi.host.fetchUrlText(url);
          if (isPromiseLike(fetched)) {
            if (!asyncMode) {
              raiseInWasm('host-io', `Async fetch-url('${url}') requires async WASM runner`);
            }
            return fetched.then((txt: string) => asS64(allocWasmStr(String(txt))), handleJsError);
          }
          return asS64(allocWasmStr(String(fetched)));
        }
        default:
          raiseInWasm('host-io', `Unknown sys_op ${op}`);
          return asS64(SP_NOTHING);
      }
    } catch (e) {
      return handleJsError(e);
    }
  };

  const ffiCallImpl = (slot: number, argc: number, argvPtr: number): any => {
    const entry = ffiSlots[slot];
    if (!entry) {
      raiseInWasm('unmodeled-host', `Unbound JS FFI slot ${slot}`);
    }
    let memo: Map<number, any> | undefined = undefined;
    let hasMutables = false;
    const jsArgs: any[] = new Array(argc);
    const basePtr = argvPtr >>> 0;
    for (let i = 0; i < argc; i++) {
      const rawBits = asU64(getDV().getBigUint64(basePtr + i * 8, true));
      const hi = Number(rawBits >> 32n) >>> 0;
      if (hi === SP_HI_PTR) {
        const tag = getDV().getUint8(Number(rawBits & 0xffffffffn) >>> 0);
        if (tag >= SP_TAG_ADT) {
          if (memo === undefined) memo = new Map<number, any>();
          if (tag === SP_TAG_ARRAY || tag === SP_TAG_REF || tag === SP_TAG_ADT || tag === SP_TAG_TUPLE || tag === SP_TAG_RECORD) {
            hasMutables = true;
          }
        }
      }
      let arg = wasmToJs(rawBits, memo);
      if (asyncMode && entry.name === 'reactor-guard' && typeof arg === 'function' && typeof arg.__promising === 'function') {
        arg = arg.__promising;
      }
      jsArgs[i] = arg;
    }
    const syncBackMutables = () => {
      if (!hasMutables || memo === undefined) return;
      for (const [, jv] of memo) {
        if (jv && typeof jv === 'object') {
          if (jv.$rawArray === true && typeof jv.__wasmPtr === 'number') {
            jsToWasm(jv);
          } else if (jv.$ref === true && typeof jv.__wasmPtr === 'number') {
            jsToWasm(jv);
          }
        }
      }
    };
    try {
      let res: any;
      if (argc === 0) res = entry.fn();
      else if (argc === 1) res = entry.fn(jsArgs[0]);
      else if (argc === 2) res = entry.fn(jsArgs[0], jsArgs[1]);
      else if (argc === 3) res = entry.fn(jsArgs[0], jsArgs[1], jsArgs[2]);
      else if (argc === 4) res = entry.fn(jsArgs[0], jsArgs[1], jsArgs[2], jsArgs[3]);
      else res = entry.fn(...jsArgs);
      if (isPromiseLike(res)) {
        if (!asyncMode) {
          raiseInWasm('host-io', `Async JS FFI call '${entry.name}' requires async WASM runner`);
        }
        return res.then(
          (resolved) => {
            syncBackMutables();
            return asS64(jsToWasm(resolved));
          },
          handleJsError
        );
      }
      syncBackMutables();
      return asS64(jsToWasm(res));
    } catch (e) {
      return handleJsError(e);
    }
  };

  const SuspendingCtor = asyncMode && typeof (WebAssembly as any).Suspending === 'function' ? (WebAssembly as any).Suspending : null;

  const imports = {
    host: {
      sin: Math.sin,
      cos: Math.cos,
      tan: Math.tan,
      asin: Math.asin,
      acos: Math.acos,
      atan: Math.atan,
      atan2: Math.atan2,
      exp: Math.exp,
      log: Math.log,
      pow: Math.pow,
      random_int: (maxExcl: number) => Math.floor(Math.random() * Math.max(1, maxExcl)) | 0,
      write: (fd: number, ptr: number, len: number) => {
        const s = readUtf8(ptr >>> 0, len >>> 0);
        if (fd === 2) stderrChunks.push(s);
        else stdoutChunks.push(s);
      },
      str_case: (isUpper: number, ptr: number, len: number) => {
        const s = readUtf8(ptr >>> 0, len >>> 0);
        const mapped = isUpper ? s.toUpperCase() : s.toLowerCase();
        return asS64(allocWasmStr(mapped));
      },
      sys_op: SuspendingCtor ? new SuspendingCtor(sysOpImpl) : sysOpImpl,
      ffi_call: ffiCallImpl,
      ffi_call_async: SuspendingCtor ? new SuspendingCtor(ffiCallImpl) : ffiCallImpl,
      gc_mark_host: (id: number) => {
        hostHandleMarks.add(id >>> 0);
      },
      gc_sweep_host: () => {
        for (let id = 1; id < hostHandles.length; id++) {
          if (hostHandles[id] !== undefined && !hostHandleMarks.has(id)) {
            hostHandles[id] = undefined;
            freeHostIds.push(id);
          }
        }
        hostHandleMarks.clear();
      },
    },
  };

  const bindInstance = (inst: any) => {
    exportsRef = inst.exports;
    memRef = inst.exports.memory;
  };

  const formatCaughtTopLevel = (err: any): { readonly exitCode: number } => {
    if (
      typeof WebAssembly !== 'undefined' &&
      (WebAssembly as any).Exception &&
      err instanceof (WebAssembly as any).Exception &&
      exportsRef &&
      exportsRef.__pyret_exn &&
      err.is(exportsRef.__pyret_exn)
    ) {
      const exnVal = err.getArg(exportsRef.__pyret_exn, 0) as bigint;
      if (runOpts?.canonicalJson) {
        const exnPtr = Number(asU64(exnVal) & 0xffffffffn) >>> 0;
        const tagPtr = getDV().getUint32(exnPtr + 16, true);
        const errTag = readCStr(tagPtr) || 'user-raise';
        stdoutChunks.push(JSON.stringify({ status: 'dyn-err', err: errTag }) + '\n');
        return { exitCode: 0 };
      }
      const scratchPtr = exportsRef.sp_scratch_argv(2) >>> 0;
      const strVal = asU64(exportsRef.sp_exn_format_uncaught(asS64(exnVal), scratchPtr, scratchPtr + 4));
      const dv = getDV();
      const exitCode = dv.getInt32(scratchPtr, true);
      const isQuiet = dv.getInt32(scratchPtr + 4, true) !== 0;
      if (!isQuiet) {
        const sPtr = Number(strVal & 0xffffffffn) >>> 0;
        const sLen = dv.getUint32(sPtr + 16, true);
        const msg = readUtf8(sPtr + 36, sLen);
        if (msg.length > 0) {
          stderrChunks.push(msg.endsWith('\n') ? msg : msg + '\n');
        }
      }
      return { exitCode: exitCode !== 0 ? exitCode : 1 };
    }
    const msg = err && err.stack ? String(err.stack) : String(err);
    stderrChunks.push(msg.endsWith('\n') ? msg : msg + '\n');
    return { exitCode: 1 };
  };

  return {
    imports,
    bindInstance,
    formatCaughtTopLevel,
    getStdout: () => stdoutChunks.join(''),
    getStderr: () => stderrChunks.join(''),
  };
}

export function runCompiledWasmSync(artifact: CompiledWasmArtifact, opts?: WasmRunOptions): WasmRunResult {
  const tInst0 = Date.now();
  const env = createWasmHostEnvironment(artifact, opts, false);
  const mod = new WebAssembly.Module(artifact.wasmBytes);
  const inst = new WebAssembly.Instance(mod, env.imports as any);
  env.bindInstance(inst);
  const instantiateMs = Date.now() - tInst0;

  const tExec0 = Date.now();
  let exitCode = 0;
  try {
    const runFn = inst.exports.sp_program_run as (canon: number) => number;
    exitCode = runFn(opts?.canonicalJson ? 1 : 0) | 0;
  } catch (e) {
    exitCode = env.formatCaughtTopLevel(e).exitCode;
  }
  const execMs = Date.now() - tExec0;

  return {
    exitCode,
    stdout: env.getStdout(),
    stderr: env.getStderr(),
    compileMs: 0,
    codegenMs: artifact.codegenMs,
    instantiateMs,
    execMs,
    wasmBytesLen: artifact.wasmBytes.length,
  };
}

export async function runCompiledWasmAsync(artifact: CompiledWasmArtifact, opts?: WasmRunOptions): Promise<WasmRunResult> {
  const tInst0 = Date.now();
  const env = createWasmHostEnvironment(artifact, opts, true);
  const { instance: inst } = await WebAssembly.instantiate(artifact.wasmBytes, env.imports as any);
  env.bindInstance(inst);
  const instantiateMs = Date.now() - tInst0;

  const tExec0 = Date.now();
  let exitCode = 0;
  try {
    const rawRun = inst.exports.sp_program_run as (canon: number) => number;
    const promisingFn =
      typeof (WebAssembly as any).promising === 'function'
        ? ((WebAssembly as any).promising(rawRun) as (canon: number) => Promise<number>)
        : async (c: number) => rawRun(c);
    exitCode = (await promisingFn(opts?.canonicalJson ? 1 : 0)) | 0;
  } catch (e) {
    exitCode = env.formatCaughtTopLevel(e).exitCode;
  }
  const execMs = Date.now() - tExec0;

  return {
    exitCode,
    stdout: env.getStdout(),
    stderr: env.getStderr(),
    compileMs: 0,
    codegenMs: artifact.codegenMs,
    instantiateMs,
    execMs,
    wasmBytesLen: artifact.wasmBytes.length,
  };
}

export function runWasmFromDAGSync(dag: CoreModuleDAG, opts?: WasmRunOptions): WasmRunResult {
  const art = compileDAGToWasm(dag, opts);
  return runCompiledWasmSync(art, opts);
}

export async function runWasmFromDAGAsync(dag: CoreModuleDAG, opts?: WasmRunOptions): Promise<WasmRunResult> {
  const art = compileDAGToWasm(dag, opts);
  return runCompiledWasmAsync(art, opts);
}

export function buildWasmFromSource(
  src: string,
  opts?: CompileStaticOptions & WasmCodegenOptions
): { readonly compileResult: CompileStaticResult; readonly artifact: CompiledWasmArtifact; readonly compileMs: number } {
  const t0 = Date.now();
  const compileResult = compileStatic(src, opts);
  const compileMs = Date.now() - t0;
  const artifact = compileDAGToWasm(compileResult.dag, opts);
  return { compileResult, artifact, compileMs };
}

export async function buildWasmFromFile(
  filePath: string,
  opts?: CompileStaticOptions & WasmCodegenOptions
): Promise<{ readonly compileResult: CompileStaticResult; readonly artifact: CompiledWasmArtifact; readonly compileMs: number }> {
  const t0 = Date.now();
  const compileResult = await compileStaticFile(filePath, opts);
  const compileMs = Date.now() - t0;
  const artifact = compileDAGToWasm(compileResult.dag, opts);
  return { compileResult, artifact, compileMs };
}

export function runWasmSourceSync(src: string, opts?: CompileStaticOptions & WasmRunOptions): WasmRunResult {
  const { artifact, compileMs } = buildWasmFromSource(src, opts);
  const res = runCompiledWasmSync(artifact, opts);
  return { ...res, compileMs };
}

export async function runWasmFileAsync(filePath: string, opts?: CompileStaticOptions & WasmRunOptions): Promise<WasmRunResult> {
  const pathMod = require('path');
  const abs = pathMod.resolve(filePath);
  const { artifact, compileMs } = await buildWasmFromFile(abs, opts);
  const mergedOpts: WasmRunOptions = {
    baseDir: pathMod.dirname(abs),
    cliArgs: opts?.cliArgs ?? [abs],
    ...opts,
  };
  const res = await runCompiledWasmAsync(artifact, mergedOpts);
  return { ...res, compileMs };
}
