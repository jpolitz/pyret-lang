'use strict';

const fs = require('fs');
const path = require('path');
const cp = require('child_process');
const assert = require('assert');

const STATIC_DIR = __dirname;
const OUT_DIR = path.resolve(STATIC_DIR, '..', '..', '..', 'build', 'wasm-rt');
const OUT_WASM = path.join(OUT_DIR, 'pyret_wasm_rt.wasm');

function findClang() {
  if (process.env.CLANG && fs.existsSync(process.env.CLANG)) {
    return process.env.CLANG;
  }
  const emsdkClang = '/home/exedev/.cache/emsdk/upstream/bin/clang';
  if (fs.existsSync(emsdkClang)) {
    return emsdkClang;
  }
  return 'clang';
}

function buildRuntimeWasm() {
  fs.mkdirSync(OUT_DIR, { recursive: true });
  const clang = findClang();
  const srcs = [
    path.join(STATIC_DIR, 'pyret_wasm_num.c'),
    path.join(STATIC_DIR, 'pyret_wasm_rt.c'),
    path.join(STATIC_DIR, 'pyret_wasm_strdict.c'),
  ];
  const args = [
    '--target=wasm32',
    '-std=c11',
    '-O3',
    '-nostdlib',
    '-mbulk-memory',
    '-mtail-call',
    '-Wall',
    '-Wextra',
    '-Werror',
    '-Wno-unused-parameter',
    '-Wl,--no-entry',
    '-Wl,--export-dynamic',
    '-Wl,--export-table',
    '-Wl,--growable-table',
    '-Wl,--export=__heap_base',
    '-Wl,--initial-memory=2097152',
    ...srcs,
    '-o',
    OUT_WASM,
  ];
  cp.execFileSync(clang, args, { stdio: 'inherit' });
  return new Uint8Array(fs.readFileSync(OUT_WASM));
}

const SP_NAN_LIMIT = 0xfff8000000000000n;
const SP_TAG_FIX_BASE = 0xfff8000000000000n;
const SP_TAG_IMM_BASE = 0xfff9000000000000n;
const SP_TAG_PTR_BASE = 0xfffa000000000000n;
const SP_TAG_HST_BASE = 0xfffb000000000000n;

const SP_NOTHING = SP_TAG_IMM_BASE | 0n;
const SP_FALSE = SP_TAG_IMM_BASE | 1n;
const SP_TRUE = SP_TAG_IMM_BASE | 2n;
const SP_UNINIT = SP_TAG_IMM_BASE | 3n;

const asU64 = (v) => BigInt.asUintN(64, v);
const asS64 = (v) => BigInt.asIntN(64, v);
const spFix = (n) => asS64(SP_TAG_FIX_BASE | BigInt(n >>> 0));
const unFix = (v) => Number(asU64(v) & 0xffffffffn) | 0;
const isFix = (v) => (asU64(v) >> 32n) === 0xfff80000n;
const isPtr = (v) => (asU64(v) >> 32n) === 0xfffa0000n;
const isRough = (v) => asU64(v) < SP_NAN_LIMIT;
const spHost = (id) => asS64(SP_TAG_HST_BASE | BigInt(id >>> 0));

function bitsToF64(v) {
  const buf = new ArrayBuffer(8);
  const dv = new DataView(buf);
  dv.setBigUint64(0, asU64(v), true);
  return dv.getFloat64(0, true);
}

function runSmokeTests(wasmBytes) {
  assert.strictEqual(WebAssembly.validate(wasmBytes), true, 'WebAssembly.validate failed');
  const mod = new WebAssembly.Module(wasmBytes);
  const modExports = WebAssembly.Module.exports(mod);
  const modImports = WebAssembly.Module.imports(mod);

  const enc = new TextEncoder();
  const dec = new TextDecoder('utf-8');

  let ex = null;
  let mem = null;
  const stdout = [];
  const stderr = [];
  const markedHostIds = [];
  let sweepCount = 0;

  const u8 = () => new Uint8Array(mem.buffer);
  const dv = () => new DataView(mem.buffer);

  const readUtf8 = (ptr, len) => (len === 0 ? '' : dec.decode(u8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0))));

  const readWasmStr = (val) => {
    const u = asU64(val);
    assert.strictEqual(isPtr(u), true, 'Expected string ptr');
    const ptr = Number(u & 0xffffffffn) >>> 0;
    assert.strictEqual(dv().getUint8(ptr), 3, 'Expected SP_TAG_STR');
    const len = dv().getUint32(ptr + 16, true);
    return readUtf8(ptr + 36, len);
  };

  let strOutBox = 0;

  const mkStr = (s) => {
    const b = enc.encode(s);
    const dst = ex.sp_str_alloc_uninit(b.length, strOutBox) >>> 0;
    if (b.length > 0) u8().set(b, dst);
    return asS64(dv().getBigUint64(strOutBox, true));
  };

  const mkCStr = (s) => {
    const sv = asU64(mkStr(s));
    return (Number(sv & 0xffffffffn) + 36) >>> 0;
  };

  const objTag = (v) => {
    assert.strictEqual(isPtr(v), true);
    return dv().getUint8(Number(asU64(v) & 0xffffffffn) >>> 0);
  };

  const hostImports = {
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
      random_int: (m) => Math.floor(0.25 * Math.max(1, m)) | 0,
      write: (fd, ptr, len) => {
        const txt = readUtf8(ptr, len);
        if (fd === 2) stderr.push(txt);
        else stdout.push(txt);
      },
      str_case: (isUpper, ptr, len) => {
        const s = readUtf8(ptr, len);
        return mkStr(isUpper ? s.toUpperCase() : s.toLowerCase());
      },
      sys_op: (op, a, _b) => {
        if (op === 1) return spFix(1700000000);
        if (op === 14) {
          const p = readWasmStr(a);
          return mkStr(p.startsWith('/') ? p : '/work/' + p);
        }
        if (op === 15) {
          let lst = ex.sp_rt_list_empty();
          lst = ex.sp_rt_list_link(mkStr('--flag'), lst);
          lst = ex.sp_rt_list_link(mkStr('prog.arr'), lst);
          return lst;
        }
        if (op === 16) {
          return mkStr('col1,col2\n10,20\n');
        }
        return asS64(SP_NOTHING);
      },
      ffi_call: (slot, argc, argvPtr) => {
        if (slot === 7) {
          let sum = 0;
          for (let i = 0; i < argc; i++) {
            sum += unFix(dv().getBigInt64((argvPtr >>> 0) + i * 8, true));
          }
          return spFix(sum + 100);
        }
        return asS64(SP_NOTHING);
      },
      ffi_call_async: () => asS64(SP_NOTHING),
      gc_mark_host: (id) => {
        markedHostIds.push(id >>> 0);
      },
      gc_sweep_host: () => {
        sweepCount++;
      },
    },
  };

  const inst = new WebAssembly.Instance(mod, hostImports);
  ex = inst.exports;
  mem = ex.memory;

  const heapBase = ex.__heap_base.value >>> 0;
  const staticScratch = (heapBase + 15) & ~15;
  const adtsPtr = staticScratch;
  const listVarsPtr = staticScratch + 64;
  const optVarsPtr = staticScratch + 112;
  const eqVarsPtr = staticScratch + 160;
  const strPoolPtr = staticScratch + 240;
  strOutBox = staticScratch + 504;
  const rootsBase = (staticScratch + 512 + 15) & ~15;
  const numRoots = 16;
  const staticEnd = rootsBase + numRoots * 8;

  let strCursor = strPoolPtr;
  const putStaticCStr = (s) => {
    const b = enc.encode(s);
    const p = strCursor;
    u8().set(b, p);
    u8()[p + b.length] = 0;
    strCursor += b.length + 1;
    return p;
  };

  const writeVariant = (base, idx, name, isSing, nfields) => {
    const off = base + idx * 12;
    dv().setUint32(off, putStaticCStr(name), true);
    dv().setUint8(off + 4, isSing ? 1 : 0);
    dv().setInt32(off + 8, nfields, true);
  };

  const writeAdt = (idx, name, nvars, varsPtr) => {
    const off = adtsPtr + idx * 12;
    dv().setUint32(off, putStaticCStr(name), true);
    dv().setInt32(off + 4, nvars, true);
    dv().setUint32(off + 8, varsPtr, true);
  };

  writeVariant(listVarsPtr, 0, 'empty', true, 0);
  writeVariant(listVarsPtr, 1, 'link', false, 2);
  writeAdt(0, 'List', 2, listVarsPtr);

  writeVariant(optVarsPtr, 0, 'none', true, 0);
  writeVariant(optVarsPtr, 1, 'some', false, 1);
  writeAdt(1, 'Option', 2, optVarsPtr);

  writeVariant(eqVarsPtr, 0, 'Equal', true, 0);
  writeVariant(eqVarsPtr, 1, 'NotEqual', false, 3);
  writeVariant(eqVarsPtr, 2, 'Unknown', false, 3);
  writeAdt(2, 'EqualityResult', 3, eqVarsPtr);

  for (let i = 0; i < numRoots; i++) {
    dv().setBigUint64(rootsBase + i * 8, SP_UNINIT, true);
  }

  ex.sp_rt_init(staticEnd, 3, adtsPtr, numRoots, rootsBase);

  const numStr = (v) => readWasmStr(ex.sp_prim_num_to_string(v));
  let testsPassed = 0;
  const check = (cond, msg) => {
    assert.ok(cond, msg);
    testsPassed++;
  };

  {
    const a = spFix(12345);
    const b = spFix(-6789);
    check(unFix(ex.sp_num_add_slow(a, b)) === 5556, 'fixnum add');
    const maxFix = spFix(2147483647);
    const over = ex.sp_num_add_slow(maxFix, spFix(1));
    check(objTag(over) === 1, 'fixnum overflow promotes to bigint');
    check(numStr(over) === '2147483648', '2^31 decimal');
    const back = ex.sp_num_sub_slow(over, spFix(1));
    check(isFix(back) && unFix(back) === 2147483647, 'bigint demotes back to fixnum');
    check(asU64(ex.sp_prim_num_is_fixnum(over)) === SP_TRUE, '2^31 is JS 53-bit fixnum');
  }

  let big10_80 = 0n;
  {
    const s40 = '1' + '0'.repeat(40);
    const s80 = '1' + '0'.repeat(80);
    const n40 = ex.sp_exact_lit(mkCStr(s40), mkCStr('1'));
    check(objTag(n40) === 1, '10^40 is bigint');
    check(asU64(ex.sp_prim_num_is_fixnum(n40)) === SP_FALSE, '10^40 is not JS fixnum');
    const n80 = ex.sp_num_mul_slow(n40, n40);
    big10_80 = n80;
    check(numStr(n80) === s80, '10^40 * 10^40 == 10^80');

    const dividend = ex.sp_num_add_slow(n80, ex.sp_num_mul_slow(n40, spFix(7)));
    const quot = ex.sp_num_div(dividend, n40);
    check(numStr(quot) === '1' + '0'.repeat(39) + '7', 'Knuth multi-limb exact division');
    const rem = ex.sp_prim_num_modulo(ex.sp_num_add_slow(n80, spFix(1234567)), n40);
    check(isFix(rem) && unFix(rem) === 1234567, 'Knuth multi-limb modulo');

    const sq = ex.sp_prim_num_sqrt(n80);
    check(objTag(sq) === 1 && numStr(sq) === s40, 'exact sqrt(10^80) == 10^40');
    const sq2 = ex.sp_prim_num_sqrt(spFix(2));
    check(isRough(sq2) && Math.abs(bitsToF64(sq2) - Math.SQRT2) < 1e-15, 'sqrt(2) is Roughnum');
  }

  {
    const r1 = ex.sp_exact_lit(mkCStr('1'), mkCStr('3'));
    const r2 = ex.sp_exact_lit(mkCStr('1'), mkCStr('6'));
    const rSum = ex.sp_num_add_slow(r1, r2);
    check(objTag(rSum) === 2 && numStr(rSum) === '1/2', '1/3 + 1/6 == 1/2');
    const rInt = ex.sp_num_add_slow(rSum, rSum);
    check(isFix(rInt) && unFix(rInt) === 1, '1/2 + 1/2 canonicalizes to SP_FIX(1)');
    const rSq = ex.sp_prim_num_sqrt(ex.sp_exact_lit(mkCStr('9'), mkCStr('16')));
    check(objTag(rSq) === 2 && numStr(rSq) === '3/4', 'exact rational sqrt(9/16) == 3/4');
  }

  {
    const posZero = 0n;
    check(isRough(posZero) && bitsToF64(posZero) === 0, '0ULL is Roughnum +0.0');
    check(numStr(0n) === '~0', 'Burger-Dybvig +0.0');
    const negZero = ex.sp_rough_double(-0.0);
    check(numStr(negZero) === '~0', 'Burger-Dybvig -0.0');
    const r01 = ex.sp_rough_double(0.1);
    const r02 = ex.sp_rough_double(0.2);
    check(numStr(r01) === '~0.1', 'Burger-Dybvig 0.1');
    check(numStr(ex.sp_num_add_slow(r01, r02)) === '~0.30000000000000004', 'Burger-Dybvig 0.1 + 0.2');
    check(numStr(ex.sp_rough_double(1e21)) === '~1e+21', 'Burger-Dybvig 1e21');
    check(numStr(ex.sp_rough_double(1e-7)) === '~1e-7', 'Burger-Dybvig 1e-7');
    const exEighth = ex.sp_prim_num_exact(ex.sp_rough_double(0.125));
    check(numStr(exEighth) === '1/8', 'num-exact(~0.125) == 1/8');
    check(numStr(ex.sp_prim_num_exact(r01)) === '1/10', 'num-exact(~0.1) == 1/10');
    const sinZero = ex.sp_prim_num_sin(spFix(0));
    check(isFix(sinZero) && unFix(sinZero) === 0, 'exact sin(0) == 0');
    const sinOne = ex.sp_prim_num_sin(spFix(1));
    check(isRough(sinOne) && Math.abs(bitsToF64(sinOne) - Math.sin(1)) < 1e-15, 'host sin(1)');
  }

  {
    const s = mkStr('a\u{1F600}b');
    check(unFix(ex.sp_prim_str_length(s)) === 4, 'UTF-16 code-unit length of a😀b is 4');
    check(readWasmStr(ex.sp_prim_str_substring(s, spFix(1), spFix(3))) === '\u{1F600}', 'UTF-16 substring astral');
    check(readWasmStr(ex.sp_prim_str_to_upper(mkStr('hello!'))) === 'HELLO!', 'ASCII str-to-upper in C');
    check(readWasmStr(ex.sp_prim_str_to_upper(mkStr('stra\u00dfe'))) === 'STRASSE', 'Unicode str-to-upper via host');
    check(readWasmStr(ex.sp_prim_str_replace(mkStr('foo-bar-foo'), mkStr('foo'), mkStr('baz'))) === 'baz-bar-baz', 'str-replace');
    const spl = ex.sp_prim_str_split(mkStr('x,y,z'), mkStr(','), asS64(SP_TRUE));
    const arrSpl = ex.sp_raw_array_from_list(spl);
    check(unFix(ex.sp_raw_array_len(arrSpl)) === 3, 'str-split count');
    check(readWasmStr(ex.sp_raw_array_get(arrSpl, spFix(1))) === 'y', 'str-split elem 1');
    check(readWasmStr(ex.sp_prim_to_repr(mkStr('hi\n"q"'))) === '"hi\\n\\"q\\""', 'str to-repr');
  }

  let liveTbl = 0n;
  {
    const fbuf = ex.sp_scratch_argv(4) >>> 0;
    const xNm = mkCStr('x');
    const yNm = mkCStr('y');
    dv().setUint32(fbuf, xNm, true);
    dv().setBigInt64(fbuf + 8, spFix(10), true);
    dv().setUint32(fbuf + 16, yNm, true);
    dv().setBigInt64(fbuf + 24, spFix(20), true);
    const rec = ex.sp_mk_record(2, fbuf);
    check(unFix(ex.sp_get_field(rec, yNm)) === 20, 'record field lookup');

    const ubuf = ex.sp_scratch_argv(4) >>> 0;
    const zNm = mkCStr('z');
    dv().setUint32(ubuf, yNm, true);
    dv().setBigInt64(ubuf + 8, spFix(99), true);
    dv().setUint32(ubuf + 16, zNm, true);
    dv().setBigInt64(ubuf + 24, spFix(30), true);
    const rec2 = ex.sp_rec_extend(rec, 2, ubuf, 0, 0);
    check(unFix(ex.sp_get_field(rec2, xNm)) === 10 && unFix(ex.sp_get_field(rec2, yNm)) === 99 && unFix(ex.sp_get_field(rec2, zNm)) === 30, 'rec-extend');

    const tbuf = ex.sp_scratch_argv(8) >>> 0;
    const cName = mkCStr('name');
    const cScore = mkCStr('score');
    dv().setUint32(tbuf, cName, true);
    dv().setUint32(tbuf + 4, cScore, true);
    const cellsPtr = tbuf + 8;
    dv().setBigInt64(cellsPtr, asS64(mkStr('Alice')), true);
    dv().setBigInt64(cellsPtr + 8, spFix(95), true);
    dv().setBigInt64(cellsPtr + 16, asS64(mkStr('Bob')), true);
    dv().setBigInt64(cellsPtr + 24, spFix(88), true);
    const tbl = ex.sp_mk_table(2, tbuf, 2, cellsPtr);
    const rowPtr = ex.sp_scratch_argv(4) >>> 0;
    dv().setUint32(rowPtr, cName, true);
    dv().setBigInt64(rowPtr + 8, asS64(mkStr('Cara')), true);
    dv().setUint32(rowPtr + 16, cScore, true);
    dv().setBigInt64(rowPtr + 24, spFix(91), true);
    const row3 = ex.sp_mk_row(2, rowPtr);
    const tbl2 = ex.sp_table_add_row(tbl, row3);
    liveTbl = tbl2;
    check(unFix(ex.sp_table_len(tbl2)) === 3, 'table add-row len');
    check(unFix(ex.sp_table_cell(tbl2, spFix(2), mkStr('score'))) === 91, 'table cell lookup');

    const hostFn = ex.sp_ffi_host_closure(7, 3, mkCStr('add3_plus_100'));
    check(unFix(ex.sp_call3(hostFn, spFix(1), spFix(2), spFix(3))) === 106, 'sp_ffi_host_closure call3');

    const abuf = ex.sp_scratch_argv(4) >>> 0;
    dv().setBigInt64(abuf, spFix(40), true);
    dv().setBigInt64(abuf + 8, spFix(-5), true);
    dv().setBigInt64(abuf + 16, ex.sp_exact_lit(mkCStr('1'), mkCStr('2')), true);
    dv().setBigInt64(abuf + 24, spFix(12), true);
    const rawArr = ex.sp_mk_raw_array(4, abuf);
    const sorted = ex.sp_raw_array_sort_nums(rawArr, asS64(SP_TRUE));
    check(unFix(ex.sp_raw_array_get(sorted, spFix(0))) === -5 && unFix(ex.sp_raw_array_get(sorted, spFix(3))) === 40, 'raw-array-sort-nums');
  }

  {
    const r1 = ex.sp_alloc_ref(spFix(5));
    const r2 = ex.sp_alloc_ref(spFix(5));
    check(asU64(ex.sp_prim_equal_always(r1, r2)) === SP_FALSE, 'equal-always distinct refs is false');
    check(asU64(ex.sp_prim_equal_now(r1, r2)) === SP_TRUE, 'equal-now distinct refs with equal vals is true');
    check(asU64(ex.sp_prim_roughly_equal(ex.sp_rough_double(1.0), ex.sp_rough_double(1.0000001))) === SP_TRUE, 'roughly-equal on close Roughnums is true');
    check(asU64(ex.sp_prim_within3(ex.sp_rough_double(0.01), ex.sp_rough_double(10.0), ex.sp_rough_double(10.05))) === SP_TRUE, 'within3 tolerance true');

    const h1 = spHost(42);
    const h2 = spHost(42);
    const h3 = spHost(99);
    check(asU64(ex.sp_prim_equal_always(h1, h2)) === SP_TRUE, 'host handle equal to itself');
    check(asU64(ex.sp_prim_equal_always(h1, h3)) === SP_FALSE, 'distinct host handles unequal');
    check(readWasmStr(ex.sp_prim_to_string(h1)) === '<opaque>', 'host handle to-string is <opaque>');
  }

  let liveImmDict = 0n;
  let liveMutDict = 0n;
  {
    const immEmpty = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-empty'));
    const immSet = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-set'));
    const immGetValue = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-get-value'));
    const immHasKey = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-has-key'));
    const immCount = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-count'));
    const immRemove = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-remove'));
    const immToMut = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-to-mut'));
    const mutSet = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-set'));
    const mutGetValue = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-get-value'));
    const mutCount = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-count'));
    const mutRemove = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-remove'));

    let d = ex.sp_call0(immEmpty);
    for (let i = 0; i < 150; i++) {
      d = ex.sp_call3(immSet, d, mkStr('key_' + i), spFix(i * 3));
    }
    check(unFix(ex.sp_call1(immCount, d)) === 150, 'HAMT imm-count 150');
    check(unFix(ex.sp_call2(immGetValue, d, mkStr('key_149'))) === 447, 'HAMT imm-get-value');
    d = ex.sp_call2(immRemove, d, mkStr('key_50'));
    check(unFix(ex.sp_call1(immCount, d)) === 149, 'HAMT imm-remove count');
    check(asU64(ex.sp_call2(immHasKey, d, mkStr('key_50'))) === SP_FALSE, 'HAMT imm-remove key absent');
    liveImmDict = d;

    const md = ex.sp_call1(immToMut, d);
    ex.sp_call3(mutSet, md, mkStr('extra'), spFix(777));
    ex.sp_call2(mutRemove, md, mkStr('key_0'));
    check(unFix(ex.sp_call1(mutCount, md)) === 149, 'MutDict count after set+remove');
    check(unFix(ex.sp_call2(mutGetValue, md, mkStr('extra'))) === 777, 'MutDict get-value');
    liveMutDict = md;
    const immMergeImm = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-merge-imm'));
    const immSameKeys = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-same-keys'));
    const mutClone = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-clone'));
    const mutToImm = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-to-imm'));
    const mdClone = ex.sp_call1(mutClone, md);
    const backImm = ex.sp_call1(mutToImm, mdClone);
    const mergedImm = ex.sp_call2(immMergeImm, d, backImm);
    check(unFix(ex.sp_call1(immCount, mergedImm)) === 150, 'HAMT merge + mut-clone + mut-to-imm');
    check(asU64(ex.sp_call2(immSameKeys, backImm, backImm)) === SP_TRUE, 'HAMT imm-same-keys');
  }

  {
    check(readWasmStr(ex.sp_prim_path_join(mkStr('/a/b/../c'), mkStr('./d.arr'))) === '/a/c/d.arr', 'path-join & normalize');
    check(readWasmStr(ex.sp_prim_path_basename(mkStr('/a/c/d.arr'), mkStr('.arr'))) === 'd', 'path-basename');
    check(readWasmStr(ex.sp_prim_path_extname(mkStr('/a/c/d.arr'))) === '.arr', 'path-extname');
    check(readWasmStr(ex.sp_prim_path_resolve(mkStr('foo.arr'))) === '/work/foo.arr', 'path-resolve via host');
    const cliArr = ex.sp_prim_sys_get_cli_args();
    check(unFix(ex.sp_raw_array_len(cliArr)) === 2 && readWasmStr(ex.sp_raw_array_get(cliArr, spFix(0))) === 'prog.arr', 'sys-get-cli-args');
  }

  {
    const parseCsv = ex.sp_wasm_builtin_ffi(2, mkCStr('parse-string'));
    const readOpts = ex.sp_wasm_builtin_ffi(2, mkCStr('read-options'));
    const fetchUrl = ex.sp_wasm_builtin_ffi(2, mkCStr('fetch-url'));

    const csvText = mkStr('name,note,val\n"Alice ""A""", "hello,\nworld" , 42 \nBob,plain,99\n');
    const obuf = ex.sp_scratch_argv(2) >>> 0;
    dv().setUint32(obuf, mkCStr('trim'), true);
    dv().setBigUint64(obuf + 8, SP_TRUE, true);
    const optsRec = ex.sp_mk_record(1, obuf);

    const rowsArr = ex.sp_call2(parseCsv, csvText, optsRec);
    check(unFix(ex.sp_raw_array_len(rowsArr)) === 3, 'csv-lib parse-string 3 rows');
    const r1 = ex.sp_raw_array_get(rowsArr, spFix(1));
    check(readWasmStr(ex.sp_raw_array_get(r1, spFix(0))) === 'Alice "A"', 'csv escaped quotes');
    check(readWasmStr(ex.sp_raw_array_get(r1, spFix(1))) === 'hello,\nworld', 'csv embedded comma & newline');
    check(readWasmStr(ex.sp_raw_array_get(r1, spFix(2))) === '42', 'csv trimmed field');

    const roTup = ex.sp_call1(readOpts, asS64(SP_NOTHING));
    check(objTag(roTup) === 7, 'csv-lib read-options returns tuple');
    check(readWasmStr(ex.sp_call1(fetchUrl, mkStr('data.csv'))) === 'col1,col2\n10,20\n', 'csv-lib fetch-url host sys_op');
  }

  {
    dv().setBigInt64(rootsBase + 0 * 8, big10_80, true);
    dv().setBigInt64(rootsBase + 1 * 8, liveTbl, true);
    dv().setBigInt64(rootsBase + 2 * 8, liveImmDict, true);
    dv().setBigInt64(rootsBase + 3 * 8, liveMutDict, true);
    dv().setBigInt64(rootsBase + 4 * 8, spHost(42), true);

    const chunk = 'x'.repeat(32700);
    for (let i = 0; i < 2500; i++) {
      mkStr(chunk + i);
      mkStr('tiny_' + i);
      ex.sp_exact_lit(mkCStr('123456789012345678901234567890'), mkCStr('7'));
      if ((i & 31) === 31) {
        ex.sp_gc_safepoint(asS64(SP_NOTHING));
      }
    }
    ex.sp_gc_safepoint(asS64(SP_NOTHING));

    check(sweepCount >= 2, 'sp_gc_safepoint triggered multiple mark-sweep GC cycles');
    check(markedHostIds.includes(42) && !markedHostIds.includes(99), 'GC marked live host handle 42 and not 99');
    check(mem.buffer.byteLength <= 64 * 1024 * 1024, 'GC free-lists bounded WASM linear memory');

    check(numStr(big10_80) === '1' + '0'.repeat(80), 'live bigint survived GC');
    check(unFix(ex.sp_table_cell(liveTbl, spFix(2), mkStr('score'))) === 91, 'live table survived GC');
    const immGetValue = ex.sp_wasm_builtin_ffi(1, mkCStr('imm-get-value'));
    const mutGetValue = ex.sp_wasm_builtin_ffi(1, mkCStr('mut-get-value'));
    check(unFix(ex.sp_call2(immGetValue, liveImmDict, mkStr('key_100'))) === 300, 'live HAMT ImmDict survived GC');
    check(unFix(ex.sp_call2(mutGetValue, liveMutDict, mkStr('extra'))) === 777, 'live MutDict survived GC');
  }

  {
    stdout.length = 0;
    ex.sp_rt_set_canonical_mode(1);
    const rc = ex.sp_rt_finish(ex.sp_exact_lit(mkCStr('7'), mkCStr('3')));
    ex.sp_rt_set_canonical_mode(0);
    const outJson = JSON.parse(stdout.join('').trim());
    check(rc === 0 && outJson.status === 'val' && outJson.value.val.num === '7' && outJson.value.val.den === '3', 'canonical JSON output');
  }

  return {
    wasmSize: wasmBytes.length,
    importCount: modImports.length,
    exportCount: modExports.length,
    funcExportCount: modExports.filter((e) => e.kind === 'function').length,
    testsPassed,
    gcSweeps: sweepCount,
    finalMemoryMB: +(mem.buffer.byteLength / (1024 * 1024)).toFixed(2),
  };
}

if (require.main === module) {
  const bytes = buildRuntimeWasm();
  if (!process.argv.includes('--no-test')) {
    const res = runSmokeTests(bytes);
    console.log(
      `Built ${OUT_WASM} (${res.wasmSize} bytes, ${res.exportCount} exports / ${res.funcExportCount} functions, ${res.importCount} host imports) — ${res.testsPassed}/${res.testsPassed} smoke checks passed (GC sweeps: ${res.gcSweeps}, heap: ${res.finalMemoryMB} MB).`
    );
  }
}

module.exports = { buildRuntimeWasm, runSmokeTests, OUT_WASM };
