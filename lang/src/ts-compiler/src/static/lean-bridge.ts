import { CanonicalOutcome, CanonicalValue, CoreProgram } from './ir';
import {
  bitsToFloat,
  decodeCheckResponse,
  decodeEvalResponse,
  encodeCheckRequest,
  encodeEvalRequest,
} from './wire';

export interface WasmCheckerInstance {
  _sp_call(ptr: number): number;
  _malloc(size: number): number;
  _free(ptr: number): void;
  lengthBytesUTF8(str: string): number;
  stringToUTF8(str: string, outPtr: number, maxBytesToWrite: number): void;
  UTF8ToString(ptr: number): string;
}

let cachedWasmPromise: Promise<WasmCheckerInstance> | undefined = undefined;
let cachedWasmInstance: WasmCheckerInstance | undefined = undefined;

export function setLeanWasmInstance(mod: WasmCheckerInstance): void {
  cachedWasmInstance = mod;
  cachedWasmPromise = Promise.resolve(mod);
}

export function getLoadedLeanWasm(): WasmCheckerInstance | undefined {
  return cachedWasmInstance;
}

function findNodeArtifact(relSegments: string[]): string | undefined {
  if (typeof process === 'undefined' || !process.versions || !process.versions.node) {
    return undefined;
  }
  const fsMod = require('fs');
  const pathMod = require('path');
  const bases = [
    pathMod.join(__dirname, '..', '..', '..'),
    pathMod.join(__dirname, '..', '..', '..', '..'),
  ];
  for (const b of bases) {
    const candidate = pathMod.join(b, ...relSegments);
    if (fsMod.existsSync(candidate)) return candidate;
  }
  return undefined;
}

export async function initLeanWasm(wasmFactoryOrOptions?: any): Promise<WasmCheckerInstance> {
  if (cachedWasmInstance) return cachedWasmInstance;
  if (cachedWasmPromise && !wasmFactoryOrOptions) return cachedWasmPromise;

  const loadPromise = (async (): Promise<WasmCheckerInstance> => {
    let factory = wasmFactoryOrOptions;
    const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
    if (!factory && g && typeof g.createStaticPyretChecker === 'function') {
      factory = g.createStaticPyretChecker;
    }
    if (!factory) {
      const checkerJsPath = findNodeArtifact(['formal', 'wasm', 'dist', 'checker.js']);
      if (!checkerJsPath) {
        throw new Error('Could not locate checker.js for Lean WASM initialization');
      }
      factory = require(checkerJsPath);
    }
    const inst: WasmCheckerInstance = typeof factory === 'function' ? await factory() : await factory;
    cachedWasmInstance = inst;
    return inst;
  })();

  cachedWasmPromise = loadPromise;
  return loadPromise;
}

export function callLeanWasmRaw(rawReq: string, inst?: WasmCheckerInstance): string {
  const mod = inst ?? cachedWasmInstance;
  if (!mod) {
    throw new Error('Lean WASM checker is not initialized; call await initLeanWasm() first');
  }
  const byteLen = mod.lengthBytesUTF8(rawReq) + 1;
  const inPtr = mod._malloc(byteLen);
  let outPtr = 0;
  try {
    mod.stringToUTF8(rawReq, inPtr, byteLen);
    outPtr = mod._sp_call(inPtr);
    return mod.UTF8ToString(outPtr);
  } finally {
    mod._free(inPtr);
    if (outPtr !== 0) {
      mod._free(outPtr);
    }
  }
}

export function checkProgramWasm(prog: CoreProgram, inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  const raw = callLeanWasmRaw(encodeCheckRequest(prog), inst);
  return decodeCheckResponse(raw);
}

export function evalProgramWasm(
  prog: CoreProgram,
  fuel: number = 200000,
  inst?: WasmCheckerInstance
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  const raw = callLeanWasmRaw(encodeEvalRequest(prog, fuel), inst);
  return decodeEvalResponse(raw);
}

export function callSpCliRaw(rawReq: string): string {
  const cliPath = findNodeArtifact(['formal', '.lake', 'build', 'bin', 'sp-cli']);
  if (!cliPath) {
    throw new Error('Could not locate sp-cli binary in lang/formal/.lake/build/bin/sp-cli');
  }
  const cp = require('child_process');
  const res = cp.spawnSync(cliPath, [], {
    input: rawReq,
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`sp-cli exited with status ${res.status}: ${res.stderr}`);
  }
  return String(res.stdout).trim();
}

export function checkProgramCli(prog: CoreProgram): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callSpCliRaw(encodeCheckRequest(prog)));
}

export function evalProgramCli(
  prog: CoreProgram,
  fuel: number = 200000
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  return decodeEvalResponse(callSpCliRaw(encodeEvalRequest(prog, fuel)));
}

export function outcomesMatch(a: CanonicalOutcome, b: CanonicalOutcome): boolean {
  if (a.status !== b.status) return false;
  if (a.status === 'dyn-err' && b.status === 'dyn-err') {
    return a.err === b.err;
  }
  if (a.status === 'val' && b.status === 'val') {
    return canonicalValuesMatch(a.value, b.value);
  }
  return false;
}

export function canonicalValuesMatch(va: CanonicalValue, vb: CanonicalValue): boolean {
  if (va.kind !== vb.kind) return false;
  switch (va.kind) {
    case 'nothing':
    case 'fun':
    case 'meth':
    case 'ref':
    case 'cycle':
      return true;
    case 'raw-array': {
      const ab = vb as typeof va;
      if (va.elems.length !== ab.elems.length) return false;
      for (let i = 0; i < va.elems.length; i++) {
        if (!canonicalValuesMatch(va.elems[i], ab.elems[i])) return false;
      }
      return true;
    }
    case 'bool':
      return va.val === (vb as typeof va).val;
    case 'str':
      return va.val === (vb as typeof va).val;
    case 'num': {
      const nb = (vb as typeof va).val;
      if (va.val.tag !== nb.tag) return false;
      if (va.val.tag === 'exact' && nb.tag === 'exact') {
        return va.val.num === nb.num && va.val.den === nb.den;
      }
      if (va.val.tag === 'rough' && nb.tag === 'rough') {
        if (va.val.bits === nb.bits) return true;
        const fa = bitsToFloat(va.val.bits);
        const fb = bitsToFloat(nb.bits);
        if (fa === 0 && fb === 0) return Object.is(fa, fb);
        const scale = Math.max(1, Math.abs(fa), Math.abs(fb));
        return Math.abs(fa - fb) <= 4 * Number.EPSILON * scale;
      }
      return false;
    }
    case 'tuple': {
      const tb = vb as typeof va;
      if (va.elems.length !== tb.elems.length) return false;
      for (let i = 0; i < va.elems.length; i++) {
        if (!canonicalValuesMatch(va.elems[i], tb.elems[i])) return false;
      }
      return true;
    }
    case 'record': {
      const rb = vb as typeof va;
      if (va.fields.length !== rb.fields.length) return false;
      const sa = [...va.fields].sort((x, y) => (x.name < y.name ? -1 : x.name > y.name ? 1 : 0));
      const sb = [...rb.fields].sort((x, y) => (x.name < y.name ? -1 : x.name > y.name ? 1 : 0));
      for (let i = 0; i < sa.length; i++) {
        if (sa[i].name !== sb[i].name) return false;
        if (!canonicalValuesMatch(sa[i].val, sb[i].val)) return false;
      }
      return true;
    }
    case 'row': {
      const rb = vb as typeof va;
      if (va.fields.length !== rb.fields.length) return false;
      for (let i = 0; i < va.fields.length; i++) {
        if (va.fields[i].name !== rb.fields[i].name) return false;
        if (!canonicalValuesMatch(va.fields[i].val, rb.fields[i].val)) return false;
      }
      return true;
    }
    case 'table': {
      const tb = vb as typeof va;
      if (va.cols.length !== tb.cols.length || va.rows.length !== tb.rows.length) return false;
      for (let i = 0; i < va.cols.length; i++) {
        if (va.cols[i] !== tb.cols[i]) return false;
      }
      for (let r = 0; r < va.rows.length; r++) {
        const ra = va.rows[r];
        const rb = tb.rows[r];
        if (ra.length !== rb.length) return false;
        for (let c = 0; c < ra.length; c++) {
          if (!canonicalValuesMatch(ra[c], rb[c])) return false;
        }
      }
      return true;
    }
    case 'adt': {
      const ab = vb as typeof va;
      if (va.adtId !== ab.adtId || va.varIdx !== ab.varIdx || va.fields.length !== ab.fields.length) return false;
      for (let i = 0; i < va.fields.length; i++) {
        if (!canonicalValuesMatch(va.fields[i], ab.fields[i])) return false;
      }
      return true;
    }
  }
}
