import {
  AdtDecl,
  CanonicalOutcome,
  CanonicalValue,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  RefineDecl,
  Ty,
} from './ir';
import {
  WirePathHint,
  WireVcGenOutput,
  bitsToFloat,
  decodeCheckResponse,
  decodeEvalResponse,
  decodeRegisterModuleResponse,
  decodeVcGenResponse,
  encodeCheckDagRequest,
  encodeCheckLeafRequest,
  encodeCheckRequest,
  encodeEvalDagRequest,
  encodeEvalLeafRequest,
  encodeEvalRequest,
  encodeGenVcsDagRequest,
  encodeGenVcsLeafRequest,
  encodeRegisterModuleRequest,
  encodeRegisterModuleSigRequest,
  encodeResetModulesRequest,
  encodeTruncateModulesRequest,
  encodeVcRegisterDepRequest,
  encodeVcResetDepsRequest,
  encodeVcTruncateDepsRequest,
} from './wire';

export interface WasmCheckerInstance {
  _sp_call(ptr: number): number;
  _malloc(size: number): number;
  _free(ptr: number): void;
  lengthBytesUTF8(str: string): number;
  stringToUTF8(str: string, outPtr: number, maxBytesToWrite: number): void;
  UTF8ToString(ptr: number): string;
}

type ShadowModuleEntry =
  | { kind: 'unit'; mod: CoreModuleUnit }
  | {
      kind: 'sig';
      name: string;
      baseAdts: number;
      baseRefines: number;
      baseDefs: number;
      adts: readonly AdtDecl[];
      refines: readonly RefineDecl[];
      slotTys: readonly Ty[];
    };

let cachedWasmPromise: Promise<WasmCheckerInstance> | undefined = undefined;
let cachedWasmInstance: WasmCheckerInstance | undefined = undefined;
let cachedNodeEvalWasmInstance: WasmCheckerInstance | undefined = undefined;
let shadowRegisteredModules: ShadowModuleEntry[] = [];
let evalRegistryDirty = false;
let wasmModuleMutationEpoch = 0;

export function getWasmModuleMutationEpoch(): number {
  return wasmModuleMutationEpoch;
}

export function setLeanWasmInstance(mod: WasmCheckerInstance): void {
  cachedWasmInstance = mod;
  cachedWasmPromise = Promise.resolve(mod);
  shadowRegisteredModules = [];
  evalRegistryDirty = true;
  wasmModuleMutationEpoch++;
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
    let evalPromise: Promise<WasmCheckerInstance | undefined> = Promise.resolve(undefined);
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
      const evalJsPath = findNodeArtifact(['formal', 'wasm', 'dist', 'eval.js']);
      if (evalJsPath) {
        const evalFactory = require(evalJsPath);
        evalPromise = typeof evalFactory === 'function' ? evalFactory() : Promise.resolve(evalFactory);
      }
    }
    const [inst, evalInst]: [WasmCheckerInstance, WasmCheckerInstance | undefined] = await Promise.all([
      typeof factory === 'function' ? factory() : Promise.resolve(factory),
      evalPromise,
    ]);
    cachedWasmInstance = inst;
    if (evalInst) {
      cachedNodeEvalWasmInstance = evalInst;
      shadowRegisteredModules = [];
      evalRegistryDirty = false;
    }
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

function isCoreModuleDAG(p: CoreProgram | CoreModuleDAG): p is CoreModuleDAG {
  return Boolean(p && typeof p === 'object' && 'leaf' in p && 'modules' in p);
}

function normalizeDagCompat(dag: CoreModuleDAG): CoreModuleDAG {
  const anyDag = dag as any;
  const overrideMain = anyDag.main !== undefined && anyDag.main !== dag.leaf.main ? anyDag.main : dag.leaf.main;
  const overrideMainTy = anyDag.mainTy !== undefined && anyDag.mainTy !== dag.leaf.mainTy ? anyDag.mainTy : dag.leaf.mainTy;
  if (overrideMain !== dag.leaf.main || overrideMainTy !== dag.leaf.mainTy) {
    return {
      modules: dag.modules,
      leaf: {
        ...dag.leaf,
        main: overrideMain,
        mainTy: overrideMainTy,
      },
    };
  }
  return dag;
}

export function checkProgramWasm(
  prog: CoreProgram | CoreModuleDAG,
  inst?: WasmCheckerInstance
): { ok: true } | { ok: false; error: string } {
  if (isCoreModuleDAG(prog)) {
    return checkDagWasm(normalizeDagCompat(prog), inst);
  }
  const raw = callLeanWasmRaw(encodeCheckRequest(prog), inst);
  return decodeCheckResponse(raw);
}

function isDefaultCheckerInstance(inst?: WasmCheckerInstance): boolean {
  return !inst || inst === cachedWasmInstance;
}

function resolveEvalWasmInstance(inst?: WasmCheckerInstance): WasmCheckerInstance | undefined {
  if (isDefaultCheckerInstance(inst) && cachedNodeEvalWasmInstance) {
    return cachedNodeEvalWasmInstance;
  }
  return inst ?? cachedWasmInstance;
}

function syncEvalModuleRegistry(evalInst: WasmCheckerInstance): void {
  if (!evalRegistryDirty) return;
  const resetRes = decodeCheckResponse(callLeanWasmRaw(encodeResetModulesRequest(), evalInst));
  if (!resetRes.ok) {
    throw new Error(`Failed to reset Lean WASM evaluator modules: ${resetRes.error}`);
  }
  for (const entry of shadowRegisteredModules) {
    const raw =
      entry.kind === 'unit'
        ? callLeanWasmRaw(encodeRegisterModuleRequest(entry.mod), evalInst)
        : callLeanWasmRaw(
            encodeRegisterModuleSigRequest(
              entry.name,
              entry.baseAdts,
              entry.baseRefines,
              entry.baseDefs,
              entry.adts,
              entry.refines,
              entry.slotTys
            ),
            evalInst
          );
    const regRes = decodeRegisterModuleResponse(raw);
    if (!regRes.ok) {
      throw new Error(`Failed to sync module to Lean WASM evaluator: ${regRes.error}`);
    }
  }
  evalRegistryDirty = false;
}

export function resetModulesWasm(inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  wasmModuleMutationEpoch++;
  const res = decodeCheckResponse(callLeanWasmRaw(encodeResetModulesRequest(), inst));
  if (res.ok && isDefaultCheckerInstance(inst)) {
    shadowRegisteredModules = [];
    evalRegistryDirty = true;
  }
  return res;
}

export function truncateModulesWasm(count: number, inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  wasmModuleMutationEpoch++;
  const res = decodeCheckResponse(callLeanWasmRaw(encodeTruncateModulesRequest(count), inst));
  if (res.ok && isDefaultCheckerInstance(inst)) {
    const k = Math.max(0, count);
    if (k < shadowRegisteredModules.length) {
      shadowRegisteredModules.length = k;
    }
    evalRegistryDirty = true;
  }
  return res;
}

export function registerModuleWasm(
  mod: CoreModuleUnit,
  inst?: WasmCheckerInstance
): { ok: true; index: number } | { ok: false; error: string } {
  wasmModuleMutationEpoch++;
  const res = decodeRegisterModuleResponse(callLeanWasmRaw(encodeRegisterModuleRequest(mod), inst));
  if (res.ok && isDefaultCheckerInstance(inst)) {
    shadowRegisteredModules.push({ kind: 'unit', mod });
    evalRegistryDirty = true;
  }
  return res;
}

export function registerModuleSigWasm(
  name: string,
  baseAdts: number,
  baseRefines: number,
  baseDefs: number,
  adts: readonly AdtDecl[],
  refines: readonly RefineDecl[],
  slotTys: readonly Ty[],
  inst?: WasmCheckerInstance
): { ok: true; index: number } | { ok: false; error: string } {
  wasmModuleMutationEpoch++;
  const res = decodeRegisterModuleResponse(
    callLeanWasmRaw(
      encodeRegisterModuleSigRequest(name, baseAdts, baseRefines, baseDefs, adts, refines, slotTys),
      inst
    )
  );
  if (res.ok && isDefaultCheckerInstance(inst)) {
    shadowRegisteredModules.push({ kind: 'sig', name, baseAdts, baseRefines, baseDefs, adts, refines, slotTys });
    evalRegistryDirty = true;
  }
  return res;
}

export function checkLeafWasm(leaf: CoreModuleUnit, inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callLeanWasmRaw(encodeCheckLeafRequest(leaf), inst));
}

export function vcResetDepsWasm(inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callLeanWasmRaw(encodeVcResetDepsRequest(), inst));
}

export function vcTruncateDepsWasm(count: number, inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callLeanWasmRaw(encodeVcTruncateDepsRequest(count), inst));
}

export function vcRegisterDepWasm(
  mod: CoreModuleUnit,
  inst?: WasmCheckerInstance
): { ok: true; index: number } | { ok: false; error: string } {
  return decodeRegisterModuleResponse(callLeanWasmRaw(encodeVcRegisterDepRequest(mod), inst));
}

export function genVcsLeafWasm(
  leaf: CoreModuleUnit,
  hints: readonly WirePathHint[],
  verifiedHashes: readonly string[],
  inst?: WasmCheckerInstance
): { readonly ok: true; readonly output: WireVcGenOutput } | { readonly ok: false; readonly error: string } {
  return decodeVcGenResponse(callLeanWasmRaw(encodeGenVcsLeafRequest(leaf, hints, verifiedHashes), inst));
}

export function genVcsDagCli(
  deps: readonly CoreModuleUnit[],
  leaf: CoreModuleUnit,
  hints: readonly WirePathHint[],
  verifiedHashes: readonly string[]
): { readonly ok: true; readonly output: WireVcGenOutput } | { readonly ok: false; readonly error: string } {
  return decodeVcGenResponse(callSpCliRaw(encodeGenVcsDagRequest(deps, leaf, hints, verifiedHashes)));
}

export function evalLeafWasm(
  leaf: CoreModuleUnit,
  fuel: number = 200000,
  inst?: WasmCheckerInstance
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  const evalInst = resolveEvalWasmInstance(inst);
  if (evalInst && evalInst === cachedNodeEvalWasmInstance && isDefaultCheckerInstance(inst)) {
    syncEvalModuleRegistry(evalInst);
  }
  return decodeEvalResponse(callLeanWasmRaw(encodeEvalLeafRequest(leaf, fuel), evalInst));
}

export function checkDagWasm(dag: CoreModuleDAG, inst?: WasmCheckerInstance): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callLeanWasmRaw(encodeCheckDagRequest(dag), inst));
}

export function evalDagWasm(
  dag: CoreModuleDAG,
  fuel: number = 200000,
  inst?: WasmCheckerInstance
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  const evalInst = resolveEvalWasmInstance(inst);
  return decodeEvalResponse(callLeanWasmRaw(encodeEvalDagRequest(dag, fuel), evalInst));
}

export function evalProgramWasm(
  prog: CoreProgram | CoreModuleDAG,
  fuel: number = 200000,
  inst?: WasmCheckerInstance
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  if (isCoreModuleDAG(prog)) {
    return evalDagWasm(normalizeDagCompat(prog), fuel, inst);
  }
  const evalInst = resolveEvalWasmInstance(inst);
  const raw = callLeanWasmRaw(encodeEvalRequest(prog, fuel), evalInst);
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

export function checkProgramCli(prog: CoreProgram | CoreModuleDAG): { ok: true } | { ok: false; error: string } {
  if (isCoreModuleDAG(prog)) {
    return checkDagCli(normalizeDagCompat(prog));
  }
  return decodeCheckResponse(callSpCliRaw(encodeCheckRequest(prog)));
}

export function evalProgramCli(
  prog: CoreProgram | CoreModuleDAG,
  fuel: number = 200000
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  if (isCoreModuleDAG(prog)) {
    return evalDagCli(normalizeDagCompat(prog), fuel);
  }
  return decodeEvalResponse(callSpCliRaw(encodeEvalRequest(prog, fuel)));
}

export function checkDagCli(dag: CoreModuleDAG): { ok: true } | { ok: false; error: string } {
  return decodeCheckResponse(callSpCliRaw(encodeCheckDagRequest(dag)));
}

export function evalDagCli(
  dag: CoreModuleDAG,
  fuel: number = 200000
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  return decodeEvalResponse(callSpCliRaw(encodeEvalDagRequest(dag, fuel)));
}

export function isUnmodeledHostOutcome(o: CanonicalOutcome): boolean {
  return o.status === 'dyn-err' && o.err === 'unmodeled-host';
}

export function explainOutcomeMismatch(a: CanonicalOutcome, b: CanonicalOutcome): string | null {
  if (outcomesMatch(a, b)) return null;
  if (isUnmodeledHostOutcome(a) || isUnmodeledHostOutcome(b)) {
    return 'Pure Lean reference stepper stopped at an unmodeled external host boundary (dyn-err "unmodeled-host"); Lean-vs-JS correspondence tests cannot cross unmodeled host primitives.';
  }
  return `Outcome mismatch: ${JSON.stringify(a)} vs ${JSON.stringify(b)}`;
}

export function assertCorrespondenceOutcomes(
  leanOutcome: CanonicalOutcome,
  jsOutcome: CanonicalOutcome,
  label?: string
): void {
  const prefix = label ? `[${label}] ` : '';
  const msg = explainOutcomeMismatch(leanOutcome, jsOutcome);
  if (msg !== null) {
    throw new Error(prefix + msg);
  }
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
