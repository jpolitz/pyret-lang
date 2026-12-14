import { jsnums } from '../interop/js-numbers';
import {
  compileModuleUnitToJS,
  compileModuleUnitWithMeta,
  compileProgramFactory,
  compileProgramToJS,
  compileStandaloneDAGBundleJs,
  instantiateLinkedFactories,
  instantiateProgram,
  JsModuleLinkInput,
  JsUnitLinkMeta,
} from './codegen';
import {
  elaborateSourceWithMeta,
  InferOptions,
  LegacyCompatIr,
  ReplScopeState,
  SessionCachedModule,
  StaticModuleSession,
} from './infer';
import { AdtDecl, CanonicalOutcome, CoreModuleDAG, CoreProgram, DynErrTag, Ty } from './ir';
import {
  checkDagCli,
  checkLeafWasm,
  getLoadedLeanWasm,
  getWasmModuleMutationEpoch,
  initLeanWasm,
  registerModuleWasm,
  resetModulesWasm,
  truncateModulesWasm,
} from './lean-bridge';
import { saveCachedBuild, tryLoadCachedBuild, UrlFileMode } from './module-loader';
import { formatSurfaceTy } from './types';
import { encodeCheckDagRequest } from './wire';

let cachedRuntimeMod: any = undefined;

function getStaticRuntimeModule(): any {
  if (cachedRuntimeMod !== undefined) return cachedRuntimeMod;
  const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
  if (g && g.StaticPyretRuntime) {
    cachedRuntimeMod = g.StaticPyretRuntime;
    return cachedRuntimeMod;
  }
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    const candidates = [
      pathMod.join(__dirname, '..', '..', '..', 'src', 'js', 'static', 'static-runtime.js'),
      pathMod.join(__dirname, '..', '..', '..', 'js', 'static', 'static-runtime.js'),
    ];
    for (const p of candidates) {
      if (fsMod.existsSync(p)) {
        cachedRuntimeMod = require(p);
        return cachedRuntimeMod;
      }
    }
  }
  throw new Error('Could not load static-runtime.js');
}

export interface RuntimeOptions {
  readonly stdout?: (s: string) => void;
  readonly maxDepth?: number;
  readonly initialGas?: number;
  readonly virtualFs?: Record<string, string>;
  readonly stdin?: string | string[] | (() => string | Promise<string>);
  readonly promptHandler?: (msg: string) => string | Promise<string>;
  readonly cliArgs?: readonly string[];
  readonly imageUrls?: Record<string, string | { readonly width: number; readonly height: number; readonly pixels?: readonly number[] }>;
  readonly outputContainer?: any;
  readonly baseDir?: string;
  readonly urlFileMode?: UrlFileMode;
  readonly reactorEvents?: readonly any[];
}

export function createRuntime(opts?: RuntimeOptions): any {
  const mod = getStaticRuntimeModule();
  return mod.createStaticRuntime(jsnums, opts);
}

export interface CheckTestEntry {
  readonly blockName: string;
  readonly loc: string;
  readonly passed: boolean;
  readonly message: string;
  readonly opTag?: string;
  readonly leftVal?: any;
  readonly rightVal?: any;
}

export interface CheckBlockSummary {
  readonly name: string;
  readonly passed: number;
  readonly failed: number;
  readonly tests: readonly CheckTestEntry[];
}

export interface CheckSummary {
  readonly total: number;
  readonly passed: number;
  readonly failed: number;
  readonly blocks: readonly CheckBlockSummary[];
  readonly message: string;
}

export function extractCheckResultsFromRuntime(
  rt: any,
  checksFormat: string = 'text'
): CheckSummary | undefined {
  if (!rt || typeof rt.getStoreCells !== 'function') return undefined;
  const cells: any[] = rt.getStoreCells();
  let foundEntries: CheckTestEntry[] | undefined = undefined;
  for (let i = 0; i < cells.length; i++) {
    const cell = cells[i];
    if (!cell || cell.$ref !== true || !cell.hasVal) continue;
    let cur = cell.val;
    const rev: CheckTestEntry[] = [];
    let isSentinel = false;
    while (cur && cur.$tuple === true) {
      if (cur.elems.length === 1 && cur.elems[0] === '__pyret_check_log_sentinel__') {
        isSentinel = true;
        break;
      }
      if (cur.elems.length === 2) {
        const rec = cur.elems[0];
        if (rec && rec.$tuple === true && (rec.elems.length === 4 || rec.elems.length === 7)) {
          rev.push({
            blockName: String(rec.elems[0]),
            loc: String(rec.elems[1]),
            passed: Boolean(rec.elems[2]),
            message: String(rec.elems[3]),
            opTag: rec.elems.length === 7 ? String(rec.elems[4]) : undefined,
            leftVal: rec.elems.length === 7 ? rec.elems[5] : undefined,
            rightVal: rec.elems.length === 7 ? rec.elems[6] : undefined,
          });
          cur = cur.elems[1];
          continue;
        }
      }
      break;
    }
    if (isSentinel) {
      rev.reverse();
      foundEntries = rev;
      break;
    }
  }
  if (!foundEntries) return undefined;

  const blockMap = new Map<string, { name: string; passed: number; failed: number; tests: CheckTestEntry[] }>();
  const blockOrder: { name: string; passed: number; failed: number; tests: CheckTestEntry[] }[] = [];
  let passed = 0;
  let failed = 0;
  for (const e of foundEntries) {
    if (e.passed) passed++;
    else failed++;
    let b = blockMap.get(e.blockName);
    if (!b) {
      b = { name: e.blockName, passed: 0, failed: 0, tests: [] };
      blockMap.set(e.blockName, b);
      blockOrder.push(b);
    }
    if (e.passed) b.passed++;
    else b.failed++;
    b.tests.push(e);
  }
  const total = passed + failed;
  let message = '';
  if (checksFormat === 'json') {
    const cleanBlocks = blockOrder.map((b) => ({
      name: b.name,
      passed: b.passed,
      failed: b.failed,
      tests: b.tests.map((t) => ({
        blockName: t.blockName,
        loc: t.loc,
        passed: t.passed,
        message: t.message,
      })),
    }));
    message = JSON.stringify({ total, passed, failed, blocks: cleanBlocks });
  } else if (total > 0) {
    if (failed === 0) {
      message =
        total === 1
          ? 'Looks shipshape, your test passed, mate!'
          : `Looks shipshape, all ${total} tests passed, mate!`;
    } else {
      const lines: string[] = [];
      for (const b of blockOrder) {
        if (b.failed === 0) continue;
        lines.push(`Check block: ${b.name}`);
        for (const t of b.tests) {
          if (!t.passed) {
            lines.push(`  Test at ${t.loc} failed: ${t.message}`);
          }
        }
      }
      lines.push(`${passed} passed, ${failed} failed in ${total} total tests.`);
      message = lines.join('\n');
    }
  }
  return {
    total,
    passed,
    failed,
    blocks: blockOrder,
    message,
  };
}

export function extractTopOutputsFromRuntime(rt: any): any[] {
  if (!rt || typeof rt.getStoreCells !== 'function') return [];
  const cells: any[] = rt.getStoreCells();
  for (let i = 0; i < cells.length; i++) {
    const cell = cells[i];
    if (!cell || cell.$ref !== true || !cell.hasVal) continue;
    let cur = cell.val;
    const rev: any[] = [];
    let isSentinel = false;
    while (cur && cur.$tuple === true) {
      if (cur.elems.length === 1 && cur.elems[0] === '__pyret_top_outputs_sentinel__') {
        isSentinel = true;
        break;
      }
      if (cur.elems.length === 2) {
        const val = cur.elems[0];
        if (val !== undefined && val !== rt.NOTHING) {
          rev.push(val);
        }
        cur = cur.elems[1];
        continue;
      }
      break;
    }
    if (isSentinel) {
      rev.reverse();
      return rev;
    }
  }
  return [];
}

export interface CompileStaticOptions extends InferOptions {
  readonly skipLeanCheck?: boolean;
  readonly compiledDir?: string;
  readonly compiledCache?: string;
  readonly filePath?: string;
  readonly noGas?: boolean;
}

export interface CompileStaticResult {
  readonly dag: CoreModuleDAG;
  readonly ir: LegacyCompatIr;
  readonly wire: string;
  readonly js: string;
  readonly leafJs: string;
  readonly jsModules: readonly string[];
  readonly jsModuleFactories: readonly ((rt: any) => any)[];
  readonly leafFactory: (rt: any) => any;
  readonly mainTy: Ty;
  readonly hasCheckLog?: boolean;
}

let syncedWasmSession: StaticModuleSession | undefined = undefined;
let syncedWasmModRefs: SessionCachedModule[] = [];
let syncedWasmEpoch = -1;

function verifyDagWithSessionAndLean(
  session: StaticModuleSession,
  dag: CoreModuleDAG,
  skipLeanCheck?: boolean
): void {
  if (skipLeanCheck) return;
  const wasmInst = getLoadedLeanWasm();
  if (wasmInst) {
    if (syncedWasmSession !== session || syncedWasmEpoch !== getWasmModuleMutationEpoch()) {
      const r = resetModulesWasm(wasmInst);
      if (!r.ok) {
        throw new Error(`Lean IR checker failed to reset modules: ${r.error}`);
      }
      syncedWasmSession = session;
      syncedWasmModRefs = [];
      syncedWasmEpoch = getWasmModuleMutationEpoch();
    }
    let common = 0;
    const minLen = Math.min(syncedWasmModRefs.length, session.modules.length);
    while (common < minLen && syncedWasmModRefs[common] === session.modules[common]) {
      common++;
    }
    if (common < syncedWasmModRefs.length) {
      const tr = truncateModulesWasm(common, wasmInst);
      if (!tr.ok) {
        throw new Error(`Lean IR checker failed to truncate modules: ${tr.error}`);
      }
      syncedWasmModRefs.length = common;
      syncedWasmEpoch = getWasmModuleMutationEpoch();
    }
    for (let i = common; i < session.modules.length; i++) {
      const cm = session.modules[i];
      const reg = registerModuleWasm(cm.unit, wasmInst);
      syncedWasmEpoch = getWasmModuleMutationEpoch();
      if (!reg.ok) {
        throw new Error(`Lean IR checker rejected module '${cm.unit.name}': ${reg.error}`);
      }
      cm.wasmRegistered = true;
      syncedWasmModRefs.push(cm);
    }
    const leafChk = checkLeafWasm(dag.leaf, wasmInst);
    if (!leafChk.ok) {
      throw new Error(`Lean IR checker rejected elaborated program: ${leafChk.error}`);
    }
  } else if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const chk = checkDagCli(dag);
    if (!chk.ok) {
      throw new Error(`Lean IR checker rejected elaborated program: ${chk.error}`);
    }
  }
}

export interface QueryStaticTypeResult {
  readonly kind: 'value' | 'type';
  readonly ty?: Ty;
  readonly adts: readonly AdtDecl[];
  readonly formatted: string;
  readonly multilineFormatted: string;
}

export function queryStaticType(src: string, opts?: CompileStaticOptions): QueryStaticTypeResult {
  const meta = elaborateSourceWithMeta(src, {
    ...opts,
    queryTailType: true,
    emitTopLevelOutputs: false,
  });
  verifyDagWithSessionAndLean(meta.session, meta.dag, opts?.skipLeanCheck);
  const allAdts = meta.allAdts ?? [];
  if (meta.queriedTypeDef !== undefined) {
    return {
      kind: 'type',
      adts: allAdts,
      formatted: meta.queriedTypeDef.replace(/\s*\n\s*/g, ' '),
      multilineFormatted: meta.queriedTypeDef,
    };
  }
  const ty = meta.queriedTy ?? meta.program.mainTy;
  return {
    kind: 'value',
    ty,
    adts: allAdts,
    formatted: formatSurfaceTy(ty, allAdts, { multiline: false, botAsWildcard: true }),
    multilineFormatted: formatSurfaceTy(ty, allAdts, { multiline: true, maxWidth: 76, botAsWildcard: true }),
  };
}

export function instantiateCompiledStatic(compiled: CompileStaticResult, rt: any): any {
  return instantiateLinkedFactories([...compiled.jsModuleFactories, compiled.leafFactory], rt);
}

export function compileStatic(src: string, opts?: CompileStaticOptions): CompileStaticResult {
  const cacheDir = opts?.compiledDir ?? opts?.compiledCache;
  const entryFile = opts?.filePath ?? opts?.uri;
  const virtParts: string[] = [];
  if (opts?.modules) {
    for (const k of Object.keys(opts.modules).sort()) {
      virtParts.push(`M:${k}=${opts.modules[k]}`);
    }
  }
  const virtRes = opts?.resources ?? opts?.csvResources;
  if (virtRes) {
    for (const k of Object.keys(virtRes).sort()) {
      virtParts.push(`R:${k}=${virtRes[k]}`);
    }
  }
  const virtDigest =
    virtParts.length > 0 && typeof process !== 'undefined' && process.versions && process.versions.node
      ? require('crypto').createHash('sha256').update(virtParts.join('\0')).digest('hex')
      : String(virtParts.length);
  const noGas = Boolean(opts?.noGas);
  const flagsKey = `${opts?.checks ?? ''}|${Boolean(opts?.checkAll)}|${opts?.checkMode !== false}|${opts?.urlFileMode ?? 'local-if-present'}|${Boolean(opts?.noPrelude)}|${Boolean(opts?.allowShadow)}|${Boolean(opts?.emitTopLevelOutputs)}|${noGas}|${virtDigest}`;

  if (cacheDir && entryFile && typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    try {
      const absEntry = pathMod.resolve(entryFile);
      if (fsMod.existsSync(absEntry)) {
        const cached = tryLoadCachedBuild(cacheDir, absEntry, flagsKey, src);
        if (cached && cached.program && cached.program.leaf) {
          const cachedDag: CoreModuleDAG = {
            modules: cached.program.modules,
            leaf: cached.program.leaf,
          };
          const bundleFactory = compileProgramFactory(cached.jsCode, cached.program.leaf.name);
          Object.defineProperty(cached.program, '__factories', {
            value: [bundleFactory],
            enumerable: false,
            configurable: true,
          });
          return {
            dag: cachedDag,
            ir: cached.program,
            get wire(): string {
              return encodeCheckDagRequest(cachedDag);
            },
            js: cached.jsCode,
            leafJs: cached.jsCode,
            jsModules: [],
            jsModuleFactories: [],
            leafFactory: bundleFactory,
            mainTy: cached.program.mainTy,
            hasCheckLog: cached.hasCheckLog,
          };
        }
      }
    } catch (_e) {}
  }

  const resolvedLocalPaths: string[] = [];
  let sawRemoteUrl = false;
  if (entryFile && typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    try {
      const absEntry = pathMod.resolve(entryFile);
      if (fsMod.existsSync(absEntry)) {
        resolvedLocalPaths.push(fsMod.realpathSync(absEntry));
      }
    } catch (_e) {}
  }

  const meta = elaborateSourceWithMeta(src, {
    ...opts,
    onResolvedLocalPath: (p: string) => {
      resolvedLocalPaths.push(p);
      opts?.onResolvedLocalPath?.(p);
    },
    onResolvedRemoteUrl: (u: string, h: string) => {
      sawRemoteUrl = true;
      opts?.onResolvedRemoteUrl?.(u, h);
    },
  });

  const { dag, session, program: ir } = meta;
  verifyDagWithSessionAndLean(session, dag, opts?.skipLeanCheck);

  const accAdts: AdtDecl[] = [];
  const accFlatGvars = new Map<number, number>();
  const jsModules: string[] = [];
  const jsModuleMetas: JsUnitLinkMeta[] = [];
  const jsModuleFactories: ((rt: any, link?: JsModuleLinkInput) => any)[] = [];
  const cgOpts = noGas ? { noGas: true } : undefined;
  for (const cm of session.modules) {
    if (
      cm.jsCode === undefined ||
      cm.jsFactory === undefined ||
      cm.jsLinkMeta === undefined ||
      cm.flatEntries === undefined ||
      Boolean(cm.jsNoGas) !== noGas
    ) {
      const prevSize = accFlatGvars.size;
      const compiledUnit = compileModuleUnitWithMeta(cm.unit, accAdts, accFlatGvars, cgOpts);
      cm.jsCode = compiledUnit.code;
      cm.jsLinkMeta = compiledUnit.meta;
      cm.jsFactory = compileProgramFactory(cm.jsCode, cm.unit.name, compiledUnit.meta);
      cm.jsNoGas = noGas;
      if (accFlatGvars.size > prevSize) {
        const added: [number, number][] = [];
        for (const [k, v] of accFlatGvars) {
          if (k >= cm.unit.baseDefs) added.push([k, v]);
        }
        cm.flatEntries = added;
      } else {
        cm.flatEntries = [];
      }
    } else {
      for (const [k, v] of cm.flatEntries) {
        accFlatGvars.set(k, v);
      }
    }
    jsModules.push(cm.jsCode);
    jsModuleMetas.push(cm.jsLinkMeta);
    jsModuleFactories.push(cm.jsFactory);
    for (const a of cm.unit.adts) accAdts.push(a);
  }
  const leafCompiled = compileModuleUnitWithMeta(dag.leaf, accAdts, accFlatGvars, cgOpts);
  const leafJs = leafCompiled.code;
  const leafFactory = compileProgramFactory(leafJs, dag.leaf.name, leafCompiled.meta);
  const allFactories = [...jsModuleFactories, leafFactory];

  Object.defineProperty(ir, '__factories', {
    value: allFactories,
    enumerable: false,
    configurable: true,
  });

  let memoBundleJs: string | undefined = undefined;
  let memoWire: string | undefined = undefined;
  const getBundleJs = (): string => {
    if (memoBundleJs === undefined) {
      memoBundleJs = compileStandaloneDAGBundleJs(jsModules, leafJs, jsModuleMetas, leafCompiled.meta);
    }
    return memoBundleJs;
  };
  const getWire = (): string => {
    if (memoWire === undefined) {
      memoWire = encodeCheckDagRequest(dag);
    }
    return memoWire;
  };

  if (
    cacheDir &&
    entryFile &&
    !sawRemoteUrl &&
    typeof process !== 'undefined' &&
    process.versions &&
    process.versions.node
  ) {
    const pathMod = require('path');
    try {
      saveCachedBuild(
        cacheDir,
        pathMod.resolve(entryFile),
        flagsKey,
        resolvedLocalPaths,
        sawRemoteUrl,
        ir,
        getBundleJs(),
        meta.hasCheckLog,
        src
      );
    } catch (_e) {}
  }

  return {
    dag,
    ir,
    get wire(): string {
      return getWire();
    },
    get js(): string {
      return getBundleJs();
    },
    leafJs,
    jsModules,
    jsModuleFactories,
    leafFactory,
    mainTy: ir.mainTy,
    hasCheckLog: meta.hasCheckLog,
  };
}

export function compileStaticDAG(src: string, opts?: CompileStaticOptions): CompileStaticResult {
  return compileStatic(src, opts);
}

export async function compileStaticFile(
  filePath: string,
  opts?: CompileStaticOptions
): Promise<CompileStaticResult> {
  if (!opts?.skipLeanCheck && !getLoadedLeanWasm()) {
    try {
      await initLeanWasm();
    } catch (_e) {}
  }
  const fsMod = require('fs');
  const pathMod = require('path');
  const absPath = pathMod.resolve(filePath);
  const src = fsMod.readFileSync(absPath, 'utf8');
  return compileStatic(src, {
    ...opts,
    uri: opts?.uri ?? absPath,
    filePath: absPath,
    baseDir: opts?.baseDir ?? pathMod.dirname(absPath),
  });
}

export interface EvalRuntimeOptions extends RuntimeOptions {
  readonly gasPerSlice?: number;
  readonly async?: boolean;
  readonly onYield?: () => void | Promise<void>;
  readonly shouldStop?: () => boolean;
  readonly runtime?: any;
  readonly pauseSchedule?: any;
  readonly pauseScheduleObj?: any;
  readonly checksFormat?: string;
}

export interface EvalStaticOptions extends CompileStaticOptions, EvalRuntimeOptions {}

export interface EvalProgramResult {
  readonly outcome: CanonicalOutcome;
  readonly rawValue?: any;
  readonly stdout: string;
  readonly checkResults?: CheckSummary;
  readonly exitCode: number;
  readonly errorMessage?: string;
}

export interface EvalStaticResult extends CompileStaticResult, EvalProgramResult {}

const ALLOWED_DYN_ERRS = new Set<string>([
  'div-by-zero',
  'domain-error',
  'equality-failure',
  'index-out-of-bounds',
  'field-not-found',
  'uninitialized',
  'host-io',
  'unmodeled-host',
  'user-raise',
]);

function resolvePauseScheduleObj(opts?: EvalRuntimeOptions): any {
  if (!opts) return undefined;
  if (opts.pauseScheduleObj && typeof opts.pauseScheduleObj === 'object') {
    return opts.pauseScheduleObj;
  }
  if (opts.pauseSchedule && typeof opts.pauseSchedule === 'object') {
    return opts.pauseSchedule;
  }
  if (typeof opts.pauseSchedule === 'string' && typeof process !== 'undefined' && process.versions && process.versions.node) {
    const vmMod = require('vm');
    const mod = { exports: {} as any };
    vmMod.runInNewContext(opts.pauseSchedule, { module: mod, exports: mod.exports, Math });
    return mod.exports;
  }
  return undefined;
}

function instantiateIrOrJs(ir: CoreProgram | CoreModuleDAG | LegacyCompatIr, rt: any, precompiledJs?: string): any {
  const attached = ir && (ir as any).__factories;
  if (Array.isArray(attached)) {
    return instantiateLinkedFactories(attached, rt);
  }
  if (precompiledJs !== undefined) {
    return instantiateProgram(precompiledJs, rt);
  }
  if ('leaf' in ir && 'modules' in ir) {
    const accAdts: AdtDecl[] = [];
    const accFlatGvars = new Map<number, number>();
    const jsMods: string[] = [];
    const modMetas: JsUnitLinkMeta[] = [];
    for (const m of ir.modules) {
      const res = compileModuleUnitWithMeta(m, accAdts, accFlatGvars);
      jsMods.push(res.code);
      modMetas.push(res.meta);
      for (const a of m.adts) accAdts.push(a);
    }
    const lf = compileModuleUnitWithMeta(ir.leaf, accAdts, accFlatGvars);
    return instantiateProgram(compileStandaloneDAGBundleJs(jsMods, lf.code, modMetas, lf.meta), rt);
  }
  return instantiateProgram(compileProgramToJS(ir), rt);
}

export function evalStaticProgramSync(
  ir: CoreProgram | CoreModuleDAG | LegacyCompatIr,
  opts?: EvalRuntimeOptions,
  precompiledJs?: string
): EvalProgramResult {
  let capturedStdout = '';
  const outFn = (s: string): void => {
    capturedStdout += s;
    if (opts?.stdout) opts.stdout(s);
  };
  const rt = opts?.runtime ?? createRuntime({
    ...opts,
    stdout: outFn,
    maxDepth: opts?.maxDepth,
    initialGas: opts?.initialGas,
  });
  if (opts?.runtime) {
    rt.setStdout(outFn);
  }
  const schedObj = resolvePauseScheduleObj(opts);
  const entry = instantiateIrOrJs(ir, rt, precompiledJs);
  try {
    const rawValue = rt.runSync(entry, {
      initialGas: opts?.initialGas,
      shouldStop: opts?.shouldStop,
      pauseSchedule: schedObj,
    });
    const canonical = rt.toCanonicalValue(rawValue);
    const checkResults = extractCheckResultsFromRuntime(rt, opts?.checksFormat);
    const exitCode = checkResults && checkResults.failed > 0 ? 1 : 0;
    return {
      outcome: { status: 'val', value: canonical },
      rawValue,
      stdout: capturedStdout,
      checkResults,
      exitCode,
    };
  } catch (err: any) {
    const checkResults = extractCheckResultsFromRuntime(rt, opts?.checksFormat);
    if (err && err.isExit === true) {
      const code = typeof err.exitCode === 'number' ? err.exitCode : 0;
      const exitMsg = err.quietExit
        ? undefined
        : code === 0
          ? 'Exited successfully with exit code 0'
          : `Exited with exit code ${code}`;
      return {
        outcome: { status: 'val', value: { kind: 'nothing' } },
        stdout: capturedStdout,
        checkResults,
        exitCode: code,
        errorMessage: exitMsg,
      };
    }
    if (err && typeof err.tag === 'string' && ALLOWED_DYN_ERRS.has(err.tag)) {
      return {
        outcome: { status: 'dyn-err', err: err.tag as DynErrTag },
        stdout: capturedStdout,
        checkResults,
        exitCode: 1,
        errorMessage: err.message ? String(err.message) : err.tag,
      };
    }
    throw err;
  }
}

export function runCompiledStaticSync(
  compiled: CompileStaticResult,
  opts?: EvalRuntimeOptions
): EvalProgramResult {
  return evalStaticProgramSync(compiled.ir, opts);
}

export async function evalStaticProgramAsync(
  ir: CoreProgram | CoreModuleDAG | LegacyCompatIr,
  opts?: EvalRuntimeOptions,
  precompiledJs?: string
): Promise<EvalProgramResult> {
  let capturedStdout = '';
  const outFn = (s: string): void => {
    capturedStdout += s;
    if (opts?.stdout) opts.stdout(s);
  };
  const rt = opts?.runtime ?? createRuntime({
    ...opts,
    stdout: outFn,
    maxDepth: opts?.maxDepth,
    initialGas: opts?.initialGas,
  });
  if (opts?.runtime) {
    rt.setStdout(outFn);
  }
  const schedObj = resolvePauseScheduleObj(opts);
  const attachedFactories = ir && (ir as any).__factories;
  if (Array.isArray(attachedFactories)) {
    const pendingBlobs: Promise<void>[] = [];
    for (const f of attachedFactories) {
      if (f && f.$blobReady) pendingBlobs.push(f.$blobReady);
    }
    if (pendingBlobs.length > 0) {
      await Promise.all(pendingBlobs);
    }
  }
  const entry = instantiateIrOrJs(ir, rt, precompiledJs);
  try {
    const rawValue = await rt.runAsync(entry, {
      gasPerSlice: opts?.gasPerSlice,
      onYield: opts?.onYield,
      shouldStop: opts?.shouldStop,
      pauseSchedule: schedObj,
    });
    const canonical = rt.toCanonicalValue(rawValue);
    const checkResults = extractCheckResultsFromRuntime(rt, opts?.checksFormat);
    const exitCode = checkResults && checkResults.failed > 0 ? 1 : 0;
    return {
      outcome: { status: 'val', value: canonical },
      rawValue,
      stdout: capturedStdout,
      checkResults,
      exitCode,
    };
  } catch (err: any) {
    const checkResults = extractCheckResultsFromRuntime(rt, opts?.checksFormat);
    if (err && err.isExit === true) {
      const code = typeof err.exitCode === 'number' ? err.exitCode : 0;
      const exitMsg = err.quietExit
        ? undefined
        : code === 0
          ? 'Exited successfully with exit code 0'
          : `Exited with exit code ${code}`;
      return {
        outcome: { status: 'val', value: { kind: 'nothing' } },
        stdout: capturedStdout,
        checkResults,
        exitCode: code,
        errorMessage: exitMsg,
      };
    }
    if (err && typeof err.tag === 'string' && ALLOWED_DYN_ERRS.has(err.tag)) {
      return {
        outcome: { status: 'dyn-err', err: err.tag as DynErrTag },
        stdout: capturedStdout,
        checkResults,
        exitCode: 1,
        errorMessage: err.message ? String(err.message) : err.tag,
      };
    }
    throw err;
  }
}

export function evalStaticStringSync(src: string, opts?: EvalStaticOptions): EvalStaticResult {
  const compiled = compileStatic(src, opts);
  const res = evalStaticProgramSync(compiled.ir, opts);
  return {
    ...compiled,
    ...res,
  };
}

export async function evalStaticString(src: string, opts?: EvalStaticOptions): Promise<EvalStaticResult> {
  if (!opts?.skipLeanCheck && !getLoadedLeanWasm()) {
    try {
      await initLeanWasm();
    } catch (_e) {}
  }
  const compiled = compileStatic(src, opts);
  const useAsync =
    opts?.async === true ||
    opts?.gasPerSlice !== undefined ||
    opts?.onYield !== undefined ||
    opts?.pauseSchedule !== undefined ||
    opts?.pauseScheduleObj !== undefined;
  const res = useAsync
    ? await evalStaticProgramAsync(compiled.ir, opts)
    : evalStaticProgramSync(compiled.ir, opts);
  return {
    ...compiled,
    ...res,
  };
}

export interface StaticCliOptions {
  readonly cliArgs?: readonly string[];
  readonly urlFileMode?: UrlFileMode;
  readonly compiledDir?: string;
  readonly compiledReadOnlyDirs?: readonly string[];
  readonly checks?: string;
  readonly checkAll?: boolean;
  readonly checkMode?: boolean;
  readonly checksFormat?: string;
  readonly allowShadow?: boolean;
  readonly pauseSchedulePath?: string;
  readonly stdinText?: string;
  readonly noGas?: boolean;
}

function loadPauseScheduleFromPath(schedulePath?: string): { src: string; obj: any } | undefined {
  if (!schedulePath) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  const vmMod = require('vm');
  const abs = pathMod.resolve(schedulePath);
  const src: string = fsMod.readFileSync(abs, 'utf8');
  const mod = { exports: {} as any };
  vmMod.runInNewContext(src, { module: mod, exports: mod.exports, Math }, { filename: abs });
  return { src, obj: mod.exports };
}

export async function runStaticFileCli(
  filePath: string,
  stdout: (s: string) => void,
  stderr: (s: string) => void,
  cliOpts?: StaticCliOptions
): Promise<number> {
  const pathMod = require('path');
  const fsMod = require('fs');
  const absPath = pathMod.resolve(filePath);
  let pipedStdin: string | undefined = cliOpts?.stdinText;
  if (pipedStdin === undefined && !process.stdin.isTTY) {
    try {
      pipedStdin = fsMod.readFileSync(0, 'utf8');
    } catch (_e) {}
  }
  const sched = loadPauseScheduleFromPath(cliOpts?.pauseSchedulePath);
  try {
    const compiled = await compileStaticFile(absPath, {
      uri: absPath,
      filePath: absPath,
      baseDir: pathMod.dirname(absPath),
      urlFileMode: cliOpts?.urlFileMode,
      compiledDir: cliOpts?.compiledDir,
      compiledReadOnlyDirs: cliOpts?.compiledReadOnlyDirs,
      checks: cliOpts?.checks,
      checkAll: cliOpts?.checkAll,
      checkMode: cliOpts?.checkMode,
      allowShadow: cliOpts?.allowShadow,
      noGas: cliOpts?.noGas ?? !cliOpts?.pauseSchedulePath,
      requireContextHeader: true,
      staticFlagEnabled: true,
    });
    const stdinLines = pipedStdin !== undefined ? pipedStdin.split(/\r?\n/) : undefined;
    const runOpts: EvalRuntimeOptions = {
      stdout,
      baseDir: process.cwd(),
      urlFileMode: cliOpts?.urlFileMode,
      cliArgs: cliOpts?.cliArgs ?? [filePath],
      stdin: stdinLines,
      checksFormat: cliOpts?.checksFormat,
      pauseScheduleObj: sched?.obj,
      async: true,
    };
    const res = await evalStaticProgramAsync(compiled.ir, runOpts);
    if (res.checkResults && res.checkResults.message) {
      stdout(res.checkResults.message + '\n');
    }
    if (res.outcome.status === 'dyn-err') {
      stderr(`The run ended in error: ${res.errorMessage ?? res.outcome.err}\n`);
      return 1;
    }
    if (res.errorMessage) {
      if (res.exitCode === 0) stdout(res.errorMessage + '\n');
      else stderr(res.errorMessage + '\n');
    }
    return res.exitCode;
  } catch (err: any) {
    stderr((err && err.message ? err.message : String(err)) + '\n');
    return 1;
  }
}

export async function compileStaticCheckOnly(
  filePath: string,
  stdout: (s: string) => void,
  stderr: (s: string) => void,
  cliOpts?: StaticCliOptions
): Promise<number> {
  const pathMod = require('path');
  const absPath = pathMod.resolve(filePath);
  try {
    await compileStaticFile(absPath, {
      uri: absPath,
      filePath: absPath,
      baseDir: pathMod.dirname(absPath),
      urlFileMode: cliOpts?.urlFileMode,
      compiledDir: cliOpts?.compiledDir,
      compiledReadOnlyDirs: cliOpts?.compiledReadOnlyDirs,
      checks: cliOpts?.checks ?? 'none',
      checkAll: cliOpts?.checkAll,
      checkMode: cliOpts?.checkMode ?? false,
      allowShadow: cliOpts?.allowShadow,
      requireContextHeader: true,
      staticFlagEnabled: true,
    });
    stdout('Cleaning up and generating standalone...\n');
    return 0;
  } catch (err: any) {
    stderr((err && err.message ? err.message : String(err)) + '\n');
    return 1;
  }
}

export function buildStaticStandaloneFile(
  filePath: string,
  outfile: string,
  cliOpts?: StaticCliOptions
): void {
  const fsMod = require('fs');
  const pathMod = require('path');
  const absPath = pathMod.resolve(filePath);
  const src = fsMod.readFileSync(absPath, 'utf8');
  const compiled = compileStatic(src, {
    uri: absPath,
    filePath: absPath,
    baseDir: pathMod.dirname(absPath),
    urlFileMode: cliOpts?.urlFileMode,
    compiledDir: cliOpts?.compiledDir,
    compiledReadOnlyDirs: cliOpts?.compiledReadOnlyDirs,
    checks: cliOpts?.checks,
    checkAll: cliOpts?.checkAll,
    checkMode: cliOpts?.checkMode,
    allowShadow: cliOpts?.allowShadow,
    noGas: cliOpts?.noGas ?? !cliOpts?.pauseSchedulePath,
    requireContextHeader: true,
    staticFlagEnabled: true,
  });
  const rootCandidates = [
    pathMod.join(__dirname, '..', '..', '..'),
    pathMod.join(__dirname, '..', '..', '..', '..'),
  ];
  const langRoot = rootCandidates.find((r: string) =>
    fsMod.existsSync(pathMod.join(r, 'src', 'js', 'base', 'js-numbers.js'))
  ) ?? rootCandidates[0];
  const jsNumsPath = pathMod.join(langRoot, 'src', 'js', 'base', 'js-numbers.js');
  const rtPath = pathMod.join(langRoot, 'src', 'js', 'static', 'static-runtime.js');
  const jsNumsSrc = fsMod.readFileSync(jsNumsPath, 'utf8');
  const rtSrc = fsMod.readFileSync(rtPath, 'utf8');
  const sched = loadPauseScheduleFromPath(cliOpts?.pauseSchedulePath);
  const urlModeStr = JSON.stringify(cliOpts?.urlFileMode ?? 'local-if-present');
  const checksFormatStr = JSON.stringify(cliOpts?.checksFormat ?? 'text');
  const schedSrcJson = sched ? JSON.stringify(sched.src) : 'null';

  const bundle = [
    '(function() {',
    '  const $fs = require("fs");',
    '  const $vm = require("vm");',
    '  let $jsnums = undefined;',
    '  function define(_name, factory) { $jsnums = typeof factory === "function" ? factory() : factory; }',
    '  define.amd = {};',
    jsNumsSrc,
    '  const $rtMod = (function() { const module = { exports: {} }; const exports = module.exports;',
    rtSrc,
    '    return module.exports; })();',
    '  let $stdinLines = undefined;',
    '  if (!process.stdin.isTTY) {',
    '    try { $stdinLines = $fs.readFileSync(0, "utf8").split(/\\r?\\n/); } catch (_e) {}',
    '  }',
    '  let $schedObj = undefined;',
    `  const $schedSrc = ${schedSrcJson};`,
    '  if ($schedSrc) {',
    '    const $m = { exports: {} };',
    '    $vm.runInNewContext($schedSrc, { module: $m, exports: $m.exports, Math });',
    '    $schedObj = $m.exports;',
    '  }',
    '  const $rt = $rtMod.createStaticRuntime($jsnums, {',
    '    baseDir: process.cwd(),',
    `    urlFileMode: ${urlModeStr},`,
    '    cliArgs: process.argv.slice(1),',
    '    stdin: $stdinLines,',
    '    maxDepth: $schedObj && typeof $schedObj.initialGas === "function" ? Math.max(1, Math.min(2000, Math.floor(Number($schedObj.initialGas())))) : undefined,',
    '    initialGas: $schedObj && typeof $schedObj.initialRunGas === "function" ? Math.max(1, Math.floor(Number($schedObj.initialRunGas()))) : undefined,',
    '  });',
    `  const $entry = (${compiled.js})($rt);`,
    '  function $printChecks() {',
    '    const $cells = $rt.getStoreCells();',
    '    let $entries = null;',
    '    for (let i = 0; i < $cells.length; i++) {',
    '      const c = $cells[i];',
    '      if (!c || c.$ref !== true || !c.hasVal) continue;',
    '      let cur = c.val;',
    '      const rev = [];',
    '      let ok = false;',
    '      while (cur && cur.$tuple === true) {',
    '        if (cur.elems.length === 1 && cur.elems[0] === "__pyret_check_log_sentinel__") { ok = true; break; }',
    '        if (cur.elems.length === 2 && cur.elems[0] && cur.elems[0].$tuple === true && (cur.elems[0].elems.length === 4 || cur.elems[0].elems.length === 7)) {',
    '          const r = cur.elems[0].elems;',
    '          rev.push({ blockName: String(r[0]), loc: String(r[1]), passed: Boolean(r[2]), message: String(r[3]) });',
    '          cur = cur.elems[1]; continue;',
    '        }',
    '        break;',
    '      }',
    '      if (ok) { rev.reverse(); $entries = rev; break; }',
    '    }',
    '    if (!$entries) return 0;',
    '    const bMap = new Map(); const bOrd = []; let p = 0; let f = 0;',
    '    for (const e of $entries) {',
    '      if (e.passed) p++; else f++;',
    '      let b = bMap.get(e.blockName);',
    '      if (!b) { b = { name: e.blockName, passed: 0, failed: 0, tests: [] }; bMap.set(e.blockName, b); bOrd.push(b); }',
    '      if (e.passed) b.passed++; else b.failed++;',
    '      b.tests.push(e);',
    '    }',
    '    const tot = p + f;',
    `    const fmt = ${checksFormatStr};`,
    '    if (fmt === "json") {',
    '      process.stdout.write(JSON.stringify({ total: tot, passed: p, failed: f, blocks: bOrd }) + "\\n");',
    '    } else if (tot > 0) {',
    '      if (f === 0) {',
    '        process.stdout.write((tot === 1 ? "Looks shipshape, your test passed, mate!" : ("Looks shipshape, all " + tot + " tests passed, mate!")) + "\\n");',
    '      } else {',
    '        for (const b of bOrd) {',
    '          if (b.failed === 0) continue;',
    '          process.stdout.write("Check block: " + b.name + "\\n");',
    '          for (const t of b.tests) { if (!t.passed) process.stdout.write("  Test at " + t.loc + " failed: " + t.message + "\\n"); }',
    '        }',
    '        process.stdout.write(p + " passed, " + f + " failed in " + tot + " total tests.\\n");',
    '      }',
    '    }',
    '    return f > 0 ? 1 : 0;',
    '  }',
    '  (async function() {',
    '    try {',
    '      await $rt.runAsync($entry, { pauseSchedule: $schedObj });',
    '      const $chkCode = $printChecks();',
    '      if ($chkCode !== 0) process.exit($chkCode);',
    '    } catch (e) {',
    '      $printChecks();',
    '      if (e && e.isExit === true) {',
    '        if (!e.quietExit) {',
    '          const c = typeof e.exitCode === "number" ? e.exitCode : 0;',
    '          if (c === 0) process.stdout.write("Exited successfully with exit code 0\\n");',
    '          else process.stderr.write("Exited with exit code " + c + "\\n");',
    '        }',
    '        process.exit(typeof e.exitCode === "number" ? e.exitCode : 0);',
    '      }',
    '      process.stderr.write("The run ended in error: " + (e && e.message ? e.message : String(e)) + "\\n");',
    '      process.exit(1);',
    '    }',
    '  })();',
    '})();',
  ].join('\n');

  fsMod.mkdirSync(pathMod.dirname(pathMod.resolve(outfile)), { recursive: true });
  fsMod.writeFileSync(outfile, bundle, 'utf8');
}

export interface StaticReplResult {
  readonly ok: boolean;
  readonly isCompileError: boolean;
  readonly uri: string;
  readonly outcome?: CanonicalOutcome;
  readonly hasAnswer: boolean;
  readonly answer?: any;
  readonly rawValue?: any;
  readonly stdout: string;
  readonly checkResults?: CheckSummary;
  readonly error?: any;
  readonly message?: string;
  readonly pyretStack?: readonly string[];
  readonly stacktrace?: readonly string[];
}

export interface StaticReplSession {
  restart(defsSrc: string, turnOpts?: EvalStaticOptions): StaticReplResult;
  runInteraction(interSrc: string, turnOpts?: EvalStaticOptions): StaticReplResult;
  getRuntime(): any;
}

function formatReplStackFrame(rawFrame: string): string {
  const m = /^(.*):(\d+):(\d+)-\d+:\d+$/.exec(rawFrame);
  if (!m) return rawFrame;
  return `${m[1]}: line ${m[2]}, column ${m[3]}`;
}

export function createStaticRepl(baseOpts?: EvalStaticOptions): StaticReplSession {
  let session = new StaticModuleSession();
  let rt: any = undefined;
  let replScope: ReplScopeState | undefined = undefined;
  let replModules = new Map<string, any>();
  let interactionCount = 0;
  let executedModCount = 0;
  let accAdts: AdtDecl[] = [];
  let accFlatGvars = new Map<number, number>();
  let replPlacedInstances: { readonly inst: any; readonly meta: JsUnitLinkMeta }[] = [];

  function executeTurn(src: string, isRestart: boolean, turnOpts?: EvalStaticOptions): StaticReplResult {
    const effOpts: EvalStaticOptions = { ...baseOpts, ...turnOpts };
    if (isRestart) {
      session = new StaticModuleSession();
      rt = undefined;
      replScope = undefined;
      replModules = new Map<string, any>();
      interactionCount = 0;
      executedModCount = 0;
      accAdts = [];
      accFlatGvars = new Map<number, number>();
      replPlacedInstances = [];
    }

    const turnNum = isRestart ? 0 : interactionCount + 1;
    const turnUri = effOpts.uri ?? (isRestart ? 'definitions://' : `interactions://${turnNum}`);
    const prevModLen = session.modules.length;

    let meta;
    try {
      meta = elaborateSourceWithMeta(src, {
        ...effOpts,
        uri: turnUri,
        session,
        replTurn: {
          turnKey: turnUri,
          priorScope: replScope,
          replModules,
        },
      });
      verifyDagWithSessionAndLean(session, meta.dag, effOpts.skipLeanCheck);
    } catch (err: any) {
      session.truncate(prevModLen);
      const msg = err && err.message ? String(err.message) : String(err);
      return {
        ok: false,
        isCompileError: true,
        uri: turnUri,
        hasAnswer: false,
        stdout: '',
        error: err,
        message: msg,
      };
    }

    let capturedStdout = '';
    const outFn = (s: string): void => {
      capturedStdout += s;
      if (effOpts.stdout) effOpts.stdout(s);
    };
    if (!rt) {
      rt = effOpts.runtime ?? createRuntime({
        ...effOpts,
        stdout: outFn,
        maxDepth: effOpts.maxDepth,
        initialGas: effOpts.initialGas,
      });
    } else {
      rt.setStdout(outFn);
    }

    const newDepFactories: ((r: any, link?: JsModuleLinkInput) => any)[] = [];
    for (let i = executedModCount; i < session.modules.length; i++) {
      const cm = session.modules[i];
      if (!cm.jsFactory || !cm.jsCode || !cm.jsLinkMeta) {
        const res = compileModuleUnitWithMeta(cm.unit, accAdts, accFlatGvars);
        cm.jsCode = res.code;
        cm.jsLinkMeta = res.meta;
        cm.jsFactory = compileProgramFactory(cm.jsCode, cm.unit.name, res.meta);
      }
      newDepFactories.push(cm.jsFactory);
      for (const a of cm.unit.adts) accAdts.push(a);
    }

    const leafRes = compileModuleUnitWithMeta(meta.dag.leaf, accAdts, accFlatGvars);
    const leafFactory = compileProgramFactory(leafRes.code, meta.dag.leaf.name, leafRes.meta);

    if (meta.replCacheEntry) {
      meta.replCacheEntry.jsCode = leafRes.code;
      meta.replCacheEntry.jsLinkMeta = leafRes.meta;
      meta.replCacheEntry.jsFactory = leafFactory;
      for (const a of meta.replCacheEntry.unit.adts) accAdts.push(a);
      session.push(meta.replCacheEntry);
    }
    executedModCount = session.modules.length;
    if (!isRestart) {
      interactionCount = turnNum;
    }

    const entries = instantiateLinkedFactories(
      [...newDepFactories, leafFactory],
      rt,
      undefined,
      replPlacedInstances
    );
    if (!meta.replCacheEntry) {
      replPlacedInstances.pop();
    }
    const schedObj = resolvePauseScheduleObj(effOpts);
    try {
      const rawValue = rt.runSync(entries, {
        initialGas: effOpts.initialGas,
        shouldStop: effOpts.shouldStop,
        pauseSchedule: schedObj,
      });
      if (meta.replNextScope) {
        replScope = meta.replNextScope;
      }
      if (meta.replTurnExports) {
        replModules.set(turnUri, meta.replTurnExports);
      }
      const canonical = rt.toCanonicalValue(rawValue);
      const checkResults = extractCheckResultsFromRuntime(rt, effOpts.checksFormat);
      const hasAnswer = canonical.kind !== 'nothing';
      return {
        ok: true,
        isCompileError: false,
        uri: turnUri,
        outcome: { status: 'val', value: canonical },
        hasAnswer,
        answer: hasAnswer ? canonical : undefined,
        rawValue,
        stdout: capturedStdout,
        checkResults,
      };
    } catch (err: any) {
      const rawStack: string[] = Array.isArray(err?.pyretStack) ? err.pyretStack.map(String) : [];
      const formattedStack = rawStack.map(formatReplStackFrame);
      const msg = err && err.message ? String(err.message) : String(err);
      const isAllowedDyn = Boolean(err && typeof err.tag === 'string' && ALLOWED_DYN_ERRS.has(err.tag));
      return {
        ok: false,
        isCompileError: false,
        uri: turnUri,
        outcome: isAllowedDyn ? { status: 'dyn-err', err: err.tag as DynErrTag } : undefined,
        hasAnswer: false,
        stdout: capturedStdout,
        error: err,
        message: msg,
        pyretStack: rawStack,
        stacktrace: formattedStack,
      };
    }
  }

  return {
    restart(defsSrc: string, turnOpts?: EvalStaticOptions): StaticReplResult {
      return executeTurn(defsSrc, true, turnOpts);
    },
    runInteraction(interSrc: string, turnOpts?: EvalStaticOptions): StaticReplResult {
      return executeTurn(interSrc, false, turnOpts);
    },
    getRuntime(): any {
      return rt;
    },
  };
}
