import { jsnums } from '../interop/js-numbers';
import { compileProgramToJS, instantiateProgram } from './codegen';
import { elaborateSourceWithMeta, InferOptions } from './infer';
import { CanonicalOutcome, CoreProgram, DynErrTag, Ty } from './ir';
import { checkProgramCli, checkProgramWasm, getLoadedLeanWasm, initLeanWasm } from './lean-bridge';
import { saveCachedBuild, tryLoadCachedBuild, UrlFileMode } from './module-loader';
import { encodeProgram } from './wire';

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
}

export interface CompileStaticResult {
  readonly ir: CoreProgram;
  readonly wire: string;
  readonly js: string;
  readonly mainTy: Ty;
  readonly hasCheckLog?: boolean;
}

function verifyIrWithLean(ir: CoreProgram, skipLeanCheck?: boolean): void {
  if (skipLeanCheck) return;
  const wasmInst = getLoadedLeanWasm();
  if (wasmInst) {
    const chk = checkProgramWasm(ir, wasmInst);
    if (!chk.ok) {
      throw new Error(`Lean IR checker rejected elaborated program: ${chk.error}`);
    }
  } else if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const chk = checkProgramCli(ir);
    if (!chk.ok) {
      throw new Error(`Lean IR checker rejected elaborated program: ${chk.error}`);
    }
  }
}

export function compileStatic(src: string, opts?: CompileStaticOptions): CompileStaticResult {
  const cacheDir = opts?.compiledDir ?? opts?.compiledCache;
  const entryFile = opts?.filePath ?? opts?.uri;
  const flagsKey = `${opts?.checks ?? ''}|${Boolean(opts?.checkAll)}|${opts?.checkMode !== false}|${opts?.urlFileMode ?? 'local-if-present'}|${Boolean(opts?.noPrelude)}|${Boolean(opts?.allowShadow)}|${Boolean(opts?.emitTopLevelOutputs)}`;

  if (cacheDir && entryFile && typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    try {
      const absEntry = pathMod.resolve(entryFile);
      if (fsMod.existsSync(absEntry)) {
        const cached = tryLoadCachedBuild(cacheDir, absEntry, flagsKey);
        if (cached) {
          return {
            ir: cached.program,
            wire: encodeProgram(cached.program),
            js: cached.jsCode,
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
  const ir = meta.program;
  verifyIrWithLean(ir, opts?.skipLeanCheck);
  const wire = encodeProgram(ir);
  const js = compileProgramToJS(ir);

  if (
    cacheDir &&
    entryFile &&
    !sawRemoteUrl &&
    resolvedLocalPaths.length > 0 &&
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
        js,
        meta.hasCheckLog
      );
    } catch (_e) {}
  }

  return {
    ir,
    wire,
    js,
    mainTy: ir.mainTy,
    hasCheckLog: meta.hasCheckLog,
  };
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

export function evalStaticProgramSync(
  ir: CoreProgram,
  opts?: EvalRuntimeOptions,
  precompiledJs?: string
): EvalProgramResult {
  const js = precompiledJs ?? compileProgramToJS(ir);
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
  const entry = instantiateProgram(js, rt);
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
  return evalStaticProgramSync(compiled.ir, opts, compiled.js);
}

export async function evalStaticProgramAsync(
  ir: CoreProgram,
  opts?: EvalRuntimeOptions,
  precompiledJs?: string
): Promise<EvalProgramResult> {
  const js = precompiledJs ?? compileProgramToJS(ir);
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
  const entry = instantiateProgram(js, rt);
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
  const res = evalStaticProgramSync(compiled.ir, opts, compiled.js);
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
    ? await evalStaticProgramAsync(compiled.ir, opts, compiled.js)
    : evalStaticProgramSync(compiled.ir, opts, compiled.js);
  return {
    ...compiled,
    ...res,
  };
}

export interface StaticCliOptions {
  readonly cliArgs?: readonly string[];
  readonly urlFileMode?: UrlFileMode;
  readonly compiledDir?: string;
  readonly checks?: string;
  readonly checkAll?: boolean;
  readonly checkMode?: boolean;
  readonly checksFormat?: string;
  readonly allowShadow?: boolean;
  readonly pauseSchedulePath?: string;
  readonly stdinText?: string;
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
      checks: cliOpts?.checks,
      checkAll: cliOpts?.checkAll,
      checkMode: cliOpts?.checkMode,
      allowShadow: cliOpts?.allowShadow,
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
    const res = await evalStaticProgramAsync(compiled.ir, runOpts, compiled.js);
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
    checks: cliOpts?.checks,
    checkAll: cliOpts?.checkAll,
    checkMode: cliOpts?.checkMode,
    allowShadow: cliOpts?.allowShadow,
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
