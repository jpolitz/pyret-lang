import { jsnums } from '../interop/js-numbers';
import { compileProgramToJS, instantiateProgram } from './codegen';
import { elaborateSource, InferOptions } from './infer';
import { CanonicalOutcome, CoreProgram, DynErrTag, Ty } from './ir';
import { checkProgramCli, checkProgramWasm, getLoadedLeanWasm, initLeanWasm } from './lean-bridge';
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
  readonly stdin?: string[] | (() => string | Promise<string>);
  readonly promptHandler?: (msg: string) => string | Promise<string>;
  readonly cliArgs?: readonly string[];
  readonly imageUrls?: Record<string, string | { readonly width: number; readonly height: number; readonly pixels?: readonly number[] }>;
  readonly outputContainer?: any;
  readonly baseDir?: string;
  readonly reactorEvents?: readonly any[];
}

export function createRuntime(opts?: RuntimeOptions): any {
  const mod = getStaticRuntimeModule();
  return mod.createStaticRuntime(jsnums, opts);
}

export interface CompileStaticOptions extends InferOptions {
  readonly skipLeanCheck?: boolean;
}

export interface CompileStaticResult {
  readonly ir: CoreProgram;
  readonly wire: string;
  readonly js: string;
  readonly mainTy: Ty;
}

export function compileStatic(src: string, opts?: CompileStaticOptions): CompileStaticResult {
  const ir = elaborateSource(src, opts);
  if (!opts?.skipLeanCheck) {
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
  const wire = encodeProgram(ir);
  const js = compileProgramToJS(ir);
  return {
    ir,
    wire,
    js,
    mainTy: ir.mainTy,
  };
}

export interface EvalRuntimeOptions extends RuntimeOptions {
  readonly gasPerSlice?: number;
  readonly async?: boolean;
  readonly onYield?: () => void | Promise<void>;
  readonly shouldStop?: () => boolean;
  readonly runtime?: any;
}

export interface EvalStaticOptions extends CompileStaticOptions, EvalRuntimeOptions {}

export interface EvalProgramResult {
  readonly outcome: CanonicalOutcome;
  readonly rawValue?: any;
  readonly stdout: string;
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
  const entry = instantiateProgram(js, rt);
  try {
    const rawValue = rt.runSync(entry, {
      initialGas: opts?.initialGas,
      shouldStop: opts?.shouldStop,
    });
    const canonical = rt.toCanonicalValue(rawValue);
    return {
      outcome: { status: 'val', value: canonical },
      rawValue,
      stdout: capturedStdout,
    };
  } catch (err: any) {
    if (err && typeof err.tag === 'string' && ALLOWED_DYN_ERRS.has(err.tag)) {
      return {
        outcome: { status: 'dyn-err', err: err.tag as DynErrTag },
        stdout: capturedStdout,
      };
    }
    throw err;
  }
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
  const entry = instantiateProgram(js, rt);
  try {
    const rawValue = await rt.runAsync(entry, {
      gasPerSlice: opts?.gasPerSlice,
      onYield: opts?.onYield,
      shouldStop: opts?.shouldStop,
    });
    const canonical = rt.toCanonicalValue(rawValue);
    return {
      outcome: { status: 'val', value: canonical },
      rawValue,
      stdout: capturedStdout,
    };
  } catch (err: any) {
    if (err && typeof err.tag === 'string' && ALLOWED_DYN_ERRS.has(err.tag)) {
      return {
        outcome: { status: 'dyn-err', err: err.tag as DynErrTag },
        stdout: capturedStdout,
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
    } catch (_e) {
    }
  }
  const compiled = compileStatic(src, opts);
  const useAsync =
    opts?.async === true ||
    opts?.gasPerSlice !== undefined ||
    opts?.onYield !== undefined;
  const res = useAsync
    ? await evalStaticProgramAsync(compiled.ir, opts, compiled.js)
    : evalStaticProgramSync(compiled.ir, opts, compiled.js);
  return {
    ...compiled,
    ...res,
  };
}

export async function runStaticFileCli(
  filePath: string,
  stdout: (s: string) => void,
  stderr: (s: string) => void
): Promise<number> {
  const fsMod = require('fs');
  const src = fsMod.readFileSync(filePath, 'utf8');
  const res = await evalStaticString(src, { uri: filePath, stdout });
  if (res.outcome.status === 'dyn-err') {
    stderr(`The run ended in error: ${res.outcome.err}\n`);
    return 1;
  }
  return 0;
}

export function buildStaticStandaloneFile(filePath: string, outfile: string): void {
  const fsMod = require('fs');
  const pathMod = require('path');
  const src = fsMod.readFileSync(filePath, 'utf8');
  const compiled = compileStatic(src, { uri: filePath });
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

  const bundle = [
    '(function() {',
    '  let $jsnums = undefined;',
    '  function define(_name, factory) { $jsnums = typeof factory === "function" ? factory() : factory; }',
    '  define.amd = {};',
    jsNumsSrc,
    '  const $rtMod = (function() { const module = { exports: {} }; const exports = module.exports;',
    rtSrc,
    '    return module.exports; })();',
    '  const $rt = $rtMod.createStaticRuntime($jsnums);',
    `  const $entry = (${compiled.js})($rt);`,
    '  try {',
    '    $rt.runSync($entry);',
    '  } catch (e) {',
    '    process.stderr.write("The run ended in error: " + (e && e.message ? e.message : String(e)) + "\\n");',
    '    process.exit(1);',
    '  }',
    '})();',
  ].join('\n');

  fsMod.mkdirSync(pathMod.dirname(pathMod.resolve(outfile)), { recursive: true });
  fsMod.writeFileSync(outfile, bundle, 'utf8');
}
