import * as fs from 'fs';
import * as path from 'path';
import { initLeanWasm } from './static/lean-bridge';
import {
  buildStaticStandaloneFile,
  compileStaticCheckOnly,
  evalStaticProgramAsync,
  runStaticFileCli,
  StaticCliOptions,
} from './static/runner';

export interface StaticPyretCliDefaults {
  readonly precompiledTroveDirs?: readonly string[];
  readonly version?: string;
  readonly localCacheRootName?: string;
}

function findExistingUpwardDir(startDir: string, dirName: string): string | undefined {
  let cur = path.resolve(startDir);
  for (;;) {
    const candidate = path.join(cur, dirName);
    try {
      if (fs.existsSync(candidate) && fs.statSync(candidate).isDirectory()) {
        return candidate;
      }
    } catch (_e) {}
    const parent = path.dirname(cur);
    if (parent === cur) return undefined;
    cur = parent;
  }
}

function discoverDefaultPrecompiledDirs(extra?: readonly string[]): string[] {
  const candidates: string[] = [];
  if (extra) {
    for (const d of extra) {
      if (d) candidates.push(path.resolve(d));
    }
  }
  candidates.push(
    path.resolve(__dirname, '..', '..', 'precompiled-trove'),
    path.resolve(__dirname, '..', '..', 'build', 'precompiled-trove'),
    path.resolve(__dirname, '..', '..', '..', 'precompiled-trove')
  );
  const out: string[] = [];
  for (const c of candidates) {
    try {
      if (!out.includes(c) && fs.existsSync(c) && fs.statSync(c).isDirectory()) {
        out.push(c);
      }
    } catch (_e) {}
  }
  return out;
}

function readPackageVersion(overrideVersion?: string): string {
  if (overrideVersion) return overrideVersion;
  const candidates = [
    path.resolve(__dirname, '..', '..', '..', '..', 'package.json'),
    path.resolve(__dirname, '..', '..', '..', 'package.json'),
  ];
  for (const p of candidates) {
    try {
      if (fs.existsSync(p)) {
        const pkg = JSON.parse(fs.readFileSync(p, 'utf8'));
        if (pkg && typeof pkg.version === 'string') return pkg.version;
      }
    } catch (_e) {}
  }
  return '0.1.0';
}

function formatUsage(version: string): string {
  return [
    `Static Pyret CLI v${version}`,
    '',
    'Usage:',
    '  static-pyret [options] <file.arr> [program-args...]',
    '  static-pyret -c <file.arr>',
    '  static-pyret -o <out.jarr> <file.arr>',
    '',
    'Options:',
    '  -h, --help                         Show this usage summary',
    '  -v, --version                      Print version',
    '  -p, --program, --run <file.arr>    Program file to compile and run',
    '  -c, --check-only, --norun          Type-check and verify without running',
    '  -o, --outfile <file.jarr>          Write standalone runnable JS bundle',
    '  --build-runnable <file.arr>        Build standalone JS bundle without running',
    '  -e, --checks <mode>                all | main | none | only:<pattern> (default: main)',
    '  -f, --checks-format <fmt>          text | json (default: text)',
    '  -k, --no-check-mode                Skip check blocks',
    '  --check-all                        Run check blocks in all imported user modules',
    '  --allow-shadow                     Allow variable shadowing',
    '  --compiled-dir <dir>               Writable module cache dir (default: .pyret/compiled)',
    '  --compiled-read-only-dir <dir>     Read-only precompiled cache dir (repeatable)',
    '  --no-cache                         Disable writing to .pyret/compiled',
    '  --clean                            Clear .pyret/compiled cache directory',
    '  --verify-all                       Re-verify all cached module bodies in Lean WASM',
    '  --require-context                  Require explicit use context header',
    '  --url-file-mode <mode>             local-if-present | all-remote | all-local',
    '  --pause-schedule <file.js>         JS pause schedule file',
    '  -q, --quiet                        Suppress informational status messages',
    '',
  ].join('\n');
}

export async function runStaticPyretCli(
  argv: readonly string[],
  defaults?: StaticPyretCliDefaults,
  stdout: (s: string) => void = (s) => process.stdout.write(s),
  stderr: (s: string) => void = (s) => process.stderr.write(s)
): Promise<number> {
  const version = readPackageVersion(defaults?.version);
  const localRootName = defaults?.localCacheRootName ?? '.pyret';

  let showHelp = false;
  let showVersion = false;
  let checkOnly = false;
  let buildRunnableOnly = false;
  let noCheckMode = false;
  let checkAll = false;
  let allowShadow = false;
  let noCache = false;
  let doClean = false;
  let verifyAllModules = false;
  let requireContextHeader = false;
  let quiet = false;
  let targetFile: string | undefined = undefined;
  let outfile: string | undefined = undefined;
  let checks: string | undefined = undefined;
  let checksFormat = 'text';
  let explicitCompiledDir: string | undefined = undefined;
  const extraReadOnlyDirs: string[] = [];
  let urlFileMode: 'all-remote' | 'all-local' | 'local-if-present' = 'local-if-present';
  let pauseSchedulePath: string | undefined = undefined;
  const programArgs: string[] = [];

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--') {
      for (let j = i + 1; j < argv.length; j++) {
        if (targetFile === undefined) targetFile = argv[j];
        else programArgs.push(argv[j]);
      }
      break;
    }
    if (arg === '-h' || arg === '--help' || arg === '-help') {
      showHelp = true;
      continue;
    }
    if (arg === '-v' || arg === '--version' || arg === '-version') {
      showVersion = true;
      continue;
    }
    if (arg === '-static' || arg === '--static') {
      continue;
    }
    if (arg === '-q' || arg === '--quiet' || arg === '-no-display-progress' || arg === '--no-display-progress') {
      quiet = true;
      continue;
    }
    if (arg === '-c' || arg === '--check-only' || arg === '--norun' || arg === '-norun') {
      checkOnly = true;
      continue;
    }
    if (arg === '--build' || arg === '-build') {
      checkOnly = true;
      if (i + 1 < argv.length && !argv[i + 1].startsWith('-') && targetFile === undefined) {
        targetFile = argv[++i];
      }
      continue;
    }
    if (arg === '--build-runnable' || arg === '-build-runnable') {
      buildRunnableOnly = true;
      checkOnly = true;
      if (i + 1 >= argv.length) {
        stderr('Missing file argument for --build-runnable\n');
        return 1;
      }
      targetFile = argv[++i];
      continue;
    }
    if (arg === '-p' || arg === '--program' || arg === '--run' || arg === '-run') {
      if (i + 1 >= argv.length) {
        stderr(`Missing file argument for ${arg}\n`);
        return 1;
      }
      targetFile = argv[++i];
      continue;
    }
    if (arg === '-o' || arg === '--outfile' || arg === '-outfile') {
      if (i + 1 >= argv.length) {
        stderr(`Missing path argument for ${arg}\n`);
        return 1;
      }
      outfile = argv[++i];
      continue;
    }
    if (arg === '-e' || arg === '--checks' || arg === '-checks') {
      if (i + 1 >= argv.length) {
        stderr(`Missing mode argument for ${arg}\n`);
        return 1;
      }
      checks = argv[++i];
      continue;
    }
    if (arg === '-f' || arg === '--checks-format' || arg === '-checks-format') {
      if (i + 1 >= argv.length) {
        stderr(`Missing format argument for ${arg}\n`);
        return 1;
      }
      checksFormat = argv[++i];
      continue;
    }
    if (arg === '-k' || arg === '--no-check-mode' || arg === '-no-check-mode' || arg === '-library' || arg === '--library') {
      noCheckMode = true;
      continue;
    }
    if (arg === '--check-all' || arg === '-check-all') {
      checkAll = true;
      continue;
    }
    if (arg === '--allow-shadow' || arg === '-allow-shadow') {
      allowShadow = true;
      continue;
    }
    if (arg === '--compiled-dir' || arg === '-compiled-dir') {
      if (i + 1 >= argv.length) {
        stderr(`Missing directory argument for ${arg}\n`);
        return 1;
      }
      explicitCompiledDir = argv[++i];
      continue;
    }
    if (arg === '--compiled-read-only-dir' || arg === '-compiled-read-only-dir') {
      if (i + 1 >= argv.length) {
        stderr(`Missing directory argument for ${arg}\n`);
        return 1;
      }
      extraReadOnlyDirs.push(path.resolve(argv[++i]));
      continue;
    }
    if (arg === '--no-cache') {
      noCache = true;
      continue;
    }
    if (arg === '--clean' || arg === '-n') {
      doClean = true;
      continue;
    }
    if (arg === '--verify-all') {
      verifyAllModules = true;
      continue;
    }
    if (arg === '--require-context') {
      requireContextHeader = true;
      continue;
    }
    if (arg === '--url-file-mode' || arg === '-url-file-mode') {
      if (i + 1 >= argv.length) {
        stderr(`Missing mode argument for ${arg}\n`);
        return 1;
      }
      const mode = argv[++i];
      if (mode !== 'all-remote' && mode !== 'all-local' && mode !== 'local-if-present') {
        stderr(`Unknown url-file-mode: ${mode}\n`);
        return 1;
      }
      urlFileMode = mode;
      continue;
    }
    if (arg === '--pause-schedule' || arg === '-pause-schedule') {
      if (i + 1 >= argv.length) {
        stderr(`Missing file argument for ${arg}\n`);
        return 1;
      }
      pauseSchedulePath = argv[++i];
      continue;
    }
    if (arg.startsWith('-') && targetFile === undefined) {
      stderr(`Unknown option: ${arg}\n\n${formatUsage(version)}`);
      return 1;
    }
    if (targetFile === undefined) {
      targetFile = arg;
    } else {
      programArgs.push(arg);
    }
  }

  if (showHelp) {
    stdout(formatUsage(version));
    return 0;
  }
  if (showVersion) {
    stdout(`Static Pyret CLI v${version}\n`);
    return 0;
  }

  if (checks !== undefined && noCheckMode && checks !== 'none') {
    stderr(`Can't use --checks ${checks} with --no-check-mode\n`);
    return 1;
  }
  if (checks !== undefined && checkAll && checks !== 'all') {
    stderr(`Can't use --checks ${checks} with --check-all\n`);
    return 1;
  }

  const foundLocalRoot = findExistingUpwardDir(process.cwd(), localRootName);
  const localRootDir = foundLocalRoot ?? path.join(process.cwd(), localRootName);
  const resolvedCompiledDir = noCache
    ? undefined
    : explicitCompiledDir !== undefined
    ? path.resolve(explicitCompiledDir)
    : path.join(localRootDir, 'compiled');

  if (doClean) {
    const dirToClean = explicitCompiledDir !== undefined ? path.resolve(explicitCompiledDir) : path.join(localRootDir, 'compiled');
    try {
      if (fs.existsSync(dirToClean)) {
        fs.rmSync(dirToClean, { recursive: true, force: true });
      }
    } catch (e: any) {
      stderr(`Failed to clean cache directory '${dirToClean}': ${e && e.message ? e.message : String(e)}\n`);
      return 1;
    }
    if (targetFile === undefined) {
      if (!quiet) stdout(`Cleaned ${dirToClean}\n`);
      return 0;
    }
  }

  if (targetFile === undefined) {
    stderr(formatUsage(version));
    return 1;
  }

  const absTarget = path.resolve(targetFile);
  if (!fs.existsSync(absTarget)) {
    stderr(`File not found: ${targetFile}\n`);
    return 1;
  }

  const readOnlyDirs = discoverDefaultPrecompiledDirs([
    ...(defaults?.precompiledTroveDirs ?? []),
    ...extraReadOnlyDirs,
  ]);

  const cliOpts: StaticCliOptions = {
    cliArgs: [targetFile, ...programArgs],
    urlFileMode,
    compiledDir: resolvedCompiledDir,
    compiledReadOnlyDirs: readOnlyDirs.length > 0 ? readOnlyDirs : undefined,
    checks,
    checkAll,
    checkMode: !noCheckMode,
    checksFormat,
    allowShadow,
    pauseSchedulePath,
    requireContextHeader,
    verifyAllModules,
  };

  try {
    await initLeanWasm();
  } catch (_e) {}

  if (buildRunnableOnly || (checkOnly && outfile !== undefined)) {
    const resolvedOut = outfile ?? `${targetFile}.jarr`;
    try {
      buildStaticStandaloneFile(absTarget, resolvedOut, cliOpts);
      return 0;
    } catch (err: any) {
      stderr((err && err.message ? err.message : String(err)) + '\n');
      return 1;
    }
  }

  if (checkOnly) {
    return await compileStaticCheckOnly(absTarget, stdout, stderr, {
      ...cliOpts,
      quiet: true,
    });
  }

  if (outfile !== undefined) {
    let pipedStdin: string | undefined = undefined;
    if (!process.stdin.isTTY) {
      try {
        pipedStdin = fs.readFileSync(0, 'utf8');
      } catch (_e) {}
    }
    try {
      const compiled = buildStaticStandaloneFile(absTarget, outfile, cliOpts);
      const res = await evalStaticProgramAsync(compiled.ir, {
        stdout,
        baseDir: process.cwd(),
        urlFileMode,
        cliArgs: [targetFile, ...programArgs],
        stdin: pipedStdin !== undefined ? pipedStdin.split(/\r?\n/) : undefined,
        checksFormat,
        async: true,
      });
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

  return await runStaticFileCli(absTarget, stdout, stderr, cliOpts);
}

if (require.main === module) {
  runStaticPyretCli(process.argv.slice(2)).then(
    (code) => process.exit(code),
    (err) => {
      process.stderr.write((err && err.message ? err.message : String(err)) + '\n');
      process.exit(1);
    }
  );
}
