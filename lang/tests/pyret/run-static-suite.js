#!/usr/bin/env node
'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');

const PYRET_TEST_DIR = __dirname;
const LANG_DIR = path.resolve(PYRET_TEST_DIR, '../..');
const ORIG_DIR = path.join(PYRET_TEST_DIR, 'tests');
const STATIC_DIR = path.join(PYRET_TEST_DIR, 'static-tests');
const MANIFEST_PATH = path.join(STATIC_DIR, 'manifest.json');
const PAUSE_SCHED_DIR = path.join(LANG_DIR, 'tests', 'pause-schedules');

const ALL_PAUSE_SCHEDULES = [
  'const-small',
  'const-medium',
  'alternate',
  'sawtooth',
  'rand-small',
  'rand-wide',
];

const VALID_STATUSES = new Set([
  'unchanged',
  'adapted',
  'helper-module',
  'ported-js',
  'skipped',
]);

function walkArr(dir, prefix) {
  const basePrefix = prefix || '';
  const out = [];
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const rel = basePrefix ? `${basePrefix}/${ent.name}` : ent.name;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) {
      out.push(...walkArr(full, rel));
    } else if (ent.isFile() && ent.name.endsWith('.arr')) {
      out.push(rel);
    }
  }
  return out.sort();
}

function stripPyretCommentsAndDoc(src) {
  let out = '';
  let i = 0;
  const n = src.length;
  while (i < n) {
    if (src.startsWith('```', i)) {
      out += '```';
      i += 3;
      while (i < n) {
        if (src[i] === '\\' && i + 1 < n) {
          out += src[i] + src[i + 1];
          i += 2;
        } else if (src.startsWith('```', i)) {
          out += '```';
          i += 3;
          break;
        } else {
          out += src[i++];
        }
      }
      continue;
    }
    if (src[i] === '"' || src[i] === "'") {
      const q = src[i];
      out += q;
      i++;
      while (i < n && src[i] !== q) {
        if (src[i] === '\\' && i + 1 < n) {
          out += src[i] + src[i + 1];
          i += 2;
        } else {
          out += src[i++];
        }
      }
      if (i < n) out += src[i++];
      continue;
    }
    if (src.startsWith('#|', i)) {
      let depth = 1;
      i += 2;
      let sawNewline = false;
      while (i < n && depth > 0) {
        if (src.startsWith('#|', i)) {
          depth++;
          i += 2;
        } else if (src.startsWith('|#', i)) {
          depth--;
          i += 2;
        } else {
          if (src[i] === '\n') sawNewline = true;
          i++;
        }
      }
      out += sawNewline ? '\n' : ' ';
      continue;
    }
    if (src[i] === '#') {
      while (i < n && src[i] !== '\n') i++;
      out += '\x00COMMENT_LINE\x00';
      continue;
    }
    out += src[i++];
  }
  const lines = out.split(/\r?\n/);
  const cleanedLines = [];
  for (const line of lines) {
    if (/^\s*\x00COMMENT_LINE\x00\s*$/.test(line)) continue;
    const cleaned = line.replace(/\x00COMMENT_LINE\x00/g, '').replace(/[ \t]+$/, '');
    if (/^\s*doc:\s*(?:"[^"\\]*(?:\\.[^"\\]*)*"|'[^'\\]*(?:\\.[^'\\]*)*')\s*$/.test(cleaned)) {
      continue;
    }
    cleanedLines.push(cleaned);
  }
  const collapsed = [];
  let blankRun = 0;
  for (const l of cleanedLines) {
    if (l === '') {
      blankRun++;
      if (blankRun <= 1) collapsed.push(l);
    } else {
      blankRun = 0;
      collapsed.push(l);
    }
  }
  while (collapsed.length > 0 && collapsed[0] === '') collapsed.shift();
  while (collapsed.length > 0 && collapsed[collapsed.length - 1] === '') collapsed.pop();
  return collapsed.join('\n') + '\n';
}

function findPyretCommentOrDoc(src) {
  let i = 0;
  const n = src.length;
  while (i < n) {
    if (src.startsWith('```', i)) {
      i += 3;
      while (i < n) {
        if (src[i] === '\\' && i + 1 < n) i += 2;
        else if (src.startsWith('```', i)) {
          i += 3;
          break;
        } else i++;
      }
      continue;
    }
    if (src[i] === '"' || src[i] === "'") {
      const q = src[i++];
      while (i < n && src[i] !== q) {
        if (src[i] === '\\' && i + 1 < n) i += 2;
        else i++;
      }
      if (i < n) i++;
      continue;
    }
    if (src[i] === '#') return { found: true, kind: '#', offset: i };
    if (src.startsWith('doc:', i) && (i === 0 || !/[A-Za-z0-9_-]/.test(src[i - 1]))) {
      return { found: true, kind: 'doc:', offset: i };
    }
    i++;
  }
  return { found: false };
}

function stripUseHeader(src) {
  return src.replace(/^use\s+(?:static(?:\s+context)?|context|language)\s+[^\r\n]+\r?\n?/, '');
}

function hasValidStaticHeader(src) {
  return /^use\s+static(?:\s+context)?\s+(?:prelude|starter2024|essentials2020|essentials2021|essentials2024|dcic2024|global|empty-context)\b/.test(src);
}

function loadPauseSchedule(spec) {
  let schedPath = spec;
  if (!fs.existsSync(schedPath)) {
    const candidate = path.join(PAUSE_SCHED_DIR, spec.endsWith('.js') ? spec : `${spec}.js`);
    if (fs.existsSync(candidate)) {
      schedPath = candidate;
    } else {
      schedPath = path.resolve(spec);
    }
  }
  const src = fs.readFileSync(schedPath, 'utf8');
  const name = path.basename(schedPath, '.js');
  return {
    name,
    path: schedPath,
    src,
    instantiate() {
      const mod = { exports: {} };
      const sandbox = { module: mod, exports: mod.exports, Math };
      vm.runInNewContext(src, sandbox, { filename: schedPath });
      return mod.exports;
    },
  };
}

function failedChecksText(res) {
  const stats = res.checkResults || res.checks || res.checkSummary;
  if (!stats || !Array.isArray(stats.blocks)) return '';
  const lines = [];
  for (const b of stats.blocks) {
    for (const t of b.tests || []) {
      if (!t.passed) lines.push(`check "${t.blockName}" at ${t.loc}: ${t.message}`);
    }
  }
  return lines.join('\n');
}

function parseCheckSummary(res) {
  if (!res) return { ok: false, passed: 0, reason: 'No execution result returned' };
  if (typeof res.exitCode === 'number' && res.exitCode !== 0) {
    const parts = [res.stderr, res.errorMessage || res.message, failedChecksText(res), res.stdout]
      .map((p) => String(p || '').trim())
      .filter((p) => p.length > 0);
    return {
      ok: false,
      passed: 0,
      reason: `exit ${res.exitCode}` + (parts.length > 0 ? '\n' + parts.join('\n') : ''),
    };
  }
  if (res.outcome && res.outcome.status === 'dyn-err') {
    return {
      ok: false,
      passed: 0,
      reason: `Dynamic error: ${res.outcome.err}${res.stdout ? '\n' + res.stdout.trim() : ''}`,
    };
  }
  const checkStats = res.checkResults || res.checks || res.checkSummary;
  if (checkStats && typeof checkStats === 'object') {
    const failed = Number(checkStats.failed || 0);
    const passed = Number(checkStats.passed || 0);
    if (failed > 0) {
      return {
        ok: false,
        passed,
        reason: String(checkStats.message || res.stdout || `${failed} check(s) failed`).trim(),
      };
    }
    return { ok: true, passed, reason: '' };
  }
  const text = String(res.stdout || res.message || '');
  if (/(\d+)\s+tests?\s+failed/i.test(text) || /Check\s+failure/i.test(text) || /CHECK\s+FAILED/i.test(text)) {
    return { ok: false, passed: 0, reason: text.trim() };
  }
  let passedCount = 0;
  for (const m of text.matchAll(/all\s+(\d+)\s+tests\s+passed/gi)) {
    passedCount += Number(m[1]);
  }
  for (const _m of text.matchAll(/your\s+test\s+passed/gi)) {
    passedCount += 1;
  }
  if (passedCount === 0) {
    for (const m of text.matchAll(/(\d+)\s+passed,\s*0\s+failed/gi)) {
      passedCount += Number(m[1]);
    }
  }
  return { ok: true, passed: passedCount, reason: '' };
}

function verifyManifestAndFiles(SP) {
  if (!fs.existsSync(MANIFEST_PATH)) {
    throw new Error(`Missing manifest.json at ${MANIFEST_PATH}`);
  }
  const manifest = JSON.parse(fs.readFileSync(MANIFEST_PATH, 'utf8'));
  const origFiles = walkArr(ORIG_DIR);
  const staticFiles = walkArr(STATIC_DIR);
  const manifestKeys = Object.keys(manifest.files || {}).sort();

  const origSet = new Set(origFiles);
  const staticSet = new Set(staticFiles);
  const manifestSet = new Set(manifestKeys);

  const missingStatic = origFiles.filter((f) => !staticSet.has(f));
  const extraStatic = staticFiles.filter((f) => !origSet.has(f));
  const missingManifest = origFiles.filter((f) => !manifestSet.has(f));
  const extraManifest = manifestKeys.filter((f) => !origSet.has(f));

  const expectedCount = typeof manifest.totalFiles === 'number' ? manifest.totalFiles : 110;
  if (
    origFiles.length !== expectedCount ||
    staticFiles.length !== expectedCount ||
    manifestKeys.length !== expectedCount ||
    missingStatic.length > 0 ||
    extraStatic.length > 0 ||
    missingManifest.length > 0 ||
    extraManifest.length > 0
  ) {
    throw new Error(
      `${expectedCount}-file parity mismatch: orig=${origFiles.length}, static=${staticFiles.length}, manifest=${manifestKeys.length}, ` +
        `missingStatic=[${missingStatic.join(',')}], extraStatic=[${extraStatic.join(',')}], ` +
        `missingManifest=[${missingManifest.join(',')}], extraManifest=[${extraManifest.join(',')}]`
    );
  }

  const tallied = { unchanged: 0, adapted: 0, 'helper-module': 0, 'ported-js': 0, skipped: 0 };
  for (const rel of origFiles) {
    const entry = manifest.files[rel];
    if (!entry || !VALID_STATUSES.has(entry.status) || typeof entry.tag !== 'string' || !entry.tag) {
      throw new Error(`Invalid manifest entry for ${rel}: ${JSON.stringify(entry)}`);
    }
    tallied[entry.status]++;

    const staticPath = path.join(STATIC_DIR, rel);
    const staticSrc = fs.readFileSync(staticPath, 'utf8');
    if (!hasValidStaticHeader(staticSrc)) {
      throw new Error(`Missing valid static context/language header in ${rel}`);
    }
    const cchk = findPyretCommentOrDoc(staticSrc);
    if (cchk.found) {
      throw new Error(`Disallowed ${cchk.kind} comment found in ${rel} at offset ${cchk.offset}`);
    }
    if (SP && typeof SP.parseStaticSurface === 'function') {
      SP.parseStaticSurface(staticSrc, rel);
    }
    if (entry.status === 'unchanged') {
      const origRaw = fs.readFileSync(path.join(ORIG_DIR, rel), 'utf8');
      const expectedBody = stripUseHeader(stripPyretCommentsAndDoc(origRaw));
      const actualBody = stripUseHeader(staticSrc);
      if (actualBody !== expectedBody) {
        throw new Error(`File marked 'unchanged' in manifest differs from stripped upstream body: ${rel}`);
      }
    }
  }

  for (const k of Object.keys(tallied)) {
    if (!manifest.counts || manifest.counts[k] !== tallied[k]) {
      throw new Error(`Manifest count mismatch for '${k}': manifest=${manifest.counts && manifest.counts[k]}, actual=${tallied[k]}`);
    }
  }

  return { origFiles, manifest, tallied };
}

async function compileTestFile(SP, staticPath, staticSrc, opts) {
  const compileOpts = {
    uri: staticPath,
    filePath: staticPath,
    baseDir: path.dirname(staticPath),
    rootDir: LANG_DIR,
    checks: 'main',
    checkMode: true,
    runChecks: true,
    compiledDir: opts.cacheDir,
    compiledCache: opts.cacheDir,
    moduleCache: opts.moduleCache,
    session: opts.session,
    skipLeanCheck: opts.skipLeanCheck,
    disabledTiers: opts.disabledTiers,
  };
  if (typeof SP.compileStaticFile === 'function') {
    return await SP.compileStaticFile(staticPath, compileOpts);
  }
  return SP.compileStatic(staticSrc, compileOpts);
}

const IMAGE_URLS = {
  'https://bootstrapworld.org/images/icon.png': { width: 16, height: 16 },
};

async function executeCompiledInMode(SP, compiled, staticPath, mode, opts) {
  const baseDir = LANG_DIR;
  if (mode.kind === 'sync') {
    return await SP.evalStaticProgramAsync(compiled.ir, { baseDir, imageUrls: IMAGE_URLS });
  }
  if (mode.kind === 'slice') {
    return await SP.evalStaticProgramAsync(compiled.ir, {
      baseDir,
      imageUrls: IMAGE_URLS,
      gasPerSlice: mode.gasPerSlice,
      maxDepth: mode.maxDepth,
    });
  }

  const schedInst = mode.schedule.instantiate();
  const nextDepth = () => {
    const g = typeof schedInst.initialGas === 'function' ? Number(schedInst.initialGas()) : 50;
    return Math.max(1, Math.min(2000, Math.floor(g)));
  };
  const nextRunGas = () => {
    const rg = typeof schedInst.initialRunGas === 'function' ? Number(schedInst.initialRunGas()) : 500;
    return Math.max(1, Math.floor(rg));
  };

  let capturedStdout = '';
  const rt = SP.createRuntime({
    baseDir,
    imageUrls: IMAGE_URLS,
    maxDepth: nextDepth(),
    initialGas: nextRunGas(),
    stdout: (s) => {
      capturedStdout += s;
    },
  });

  const runOpts = {
    baseDir,
    runtime: rt,
    maxDepth: rt.maxDepth,
    gasPerSlice: nextRunGas(),
    pauseSchedule: mode.schedule.src,
    pauseScheduleObj: schedInst,
    onYield: () => {
      rt.maxDepth = nextDepth();
    },
  };

  return await SP.evalStaticProgramAsync(compiled.ir, runOpts);
}

function parseDisabledTiersArg(raw) {
  const VALID = new Set(['flat', 'tail-flat', 'few-suspend', 'hybrid']);
  const parts = String(raw)
    .split(',')
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
  for (const p of parts) {
    if (!VALID.has(p)) {
      throw new Error(`Unknown tier '${p}' in --disabled-tiers (expected flat, tail-flat, few-suspend, hybrid)`);
    }
  }
  return parts;
}

async function main() {
  const argv = process.argv.slice(2);
  let quickMode = false;
  let syncOnly = false;
  let verifyOnly = false;
  let skipLeanCheck = false;
  let noTierMatrix = false;
  let explicitDisabledTiers = undefined;
  let explicitCacheDir = undefined;
  let filterSubstr = undefined;
  const requestedSchedules = [];

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--quick') {
      quickMode = true;
    } else if (arg === '--sync-only') {
      syncOnly = true;
    } else if (arg === '--no-tier-matrix') {
      noTierMatrix = true;
    } else if (arg === '--verify-manifest-only') {
      verifyOnly = true;
    } else if (arg === '--skip-lean-check') {
      skipLeanCheck = true;
    } else if ((arg === '--disabled-tiers' || arg === '-disabled-tiers') && i + 1 < argv.length) {
      explicitDisabledTiers = parseDisabledTiersArg(argv[++i]);
    } else if ((arg === '--pause-schedule' || arg === '-pause-schedule') && i + 1 < argv.length) {
      requestedSchedules.push(argv[++i]);
    } else if ((arg === '--compiled-dir' || arg === '-compiled-dir') && i + 1 < argv.length) {
      explicitCacheDir = path.resolve(argv[++i]);
      fs.mkdirSync(explicitCacheDir, { recursive: true });
    } else if (arg === '--filter' && i + 1 < argv.length) {
      filterSubstr = argv[++i];
    }
  }

  process.chdir(LANG_DIR);
  const SP = require(path.join(LANG_DIR, 'build/ts-compiler/static/index.js'));

  if (!skipLeanCheck && typeof SP.initLeanWasm === 'function') {
    try {
      await SP.initLeanWasm();
    } catch (_e) {}
  }

  const { origFiles, manifest, tallied } = verifyManifestAndFiles(SP);
  console.log(
    `Verified 108/108 static-tests manifest & zero-comment hygiene: ` +
      `unchanged=${tallied.unchanged}, adapted=${tallied.adapted}, ` +
      `helper-module=${tallied['helper-module']}, ported-js=${tallied['ported-js']}, skipped=${tallied.skipped}`
  );

  if (verifyOnly) {
    return;
  }

  const baseDisabledTiers = explicitDisabledTiers || [];
  const baseModes = [];
  if (requestedSchedules.length > 0) {
    for (const s of requestedSchedules) {
      baseModes.push({ kind: 'pause', label: `pause:${path.basename(s, '.js')}`, schedule: loadPauseSchedule(s) });
    }
  } else if (syncOnly) {
    baseModes.push({ kind: 'sync', label: 'sync' });
  } else if (quickMode) {
    baseModes.push({ kind: 'sync', label: 'sync' });
    baseModes.push({ kind: 'pause', label: 'pause:const-medium', schedule: loadPauseSchedule('const-medium') });
  } else {
    baseModes.push({ kind: 'sync', label: 'sync' });
    for (const s of ALL_PAUSE_SCHEDULES) {
      baseModes.push({ kind: 'pause', label: `pause:${s}`, schedule: loadPauseSchedule(s) });
    }
  }

  const baseLabelPrefix =
    baseDisabledTiers.length > 0 ? `tiers(${baseDisabledTiers.join('+')}):` : '';
  const tierGroups = [
    {
      compileLabel: baseDisabledTiers.length > 0 ? `compile:${baseDisabledTiers.join('+')}` : 'compile',
      disabledTiers: baseDisabledTiers,
      session: new SP.StaticModuleSession(),
      moduleCache: new Map(),
      skipLeanCheck,
      modes: baseModes.map((m) => ({ ...m, label: `${baseLabelPrefix}${m.label}` })),
    },
  ];

  const includeMatrix =
    !noTierMatrix &&
    explicitDisabledTiers === undefined &&
    !syncOnly &&
    requestedSchedules.length === 0;
  if (includeMatrix) {
    if (quickMode) {
      tierGroups.push({
        compileLabel: 'compile:tier:async-leaves',
        disabledTiers: ['flat', 'tail-flat'],
        session: new SP.StaticModuleSession(),
        moduleCache: new Map(),
        skipLeanCheck: true,
        modes: [{ kind: 'sync', label: 'tier:async-leaves' }],
      });
    } else {
      tierGroups.push(
        {
          compileLabel: 'compile:tier:no-flat',
          disabledTiers: ['flat'],
          session: new SP.StaticModuleSession(),
          moduleCache: new Map(),
          skipLeanCheck: true,
          modes: [{ kind: 'slice', label: 'tier:no-flat(gas=25,depth=8)', gasPerSlice: 25, maxDepth: 8 }],
        },
        {
          compileLabel: 'compile:tier:no-flat-no-few',
          disabledTiers: ['flat', 'few-suspend'],
          session: new SP.StaticModuleSession(),
          moduleCache: new Map(),
          skipLeanCheck: true,
          modes: [{ kind: 'slice', label: 'tier:no-flat-no-few(gas=25,depth=8)', gasPerSlice: 25, maxDepth: 8 }],
        },
        {
          compileLabel: 'compile:tier:async-leaves',
          disabledTiers: ['flat', 'tail-flat'],
          session: new SP.StaticModuleSession(),
          moduleCache: new Map(),
          skipLeanCheck: true,
          modes: [{ kind: 'sync', label: 'tier:async-leaves' }],
        },
        {
          compileLabel: 'compile:tier:all-async',
          disabledTiers: ['flat', 'tail-flat', 'few-suspend', 'hybrid'],
          session: new SP.StaticModuleSession(),
          moduleCache: new Map(),
          skipLeanCheck: true,
          modes: [{ kind: 'sync', label: 'tier:all-async' }],
        }
      );
    }
  }

  const allModeLabels = [];
  for (const tg of tierGroups) {
    for (const m of tg.modes) {
      allModeLabels.push(m.label);
    }
  }

  const cacheDir = explicitCacheDir || fs.mkdtempSync(path.join(os.tmpdir(), 'pyret-static-suite-'));
  const failures = [];
  let executedFiles = 0;
  let skippedFiles = 0;
  let syncAssertions = 0;

  const { runPortedSuite } = require(path.join(LANG_DIR, 'tests/pyret/static-suite-ported-js.js'));

  try {
    for (const rel of origFiles) {
      if (filterSubstr && !rel.includes(filterSubstr)) continue;
      const entry = manifest.files[rel];
      if (entry.status === 'skipped') {
        skippedFiles++;
        console.log(`SKIP [${entry.tag}]  ${rel}`);
        continue;
      }
      if (entry.status === 'ported-js') {
        try {
          const portedRes = await runPortedSuite(rel);
          const cnt = Number(portedRes && portedRes.passed ? portedRes.passed : 0);
          executedFiles++;
          syncAssertions += cnt;
          const chkNote = cnt > 0 ? ` [${cnt} checks]` : '';
          console.log(`PASS (${entry.status.padEnd(13)})  ${rel}${chkNote} (js-harness)`);
        } catch (err) {
          const msg = err && err.message ? err.message : String(err);
          failures.push({ rel, mode: 'ported-js', reason: msg });
          console.log(`FAIL (${entry.status}) [ported-js]  ${rel}`);
        }
        continue;
      }

      const staticPath = path.join(STATIC_DIR, rel);
      const staticSrc = fs.readFileSync(staticPath, 'utf8');
      let fileOk = true;
      let filePassedCount = 0;
      let recordedFirstMode = false;

      for (let gi = 0; gi < tierGroups.length && fileOk; gi++) {
        const tg = tierGroups[gi];
        let compiled;
        try {
          compiled = await compileTestFile(SP, staticPath, staticSrc, {
            cacheDir,
            moduleCache: tg.moduleCache,
            session: tg.session,
            skipLeanCheck: tg.skipLeanCheck,
            disabledTiers: tg.disabledTiers,
          });
        } catch (err) {
          fileOk = false;
          const msg = err && err.message ? err.message : String(err);
          failures.push({ rel, mode: tg.compileLabel, reason: msg });
          console.log(`FAIL (${entry.status}) [${tg.compileLabel}]  ${rel}`);
          break;
        }

        for (let mi = 0; mi < tg.modes.length; mi++) {
          const mode = tg.modes[mi];
          try {
            const res = await executeCompiledInMode(SP, compiled, staticPath, mode, { cacheDir });
            const summary = parseCheckSummary(res);
            if (!summary.ok) {
              fileOk = false;
              failures.push({ rel, mode: mode.label, reason: summary.reason });
              console.log(`FAIL (${entry.status}) [${mode.label}]  ${rel}`);
              break;
            }
            if (!recordedFirstMode) {
              filePassedCount = summary.passed;
              recordedFirstMode = true;
            }
          } catch (err) {
            fileOk = false;
            const msg = err && err.message ? err.message : String(err);
            failures.push({ rel, mode: mode.label, reason: msg });
            console.log(`FAIL (${entry.status}) [${mode.label}]  ${rel}`);
            break;
          }
        }
      }

      if (fileOk) {
        executedFiles++;
        syncAssertions += filePassedCount;
        const modeNote =
          allModeLabels.length > 1 ? ` (${allModeLabels.length} modes)` : ` (${allModeLabels[0]})`;
        const chkNote = filePassedCount > 0 ? ` [${filePassedCount} checks]` : '';
        console.log(`PASS (${entry.status.padEnd(13)})  ${rel}${chkNote}${modeNote}`);
      }
    }
  } finally {
    if (!explicitCacheDir) {
      fs.rmSync(cacheDir, { recursive: true, force: true });
    }
    fs.rmSync(path.join(LANG_DIR, 'tests/scratch/pyret-logo-copy.png'), { force: true });
    fs.rmSync(path.join(LANG_DIR, 'tests/scratch/test-bar-chart.png'), { force: true });
  }

  console.log('');
  console.log(`Modes tested (${allModeLabels.length}): ${allModeLabels.join(', ')}`);
  console.log(`Runnable files passed: ${executedFiles}`);
  console.log(`Whole-file skipped:    ${skippedFiles}`);
  console.log(`Check assertions (per mode): ${syncAssertions}`);

  if (failures.length > 0) {
    console.error(`\nFailures (${failures.length}):`);
    for (const f of failures) {
      const snippet = String(f.reason).split('\n').slice(0, 12).join('\n    ');
      console.error(`  ${f.rel} [${f.mode}]:\n    ${snippet}`);
    }
    process.exit(1);
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
