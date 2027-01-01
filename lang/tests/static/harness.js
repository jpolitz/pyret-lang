const assert = require('node:assert/strict');
const cp = require('node:child_process');
const path = require('node:path');
const util = require('node:util');

const LANG_DIR = path.resolve(__dirname, '..', '..');
const SP = require(path.join(LANG_DIR, 'build', 'ts-compiler', 'static', 'index.js'));
const PYRET_CLI = path.join(LANG_DIR, 'build', 'ts-compiler', 'pyret.js');
const FUEL = 900000;

process.chdir(LANG_DIR);

const fmt = (x) => util.inspect(x, { depth: 8 });

async function checkAccepts(name, src, opts, wasm) {
  const o = opts || {};
  const compiled = SP.compileStatic(src, {
    uri: path.join(LANG_DIR, `${name}.arr`),
    baseDir: LANG_DIR,
    skipLeanCheck: true,
    ...(o.compile || {}),
  });

  const wasmChk = SP.checkProgramWasm(compiled.ir, wasm);
  assert.equal(wasmChk.ok, true, `[${name}] checker.wasm rejected IR: ${fmt(wasmChk)}`);
  const cliChk = SP.checkProgramCli(compiled.ir);
  assert.equal(cliChk.ok, true, `[${name}] sp-cli rejected IR: ${fmt(cliChk)}`);

  const wasmEval = SP.evalProgramWasm(compiled.ir, FUEL, wasm);
  assert.equal(wasmEval.kind, 'done', `[${name}] checker.wasm eval did not finish: ${fmt(wasmEval)}`);
  const cliEval = SP.evalProgramCli(compiled.ir, FUEL);
  assert.equal(cliEval.kind, 'done', `[${name}] sp-cli eval did not finish: ${fmt(cliEval)}`);
  const lean = wasmEval.outcome;
  const same = (label, other) =>
    assert.equal(SP.outcomesMatch(lean, other), true, `[${name}] Lean wasm vs ${label}: ${fmt(lean)} vs ${fmt(other)}`);
  same('Lean cli', cliEval.outcome);

  const jsDefault = await SP.evalStaticProgramAsync(compiled.ir, undefined, compiled.js);
  same('JS default', jsDefault.outcome);
  const jsGas1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 }, compiled.js);
  same('JS gas=1', jsGas1.outcome);
  const jsGas5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 }, compiled.js);
  same('JS gas=5', jsGas5.outcome);
  assert.equal(jsDefault.stdout, jsGas1.stdout, `[${name}] stdout differs under gas=1`);

  if (o.dynErr) {
    assert.equal(lean.status, 'dyn-err', `[${name}] expected a dyn-err outcome: ${fmt(lean)}`);
    assert.equal(lean.err, o.dynErr, `[${name}] expected dyn-err ${o.dynErr}: ${fmt(lean)}`);
  }
  if (o.valueKind) {
    assert.equal(lean.status, 'val', `[${name}] expected a value outcome: ${fmt(lean)}`);
    assert.equal(lean.value.kind, o.valueKind, `[${name}] expected a ${o.valueKind} value: ${fmt(lean)}`);
  }
  if (o.value) {
    assert.equal(lean.status, 'val', `[${name}] expected a value outcome: ${fmt(lean)}`);
    if (jsDefault.checkResults) {
      assert.equal(jsDefault.checkResults.failed, 0, `[${name}] check block failures: ${jsDefault.checkResults.message}`);
    }
  }
}

function checkRejects(name, src, pattern) {
  let err = null;
  try {
    SP.compileStatic(src, { uri: `${name}.arr`, baseDir: LANG_DIR });
  } catch (e) {
    err = e;
  }
  assert.notEqual(err, null, `[reject:${name}] compiled cleanly`);
  assert.equal(
    err instanceof SP.StaticCompileError || err.name === 'PyretParseError',
    true,
    `[reject:${name}] unexpected error type: ${err && err.stack ? err.stack : err}`
  );
  if (pattern) {
    assert.equal(pattern.test(String(err.message || err)), true, `[reject:${name}] message does not match ${pattern}: ${err.message}`);
  }
}

function checkForged(name, ir, wasm) {
  assert.equal(SP.checkProgramWasm(ir, wasm).ok, false, `[forged:${name}] checker.wasm accepted forged IR`);
  assert.equal(SP.checkProgramCli(ir).ok, false, `[forged:${name}] sp-cli accepted forged IR`);
}

function checkForgedWire(name, wire, wasm) {
  assert.equal(SP.callLeanWasmRaw(wire, wasm).startsWith('(ok)'), false, `[wire:${name}] checker.wasm accepted bad wire`);
  assert.equal(SP.callSpCliRaw(wire).startsWith('(ok)'), false, `[wire:${name}] sp-cli accepted bad wire`);
}

async function runTopic(topic, wasm) {
  const counts = { accepts: 0, rejects: 0, forged: 0 };
  for (const [name, src, opts] of topic.accepts) {
    await checkAccepts(name, src, opts, wasm);
    counts.accepts++;
  }
  for (const [name, src, pattern] of topic.rejects) {
    checkRejects(name, src, pattern);
    counts.rejects++;
  }
  for (const [name, ir] of topic.forged()) {
    checkForged(name, ir, wasm);
    counts.forged++;
  }
  for (const [name, wire] of topic.forgedWire || []) {
    checkForgedWire(name, wire, wasm);
    counts.forged++;
  }
  return counts;
}

function runPyretCli(args, cwd) {
  return cp.spawnSync(process.execPath, [PYRET_CLI, ...args], { cwd, encoding: 'utf8', timeout: 60000 });
}

function runMain(main) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}

module.exports = { SP, LANG_DIR, PYRET_CLI, fmt, checkAccepts, checkRejects, checkForged, checkForgedWire, runTopic, runPyretCli, runMain };
