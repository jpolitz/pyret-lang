const assert = require('node:assert/strict');
const cp = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { LANG_DIR, PYRET_CLI, runMain } = require('./harness');
const STATIC_PYRET_BIN = path.resolve(LANG_DIR, '..', 'npm', 'static-pyret.js');

runMain(async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'static-pyret-cli-'));
  const roTroveDir = path.join(tmpDir, 'ro-trove');
  try {
    const arrFile = path.join(tmpDir, 'prog.arr');
    const outFile = path.join(tmpDir, 'prog.jarr');
    fs.writeFileSync(
      arrFile,
      'use static prelude\nfun fib(n :: Number) -> Number:\n  if n <= 1: n else: fib(n - 1) + fib(n - 2) end\nend\nprint(fib(10))\n',
      'utf8'
    );
    const runOut = cp.execFileSync(process.execPath, [PYRET_CLI, '-static', '--run', arrFile], { encoding: 'utf8' });
    assert.equal(runOut.trim(), '55');
    cp.execFileSync(process.execPath, [PYRET_CLI, '-static', '--build-runnable', arrFile, '--outfile', outFile], { encoding: 'utf8' });
    const standaloneOut = cp.execFileSync(process.execPath, [outFile], { encoding: 'utf8' });
    assert.equal(standaloneOut.trim(), '55');

    cp.execFileSync(
      process.execPath,
      [path.join(LANG_DIR, 'src', 'scripts', 'precompile-static-trove.js'), roTroveDir],
      { encoding: 'utf8' }
    );
    assert(fs.readdirSync(roTroveDir).some((f) => f.endsWith('.iface.json')));
    assert(!fs.readdirSync(roTroveDir).some((f) => f.startsWith('static-v2-leaf_')));

    const projDir = path.join(tmpDir, 'proj');
    const subDir = path.join(projDir, 'sub');
    fs.mkdirSync(subDir, { recursive: true });

    const libFile = path.join(projDir, 'helper.arr');
    fs.writeFileSync(
      libFile,
      [
        'use static prelude',
        'provide: triple end',
        'fun triple(n :: Number) -> Number: n * 3 end',
        'check "helper-chk":',
        '  triple(4) is 12',
        'end',
      ].join('\n') + '\n',
      'utf8'
    );

    const mainFile = path.join(projDir, 'main.arr');
    fs.writeFileSync(
      mainFile,
      [
        'use static context prelude',
        'import file("helper.arr") as H',
        'import system as SYS',
        'check "main-chk":',
        '  H.triple(7) is 21',
        'end',
        'print([string: SYS.get-cli-args().join-str("|"), "\\n"])',
      ].join('\n') + '\n',
      'utf8'
    );

    const res1 = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, 'main.arr', 'alpha', '--', '--flag-val'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(res1.status, 0, res1.stderr);
    assert.match(res1.stdout, /main\.arr\|alpha\|--flag-val/);
    assert.match(res1.stdout, /Looks shipshape, your test passed, mate!/);
    assert.equal(fs.existsSync(path.join(projDir, '.pyret', 'compiled')), true);

    const resSubJson = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '--check-all', '-f', 'json', path.join('..', 'main.arr')],
      { cwd: subDir, encoding: 'utf8' }
    );
    assert.equal(resSubJson.status, 0, resSubJson.stderr);
    const jsonLines = resSubJson.stdout.trim().split('\n');
    const parsedSummary = JSON.parse(jsonLines[jsonLines.length - 1]);
    assert.equal(parsedSummary.total, 2);
    assert.equal(parsedSummary.passed, 2);
    assert.equal(parsedSummary.failed, 0);

    const resVerifyAll = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '--verify-all', '-c', 'main.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resVerifyAll.status, 0, resVerifyAll.stderr);
    assert.equal(resVerifyAll.stdout, '');

    const badFile = path.join(projDir, 'bad.arr');
    fs.writeFileSync(badFile, 'use static prelude\nx :: Number = "not-a-number"\n', 'utf8');
    const resBad = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-c', 'bad.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resBad.status, 1);
    assert.match(resBad.stderr, /bad\.arr:2:/);

    const unmarkedFile = path.join(projDir, 'unmarked.arr');
    fs.writeFileSync(unmarkedFile, 'x = 1 + 2\n', 'utf8');
    const resUnmarked = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-c', 'unmarked.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resUnmarked.status, 1);
    assert.match(resUnmarked.stderr, /use static/);

    const oldCtxFile = path.join(projDir, 'old-ctx.arr');
    fs.writeFileSync(oldCtxFile, 'use context starter2024\nx = 1 + 2\n', 'utf8');
    const resOldCtx = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-c', 'old-ctx.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resOldCtx.status, 1);
    assert.match(resOldCtx.stderr, /use static/);

    const builtOut = path.join(projDir, 'built.jarr');
    const resBuildOut = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-c', '-o', builtOut, 'main.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resBuildOut.status, 0, resBuildOut.stderr);
    assert.equal(resBuildOut.stdout, '');
    const builtExec = cp.execFileSync(process.execPath, [builtOut, 'x1'], { encoding: 'utf8' });
    assert.match(builtExec, /x1/);
    assert.match(builtExec, /Looks shipshape/);

    fs.writeFileSync(
      path.join(projDir, 'sectioned.arr'),
      [
        'use static context starter2024',
        'k = 19',
        '@section: ""',
        'm = k + 23',
        '@section: ```note```',
        'print([string: m, "\\n"])',
      ].join('\n'),
      'utf8'
    );
    const resSec = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-q', 'sectioned.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resSec.status, 0, resSec.stderr);
    assert.equal(resSec.stdout.trim(), '42');

    const dynErrFile = path.join(projDir, 'dyn-err.arr');
    fs.writeFileSync(dynErrFile, 'use static prelude\nprint(1 / 0)\n', 'utf8');
    const resDynErr = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-q', 'dyn-err.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resDynErr.status, 1);
    assert.match(resDynErr.stderr, /The run ended in error: \[div-by-zero\] /);

    const dynErrOut = path.join(projDir, 'dyn-err.jarr');
    const resDynBuild = cp.spawnSync(
      process.execPath,
      [STATIC_PYRET_BIN, '--compiled-read-only-dir', roTroveDir, '-c', '-o', dynErrOut, 'dyn-err.arr'],
      { cwd: projDir, encoding: 'utf8' }
    );
    assert.equal(resDynBuild.status, 0, resDynBuild.stderr);
    const resDynStandalone = cp.spawnSync(process.execPath, [dynErrOut], { cwd: projDir, encoding: 'utf8' });
    assert.equal(resDynStandalone.status, 1);
    assert.match(resDynStandalone.stderr, /The run ended in error: \[div-by-zero\] /);

    const resClean = cp.spawnSync(process.execPath, [STATIC_PYRET_BIN, '--clean', '-q'], {
      cwd: projDir,
      encoding: 'utf8',
    });
    assert.equal(resClean.status, 0, resClean.stderr);
    assert.equal(fs.existsSync(path.join(projDir, '.pyret', 'compiled')), false);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  console.log('CLI_OK');
});
