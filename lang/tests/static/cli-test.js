const assert = require('node:assert/strict');
const cp = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { PYRET_CLI, runMain } = require('./harness');

runMain(async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'static-pyret-cli-'));
  try {
    const arrFile = path.join(tmpDir, 'prog.arr');
    const outFile = path.join(tmpDir, 'prog.jarr');
    fs.writeFileSync(
      arrFile,
      'use context static-pyret\nfun fib(n :: Number) -> Number:\n  if n <= 1: n else: fib(n - 1) + fib(n - 2) end\nend\nprint(fib(10))\n',
      'utf8'
    );
    const runOut = cp.execFileSync(process.execPath, [PYRET_CLI, '-static', '--run', arrFile], { encoding: 'utf8' });
    assert.equal(runOut.trim(), '55');
    cp.execFileSync(process.execPath, [PYRET_CLI, '-static', '--build-runnable', arrFile, '--outfile', outFile], { encoding: 'utf8' });
    const standaloneOut = cp.execFileSync(process.execPath, [outFile], { encoding: 'utf8' });
    assert.equal(standaloneOut.trim(), '55');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  console.log('CLI_OK');
});
