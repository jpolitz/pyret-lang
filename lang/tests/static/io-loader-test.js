'use strict';

const assert = require('node:assert/strict');
const cp = require('node:child_process');
const crypto = require('node:crypto');
const fs = require('node:fs');
const http = require('node:http');
const os = require('node:os');
const path = require('node:path');

const LANG_DIR = path.resolve(__dirname, '../..');
const PYRET_CLI = path.join(LANG_DIR, 'build/ts-compiler/pyret.js');
const IO_TESTS_DIR = path.join(LANG_DIR, 'tests/io-tests/tests');
const LOADER_FIXTURES_DIR = path.join(LANG_DIR, 'tests/loader-tests/fixtures');
const PACKAGE = 'pyret-test-files';
const PACKAGE_SRC = path.join(LANG_DIR, 'tests/pyret/static-tests/node_modules', PACKAGE);

function spawnAsync(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = cp.spawn(cmd, args, {
      cwd: opts.cwd || LANG_DIR,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      stdout += chunk;
    });
    child.stderr.on('data', (chunk) => {
      stderr += chunk;
    });
    child.on('error', reject);
    child.on('close', (code) => {
      resolve({ status: code, stdout, stderr });
    });
    if (opts.input !== undefined && opts.input !== '') {
      child.stdin.write(opts.input);
    }
    child.stdin.end();
  });
}

function startStaticFileServer(rootDir) {
  return new Promise((resolve, reject) => {
    const server = http.createServer((req, res) => {
      const urlPath = decodeURIComponent((req.url || '/').split('?')[0]);
      const safeRel = path.normalize(urlPath).replace(/^(\.\.(\/|\\|$))+/, '');
      const fullPath = path.join(rootDir, safeRel);
      if (!fullPath.startsWith(rootDir) || !fs.existsSync(fullPath) || !fs.statSync(fullPath).isFile()) {
        res.statusCode = 404;
        res.end('Not Found');
        return;
      }
      res.statusCode = 200;
      res.end(fs.readFileSync(fullPath));
    });
    server.on('error', reject);
    server.listen(0, '127.0.0.1', () => {
      const addr = server.address();
      resolve({
        server,
        port: addr.port,
        close: () => new Promise((r) => server.close(() => r())),
      });
    });
  });
}

function parseIoDirectives(raw) {
  let stdioExpected = '';
  let stdInToInject = '';
  let stderrExpected = '';
  let compilestderrExpected = '';
  let extraArgs = [];
  for (const line of raw.split(/\r?\n/)) {
    if (line.startsWith('###<')) stdInToInject = line.slice(line.indexOf(' ')).trim() + '\n';
    if (line.startsWith('###>')) stdioExpected = line.slice(line.indexOf(' ')).trim();
    if (line.startsWith('###!')) stderrExpected = line.slice(line.indexOf(' ')).trim();
    if (line.startsWith('###@')) extraArgs = line.slice(line.indexOf(' ')).trim().split(/\s+/);
    if (line.startsWith('###*')) compilestderrExpected = line.slice(line.indexOf(' ')).trim();
  }
  return {
    stdioExpected,
    stdInToInject,
    stderrExpected,
    compilestderrExpected,
    extraArgs,
  };
}

function stripLineComments(src) {
  return src
    .split(/\r?\n/)
    .filter((l) => !l.trimStart().startsWith('#'))
    .join('\n');
}

function rewritePort(src, port) {
  return src.replace(/http:\/\/0\.0\.0\.0:7999/g, `http://127.0.0.1:${port}`);
}

async function runIoTests() {
  const srv = await startStaticFileServer(IO_TESTS_DIR);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p12-io-'));
  let passed = 0;

  try {
    const stagedNestedDir = path.join(tmpDir, 'io-work');
    fs.cpSync(IO_TESTS_DIR, stagedNestedDir, { recursive: true });
    for (const rel of ['library-code.arr', 'nested/library-code.arr', 'nested/imports-library-with-dotdot.arr']) {
      const p = path.join(stagedNestedDir, rel);
      const orig = fs.readFileSync(p, 'utf8');
      fs.writeFileSync(p, `use static starter2024\n${stripLineComments(rewritePort(orig, srv.port))}\n`, 'utf8');
    }

    const remoteSrv = await startStaticFileServer(stagedNestedDir);
    try {
      const testFiles = fs
        .readdirSync(IO_TESTS_DIR)
        .filter((f) => f.startsWith('test-') && f.endsWith('.arr'))
        .sort();
      assert.equal(testFiles.length, 13);

      const staticTypeRejectedInStaticPyret = new Map([
        ['test-input-incorrect-prompt-input-type.arr', /String[\s\S]*Number|expected String, got Number/],
        ['test-input-missing-prompt-input.arr', /expects 1 argument|arity|arguments/i],
      ]);

      for (const fname of testFiles) {
        const raw = fs.readFileSync(path.join(IO_TESTS_DIR, fname), 'utf8');
        const dir = parseIoDirectives(raw);
        const body = stripLineComments(rewritePort(raw, remoteSrv.port));
        const stagedProg = path.join(stagedNestedDir, `__static_${fname}`);
        const cacheDir = path.join(tmpDir, `cache_${fname}`);
        const outJarr = path.join(tmpDir, `${fname}.jarr`);
        fs.writeFileSync(stagedProg, `use static starter2024\n${body}\n`, 'utf8');

        const cProc = await spawnAsync(process.execPath, [
          PYRET_CLI,
          '--static',
          '--build-runnable',
          stagedProg,
          '--outfile',
          outJarr,
          '--compiled-dir',
          cacheDir,
          ...dir.extraArgs,
        ]);

        if (staticTypeRejectedInStaticPyret.has(fname)) {
          assert.notEqual(cProc.status, 0, `[${fname}] expected static compile error`);
          assert.match(cProc.stderr, staticTypeRejectedInStaticPyret.get(fname), `[${fname}] stderr=${cProc.stderr}`);
          passed++;
          continue;
        }

        if (dir.compilestderrExpected !== '') {
          assert.notEqual(cProc.status, 0, `[${fname}] expected compile failure`);
          assert.match(cProc.stderr, new RegExp(dir.compilestderrExpected, 's'), `[${fname}] stderr=${cProc.stderr}`);
          passed++;
          continue;
        }

        assert.equal(cProc.stderr, '', `[${fname}] unexpected compile stderr: ${cProc.stderr}`);
        assert.equal(cProc.status, 0, `[${fname}] unexpected compile exit ${cProc.status}`);

        const rProc = await spawnAsync(process.execPath, [outJarr], { input: dir.stdInToInject });
        if (dir.stderrExpected !== '') {
          assert.notEqual(rProc.status, 0, `[${fname}] expected runtime failure`);
          assert.match(rProc.stderr, new RegExp(dir.stderrExpected, 's'), `[${fname}] stderr=${rProc.stderr}`);
        } else {
          assert.equal(rProc.status, 0, `[${fname}] runtime failed: ${rProc.stderr}`);
          assert.match(rProc.stdout, new RegExp(dir.stdioExpected, 's'), `[${fname}] stdout=${rProc.stdout}`);
        }
        passed++;
      }

      const activeAllRemoteProg = path.join(stagedNestedDir, '__static_active_both_remote.arr');
      const activeOut = path.join(tmpDir, 'active_both_remote.jarr');
      fs.writeFileSync(
        activeAllRemoteProg,
        [
          'use static starter2024',
          `import url-file("http://127.0.0.1:${remoteSrv.port}/nested", "library-code.arr") as L1`,
          `import url-file("http://127.0.0.1:${remoteSrv.port}", "library-code.arr") as L2`,
          'print([string: L1.x, " | ", L2.x])',
        ].join('\n'),
        'utf8'
      );
      const cRemote = await spawnAsync(process.execPath, [
        PYRET_CLI,
        '--static',
        '--build-runnable',
        activeAllRemoteProg,
        '--outfile',
        activeOut,
        '--compiled-dir',
        path.join(tmpDir, 'cache_active_remote'),
        '--url-file-mode',
        'all-remote',
      ]);
      assert.equal(cRemote.stderr, '');
      assert.equal(cRemote.status, 0);
      const rRemote = await spawnAsync(process.execPath, [activeOut]);
      assert.equal(rRemote.status, 0);
      assert.match(rRemote.stdout, /nested.*same dir/s);
      passed++;
    } finally {
      await remoteSrv.close();
    }
  } finally {
    await srv.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  return passed;
}

function artifactName(uri, name) {
  return `${name}-${crypto.createHash('sha256').update(uri).digest('hex')}`;
}

function artifactsFor(dir, name) {
  if (!fs.existsSync(dir)) return [];
  return fs.readdirSync(dir).filter((f) => f.startsWith(`${name}-`));
}

function makeNpmProject(root, { symlinkPackage } = {}) {
  fs.mkdirSync(path.join(root, 'node_modules'), { recursive: true });
  const rawMain = fs.readFileSync(path.join(LOADER_FIXTURES_DIR, 'npm-main.arr'), 'utf8');
  fs.writeFileSync(path.join(root, 'main.arr'), `use static starter2024\n${stripLineComments(rawMain)}\n`, 'utf8');
  const target = symlinkPackage
    ? path.join(root, '..', 'real', PACKAGE)
    : path.join(root, 'node_modules', PACKAGE);
  fs.cpSync(PACKAGE_SRC, target, { recursive: true });
  if (symlinkPackage) {
    fs.symlinkSync(target, path.join(root, 'node_modules', PACKAGE), 'dir');
  }
  return root;
}

async function compileStaticCli(program, outfile, compiledDir, extra = [], cwd = LANG_DIR) {
  return await spawnAsync(
    process.execPath,
    [
      PYRET_CLI,
      '--static',
      '--build-runnable',
      program,
      '--outfile',
      outfile,
      '--compiled-dir',
      compiledDir,
      '-no-check-mode',
      ...extra,
    ],
    { cwd }
  );
}

async function runLoaderTests() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p12-loader-'));
  let passed = 0;
  const LIB_NAME = 'root-of-package.arr';
  const LIB_KEY = artifactName(`npm://${PACKAGE}/${LIB_NAME}`, LIB_NAME);

  const tmpProjRoot = path.join(tmp, 'proj-root');
  const stagedFixturesDir = path.join(tmpProjRoot, 'tests/loader-tests/fixtures');
  const stagedProjectPathDir = path.join(stagedFixturesDir, 'project-path');
  fs.mkdirSync(stagedFixturesDir, { recursive: true });
  fs.writeFileSync(path.join(tmpProjRoot, 'package.json'), '{"name":"sp-loader-proj"}\n', 'utf8');
  fs.cpSync(LOADER_FIXTURES_DIR, stagedFixturesDir, { recursive: true });
  const stagedTarget = path.join(stagedFixturesDir, 'target.arr');
  if (fs.existsSync(stagedTarget)) {
    fs.writeFileSync(stagedTarget, `use static starter2024\n${stripLineComments(fs.readFileSync(stagedTarget, 'utf8'))}\n`, 'utf8');
  }
  const stagedImporter = path.join(stagedProjectPathDir, '__static_importer.arr');
  const stagedImporterFile = path.join(stagedProjectPathDir, '__static_importer_file.arr');

  try {
    const rawImp = fs.readFileSync(path.join(stagedProjectPathDir, 'importer.arr'), 'utf8');
    const rawImpFile = fs.readFileSync(path.join(stagedProjectPathDir, 'importer-file.arr'), 'utf8');
    fs.writeFileSync(stagedImporter, `use static starter2024\n${rawImp}\n`, 'utf8');
    fs.writeFileSync(stagedImporterFile, `use static starter2024\n${rawImpFile}\n`, 'utf8');

    {
      const out = path.join(tmp, 'project-path.jarr');
      const c = await compileStaticCli(
        'tests/loader-tests/fixtures/project-path/__static_importer.arr',
        out,
        path.join(tmp, 'pp-cache'),
        [],
        tmpProjRoot
      );
      assert.equal(c.stderr, '');
      assert.equal(c.status, 0);
      const r = await spawnAsync(process.execPath, [out]);
      assert.equal(r.status, 0);
      assert.match(r.stdout, /project-path-target-ok/);
      passed++;
    }

    {
      const out = path.join(tmp, 'project-path-file.jarr');
      const c = await compileStaticCli(
        'tests/loader-tests/fixtures/project-path/__static_importer_file.arr',
        out,
        path.join(tmp, 'pp-file-cache'),
        [],
        tmpProjRoot
      );
      assert.notEqual(c.status, 0);
      passed++;
    }

    const cacheA = path.join(tmp, 'cache-a');
    {
      const projA = makeNpmProject(path.join(tmp, 'a/proj'));
      const outA = path.join(tmp, 'a.jarr');
      const c = await compileStaticCli(path.join(projA, 'main.arr'), outA, cacheA);
      assert.equal(c.stderr, '');
      assert.equal(c.status, 0);
      assert.equal(fs.existsSync(path.join(cacheA, `${LIB_KEY}-static.js`)), true);
      assert.equal(fs.existsSync(path.join(cacheA, `${LIB_KEY}-module.js`)), true);
      const r = await spawnAsync(process.execPath, [outA]);
      assert.equal(r.status, 0);
      assert.match(r.stdout, /root-of-package/);
      passed++;
    }

    {
      const projB = makeNpmProject(path.join(tmp, 'b/proj'));
      const future = new Date(Date.now() + 60 * 60 * 1000);
      fs.utimesSync(path.join(projB, 'node_modules', PACKAGE, LIB_NAME), future, future);
      const cacheB = path.join(tmp, 'cache-b');
      const outB = path.join(tmp, 'b.jarr');
      const c = await compileStaticCli(path.join(projB, 'main.arr'), outB, cacheB, [
        '--compiled-read-only-dir',
        cacheA,
      ]);
      assert.equal(c.stderr, '');
      assert.equal(c.status, 0);
      assert.deepEqual(artifactsFor(cacheB, LIB_NAME), []);
      assert.ok(artifactsFor(cacheB, 'static-v2').length > 0);
      const r = await spawnAsync(process.execPath, [outB]);
      assert.equal(r.status, 0);
      assert.match(r.stdout, /root-of-package/);
      passed++;
    }

    {
      const projC = makeNpmProject(path.join(tmp, 'c/proj'), { symlinkPackage: true });
      const cacheC = path.join(tmp, 'cache-c');
      const outC = path.join(tmp, 'c.jarr');
      const c = await compileStaticCli(path.join(projC, 'main.arr'), outC, cacheC);
      assert.equal(c.stderr, '');
      assert.equal(c.status, 0);
      assert.equal(fs.existsSync(path.join(cacheC, `${LIB_KEY}-static.js`)), true);
      const r = await spawnAsync(process.execPath, [outC]);
      assert.equal(r.status, 0);
      assert.match(r.stdout, /root-of-package/);
      passed++;
    }
  } finally {
    fs.rmSync(stagedImporter, { force: true });
    fs.rmSync(stagedImporterFile, { force: true });
    fs.rmSync(tmp, { recursive: true, force: true });
  }

  return passed;
}

async function main() {
  const ioPassed = await runIoTests();
  const loaderPassed = await runLoaderTests();
  console.log('IO_LOADER_OK', JSON.stringify({ ioPassed, loaderPassed }));
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
