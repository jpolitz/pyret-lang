const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');

const playwrightPkgPath = path.resolve(__dirname, '..', '..', '..', 'browser-test', 'node_modules', 'playwright');
const { chromium } = require(playwrightPkgPath);

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.wasm': 'application/wasm',
};

function startStaticServer(rootDir) {
  return new Promise((resolve, reject) => {
    const server = http.createServer((req, res) => {
      const urlPath = (req.url || '/').split('?')[0];
      const rel = urlPath === '/' ? 'index.html' : urlPath.replace(/^\/+/, '');
      const fullPath = path.join(rootDir, rel);
      if (!fullPath.startsWith(rootDir) || !fs.existsSync(fullPath)) {
        res.writeHead(404);
        res.end('Not Found');
        return;
      }
      const ext = path.extname(fullPath);
      res.writeHead(200, { 'Content-Type': MIME[ext] || 'application/octet-stream' });
      fs.createReadStream(fullPath).pipe(res);
    });
    server.on('error', reject);
    server.listen(0, '127.0.0.1', () => {
      resolve({ server, port: server.address().port });
    });
  });
}

async function main() {
  const rootDir = path.resolve(__dirname, '..', '..', 'build', 'static-browser');
  const { server, port } = await startStaticServer(rootDir);
  const browser = await chromium.launch({ headless: true });
  try {
    const page = await browser.newPage();
    const pageErrors = [];
    page.on('pageerror', (e) => pageErrors.push(String(e)));

    await page.goto(`http://127.0.0.1:${port}/index.html`);
    await page.waitForFunction(() => {
      const el = document.getElementById('wasm-status');
      return el && el.textContent === 'Lean WASM Ready';
    }, null, { timeout: 15000 });

    const coi = await page.evaluate(() => window.crossOriginIsolated);
    assert.equal(coi, false);

    await page.click('#run-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('3628800') && out.textContent.includes('720');
    }, null, { timeout: 10000 });

    await page.fill('#repl-input', 'fact(7) + 1');
    await page.click('#eval-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('5041');
    }, null, { timeout: 10000 });

    await page.fill('#repl-input', '1 + "type-error"');
    await page.click('#eval-btn');
    await page.waitForFunction(() => {
      const errs = document.querySelectorAll('#output .badge-err');
      return errs.length >= 1;
    }, null, { timeout: 10000 });

    const tamperRejected = await page.evaluate(() => {
      const SP = window.__staticPyretReplApi.SP;
      const forged = {
        adts: [],
        defs: [],
        main: { tag: 'sub', expr: { tag: 'lit', lit: { tag: 'str', val: 'forged' } }, ty: SP.tyNum },
        mainTy: SP.tyNum,
      };
      const chk = SP.checkProgramWasm(forged);
      return chk.ok === false;
    });
    assert.equal(tamperRejected, true);

    await page.fill(
      '#defs-editor',
      'use context static-pyret\nfun loop(n :: Number) -> Number:\n  loop(n + 1)\nend\nloop(0)'
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => !document.getElementById('stop-btn').disabled, null, { timeout: 5000 });
    await page.waitForTimeout(80);
    await page.click('#stop-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('Stopped by user');
    }, null, { timeout: 10000 });

    await page.fill('#repl-input', 'num-exact(~0.1) + 9/10');
    await page.click('#eval-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('>>> num-exact(~0.1) + 9/10') && out.textContent.includes('1');
    }, null, { timeout: 10000 });

    assert.deepEqual(pageErrors, []);
    console.log('PHASE1_BROWSER_PLAYWRIGHT_OK');
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
