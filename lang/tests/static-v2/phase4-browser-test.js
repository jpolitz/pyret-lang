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
  '.svg': 'image/svg+xml',
};

const TEST_SVG =
  '<svg xmlns="http://www.w3.org/2000/svg" width="24" height="16"><rect width="24" height="16" fill="#ff0000"/></svg>';

function startStaticServer(rootDir) {
  return new Promise((resolve, reject) => {
    const server = http.createServer((req, res) => {
      const urlPath = (req.url || '/').split('?')[0];
      if (urlPath === '/test-badge.svg') {
        res.writeHead(200, { 'Content-Type': 'image/svg+xml' });
        res.end(TEST_SVG);
        return;
      }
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

    assert.equal(await page.evaluate(() => window.crossOriginIsolated), false);

    await page.fill(
      '#defs-editor',
      [
        'use context static-pyret',
        'import image as I',
        'import color as C',
        'import charts as CH',
        `loaded = I.image-url("http://127.0.0.1:${port}/test-badge.svg")`,
        'badge = I.overlay(I.circle(6, "solid", C.blue), loaded)',
        'chart-img = CH.render-chart(CH.from-list.bar-chart([list: "X", "Y"], [list: 10, 20])).get-image()',
        '_ = CH.render-chart(CH.from-list.bar-chart([list: "X", "Y"], [list: 10, 20])).display()',
        '{I.image-width(loaded); I.image-height(loaded); I.image-width(badge); I.image-width(chart-img) > 0}',
      ].join('\n')
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('{ 24; 16; 24; true }');
    }, null, { timeout: 15000 });

    const hasCanvas = await page.evaluate(() => document.querySelectorAll('#output canvas').length >= 1);
    assert.equal(hasCanvas, true);

    await page.fill(
      '#defs-editor',
      [
        'use context static-pyret',
        'import reactors as R',
        'import image as I',
        'import color as C',
        'r = reactor:',
        '  init: 0,',
        '  seconds-per-tick: 0.02,',
        '  on-tick: lam(n :: Number) -> Number: n + 1 end,',
        '  to-draw: lam(n :: Number) -> I.Image: I.circle(10 + (n * 3), "solid", C.red) end,',
        '  stop-when: lam(n :: Number) -> Boolean: n >= 4 end,',
        '  close-when-stop: true',
        'end',
        'tr = R.interact-trace(r)',
        '{tr.length(); tr.row-n(4)["state"]}',
      ].join('\n')
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('{ 5; 4 }');
    }, null, { timeout: 15000 });

    await page.fill(
      '#defs-editor',
      [
        'use context static-pyret',
        'import reactors as R',
        'import image as I',
        'import color as C',
        'inf = reactor:',
        '  init: 0,',
        '  seconds-per-tick: 0.02,',
        '  on-tick: lam(n :: Number) -> Number: n + 1 end,',
        '  to-draw: lam(n :: Number) -> I.Image: I.circle(12, "solid", C.green) end',
        'end',
        'R.interact(inf)',
      ].join('\n')
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => document.querySelectorAll('#output canvas').length >= 1, null, { timeout: 15000 });
    await page.click('#stop-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      const runBtn = document.getElementById('run-btn');
      return out && out.textContent.includes('Stopped by user') && runBtn && !runBtn.disabled;
    }, null, { timeout: 15000 });

    const valueRestrictionTamperRejected = await page.evaluate(() => {
      const SP = window.__staticPyretReplApi.SP;
      const forged = {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: { tag: 'alloc-uninit', ty: SP.tyVar(0) },
        },
        mainTy: SP.tyForall(SP.tyRef(SP.tyVar(0))),
      };
      return SP.checkProgramWasm(forged).ok === false;
    });
    assert.equal(valueRestrictionTamperRejected, true);
    assert.deepEqual(pageErrors, []);
    console.log('PHASE4_BROWSER_PLAYWRIGHT_OK');
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
