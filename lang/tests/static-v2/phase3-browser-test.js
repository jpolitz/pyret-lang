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

    const crossOriginIsolated = await page.evaluate(() => window.crossOriginIsolated);
    assert.equal(crossOriginIsolated, false);

    await page.fill(
      '#defs-editor',
      [
        'use context static-pyret',
        'import tables as TS',
        'import statistics as S',
        'fun dot-product<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, c1 :: C1, c2 :: C2) -> Number:',
        '  for fold2(acc from 0, x from t.column(c1), y from t.column(c2)):',
        '    acc + (x * y)',
        '  end',
        'end',
        'fun move(b): b.{ x: b.x + b.vx } end',
        'grades = table: student, q1, q2',
        '  row: "Ada", 8, 9',
        '  row: "Grace", 10, 7',
        'end',
        'ext = extend grades using q1, q2:',
        '  total: q1 + q2,',
        '  rsum: TS.running-sum of q1',
        'end',
        'moved = move({ x: 5, vx: 7, tag: "ok" })',
        '{dot-product(grades, "q1", "q2"); S.mean(extract total from ext end); moved.x; moved.tag; grades.row("Alan", 9, 10)["student"]}',
      ].join('\n')
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('{ 142; 17; 12; "ok"; "Alan" }');
    }, null, { timeout: 15000 });

    const apartnessTamperRejected = await page.evaluate(() => {
      const SP = window.__staticPyretReplApi.SP;
      const forged = {
        adts: [],
        defs: [],
        main: {
          tag: 'key-app',
          expr: {
            tag: 'key-lam',
            avoid: [SP.colKeyLit('q1')],
            body: { tag: 'lit', lit: { tag: 'nothing' } },
          },
          key: SP.colKeyLit('q1'),
        },
        mainTy: SP.tyNothing,
      };
      return SP.checkProgramWasm(forged).ok === false;
    });
    assert.equal(apartnessTamperRejected, true);
    assert.deepEqual(pageErrors, []);
    console.log('PHASE3_BROWSER_PLAYWRIGHT_OK');
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
