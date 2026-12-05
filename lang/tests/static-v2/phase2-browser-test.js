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

    await page.fill(
      '#defs-editor',
      [
        'use context static-pyret',
        'import math as M',
        'data Tree<A>:',
        '  | leaf',
        '  | node(v :: A, l :: Tree<A>, r :: Tree<A>)',
        'end',
        'fun inorder<A>(t :: Tree<A>) -> List<A>:',
        '  cases (Tree) t:',
        '    | leaf => empty',
        '    | node(v, l, r) => inorder(l) + link(v, inorder(r))',
        '  end',
        'end',
        'counter = {',
        '  n: 10,',
        '  method bump(self, k :: Number): { n: self.n + k, method get(s): s.n end } end',
        '}',
        'vals = inorder(node(4, node(2, leaf, leaf), node(7, leaf, leaf)))',
        '{M.sum(vals); counter.bump(5).get(); vals.join-str("-")}',
      ].join('\n')
    );
    await page.click('#run-btn');
    await page.waitForFunction(() => {
      const out = document.getElementById('output');
      return out && out.textContent.includes('{ 13; 15; "2-4-7" }');
    }, null, { timeout: 15000 });

    const varianceTamperRejected = await page.evaluate(() => {
      const SP = window.__staticPyretReplApi.SP;
      const forged = {
        adts: [
          {
            name: 'Bad',
            variances: ['cov'],
            variants: [{ name: 'c', isSingleton: false, fields: [{ name: 'f', ty: SP.tyArrow([SP.tyVar(0)], SP.tyNum) }] }],
          },
        ],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'nothing' } },
        mainTy: SP.tyNothing,
      };
      return SP.checkProgramWasm(forged).ok === false;
    });
    assert.equal(varianceTamperRejected, true);
    assert.deepEqual(pageErrors, []);
    console.log('PHASE2_BROWSER_PLAYWRIGHT_OK');
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
