/**
 * Due to some web technology / CORS stuff that I (@GZGavinZhao) don't
 * understand, we need some special HTTP response headers when serving the z3
 * WASM/JS bundle for z3 to run properly. This test tests exactly that and
 * ensures z3 runs properly in the browser
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');

const browserify = require('browserify');
const playwrightPkgPath = path.resolve(__dirname, '..', '..', '..', '..', 'browser-test', 'node_modules', 'playwright');
const { chromium } = require(playwrightPkgPath);

function browserBundle() {
  return new Promise((resolve, reject) => {
    const bundle = browserify();
    bundle.require('z3-solver', { expose: 'z3-solver' });
    bundle.bundle((error, output) => error ? reject(error) : resolve(output));
  });
}

async function main() {
  const bundle = await browserBundle();
  const z3Dir = path.resolve(__dirname, '..', '..', '..', 'node_modules', 'z3-solver', 'build');
  const server = http.createServer((req, res) => {
    const url = (req.url || '/').split('?')[0];
    if (url === '/') {
      res.writeHead(200, {
        'Content-Type': 'text/html; charset=utf-8',
        'Cross-Origin-Opener-Policy': 'same-origin',
        'Cross-Origin-Embedder-Policy': 'require-corp',
      });
      res.end('<script src="/z3/z3-built.js"></script><script src="/browser.js"></script>');
    } else if (url === '/browser.js') {
      res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8' });
      res.end(bundle);
    } else if (url === '/z3/z3-built.js' || url === '/z3/z3-built.wasm') {
      res.writeHead(200, {
        'Content-Type': url.endsWith('.wasm') ? 'application/wasm' : 'text/javascript; charset=utf-8',
        // THE special HTTP response header
        'Cross-Origin-Embedder-Policy': 'require-corp',
      });
      fs.createReadStream(path.join(z3Dir, path.basename(url))).pipe(res);
    } else {
      res.writeHead(404).end();
    }
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', resolve);
  });

  const browser = await chromium.launch({ headless: true });
  try {
    const page = await browser.newPage();
    await page.goto(`http://127.0.0.1:${server.address().port}/`);
    // Try evaluating a very simple SMT statement with Z3.
    const answer = await page.evaluate(async () => {
      const { init } = require('z3-solver');
      const { Context } = await init({
        mainScriptUrlOrBlob: new URL('/z3/z3-built.js', location.href).href,
        locateFile: (file) => new URL(file, new URL('/z3/z3-built.js', location.href)).href,
      });
      const { Solver, Int, And } = new Context('main');
      const x = Int.const('x');
      const solver = new Solver();
      solver.add(And(x.ge(0), x.le(9)));
      const result = await solver.check();
      solver.release();
      return result;
    });
    assert.equal(answer, 'sat');
    console.log('BROWSER_Z3_OK: sat');
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((error) => {
  console.error(error);
  process.exit(1);
});
