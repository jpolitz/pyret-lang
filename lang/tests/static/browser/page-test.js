const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');

const playwrightPkgPath = path.resolve(__dirname, '..', '..', '..', '..', 'browser-test', 'node_modules', 'playwright');
const { chromium } = require(playwrightPkgPath);

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.mjs': 'application/javascript; charset=utf-8',
  '.arr': 'text/plain; charset=utf-8',
  '.csv': 'text/csv; charset=utf-8',
  '.wasm': 'application/wasm',
  '.svg': 'image/svg+xml',
};

const ESM_HARNESS_HTML =
  '<!doctype html><html><head><meta charset="utf-8"></head><body><div id="mount"></div></body></html>';

const REMOTE_HELPER_ARR =
  'use static prelude\nprovide *\nfun triple(n :: Number) -> Number: n * 3 end\n';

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
      if (urlPath === '/esm-harness.html') {
        res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
        res.end(ESM_HARNESS_HTML);
        return;
      }
      if (urlPath === '/remote-libs/helper.arr') {
        res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end(REMOTE_HELPER_ARR);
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

async function runReplStopAndNumbers(page, port) {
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
    'use static prelude\nfun loop(n :: Number) -> Number:\n  loop(n + 1)\nend\nloop(0)'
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
}

async function dataAndObjects(page, port) {
  await page.fill(
    '#defs-editor',
    [
      'use static prelude',
      'import math as M',
      'data Tree<A>:',
      '  | leaf',
      '  | node(v :: A, l :: Tree<A>, r :: Tree<A>)',
      'end',
      'fun inorder<A>(t :: Tree<A>) -> List<A>:',
      '  cases (Tree) t:',
      '    | leaf => empty',
      '    | node(v, l, r) => inorder(l).append(link(v, inorder(r)))',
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
}

async function tablesAndRows(page, port) {
  const crossOriginIsolated = await page.evaluate(() => window.crossOriginIsolated);
  assert.equal(crossOriginIsolated, false);

  await page.fill(
    '#defs-editor',
    [
      'use static prelude',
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
}

async function imagesChartsAndReactors(page, port) {
  assert.equal(await page.evaluate(() => window.crossOriginIsolated), false);

  await page.fill(
    '#defs-editor',
    [
      'use static prelude',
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
      'use static prelude',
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
      'use static prelude',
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
}

const SCENARIOS = { runReplStopAndNumbers, dataAndObjects, tablesAndRows, imagesChartsAndReactors };

async function runEvaluatorAndRendererEsmScenario(browser, port) {
  const page = await browser.newPage();
  const pageErrors = [];
  page.on('pageerror', (e) => pageErrors.push(String(e)));
  await page.goto(`http://127.0.0.1:${port}/esm-harness.html`);

  const result = await page.evaluate(async (srvPort) => {
    const origin = `http://127.0.0.1:${srvPort}`;
    const evalMod = await import(`${origin}/pyret-eval.mjs`);
    const renderMod = await import(`${origin}/pyret-render.mjs`);

    const highlightedLocs = [];
    const renderer = renderMod.createPyretRenderer({
      modalContainer: document.body,
      compactChecks: true,
      onHighlightLoc(loc) {
        highlightedLocs.push(loc);
      },
    });

    renderer.registerOpaqueRenderer('Badge', (label, _raw, ctx) => {
      const el = ctx.document.createElement('strong');
      el.className = 'custom-badge-widget';
      el.textContent = `BADGE:${label}`;
      return el;
    });

    const badgeMod = evalMod.definePyretModule({
      provides: {
        types: { Badge: evalMod.t.opaque('Badge') },
        values: { badge: evalMod.t.fn([evalMod.t.str], evalMod.t.opaque('Badge')) },
      },
      setup(rt) {
        return {
          badge(s) {
            return rt.opaque('Badge', s);
          },
        };
      },
    });

    const pyret = await evalMod.createPyret({
      ...renderer.runtimeHooks,
      moduleLoader: evalMod.httpModuleLoader({
        allowOrigins: [origin],
        urlFileMap: {
          'https://virtual.example/libs/': `${origin}/remote-libs/`,
        },
      }),
      jsModules: {
        'badge-lib': badgeMod,
      },
    });

    const mount = document.getElementById('mount');
    const secDoc = evalMod.serializeSectionDoc({
      headerSource: [
        'use static context starter2024',
        'include tables',
        'import url-file("https://virtual.example/libs/", "helper.arr") as H',
        'import badge-lib as B',
      ].join('\n'),
      sections: [
        { data: { editor: 'esm-test' }, source: '' },
        {
          data: { id: 'sec1' },
          source: [
            't = table: name, score',
            '  row: "Ada", 1 / 3',
            '  row: "Grace", H.triple(4)',
            'end',
            'fun fib(n :: Number) -> Number:',
            '  if n <= 1: n else: fib(n - 1) + fib(n - 2) end',
            'end',
            'check "math":',
            '  fib(5) is 5',
            'end',
            '{ t; B.badge("ok") }',
          ].join('\n'),
        },
      ],
    });

    const secRun = await pyret.runSections(secDoc, { trace: true });
    const secDom = await renderer.renderOutcome(secRun.sections[1]);
    mount.appendChild(secDom);

    const ratEl = mount.querySelector('.rationalNumber');
    const ratBefore = ratEl ? ratEl.textContent : '';
    if (ratEl) ratEl.click();
    const ratAfter = ratEl ? ratEl.textContent : '';

    const errRun = await pyret.run('use static prelude\n1 + "bad"', { uri: 'box-err.arr' });
    const errDom = renderer.renderError(errRun.error, {
      sources: { 'box-err.arr': 'use static prelude\n1 + "bad"' },
    });
    mount.appendChild(errDom);
    const locLink = errDom.querySelector('.srcloc');
    if (locLink) locLink.click();

    const rtErrRun = await pyret.run('use static prelude\n1 / 0', { uri: 'rt-div0.arr' });
    const rtErrDom = await renderer.renderOutcome(rtErrRun, {
      sources: { 'rt-div0.arr': 'use static prelude\n1 / 0' },
    });
    mount.appendChild(rtErrDom);
    const rtTagBadgeText = rtErrDom.querySelector('.pyret-error-tag')?.textContent || '';

    const reactorPromise = pyret.run([
      'use static context starter2024',
      'include reactors',
      'r = reactor:',
      '  init: 5,',
      '  title: "Dialog Reactor",',
      '  on-key: lam(s, k): if k == "right": s + 10 else: s end end,',
      '  to-draw: lam(s): circle(s + 10, "solid", "blue") end',
      'end',
      'r.interact().get-value()',
    ].join('\n'));

    await new Promise((r) => setTimeout(r, 80));
    const dialogEl = document.querySelector('dialog.pyret-modal-dialog');
    const dialogWasOpen = Boolean(dialogEl && dialogEl.open);
    window.dispatchEvent(new KeyboardEvent('keydown', { key: 'ArrowRight', bubbles: true }));
    await new Promise((r) => setTimeout(r, 60));
    const closeBtn = dialogEl ? dialogEl.querySelector('.pyret-modal-close') : null;
    if (closeBtn) closeBtn.click();
    const reactorRes = await reactorPromise;
    const dialogClosedAfter = !document.querySelector('dialog.pyret-modal-dialog');

    return {
      ok: secRun.ok,
      hasTable: Boolean(mount.querySelector('table.pyret-table')),
      hasBadge: mount.querySelector('.custom-badge-widget')?.textContent === 'BADGE:ok',
      hasTrace: Boolean(mount.querySelector('.pyret-call-trace')),
      hasCheck: Boolean(mount.querySelector('.check-block-success')),
      ratBefore,
      ratAfter,
      highlightedCount: highlightedLocs.length,
      dialogWasOpen,
      dialogClosedAfter,
      reactorFinal: pyret.ffi.toFloat(reactorRes.answer),
      rtTagBadgeText,
      rtErrMsg: rtErrRun.errorMessage || '',
    };
  }, port);

  assert.equal(result.ok, true);
  assert.equal(result.hasTable, true);
  assert.equal(result.hasBadge, true);
  assert.equal(result.hasTrace, true);
  assert.equal(result.hasCheck, true);
  assert.equal(result.ratBefore, '0.3');
  assert.equal(result.ratAfter, '1/3');
  assert.ok(result.highlightedCount >= 1);
  assert.equal(result.dialogWasOpen, true);
  assert.equal(result.dialogClosedAfter, true);
  assert.equal(result.reactorFinal, 15);
  assert.equal(result.rtTagBadgeText, '[div-by-zero]');
  assert.match(result.rtErrMsg, /^\[div-by-zero\] /);
  assert.deepEqual(pageErrors, [], '[evaluatorAndRendererEsm] page errors');
  await page.close();
}

async function main() {
  const rootDir = path.resolve(__dirname, '..', '..', '..', 'build', 'static-browser');
  const { server, port } = await startStaticServer(rootDir);
  const browser = await chromium.launch({ headless: true });
  try {
    for (const [name, scenario] of Object.entries(SCENARIOS)) {
      const page = await browser.newPage();
      const pageErrors = [];
      page.on('pageerror', (e) => pageErrors.push(String(e)));
      await page.goto(`http://127.0.0.1:${port}/index.html`);
      await page.waitForFunction(() => {
        const el = document.getElementById('wasm-status');
        return el && el.textContent === 'Lean WASM Ready';
      }, null, { timeout: 15000 });
      await scenario(page, port);
      assert.deepEqual(pageErrors, [], `[${name}] page errors`);
      await page.close();
    }
    await runEvaluatorAndRendererEsmScenario(browser, port);
    console.log(`BROWSER_PAGE_OK: scenarios=${Object.keys(SCENARIOS).length + 1}`);
  } finally {
    await browser.close();
    server.close();
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
