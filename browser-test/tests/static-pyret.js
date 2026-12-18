const assert = require("node:assert/strict");
const http = require("node:http");
const { test } = require("node:test");
const {
  runAndCheckAllTestsPassed,
  testErrorRendersString,
  evalAtReplNoError,
} = require("../shared/cpo-assertions");

async function installDefs(page, code) {
  await page.inject();
  for (let i = 0; i < 20; i++) {
    await page.eval("window.PA.setDefinitions(" + JSON.stringify(code) + ")");
    if ((await page.eval("window.PA.cmValue()")) === code) return;
    await new Promise((r) => setTimeout(r, 100));
  }
  throw new Error("could not install definitions");
}

module.exports = function registerStaticPyret(getSession) {
  test("typechecks and runs inference, tables, row polymorphism, and slush buckets", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const prog = [
      "use context static-pyret",
      "include tables",
      "fun add-senior<R>(t :: Table<{ age :: Number | R }>) -> Table<{ age :: Number, senior :: Boolean | R }>:",
      "  extend t using age:",
      "    senior: age >= 65",
      "  end",
      "end",
      "fun read-bool(r :: Row<{ ok :: Boolean | ...Boolean }>, k :: String) -> Boolean:",
      "  r[k]",
      "end",
      "people = table: name, age",
      "  row: 'Ada', 36",
      "  row: 'Grace', 72",
      "end",
      "flags = table: label, ok, extra",
      "  row: 'x', true, false",
      "end",
      "res = add-senior(people)",
      "check 'static-table-suite':",
      "  (extract senior from res end) is [list: false, true]",
      "  read-bool(flags.drop('label').row-n(0), 'extra') is false",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, prog, "static-table-suite");

    const replOut = await evalAtReplNoError(page, "res.row-n(1)['name']");
    assert.ok(replOut.some((s) => s.includes("Grace")), "expected Grace in REPL output, got " + JSON.stringify(replOut));
  });

  test("rejects ill-typed programs with static compile error", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const badProg = [
      "use context static-pyret",
      "t = table: name, age",
      "  row: 'Ada', 36",
      "end",
      "bad = t.column('missing_col')",
    ].join("\n");
    await testErrorRendersString(page, badProg, "missing_col");
    const badKeyAliasProg = [
      "use context static-pyret",
      "include tables",
      "fun coerce<C1, C2, R>(t :: Table<{ [C1] :: String, [C2] :: Number | R }>, c1 :: C1, c2 :: C2) -> Number:",
      "  t.column(c2).first",
      "end",
      "coerce(table: k row: 'Bob' end, 'k', 'k')",
    ].join("\n");
    await testErrorRendersString(page, badKeyAliasProg, "Duplicate or aliasing column");
  });

  test("runs deep heap-allocated recursion beyond JS call stack", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const deepProg = [
      "use context static-pyret",
      "fun deep(n :: Number) -> Number:",
      "  if n <= 0: 0",
      "  else: 1 + deep(n - 1)",
      "  end",
      "end",
      "check 'deep-stack':",
      "  deep(20000) is 20000",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, deepProg, "deep-stack");
  });

  test("stop button interrupts non-terminating loop cleanly", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const infProg = [
      "use context static-pyret",
      "fun spin(n :: Number) -> Number:",
      "  spin(n + 1)",
      "end",
      "spin(0)",
    ].join("\n");
    await installDefs(page, infProg);
    await page.eval("window.PA.clearOutput()");
    await page.eval("window.PA.run()");
    await new Promise((r) => setTimeout(r, 250));
    await page.eval("document.getElementById('breakButton').click()");
    await page.waitFor("window.PA.breakDone()", 15000);
    const outText = await page.eval("window.PA.outputText()");
    assert.ok(outText.toLowerCase().includes("stopped"), "expected stopped message, got " + outText);
  });

  test("renders async image-url, charts, and interactive reactor", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const svgDataUrl = "data:image/svg+xml;utf8," + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" width="40" height="30"><circle cx="20" cy="15" r="10" fill="red"/></svg>');
    const mediaProg = [
      "use context static-pyret",
      "include image",
      "include charts",
      "include reactors",
      `loaded-img = image-url(${JSON.stringify(svgDataUrl)})`,
      "chart-img = render-chart(from-list.scatter-plot([list: 1, 2, 3], [list: 2, 4, 9])).title('Demo').get-image()",
      "r = reactor:",
      "  init: 0,",
      "  on-tick: lam(s :: Number): s + 1 end,",
      "  to-draw: lam(s :: Number): circle(10 + s, 'solid', 'blue') end,",
      "  stop-when: lam(s :: Number): s >= 2 end,",
      "  close-when-stop: true",
      "end",
      "final-r = r.interact()",
      "check 'media-and-reactor':",
      "  image-width(loaded-img) is 40",
      "  image-height(loaded-img) is 30",
      "  is-image(chart-img) is true",
      "  final-r.get-value() is 2",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, mediaProg, "media-and-reactor");
  });

  test("compiles SCC recursion, ADTs, mutable refs, SQL tables, and B2T2 schemas in-browser and verifies Lean 4 type soundness", { timeout: 180000 }, async () => {
    const page = getSession().page;
    const soundnessProg = [
      "use context static-pyret",
      "include either",
      "include tables",
      "data Shape:",
      "  | seg(len :: Number)",
      "  | rect(w :: Number, h :: Number)",
      "end",
      "fun is-even(n :: Number) -> Boolean:",
      "  if n == 0: true else: is-odd(n - 1) end",
      "end",
      "fun is-odd(n :: Number) -> Boolean:",
      "  if n == 0: false else: is-even(n - 1) end",
      "end",
      "fun list-sum(xs):",
      "  list-fold(lam(acc, x): acc + x end, 0, xs)",
      "end",
      "fun list-fold(combine, base, xs):",
      "  cases (List) xs:",
      "    | empty => base",
      "    | link(h, t) => list-fold(combine, combine(base, h), t)",
      "  end",
      "end",
      "fun strip-col<K, V, R>(t :: Table<{ [K] :: V | R }>, col :: K):",
      "  t.drop(col)",
      "end",
      "fun labeled-score<CLbl, CVal, R>(t :: Table<{ [CLbl] :: String, [CVal] :: Number | R }>, lbl :: CLbl, val :: CVal) -> { String; Number }:",
      "  { t.row-n(0)[lbl]; t.column(val).first }",
      "end",
      "var counter = 0",
      "box = { ref hits: 10, tag: 'ok' }",
      "box!{ hits: box!hits + 5 }",
      "when is-even(4):",
      "  counter := counter + box!hits",
      "end",
      "emp = table: name :: String, dept :: Number, score :: Number",
      "  row: 'Ada', 1, 95",
      "  row: 'Grace', 2, 98",
      "end",
      "trimmed :: Table<{ name :: String, score :: Number }> = strip-col(emp, 'dept')",
      "first-pair = labeled-score(trimmed, 'name', 'score')",
      "top-scores = extract score from (sieve trimmed using score: not(score == 0) end) end",
      "summary = list-sum(top-scores) + counter + first-pair.{1}",
      "check 'browser-lean-soundness':",
      "  first-pair is { 'Ada'; 95 }",
      "  summary is 303",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, soundnessProg, "browser-lean-soundness");

    const wasmRejectedTamper = await page.eval(`(function() {
      const sp = window.StaticPyretBundle.staticPyret;
      const meta = sp.elaborateSourceWithMeta("use context static-pyret\\nvar x = 'hi'\\nx := 'bye'\\nx\\n");
      const validChk = sp.checkProgramWasm(meta.program);
      if (!validChk.ok) {
        return { rejected: false, error: "valid program failed: " + validChk.error };
      }
      const tampered = Object.assign({}, meta.program, { mainTy: { tag: "num" } });
      const badChk = sp.checkProgramWasm(tampered);
      return { rejected: !badChk.ok, error: badChk.ok ? "" : String(badChk.error) };
    })()`);
    assert.equal(wasmRejectedTamper.rejected, true, "expected in-browser Lean WASM checker to reject tampered Core IR: " + JSON.stringify(wasmRejectedTamper));
    assert.ok(wasmRejectedTamper.error.length > 0);
  });

  test("measures Canvas 2D text metrics and compares rasterized images", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const textProg = [
      "use context essentials2024",
      "include either",
      "w-wide = image-width(text('WWW', 36, tan))",
      "w-narrow = image-width(text('iii', 36, tan))",
      "t-norm = text-font('Pyret', 32, black, 'Arial', ff-swiss, fs-normal, fw-normal, false)",
      "t-bold = text-font('Pyret', 32, black, 'Arial', ff-swiss, fs-normal, fw-bold, true)",
      "t-norm-2 = text-font('Pyret', 32, black, 'Arial', ff-swiss, fs-normal, fw-normal, false)",
      "padded = overlay(t-norm, rectangle(200, 100, 'solid', transparent))",
      "trimmed = trim-image(padded)",
      "diff-same = images-difference(t-norm, t-norm-2)",
      "c1 = circle(20, 'solid', red)",
      "c2 = circle(20, 'solid', blue)",
      "diff-col = images-difference(c1, c2)",
      "check 'canvas-text-and-raster':",
      "  is-Color(tan) is true",
      "  (w-wide > w-narrow) is true",
      "  images-equal(t-norm, t-norm-2) is true",
      "  (t-norm == t-norm-2) is true",
      "  images-equal(t-norm, t-bold) is false",
      "  (image-width(trimmed) < 200) is true",
      "  (image-width(trimmed) > 0) is true",
      "  color-at-position(c1, 20, 20) is red",
      "  cases (Either) diff-same:",
      "    | left(_) => false",
      "    | right(b) => b <= 0.001",
      "  end is true",
      "  cases (Either) diff-col:",
      "    | left(_) => false",
      "    | right(b) => (b > 10) and (b < 256)",
      "  end is true",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, textProg, "canvas-text-and-raster");
  });

  test("loads public CSV gdrive-sheets endpoints and runs dcic2024 helpers", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const mockServer = http.createServer((req, res) => {
      res.setHeader("Access-Control-Allow-Origin", "*");
      const u = req.url || "";
      if (u.startsWith("/mock-sheet/htmlview")) {
        res.writeHead(200, { "Content-Type": "text/html; charset=utf-8" });
        res.end('<script>items.push({name: "Pets Data", pageUrl: "p1", gid: "0"}); items.push({name: "Codes", pageUrl: "p2", gid: "777"});</script>');
        return;
      }
      if (u.startsWith("/mock-sheet/gviz/tq?tqx=out:csv&sheet=Pets%20Data")) {
        res.writeHead(200, { "Content-Type": "text/csv; charset=utf-8" });
        res.end("name,species,age,pounds,fixed\nRex,dog,4,35,TRUE\nFido,dog,6,45,FALSE\nMittens,cat,2,9,TRUE\n");
        return;
      }
      if (u.startsWith("/mock-sheet/export?format=csv&gid=777")) {
        res.writeHead(200, { "Content-Type": "text/csv; charset=utf-8" });
        res.end("zip,count\n02912,5\n10001,8\n");
        return;
      }
      res.writeHead(404);
      res.end("not found");
    });
    await new Promise((resolve) => mockServer.listen(0, "127.0.0.1", resolve));
    const port = mockServer.address().port;
    try {
      const sheetBase = `http://127.0.0.1:${port}/mock-sheet`;
      const dcicProg = [
        "use context dcic2024",
        "include gdrive-sheets",
        "import data-source as DS",
        `ss = load-spreadsheet(${JSON.stringify(sheetBase)})`,
        "pets = load-table: name :: String, species :: String, age :: Number, pounds :: Number, fixed :: Boolean",
        "  source: ss.sheet-by-name('Pets Data', true)",
        "end",
        "zips = load-table: zip, count :: Number",
        "  source: open-sheet-by-index(ss, 1, true)",
        "  sanitize zip using DS.string-sanitizer",
        "end",
        "g = group(pets, 'species')",
        "cnt = count(pets, 'species')",
        "with-oz = build-column(pets, 'oz', lam(r): r['pounds'] * 16 end)",
        "sorted = order-by(pets, 'age', true)",
        "check 'sheets-and-dcic':",
        "  ss.sheet-names() is [list: 'Pets Data', 'Codes']",
        "  pets.length() is 3",
        "  get-row(sorted, 0)['name'] is 'Mittens'",
        "  with-oz.row-n(0)['oz'] is 560",
        "  mean(pets, 'age') is 4",
        "  median(pets, 'age') is 4",
        "  modes(pets, 'species') is [list: 'dog']",
        "  sum(pets, 'pounds') is 89",
        "  g.length() is 2",
        "  cnt.length() is 2",
        "  zips.row-n(0)['zip'] is '02912'",
        "  zips.row-n(1)['count'] is 8",
        "  num-round(E) is 3",
        "end",
      ].join("\n");
      await runAndCheckAllTestsPassed(page, dcicProg, "sheets-and-dcic");
    } finally {
      await new Promise((resolve) => mockServer.close(resolve));
    }
  });

  test("runs reactor without to-draw and suppresses modal replay on subsequent REPL evaluation", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const rawReactorProg = [
      "use context starter2024",
      "include reactors",
      "r = reactor:",
      "  init: { ticks: 0, label: 'go' },",
      "  on-tick: lam(st): { ticks: st.ticks + 1, label: st.label } end,",
      "  stop-when: lam(st): st.ticks >= 2 end,",
      "  close-when-stop: true",
      "end",
      "done-r = r.interact()",
      "check 'raw-reactor-state':",
      "  done-r.get-value().ticks is 2",
      "end",
    ].join("\n");
    await runAndCheckAllTestsPassed(page, rawReactorProg, "raw-reactor-state");
    const replOut = await evalAtReplNoError(page, "done-r.get-value().ticks + 40");
    assert.ok(replOut.some((s) => s.includes("42")), "expected 42 after REPL replay without modal hang, got " + JSON.stringify(replOut));
  });

  test("imports user definePyretModule js-file with opaque handle and async reentrant Pyret callback", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const http = require("http");
    const jsModSrc = [
      'const { definePyretModule, t } = require("static-pyret/ffi");',
      'const Box = t.opaque("Box");',
      'module.exports = definePyretModule({',
      '  provides: {',
      '    types: { Box },',
      '    values: {',
      '      "make-box": t.fn([t.num], Box),',
      '      "read-box": t.fn([Box], t.num),',
      '      "async-map": t.forall(["A", "B"], ([A, B]) => t.fn([t.fn([A], B), t.list(A)], t.list(B))),',
      '    },',
      '  },',
      '  setup(rt) {',
      '    return {',
      '      "make-box": (n) => rt.opaque("Box", rt.toFloat(n)),',
      '      "read-box": (b) => rt.int(rt.unwrapOpaque(b, "Box")),',
      '      "async-map": async (fn, lst) => {',
      '        const out = [];',
      '        for (const item of rt.toArray(lst)) {',
      '          await new Promise((r) => setTimeout(r, 1));',
      '          out.push(await fn(item));',
      '        }',
      '        return rt.list(out);',
      '      },',
      '    };',
      '  },',
      '});',
    ].join("\n");
    const entryArrSrc = [
      'import js-file("box-ffi") as B',
      'provide: make-and-sum end',
      'fun make-and-sum(xs :: List<Number>) -> Number:',
      '  boxes = B.async-map(lam(n :: Number): B.make-box(n * 10) end, xs)',
      '  nums = B.async-map(lam(b :: B.Box): B.read-box(b) end, boxes)',
      '  nums.foldl(lam(x, acc): x + acc end, 0)',
      'end',
    ].join("\n");
    const mockServer = http.createServer((req, res) => {
      const u = req.url || "";
      if (u === "/ffi-test/wrapper.arr") {
        res.writeHead(200, { "Content-Type": "text/plain; charset=utf-8", "Access-Control-Allow-Origin": "*" });
        res.end(entryArrSrc);
        return;
      }
      if (u === "/ffi-test/box-ffi.js") {
        res.writeHead(200, { "Content-Type": "application/javascript; charset=utf-8", "Access-Control-Allow-Origin": "*" });
        res.end(jsModSrc);
        return;
      }
      res.writeHead(404);
      res.end("not found");
    });
    await new Promise((resolve) => mockServer.listen(0, "127.0.0.1", resolve));
    const port = mockServer.address().port;
    try {
      const prog = [
        "use context static-pyret",
        `import url("http://127.0.0.1:${port}/ffi-test/wrapper.arr") as W`,
        "check 'browser-js-ffi':",
        "  W.make-and-sum([list: 1, 2, 3, 4]) is 100",
        "end",
      ].join("\n");
      await runAndCheckAllTestsPassed(page, prog, "browser-js-ffi");
    } finally {
      await new Promise((resolve) => mockServer.close(resolve));
    }
  });

  test("remaps REPL runtime evaluation trace frames back to definitions and 1-based interactions lines", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const defsProg = [
      "use context static-pyret",
      "include image",
      "",
      "fun draw(pos):",
      '  put-image(circle(10, "solid", "red"), 15, pos,',
      '    rectangle(30, 200, "outline", "blac"))',
      "end",
    ].join("\n");
    await installDefs(page, defsProg);
    await page.eval("window.PA.clearOutput()");
    await page.eval("window.PA.run()");
    await page.waitFor("window.replWidget.isRunning() !== true", 20000);
    const interRes = await page.eval(`(async function() {
      const r = await window.RUN_INTERACTION("draw(50)");
      const toggles = document.querySelectorAll(".stack-trace-toggle");
      if (toggles.length > 0) {
        toggles[toggles.length - 1].click();
      }
      const traces = document.querySelectorAll(".pyret-stack-trace");
      const lastTrace = traces.length > 0 ? traces[traces.length - 1] : null;
      const headers = lastTrace
        ? Array.from(lastTrace.querySelectorAll(".cm-snippet header a, a.srcloc")).map((el) => el.textContent.trim())
        : [];
      const snippetCount = lastTrace ? lastTrace.querySelectorAll(".cm-snippet").length : 0;
      const snippetText = lastTrace
        ? Array.from(lastTrace.querySelectorAll(".cm-snippet")).map((el) => el.textContent).join("\\n")
        : "";
      return { ok: r && r.ok, headers, snippetCount, snippetText };
    })()`);
    assert.equal(interRes.ok, false);
    assert.ok(
      interRes.headers.some((h) => /(?:definitions|\.arr):6:4-6:41$/.test(h)),
      "expected definitions:6:4-6:41 (or <file>.arr:6:4-6:41) in trace headers, got " + JSON.stringify(interRes.headers)
    );
    assert.ok(
      interRes.headers.includes("interactions:1:0-1:8"),
      "expected interactions:1:0-1:8 in trace headers, got " + JSON.stringify(interRes.headers)
    );
    assert.ok(
      !interRes.headers.some((h) => /^interactions:[58]:/.test(h)),
      "expected no unmapped combined-buffer interactions lines, got " + JSON.stringify(interRes.headers)
    );
    assert.ok(interRes.snippetCount >= 2, "expected inline snippets for definitions and interactions frames, got " + interRes.snippetCount);
    assert.ok(interRes.snippetText.includes("blac") && interRes.snippetText.includes("draw(50)"));
  });

  test("renders Roughnum scatter/function plots to Image and steers on-raw-key reactor with ArrowLeft/ArrowRight", { timeout: 60000 }, async () => {
    const page = getSession().page;
    const prog = [
      "use context starter2024",
      "include chart",
      "include image",
      "include reactors",
      "",
      "xs = [list: ~3.705252470818071, ~-1.1214553836787655, ~0.42]",
      "ys = [list: ~-15.2, ~18.4, ~1.1]",
      "sc = from-list.scatter-plot(xs, ys)",
      "fn-s = from-list.function-plot(lam(x): (~-4.2 * x) + ~0.5 end)",
      "plot-img = render-charts([list: sc, fn-s]).get-image()",
      "bp-img = render-chart(from-list.box-plot([list: xs, ys])).get-image()",
      "",
      "type Car = { steer :: Number, left-held :: Boolean, right-held :: Boolean, ticks :: Number }",
      "fun on-raw(c :: Car, ev) -> Car:",
      '  down = ev.action == "keydown"',
      '  up = ev.action == "keyup"',
      "  nl = if (ev.key == \"left\") and down: true else if (ev.key == \"left\") and up: false else: c.left-held end",
      "  nr = if (ev.key == \"right\") and down: true else if (ev.key == \"right\") and up: false else: c.right-held end",
      "  c.{ left-held: nl, right-held: nr }",
      "end",
      "fun step-car(c :: Car) -> Car:",
      "  delta = if c.left-held: -8 else if c.right-held: 8 else: 0 end",
      "  c.{ steer: c.steer + delta, ticks: c.ticks + 1 }",
      "end",
      "r = reactor:",
      "  init: { steer: 0, left-held: false, right-held: false, ticks: 0 },",
      "  on-tick: step-car,",
      "  on-raw-key: on-raw,",
      "  seconds-per-tick: 0.02,",
      '  to-draw: lam(c :: Car): circle(20, "solid", "royalblue") end,',
      "  stop-when: lam(c :: Car): (c.ticks >= 4) and (c.steer < 0) end,",
      "  close-when-stop: true",
      "end",
      "final-car = r.interact().get-value()",
      "",
      "check 'roughnum-chart-and-on-raw-key':",
      "  (image-width(plot-img) > 100) is true",
      "  (image-width(bp-img) > 100) is true",
      "  (final-car.steer < 0) is true",
      "end",
    ].join("\n");
    await installDefs(page, prog);
    await page.eval("window.PA.clearOutput()");
    await page.eval(`(function() {
      setTimeout(function() {
        window.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowLeft", keyCode: 37, bubbles: true }));
      }, 80);
      window.PA.run();
    })()`);
    await page.waitFor("window.replWidget.isRunning() !== true", 20000);
    const out = await page.eval("window.PA.outputText()");
    assert.ok(
      out.includes("Looks shipshape, all 3 tests passed, mate!"),
      "expected all 3 Roughnum chart + on-raw-key tests to pass, got: " + out
    );
  });
};
