const assert = require("node:assert/strict");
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
};
