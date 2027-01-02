const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { SP, LANG_DIR, runMain } = require('./harness');

async function runHostIoTests(wasm, baseDir) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p4-'));
  try {
    const filePath = path.join(tmpDir, 'notes.txt');
    const csvPath = path.join(tmpDir, 'items.csv');
    fs.writeFileSync(csvPath, 'item,price\napple,3\npear,5\n', 'utf8');

    const fsSrc = [
      'import filesystem as FS',
      'import file as F',
      'import pathlib as P',
      'import timing as T',
      'import csv as CSV',
      'import data-source as DS',
      'block:',
      `  p = ${JSON.stringify(filePath)}`,
      `  cp = ${JSON.stringify(csvPath)}`,
      '  _ = FS.write-file-string(p, "hello-fs")',
      '  ex = FS.exists(p) and FS.is-file(p)',
      '  txt = F.file-to-string(p)',
      '  bn = P.basename(p, ".txt")',
      '  t0 = T.time-now()',
      '  loaded = load-table: item :: String, price :: Number',
      '    source: CSV.csv-table-file(cp, { header-row: true })',
      '    sanitize item using DS.string-sanitizer',
      '    sanitize price using DS.num-sanitizer',
      '  end',
      '  {ex; txt; bn; t0 > 0; loaded.length(); loaded.row-n(1)["price"]}',
      'end',
    ].join('\n');

    const compiledFs = SP.compileStatic(fsSrc, { uri: 'host-fs.arr', baseDir, skipLeanCheck: true });
    assert.equal(SP.checkProgramWasm(compiledFs.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledFs.ir).ok, true);
    const leanSandboxFs = SP.evalProgramWasm(compiledFs.ir, 200000, wasm);
    assert.equal(leanSandboxFs.kind, 'done');
    assert.equal(leanSandboxFs.outcome.status, 'dyn-err');
    assert.equal(leanSandboxFs.outcome.err, 'unmodeled-host');

    const jsFsAsync = await SP.evalStaticProgramAsync(compiledFs.ir, { gasPerSlice: 3 }, compiledFs.js);
    assert.equal(jsFsAsync.outcome.status, 'val');
    assert.equal(jsFsAsync.outcome.value.kind, 'tuple');
    assert.equal(jsFsAsync.outcome.value.elems[0].val, true);
    assert.equal(jsFsAsync.outcome.value.elems[1].val, 'hello-fs');
    assert.equal(jsFsAsync.outcome.value.elems[2].val, 'notes');
    assert.equal(jsFsAsync.outcome.value.elems[3].val, true);
    assert.equal(jsFsAsync.outcome.value.elems[4].val.num, 2n);
    assert.equal(jsFsAsync.outcome.value.elems[5].val.num, 5n);

    const promptsSeen = [];
    const ioSrc = [
      'import iolib as IO',
      'block:',
      '  fun ask-twice(n :: Number) -> String:',
      '    if n <= 0: ""',
      '    else: [string: IO.prompt([string: "Q", n]), ":", ask-twice(n - 1)]',
      '    end',
      '  end',
      '  [string: ask-twice(2), IO.input()]',
      'end',
    ].join('\n');
    const compiledIo = SP.compileStatic(ioSrc, { uri: 'host-io.arr', baseDir, skipLeanCheck: true });
    assert.equal(SP.checkProgramWasm(compiledIo.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledIo.ir).ok, true);
    const answers = ['ans2', 'ans1', 'tail'];
    let ansIdx = 0;
    const jsIo = await SP.evalStaticProgramAsync(
      compiledIo.ir,
      {
        gasPerSlice: 2,
        promptHandler: (promptMsg) =>
          new Promise((resolve) => {
            promptsSeen.push(promptMsg);
            setTimeout(() => resolve(answers[ansIdx++]), 2);
          }),
        stdin: () =>
          new Promise((resolve) => {
            setTimeout(() => resolve(answers[ansIdx++]), 2);
          }),
      },
      compiledIo.js
    );
    assert.equal(jsIo.outcome.status, 'val');
    assert.equal(jsIo.outcome.value.val, 'ans2:ans1:tail');
    assert.deepEqual(promptsSeen, ['Q2', 'Q1']);

    const chartHostSrc = [
      'import charts as CH',
      'import image as I',
      'block:',
      '  bar = CH.from-list.bar-chart([list: "A", "B", "C"], [list: 10, 25, 15])',
      '  win = CH.render-chart(bar).title("Quarterly")',
      '  img = win.get-image()',
      '  {I.is-image(img); I.image-width(img) == 800; I.image-height(img) == 600}',
      'end',
    ].join('\n');
    const compiledChart = SP.compileStatic(chartHostSrc, {
      uri: 'host-chart.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledChart.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledChart.ir).ok, true);
    const leanChart = SP.evalProgramWasm(compiledChart.ir, 300000, wasm);
    const leanChartCli = SP.evalProgramCli(compiledChart.ir, 300000);
    assert.equal(leanChart.kind, 'done');
    assert.deepEqual(leanChart, leanChartCli);
    assert.equal(leanChart.outcome.status, 'dyn-err');
    assert.equal(leanChart.outcome.err, 'unmodeled-host');
    const jsChartAsync = await SP.evalStaticProgramAsync(compiledChart.ir, { gasPerSlice: 5 }, compiledChart.js);
    assert.equal(jsChartAsync.outcome.status, 'val');
    assert.deepEqual(
      jsChartAsync.outcome.value.elems.map((e) => e.val),
      [true, true, true]
    );

    const sdHostSrc = [
      'import string-dict as SD',
      'data Cyc: | cyc-d(d :: SD.MutableStringDict<Cyc>) end',
      'block:',
      '  d1 = [SD.string-dict: "a", 15, "b", 10]',
      '  d2 = [SD.string-dict: "b", 10, "a", 15]',
      '  d3 = d1.set("c", 99).remove("a")',
      '  msd = [SD.mutable-string-dict: "a", 1, "b", 2]',
      '  frz = msd.freeze()',
      '  sealed = msd.seal()',
      '  _ = msd.set-now("b", 20)',
      '  c1 :: SD.MutableStringDict<Cyc> = [SD.mutable-string-dict:]',
      '  c2 :: SD.MutableStringDict<Cyc> = [SD.mutable-string-dict:]',
      '  _ = c1.set-now("self", cyc-d(c1))',
      '  _ = c2.set-now("self", cyc-d(c2))',
      '  k0 :: "a" = "a"',
      '  k1 :: "b" = "b"',
      '  k2 :: "c" = "c"',
      '  d-sing = [SD.string-dict: k0, 1, k1, 2, k2, 3]',
      '  my-sd = SD.string-dict',
      '  d-alias6 = [my-sd: "a", 10, "b", 20, "c", 30]',
      '  {d1 == d2; d3.count(); d3.get-value("c"); is-none(d3.get("a")); sealed.get-value-now("b"); frz.get-value("b"); equal-now(msd, [SD.mutable-string-dict: "b", 20, "a", 1]); not(msd <=> [SD.mutable-string-dict: "b", 20, "a", 1]); equal-now(c1, c2); d-sing.count(); d-alias6.get-value("c")}',
      'end',
    ].join('\n');
    const compiledSd = SP.compileStatic(sdHostSrc, {
      uri: 'host-sd.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledSd.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledSd.ir).ok, true);
    const leanSd = SP.evalProgramWasm(compiledSd.ir, 300000, wasm);
    assert.equal(leanSd.kind, 'done');
    assert.equal(leanSd.outcome.status, 'dyn-err');
    assert.equal(leanSd.outcome.err, 'unmodeled-host');
    const jsSdSync = await SP.evalStaticProgramAsync(compiledSd.ir, undefined, compiledSd.js);
    const jsSdP1 = await SP.evalStaticProgramAsync(compiledSd.ir, { gasPerSlice: 1 }, compiledSd.js);
    const jsSdP5 = await SP.evalStaticProgramAsync(compiledSd.ir, { gasPerSlice: 5 }, compiledSd.js);
    assert.equal(jsSdSync.outcome.status, 'val');
    assert.equal(SP.outcomesMatch(jsSdSync.outcome, jsSdP1.outcome), true);
    assert.equal(SP.outcomesMatch(jsSdSync.outcome, jsSdP5.outcome), true);
    assert.deepEqual(
      jsSdSync.outcome.value.elems.map((e) => (e.kind === 'num' ? e.val.num : e.val)),
      [true, 2n, 99n, true, 20n, 2n, true, true, true, 3n, 30n]
    );

    const sealedErrSrc = 'import string-dict as SD\nblock:\n  s = [SD.mutable-string-dict: "a", 1].seal()\n  s.set-now("a", 2)\nend';
    const compiledSealed = SP.compileStatic(sealedErrSrc, {
      uri: 'host-sd-sealed.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledSealed.ir, wasm).ok, true);
    const jsSealedSync = await SP.evalStaticProgramAsync(compiledSealed.ir, undefined, compiledSealed.js);
    const jsSealedP1 = await SP.evalStaticProgramAsync(compiledSealed.ir, { gasPerSlice: 1 }, compiledSealed.js);
    assert.equal(jsSealedSync.outcome.status, 'dyn-err');
    assert.equal(jsSealedSync.outcome.err, 'user-raise');
    assert.equal(SP.outcomesMatch(jsSealedSync.outcome, jsSealedP1.outcome), true);

    const jsonHostSrc = [
      'include either',
      'import json as J',
      'import string-dict as SD',
      'block:',
      '  parsed = J.read-json("{\\"name\\": \\"Ada\\", \\"nums\\": [10, 20], \\"ok\\": true, \\"nil\\": null}")',
      '  ser1 = parsed.serialize()',
      '  re = J.read-json(ser1)',
      '  j2 = J.tojson({ a: 1, b: [list: true, "hi"] })',
      '  tricky = J.tojson({ s: "link(1, empty)", d: [SD.string-dict: "k", "j-null"] })',
      '  cyc :: SD.MutableStringDict<Any> = [SD.mutable-string-dict:]',
      '  cyc.set-now("self", cyc)',
      '  cycFailed = cases (Either) run-task(lam(): J.tojson(cyc) end): | left(_) => false | right(_) => true end',
      '  {parsed == re; j2.serialize(); tricky.serialize(); cycFailed}',
      'end',
    ].join('\n');
    const compiledJson = SP.compileStatic(jsonHostSrc, {
      uri: 'host-json.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledJson.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledJson.ir).ok, true);
    const leanJson = SP.evalProgramWasm(compiledJson.ir, 300000, wasm);
    assert.equal(leanJson.kind, 'done');
    assert.equal(leanJson.outcome.status, 'dyn-err');
    assert.equal(leanJson.outcome.err, 'unmodeled-host');
    const jsJsonSync = await SP.evalStaticProgramAsync(compiledJson.ir, undefined, compiledJson.js);
    const jsJsonP1 = await SP.evalStaticProgramAsync(compiledJson.ir, { gasPerSlice: 1 }, compiledJson.js);
    const jsJsonP5 = await SP.evalStaticProgramAsync(compiledJson.ir, { gasPerSlice: 5 }, compiledJson.js);
    assert.equal(jsJsonSync.outcome.status, 'val');
    assert.equal(SP.outcomesMatch(jsJsonSync.outcome, jsJsonP1.outcome), true);
    assert.equal(SP.outcomesMatch(jsJsonSync.outcome, jsJsonP5.outcome), true);
    assert.deepEqual(
      jsJsonSync.outcome.value.elems.map((e) => e.val),
      [
        true,
        '{"a": 1, "b": [true, "hi"]}',
        '{"s": "link(1, empty)", "d": {"k": "j-null"}}',
        true,
      ]
    );

    const noSideChannelSrc = [
      'use static starter2024',
      'import either as E',
      'data FakeBox: | fake-box(ref val :: Number) end',
      'fb = fake-box(10)',
      'r1 = to-repr({"__pyret_fun_arity_req__"; lam(x :: Number, y :: Number): x + y end})',
      'r2 = to-repr({"__pyret_narrow_box__"; "adt"; fb; empty-image})',
      'badImg = cases (E.Either) run-task(lam(): check-image(color-named("red")) end): | left(_) => false | right(_) => true end',
      'goodImg = image-width(check-image(circle(7, "solid", "red")))',
      '_ = print({"__pyret_display__"; 99})',
      '{r1; r2; fb!val; fun-arity(lam(a :: Number, b :: Number): a + b end); badImg; goodImg}',
    ].join('\n');
    const compiledNoSide = SP.compileStatic(noSideChannelSrc, {
      uri: 'no-sidechannel.arr',
      baseDir,
      session: new SP.StaticModuleSession(),
    });
    const noSideOut = await SP.evalStaticProgramAsync(compiledNoSide.ir, undefined, compiledNoSide.js);
    assert.equal(noSideOut.outcome.status, 'val');
    assert.equal(noSideOut.stdout, '{ __pyret_display__; 99 }');
    assert.equal(noSideOut.outcome.value.elems[0].val, '{ "__pyret_fun_arity_req__"; <function> }');
    assert.match(noSideOut.outcome.value.elems[1].val, /^\{ "__pyret_narrow_box__"; "adt"; fake-box\(10\); /);
    assert.equal(Number(noSideOut.outcome.value.elems[2].val.num), 10);
    assert.equal(Number(noSideOut.outcome.value.elems[3].val.num), 2);
    assert.equal(noSideOut.outcome.value.elems[4].val, true);
    assert.equal(Number(noSideOut.outcome.value.elems[5].val.num), 14);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function runUnmodeledHostChartBoundaryTests() {
  const preBoundaryValidationSrc = [
    'use static starter2024',
    'include charts',
    'from-list.bar-chart([list: "a", "b"], [list: 1])',
  ].join('\n');
  const preComp = SP.compileStatic(preBoundaryValidationSrc, { uri: 'chart-pre-boundary.arr' });
  assert.equal(SP.checkProgramWasm(preComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(preComp.ir).ok, true);
  const preWasm = SP.evalProgramWasm(preComp.ir, 300000);
  const preCli = SP.evalProgramCli(preComp.ir, 300000);
  const preJs = await SP.evalStaticProgramAsync(preComp.ir, undefined, preComp.js);
  assert.equal(preWasm.kind, 'done');
  assert.deepEqual(preWasm, preCli);
  assert.equal(preWasm.outcome.status, 'dyn-err');
  assert.equal(preWasm.outcome.err, 'user-raise');
  SP.assertCorrespondenceOutcomes(preWasm.outcome, preJs.outcome, 'chart-pre-boundary');

  const specBoundarySrc = [
    'use static starter2024',
    'include charts',
    'spec = render-chart(from-list.bar-chart([list: "Ada", "Grace"], [list: 3, 5])).width(240).height(180).get-spec()',
    'string-contains(spec, "https://vega.github.io/schema/vega/v6.json")',
  ].join('\n');
  const specComp = SP.compileStatic(specBoundarySrc, { uri: 'chart-spec-boundary.arr' });
  assert.equal(SP.checkProgramWasm(specComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(specComp.ir).ok, true);
  const specWasm = SP.evalProgramWasm(specComp.ir, 400000);
  const specCli = SP.evalProgramCli(specComp.ir, 400000);
  assert.equal(specWasm.kind, 'done');
  assert.deepEqual(specWasm, specCli);
  assert.equal(SP.isUnmodeledHostOutcome(specWasm.outcome), true);
  assert.deepEqual(specWasm.outcome, { status: 'dyn-err', err: 'unmodeled-host' });

  const specJsSync = await SP.evalStaticProgramAsync(specComp.ir, undefined, specComp.js);
  const specJsAsync = await SP.evalStaticProgramAsync(specComp.ir, { gasPerSlice: 5 }, specComp.js);
  assert.deepEqual(specJsSync.outcome, { status: 'val', value: { kind: 'bool', val: true } });
  assert.equal(SP.outcomesMatch(specJsSync.outcome, specJsAsync.outcome), true);

  assert.throws(
    () => SP.assertCorrespondenceOutcomes(specWasm.outcome, specJsSync.outcome, 'chart-spec-boundary'),
    /unmodeled-host/
  );

  const tryCatchEscapeSrc = [
    'use static prelude',
    'include builtin-prims',
    'include image',
    'include charts',
    'prim-try-catch(',
    '  lam() -> Number:',
    '    img = render-chart(from-list.pie-chart([list: "A", "B"], [list: 2, 3])).width(200).height(150).get-image()',
    '    image-width(img)',
    '  end,',
    '  lam(_tag :: String, _payload :: Any) -> Number: -1 end)',
  ].join('\n');
  const tryComp = SP.compileStatic(tryCatchEscapeSrc, { uri: 'chart-uncatchable.arr' });
  assert.equal(SP.checkProgramWasm(tryComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(tryComp.ir).ok, true);
  const tryWasm = SP.evalProgramWasm(tryComp.ir, 400000);
  const tryCli = SP.evalProgramCli(tryComp.ir, 400000);
  assert.equal(tryWasm.kind, 'done');
  assert.deepEqual(tryWasm, tryCli);
  assert.deepEqual(tryWasm.outcome, { status: 'dyn-err', err: 'unmodeled-host' });

  const tryJsSync = await SP.evalStaticProgramAsync(tryComp.ir, undefined, tryComp.js);
  const tryJsAsync = await SP.evalStaticProgramAsync(tryComp.ir, { gasPerSlice: 5 }, tryComp.js);
  assert.equal(tryJsSync.outcome.status, 'val');
  assert.equal(tryJsSync.outcome.value.kind, 'num');
  assert.equal(SP.outcomesMatch(tryJsSync.outcome, tryJsAsync.outcome), true);

  const rtCheck = SP.createRuntime();
  assert.throws(
    () =>
      rtCheck.runTryCatch(
        () => {
          throw new rtCheck.StaticPyretError('unmodeled-host', 'synthetic unmodeled host boundary');
        },
        () => 99
      ),
    (err) => Boolean(err && err.tag === 'unmodeled-host')
  );
}

async function runImageTextSheetsDcicAndReactorTests() {
  const textRasterSrc = [
    'use static essentials2024',
    'include either',
    'include image-structs',
    't1 = text("WWW", 36, tan)',
    't2 = text("iii", 36, tan)',
    'tf1 = text-font("Pyret", 28, black, "Helvetica", ff-modern, fs-normal, fw-normal, false)',
    'tf2 = text-font("Pyret", 28, black, "Helvetica", ff-modern, fs-italic, fw-bold, true)',
    'c1 = circle(15, "solid", red)',
    'c2 = circle(15, "solid", blue)',
    'diff0 = images-difference(c1, c1)',
    'diff1 = images-difference(c1, c2)',
    'ok0 = cases (Either) diff0: | left(_) => false | right(b) => b <= 0.0001 end',
    'ok1 = cases (Either) diff1: | left(_) => false | right(b) => (b > 10) and (b < 256) end',
    '(image-width(t1) > image-width(t2)) and images-equal(tf1, tf1) and not(images-equal(tf1, tf2)) and (color-at-position(c1, 15, 15) == red) and ok0 and ok1',
  ].join('\n');
  const textComp = SP.compileStatic(textRasterSrc, { uri: 'text-raster-boundary.arr' });
  assert.equal(SP.checkProgramWasm(textComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(textComp.ir).ok, true);
  const textWasm = SP.evalProgramWasm(textComp.ir, 300000);
  const textCli = SP.evalProgramCli(textComp.ir, 300000);
  assert.equal(textWasm.kind, 'done');
  assert.deepEqual(textWasm, textCli);
  assert.deepEqual(textWasm.outcome, { status: 'dyn-err', err: 'unmodeled-host' });

  const textJsSync = await SP.evalStaticProgramAsync(textComp.ir, undefined, textComp.js);
  const textJsAsync = await SP.evalStaticProgramAsync(textComp.ir, { gasPerSlice: 5 }, textComp.js);
  assert.deepEqual(textJsSync.outcome, { status: 'val', value: { kind: 'bool', val: true } });
  assert.equal(SP.outcomesMatch(textJsSync.outcome, textJsAsync.outcome), true);

  const sheetsDcicSrc = [
    'use static dcic2024',
    'include gdrive-sheets',
    'import data-source as DS',
    'ss = load-spreadsheet("https://docs.google.com/spreadsheets/d/HERMETIC_SHEET_99/edit#gid=0")',
    'pets = load-table: name :: String, species :: String, age :: Number, pounds :: Number, weight-opt :: Option<Number>',
    '  source: ss.sheet-by-name("Pets Data", true)',
    'end',
    'zips = load-table: zip, qty :: Number',
    '  source: open-sheet-by-index(ss, 1, true)',
    '  sanitize zip using DS.string-sanitizer',
    'end',
    'g = group(pets, "species")',
    'cnt = count(pets, "species")',
    'sorted = order-by(pets, "age", true)',
    'oz = build-column(pets, "oz", lam(r): r["pounds"] * 16 end)',
    'check:',
    '  ss.sheet-names() is [list: "Pets Data", "Zips"]',
    '  get-row(sorted, 0)["name"] is "Mittens"',
    '  oz.row-n(0)["oz"] is 560',
    '  mean(pets, "age") is 4',
    '  median(pets, "age") is 4',
    '  modes(pets, "species") is [list: "dog"]',
    '  sum(pets, "pounds") is 89',
    '  g.length() is 2',
    '  cnt.length() is 2',
    '  pets.row-n(0)["weight-opt"] is some(35.5)',
    '  pets.row-n(2)["weight-opt"] is none',
    '  zips.row-n(0)["zip"] is "02912"',
    '  zips.row-n(1)["qty"] is 8',
    '  num-round(E) is 3',
    'end',
  ].join('\n');
  const sdComp = SP.compileStatic(sheetsDcicSrc, { uri: 'sheets-dcic.arr' });
  assert.equal(SP.checkProgramWasm(sdComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(sdComp.ir).ok, true);
  const sdRes = await SP.evalStaticProgramAsync(
    sdComp.ir,
    {
      urlFiles: {
        'https://docs.google.com/spreadsheets/d/HERMETIC_SHEET_99/htmlview':
          '<script>items.push({name: "Pets Data", pageUrl: "p1", gid: "0"}); items.push({name: "Zips", pageUrl: "p2", gid: "4242"});</script>',
        'https://docs.google.com/spreadsheets/d/HERMETIC_SHEET_99/gviz/tq?tqx=out:csv&sheet=Pets%20Data':
          'name,species,age,pounds,weight-opt,\nRex,dog,4,35,35.5,\n,,,,,\nFido,dog,6,45,45,\nMittens,cat,2,9,,\n',
        'https://docs.google.com/spreadsheets/d/HERMETIC_SHEET_99/export?format=csv&gid=4242':
          'zip,qty\n02912,5\n10001,8\n',
      },
    },
    sdComp.js
  );
  assert.equal(sdRes.outcome.status, 'val');
  assert.equal(sdRes.checkResults.failed, 0, sdRes.checkResults.message);

  for (const ctxName of ['dcic2024', 'essentials2024']) {
    const noColorShadowSrc = [
      `use static context ${ctxName}`,
      'fun my-circle(color):',
      '  circle(20, "solid", color)',
      'end',
      'fun palette(snow, pink, red, e):',
      '  [list: snow, pink, red, e]',
      'end',
      'check:',
      '  image-width(my-circle("red")) is 40',
      '  palette(1, 2, 3, 4).length() is 4',
      'end',
    ].join('\n');
    const ncComp = SP.compileStatic(noColorShadowSrc, { uri: `no-color-shadow-${ctxName}.arr` });
    assert.equal(SP.checkProgramWasm(ncComp.ir).ok, true);
    const ncRes = await SP.evalStaticProgramAsync(ncComp.ir, undefined, ncComp.js);
    assert.equal(ncRes.outcome.status, 'val');
    assert.equal(ncRes.checkResults.failed, 0, ncRes.checkResults.message);
  }

  assert.throws(
    () =>
      SP.compileStatic(
        [
          'use static dcic2024',
          't = table: name :: String, age :: Number row: "Rex", 4 end',
          'scatter-plot(t, "name", "age")',
        ].join('\n'),
        { uri: 'bad-dcic-col.arr' }
      ),
    /Number[\s\S]*String/
  );

  const worldSrc = [
    'use static starter2024',
    'include world',
    'big-bang(',
    '  10,',
    '  [list:',
    '    on-tick(lam(n :: Number) -> Number: n + 1 end),',
    '    on-key(lam(n :: Number, k :: String) -> Number: if k == "a": n + 100 else: n end end),',
    '    on-key-release(lam(n :: Number, k :: String) -> Number: if k == "a": n + 50 else: n end end),',
    '    close-when-stop(true),',
    '    stop-when(lam(n :: Number) -> Boolean: n >= 162 end)',
    '  ])',
  ].join('\n');
  const wComp = SP.compileStatic(worldSrc, { uri: 'world-keyup.arr' });
  assert.equal(SP.checkProgramWasm(wComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(wComp.ir).ok, true);
  const wRes = await SP.evalStaticProgramAsync(
    wComp.ir,
    { reactorEvents: [['keypress', 'a'], ['keyup', 'a'], 'tick', 'tick'] },
    wComp.js
  );
  assert.deepEqual(wRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 162n, den: 1n } },
  });
  const wSuppressed = await SP.evalStaticProgramAsync(
    wComp.ir,
    { suppressInteractiveModal: () => true },
    wComp.js
  );
  assert.deepEqual(wSuppressed.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 10n, den: 1n } },
  });

  const fs = require('fs');
  const path = require('path');
  const goodReactorTypeTests = [
    'tests/type-check/good/good-reactor-events.arr',
    'tests/type-check/good/good-reactor-event-syntax.arr',
    'tests/type-check/good/good-reactor-sinks.arr',
  ];
  for (const rel of goodReactorTypeTests) {
    const full = path.join(LANG_DIR, rel);
    const src = 'use static prelude\n' + fs.readFileSync(full, 'utf8');
    const c = SP.compileStatic(src, { uri: full });
    assert.equal(SP.checkProgramWasm(c.ir).ok, true, rel);
    assert.equal(SP.checkProgramCli(c.ir).ok, true, rel);
  }
  const badReactorDir = path.join(LANG_DIR, 'tests/type-check/bad');
  for (const fn of fs.readdirSync(badReactorDir).filter((n) => n.startsWith('bad-reactor-')).sort()) {
    const full = path.join(badReactorDir, fn);
    const src = 'use static prelude\n' + fs.readFileSync(full, 'utf8');
    assert.throws(() => SP.compileStatic(src, { uri: full }), /.+/, `Expected static rejection on ${fn}`);
  }

  const liveCustomEventsSrc = [
    'use static prelude',
    'import reactors as R',
    'r = reactor:',
    '  init: 0,',
    '  on-to(R.every(0.01), R.spy-on): lam(w, n):',
    '    {w + n; [string: "reply ", n]}',
    '  end,',
    '  to(R.spy-on): lam(w): [string: "state ", w] end,',
    '  stop-when: lam(w): w >= 3 end,',
    '  close-when-stop: true',
    'end',
    't = r.start-trace().interact()',
    'msgs = t.get-message-trace-as-table()',
    'check:',
    '  t.get-trace() is [list: 0, 1, 3]',
    '  msgs.get-column("message") is [list: "state 0", "reply 1", "state 1", "reply 2", "state 3"]',
    '  msgs.get-column("tick") is [list: 0, 1, 1, 2, 2]',
    '  msgs.get-column("handler").map(lam(h): R.event-sink-name(h.sink) end)',
    '    is [list: "spy-on", "spy-on", "spy-on", "spy-on", "spy-on"]',
    '  torepr(msgs.get-column("handler").get(1).source) is "every(1/100)"',
    'end',
    't.get-value()',
  ].join('\n');
  const ceComp = SP.compileStatic(liveCustomEventsSrc, { uri: 'live-custom-events.arr', checks: 'main' });
  assert.equal(SP.checkProgramWasm(ceComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(ceComp.ir).ok, true);
  const spiedMsgs = [];
  const fakeDomContainer = {};
  const ceRes = await SP.evalStaticProgramAsync(
    ceComp.ir,
    {
      outputContainer: fakeDomContainer,
      onSpy: (msg, items) => {
        if (msg === 'spy-on' && items.length > 0) {
          spiedMsgs.push(items[0].val);
        }
      },
    },
    ceComp.js
  );
  assert.deepEqual(ceRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 3n, den: 1n } },
  });
  assert.equal(ceRes.checkResults.failed, 0, ceRes.checkResults.message);
  assert.deepEqual(spiedMsgs, ['state 0', 'reply 1', 'state 1', 'reply 2', 'state 3']);

  assert.throws(
    () =>
      SP.compileStatic(
        'use static prelude\nimport js-file("reactor-lib") as RL\nRL.unsafe-host-cast(42)\n',
        { uri: 'no-unsafe-cast.arr' }
      ),
    /unsafe-host-cast/
  );

  const os = require('os');
  const tmpBadSrcDir = fs.mkdtempSync(path.join(os.tmpdir(), 'pyret-typed-evsrc-'));
  try {
    const ffiPath = path.join(tmpBadSrcDir, 'bad-src.js');
    fs.writeFileSync(
      ffiPath,
      [
        'const { definePyretModule, t } = require(' + JSON.stringify(path.join(LANG_DIR, 'build/ts-compiler/static/ffi.js')) + ');',
        'const EventSourceStr = t.imported({ builtin: "reactors" }, "EventSource", [t.str]);',
        'module.exports = definePyretModule({',
        '  requires: { reactors: { builtin: "reactors" } },',
        '  provides: { values: { "bad-str-source": EventSourceStr } },',
        '  setup(_rt, deps) {',
        '    const src = deps.reactors._internal.makeTypedEventSource(t.str, "bad-str", function(emit) {',
        '      const tid = setTimeout(function() { emit(42); }, 5);',
        '      return function() { clearTimeout(tid); };',
        '    });',
        '    return { "bad-str-source": src };',
        '  },',
        '});',
      ].join('\n')
    );
    const badSrcArr = [
      'use static prelude',
      'import reactors as R',
      'import js-file("bad-src") as B',
      'r = reactor:',
      '  init: "start",',
      '  on(B.bad-str-source): lam(w, msg :: String): string-append(w, msg) end,',
      '  stop-when: lam(w): string-length(w) > 10 end,',
      '  close-when-stop: true',
      'end',
      'r.interact().get-value()',
    ].join('\n');
    const badComp = SP.compileStatic(badSrcArr, {
      uri: path.join(tmpBadSrcDir, 'main.arr'),
      baseDir: tmpBadSrcDir,
    });
    assert.equal(SP.checkProgramWasm(badComp.ir).ok, true);
    assert.equal(SP.checkProgramCli(badComp.ir).ok, true);
    const badRes = await SP.evalStaticProgramAsync(
      badComp.ir,
      { outputContainer: {} },
      badComp.js
    );
    assert.equal(badRes.outcome.status, 'dyn-err');
    assert.match(String(badRes.errorMessage), /emitted invalid payload: expected String/);
  } finally {
    fs.rmSync(tmpBadSrcDir, { recursive: true, force: true });
  }
}

runMain(async () => {
  const wasm = await SP.initLeanWasm();
  await runHostIoTests(wasm, LANG_DIR);
  await runUnmodeledHostChartBoundaryTests();
  await runImageTextSheetsDcicAndReactorTests();
  console.log('HOST_LIBRARIES_OK');
});
