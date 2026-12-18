const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { SP, runMain } = require('./harness');

async function testTypedJsFfiAndTypescriptBoundary(wasm) {
  const cp = require('child_process');
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-ffi-ts-'));
  try {
    const ffiDtsPath = path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'static', 'ffi.d.ts');
    const tscBin = path.resolve(__dirname, '..', '..', 'src', 'ts-compiler', 'node_modules', '.bin', 'tsc');
    assert.equal(fs.existsSync(ffiDtsPath), true);
    assert.equal(fs.existsSync(tscBin), true);

    const nmDir = path.join(tmpDir, 'node_modules', 'static-pyret');
    fs.mkdirSync(nmDir, { recursive: true });
    fs.copyFileSync(ffiDtsPath, path.join(nmDir, 'ffi.d.ts'));
    fs.writeFileSync(
      path.join(nmDir, 'package.json'),
      JSON.stringify({
        name: 'static-pyret',
        version: '0.0.1',
        exports: { './ffi': { types: './ffi.d.ts', default: './ffi.js' } },
      }),
      'utf8'
    );

    const goodTsPath = path.join(tmpDir, 'user-lib.ts');
    fs.writeFileSync(
      goodTsPath,
      [
        "import { Awaitable, definePyretModule, PNumber, POpaque, t } from 'static-pyret/ffi';",
        '',
        "interface AccState { total: number; readonly label: string }",
        "const Acc = t.opaque<'Acc', AccState>('Acc');",
        "const Color = t.imported({ builtin: 'color' }, 'Color');",
        '',
        'export default definePyretModule({',
        "  requires: { lists: { builtin: 'lists' } },",
        '  provides: {',
        '    types: {',
        '      Acc,',
        '      NumPair: t.tuple([t.num, t.num]),',
        '    },',
        '    values: {',
        "      'make-acc': t.fn([t.str, t.num], Acc),",
        "      'add-acc': t.fn([Acc, t.num], t.num),",
        "      'acc-summary': t.fn([Acc], t.record({ label: t.str, total: t.num })),",
        "      'async-fold-with-delay': t.forall(['A', 'B'], ([A, B]) =>",
        '        t.fn([t.fn([B, A], B), B, t.list(A)], B)',
        '      ),',
        "      'maybe-red': t.fn([Color, t.bool], t.option(t.num)),",
        "      'split-pair': t.pyret('(Number -> { Number; Number })'),",
        '    },',
        '  },',
        '  setup(rt, deps) {',
        '    void deps;',
        '    return {',
        "      'make-acc': (label, init): POpaque<'Acc', AccState> =>",
        "        rt.opaque('Acc', { total: rt.toFloat(init), label }),",
        "      'add-acc': (acc, delta): PNumber => {",
        "        const st = rt.unwrapOpaque(acc, 'Acc');",
        '        st.total += rt.toFloat(delta);',
        '        return rt.int(st.total);',
        '      },',
        "      'acc-summary': (acc) => {",
        "        const st = rt.unwrapOpaque(acc, 'Acc');",
        '        return rt.record({ label: st.label, total: rt.int(st.total) });',
        '      },',
        "      'async-fold-with-delay': async (stepFn, initVal, xs) => {",
        '        let cur = initVal;',
        '        for (const item of rt.toArray(xs)) {',
        '          await new Promise((r) => setTimeout(r, 1));',
        '          cur = await stepFn(cur, item);',
        '        }',
        '        return cur;',
        '      },',
        "      'maybe-red': (col, keep) => (keep ? rt.some(col.fields[0] as PNumber) : rt.none()),",
        "      'split-pair': (n: PNumber): Awaitable<any> => rt.tuple([n, rt.numMul(n, rt.int(2))]),",
        '    };',
        '  },',
        '});',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'tsconfig.good.json'),
      JSON.stringify({
        compilerOptions: {
          target: 'ES2020',
          module: 'node16',
          moduleResolution: 'node16',
          strict: true,
          outDir: tmpDir,
          skipLibCheck: true,
        },
        files: ['user-lib.ts'],
      }),
      'utf8'
    );

    cp.execFileSync(tscBin, ['-p', path.join(tmpDir, 'tsconfig.good.json')], {
      cwd: tmpDir,
      encoding: 'utf8',
    });
    assert.equal(fs.existsSync(path.join(tmpDir, 'user-lib.js')), true);

    const badCases = [
      [
        'raw-js-number-returned-as-PNumber',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          'export default definePyretModule({',
          '  provides: { values: { bad: t.fn([t.num], t.num) } },',
          '  setup(_rt) { return { bad: (_x) => 42 }; },',
          '});',
        ].join('\n'),
      ],
      [
        'undefined-returned-as-PNothing',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          'export default definePyretModule({',
          '  provides: { values: { bad: t.fn([], t.nothing) } },',
          '  setup(_rt) { return { bad: () => undefined }; },',
          '});',
        ].join('\n'),
      ],
      [
        'wrong-opaque-tag-returned',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          "const Right = t.opaque<'Right', number>('Right');",
          'export default definePyretModule({',
          '  provides: { types: { Right }, values: { bad: t.fn([], Right) } },',
          "  setup(rt) { return { bad: () => rt.opaque('Wrong', 1) }; },",
          '});',
        ].join('\n'),
      ],
    ];

    for (const [bName, bSrc] of badCases) {
      const bFile = path.join(tmpDir, `bad-${bName}.ts`);
      const bCfg = path.join(tmpDir, `tsconfig.${bName}.json`);
      fs.writeFileSync(bFile, bSrc, 'utf8');
      fs.writeFileSync(
        bCfg,
        JSON.stringify({
          compilerOptions: {
            target: 'ES2020',
            module: 'node16',
            moduleResolution: 'node16',
            strict: true,
            noEmit: true,
            skipLibCheck: true,
          },
          files: [path.basename(bFile)],
        }),
        'utf8'
      );
      let rejectedOut = '';
      try {
        cp.execFileSync(tscBin, ['-p', bCfg], { cwd: tmpDir, encoding: 'utf8', stdio: 'pipe' });
      } catch (e) {
        rejectedOut = String((e && e.stdout) || (e && e.stderr) || e);
      }
      assert.equal(
        rejectedOut.includes('TS2322'),
        true,
        `Expected TS2322 FFI boundary rejection for '${bName}', got: ${rejectedOut}`
      );
    }

    const appPath = path.join(tmpDir, 'app.arr');
    const appSrc = [
      'use context static-pyret',
      'import js-file("./user-lib") as U',
      'import color as C',
      '',
      'fun deep-step(acc :: Number, x :: Number) -> Number:',
      '  fun countdown(k :: Number) -> Number:',
      '    if k <= 0: 0',
      '    else: 1 + countdown(k - 1)',
      '    end',
      '  end',
      '  acc + countdown(x)',
      'end',
      '',
      'block:',
      '  h :: U.Acc = U.make-acc("score", 10)',
      '  t1 = U.add-acc(h, 5)',
      '  t2 = U.add-acc(h, 25)',
      '  sumRec = U.acc-summary(h)',
      '  folded = U.async-fold-with-delay(deep-step, 0, [list: 4, 250, 6])',
      '  optR = U.maybe-red(C.red, true)',
      '  optN = U.maybe-red(C.blue, false)',
      '  pr :: U.NumPair = U.split-pair(21)',
      '  {t1; t2; sumRec.label; sumRec.total; folded; is-some(optR); is-none(optN); pr.{1}; to-repr(h)}',
      'end',
    ].join('\n');
    fs.writeFileSync(appPath, appSrc, 'utf8');

    const session = new SP.StaticModuleSession();
    const compiled = SP.compileStatic(appSrc, {
      uri: appPath,
      filePath: appPath,
      baseDir: tmpDir,
      session,
    });
    assert.equal(SP.checkDagWasm(compiled.dag, wasm).ok, true);
    assert.equal(SP.checkDagCli(compiled.dag).ok, true);

    const leanRes = SP.evalProgramWasm(compiled.ir, 100000, wasm);
    assert.equal(leanRes.kind, 'done');
    assert.equal(leanRes.outcome.status, 'dyn-err');
    assert.equal(leanRes.outcome.err, 'unmodeled-host');

    const badOpaqueTypeSrc = [
      'use context static-pyret',
      'import js-file("./user-lib") as U',
      'U.add-acc(42, 1)',
    ].join('\n');
    assert.throws(() => {
      SP.compileStatic(badOpaqueTypeSrc, { uri: path.join(tmpDir, 'bad-opaque.arr'), baseDir: tmpDir });
    });

    const jsRes = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 3 }, compiled.js);
    assert.equal(jsRes.outcome.status, 'val');
    const el = jsRes.outcome.value.elems;
    assert.equal(el[0].val.num, 15n);
    assert.equal(el[1].val.num, 40n);
    assert.equal(el[2].val, 'score');
    assert.equal(el[3].val.num, 40n);
    assert.equal(el[4].val.num, 260n);
    assert.equal(el[5].val, true);
    assert.equal(el[6].val, true);
    assert.equal(el[7].val.num, 42n);
    assert.equal(el[8].val, '<opaque:Acc>');

    const outBundle = path.join(tmpDir, 'standalone-app.js');
    SP.buildStaticStandaloneFile(appPath, outBundle);
    const cliOut = cp.execFileSync(process.execPath, [outBundle], { cwd: tmpDir, encoding: 'utf8' });
    assert.equal(typeof cliOut, 'string');

    const vscodeSampleDir = path.resolve(__dirname, '..', '..', '..', 'vscode', 'sampleFiles');
    if (fs.existsSync(path.join(vscodeSampleDir, 'jsfile-importer.arr'))) {
      const leg1 = await SP.compileStaticFile(path.join(vscodeSampleDir, 'jsfile-importer.arr'), {
        requireContextHeader: false,
      });
      assert.equal(SP.checkDagWasm(leg1.dag, wasm).ok, true);
      const leg1Val = await SP.evalStaticProgramAsync(leg1.ir, {}, leg1.js);
      assert.equal(leg1Val.outcome.status, 'val');
      assert.equal(leg1Val.outcome.value.val.num, 42n);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testExtractedTroveFfiLibraries(wasm) {
  const csvAndImageSrc = [
    'use context static-pyret',
    'import csv as CSV',
    'import csv-lib as CL',
    'import gdrive-sheets as GS',
    'import image as I',
    'import reactors as R',
    'import option as O',
    'import either as E',
    '',
    'block:',
    '  rawCsv = "\\uFEFF# leading comment\\r\\nname;note;qty\\r\\n\\r\\n  \\"Ada\\"\\"L.\\"  ; \\"line1\\nline2\\" ; 12 \\r\\n# mid comment\\r\\nGrace;hopper;7\\r\\nExtra;ignored;99"',
    '  rows = CL.parse-string(rawCsv, { delimiter: ";", trim: true, comment: "#", ignore-empty: true, max-rows: 3 })',
    '  t1 = load-table: label :: String, score :: Number',
    '    source: CSV.csv-table-str("header-row: false,10\\nalpha,25", { header-row: false, infer-content: true, orig-headers: O.some([raw-array: "header-row: false", "score"]) })',
    '  end',
    '  tUrl = load-table: k :: String, v :: Number',
    '    source: CSV.csv-table-url("https://example.test/data.csv", { header-row: true, infer-content: true })',
    '  end',
    '  ss = GS.load-spreadsheet("MOCK_SHEET_ID")',
    '  names = ss.sheet-names()',
    '  ws = ss.sheet-by-index(1, false)',
    '  tSheet = load-table: team :: String, pts :: Number',
    '    source: ws',
    '  end',
    '  c1 = I.circle(16, "solid", "red")',
    '  c2 = I.circle(16, "solid", "red")',
    '  c3 = I.circle(16, "solid", "blue")',
    '  eqSame = (c1 == c2) and equal-always(c1, c2)',
    '  neqDiff = (c1 <> c3)',
    '  pxMid = I.color-at-position(c1, 16, 16)',
    '  diffZero = E.is-right(I.images-difference(c1, c2))',
    '  txtImg = I.text("Pyret", 18, "black")',
    '  rc = reactor:',
    '    init: 0,',
    '    on-tick: lam(n): n + 1 end,',
    '    stop-when: lam(n): n >= 3 end',
    '  end',
    '  tr = R.simulate-trace(rc, 10)',
    '  {',
    '    raw-array-length(rows);',
    '    raw-array-get(raw-array-get(rows, 1), 0);',
    '    raw-array-get(raw-array-get(rows, 1), 1);',
    '    t1.length();',
    '    t1.row-n(1)["score"];',
    '    tUrl.length();',
    '    tSheet.length();',
    '    eqSame;',
    '    neqDiff;',
    '    I.image-width(txtImg) > 0;',
    '    diffZero;',
    '    tr.length()',
    '  }',
    'end',
  ].join('\n');

  const compiled = SP.compileStatic(csvAndImageSrc, { uri: 'trove-ffi-check.arr' });
  assert.equal(SP.checkDagWasm(compiled.dag, wasm).ok, true);
  assert.equal(SP.checkDagCli(compiled.dag).ok, true);

  const mockHtmlView =
    '<html><body><script>items.push({name: "Overview", gid: "0"}); items.push({name: "Scores", gid: "42"})</script></body></html>';
  const urlFiles = {
    'https://example.test/data.csv': 'k,v\nx,1\ny,2\nz,3\n',
    'https://docs.google.com/spreadsheets/d/MOCK_SHEET_ID/htmlview': mockHtmlView,
    'https://docs.google.com/spreadsheets/d/MOCK_SHEET_ID/export?format=csv&gid=42': 'Alpha,100\nBeta,200\n',
  };

  const res = await SP.evalStaticProgramAsync(compiled.ir, { urlFiles }, compiled.js);
  assert.equal(res.outcome.status, 'val');
  const elems = res.outcome.value.elems;
  assert.equal(elems[0].val.num, 3n);
  assert.equal(elems[1].val, 'Ada"L.');
  assert.equal(elems[2].val, 'line1\nline2');
  assert.equal(elems[3].val.num, 2n);
  assert.equal(elems[4].val.num, 25n);
  assert.equal(elems[5].val.num, 3n);
  assert.equal(elems[6].val.num, 2n);
  assert.equal(elems[7].val, true);
  assert.equal(elems[8].val, true);
  assert.equal(elems[9].val, true);
  assert.equal(elems[10].val, true);
  assert.equal(elems[11].val.num, 4n);

  const badCsvSrc = [
    'use context static-pyret',
    'import csv-lib as CL',
    'CL.parse-string("a,\\"unterminated\\nb,c", {})',
  ].join('\n');
  const badCsvComp = SP.compileStatic(badCsvSrc, { uri: 'bad-csv-quote.arr' });
  assert.equal(SP.checkDagWasm(badCsvComp.dag, wasm).ok, true);
  const badCsvRes = await SP.evalStaticProgramAsync(badCsvComp.ir, {}, badCsvComp.js);
  assert.equal(badCsvRes.outcome.status, 'dyn-err');
}

async function testTroveExportSemanticsParity(wasm) {
  assert.throws(() => SP.compileStatic('use context empty-context\nimport lists as L\nL.some(1)\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport lists as L\nL.left(1)\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport sets as S\nS.pick-none\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport sets as S\nS.set-elem-lt\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport world as W\nW.circle\n'));
  assert.throws(() =>
    SP.compileStatic('use context empty-context\ninclude mymod\ncircle(10, "solid", "red")\n', {
      modules: {
        mymod: 'use context empty-context\nprovide *\nprovide-types *\ninclude image\n',
      },
    })
  );
  const imgTypedComp = SP.compileStatic(
    'use context empty-context\ninclude image-typed\nimage-width(circle(10, "solid", "red"))\n'
  );
  assert.equal(SP.checkDagWasm(imgTypedComp.dag, wasm).ok, true);
  assert.equal((await SP.evalStaticProgramAsync(imgTypedComp.ir)).outcome.value.val.num, 20n);
}

runMain(async () => {
  const wasm = await SP.initLeanWasm();
  await testTypedJsFfiAndTypescriptBoundary(wasm);
  await testExtractedTroveFfiLibraries(wasm);
  await testTroveExportSemanticsParity(wasm);
  console.log('FFI_OK');
});
