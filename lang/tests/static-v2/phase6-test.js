const assert = require('node:assert/strict');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const POSITIVE_6WAY_CASES = [
  [
    'late-bound-self-data-override',
    [
      'use context static-pyret',
      'o = { y: 1, method m(self): self.y end }',
      'o.{ y: 10 }.m()',
    ].join('\n'),
  ],
  [
    'late-bound-self-chained-override',
    [
      'use context static-pyret',
      'o = { y: 1, method add(self, dx :: Number): self.y + dx end }',
      'o.{ y: 10 }.{ y: 90 }.add(9)',
    ].join('\n'),
  ],
  [
    'late-bound-self-mutual-method-override',
    [
      'use context static-pyret',
      'o = { method f(self): self.g() + 1 end, method g(self): 10 end }',
      'o.{ g: method(self): 100 end }.f()',
    ].join('\n'),
  ],
  [
    'late-bound-self-mu-data-and-extra-field',
    [
      'use context static-pyret',
      'o = { y: 5, method f(self): self.g() + self.y end, method g(self): 10 end }',
      'o.{ y: 20, extra: "ok" }.f()',
    ].join('\n'),
  ],
  [
    'late-bound-self-incomplete-object-completion',
    [
      'use context static-pyret',
      'm1 = method(self :: { y :: Number }): self.y * 3 end',
      'o = { x: 1, m: m1 }',
      'o.{ y: 7 }.m()',
    ].join('\n'),
  ],
  [
    'width-subtyped-erased-method-stays-sound',
    [
      'use context static-pyret',
      'o = { secret: "hi", method m(self): string-length(self.secret) end }',
      'p :: { m :: ( -> Number) } = o',
      'p.{ secret: 999 }.m()',
    ].join('\n'),
  ],
  [
    'value-skeleton-output-methods-6way',
    [
      'use context starter2024',
      'import matrices as M',
      'mat = [M.matrix(2, 2): 1, 2, 3, 4]',
      'img = circle(10, "solid", "red")',
      '{ img._output(); mat._output() }',
    ].join('\n'),
  ],
  [
    'within-always-vs-within-now-and-roughly-equal-6way',
    [
      'use context starter2024',
      'data Box<A>:',
      '  | box(ref v :: A)',
      'end',
      'b1 = box(~1.0)',
      'b2 = box(~1.0000001)',
      'r1 = [raw-array: ~2.0, ~3.0]',
      'r2 = [raw-array: ~2.02, ~2.99]',
      '{ not(within-abs(0.05)(r1, r2)); within-abs-now(0.05)(r1, r2); not(roughly-equal-always(b1, b2)); roughly-equal-now(b1, b2) }',
    ].join('\n'),
  ],
  [
    'list-get-set-oob-and-template-dots-messages',
    [
      'use context starter2024',
      'fun todo-fn(n :: Number) -> Number:',
      '  ...',
      'end',
      'check "oob and template":',
      '  [list: "cat", "dog"].get(5) raises "get: n too large 5"',
      '  [list: "cat", "dog"].set(4, "owl") raises "set: n too large 4"',
      '  todo-fn(3) raises "Template expressions cannot be evaluated"',
      'end',
      '42',
    ].join('\n'),
  ],
  [
    'unannotated-table-receiver-filter-and-build',
    [
      'use context static-pyret',
      'fun count-true-brown(t):',
      '  t.filter(lam(r): r["brown"] end).length()',
      'end',
      'fun first-age(t):',
      '  t.row-n(0)["age"]',
      'end',
      'jelly = table: name, brown, age',
      '  row: "Ada", true, 12',
      '  row: "Bob", false, 13',
      '  row: "Cam", true, 14',
      'end',
      '{ count-true-brown(jelly); first-age(jelly) }',
    ].join('\n'),
  ],
  [
    'if-is-predicate-narrowing-and-explicit-shadow',
    [
      'use context static-pyret',
      'fun as-len(v :: Union<Number, String>) -> Number:',
      '  if is-string(v):',
      '    string-length(v)',
      '  else:',
      '    v + 10',
      '  end',
      'end',
      'score = 10',
      'shadow score = 25',
      'as-len("hello") + score',
    ].join('\n'),
  ],
];

function buildPhase6TamperCases() {
  const baseRecExpr = {
    tag: 'record',
    fields: [
      { name: 'y', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } },
      {
        name: 'm',
        expr: {
          tag: 'meth-val',
          selfTy: SP.tyRecord([{ name: 'y', ty: SP.tyNum }]),
          params: [],
          body: { tag: 'get-field', expr: { tag: 'bvar', idx: 0 }, field: 'y' },
        },
      },
    ],
  };
  const updY10 = [{ name: 'y', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 10n, den: 1n } } } }];
  const outRecTy = SP.tyRecord([
    { name: 'y', ty: SP.tyNum },
    { name: 'm', ty: SP.tyMeth(SP.tyRecord([{ name: 'y', ty: SP.tyNum }]), [], SP.tyNum) },
  ]);

  return [
    [
      'rec-extend-missing-kept-meth-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'seq',
          first: { tag: 'rec-extend', lateMeths: [], base: baseRecExpr, updates: updY10 },
          second: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'rec-extend-non-meth-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-extend',
          lateMeths: ['y', 'm'],
          base: baseRecExpr,
          updates: [{ name: 'z', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 2n, den: 1n } } } }],
        },
        mainTy: SP.tyRecord([
          { name: 'y', ty: SP.tyNum },
          { name: 'm', ty: SP.tyMeth(SP.tyRecord([{ name: 'y', ty: SP.tyNum }]), [], SP.tyNum) },
          { name: 'z', ty: SP.tyNum },
        ]),
      },
    ],
    [
      'rec-extend-overridden-field-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-extend',
          lateMeths: ['m'],
          base: baseRecExpr,
          updates: [
            {
              name: 'm',
              expr: {
                tag: 'meth-val',
                selfTy: SP.tyRecord([{ name: 'y', ty: SP.tyNum }]),
                params: [],
                body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 5n, den: 1n } } },
              },
            },
          ],
        },
        mainTy: outRecTy,
      },
    ],
    [
      'rec-extend-nonempty-lateMeths-on-open-rec',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-lam',
          avoid: [{ tag: 'lit', name: 'x' }],
          body: {
            tag: 'lam',
            params: [
              {
                tag: 'open-rec',
                schema: { entries: [], tail: { tag: 'rvar', idx: 0 }, ordered: false },
              },
            ],
            body: {
              tag: 'rec-extend',
              lateMeths: ['m'],
              base: { tag: 'bvar', idx: 0 },
              updates: [{ name: 'x', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } }],
            },
          },
        },
        mainTy: {
          tag: 'forall-row',
          avoid: [{ tag: 'lit', name: 'x' }],
          body: SP.tyArrow(
            [{ tag: 'open-rec', schema: { entries: [], tail: { tag: 'rvar', idx: 0 }, ordered: false } }],
            {
              tag: 'open-rec',
              schema: {
                entries: [{ key: { tag: 'lit', name: 'x' }, ty: SP.tyNum }],
                tail: { tag: 'rvar', idx: 0 },
                ordered: false,
              },
            }
          ),
        },
      },
    ],
  ];
}

async function run6WayPositive() {
  for (const [name, src] of POSITIVE_6WAY_CASES) {
    const compiled = SP.compileStatic(src, { uri: `${name}.arr` });
    const wasmChk = SP.checkProgramWasm(compiled.ir);
    const cliChk = SP.checkProgramCli(compiled.ir);
    assert.equal(wasmChk.ok, true, `[${name}] WASM check failed: ${fmt(wasmChk)}`);
    assert.equal(cliChk.ok, true, `[${name}] CLI check failed: ${fmt(cliChk)}`);

    const wasmEval = SP.evalProgramWasm(compiled.ir, 200000);
    const cliEval = SP.evalProgramCli(compiled.ir, 200000);
    assert.equal(wasmEval.kind, 'done', `[${name}] WASM stepFn did not finish: ${fmt(wasmEval)}`);
    assert.deepEqual(wasmEval, cliEval, `[${name}] WASM stepFn != CLI stepFn`);
    assert.equal(wasmEval.outcome.status, 'val', `[${name}] Expected value outcome: ${fmt(wasmEval)}`);

    const jsSync = SP.evalStaticProgramSync(compiled.ir, undefined, compiled.js);
    const jsAsync1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 }, compiled.js);
    const jsAsync5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 }, compiled.js);

    assert.deepEqual(jsSync.outcome, wasmEval.outcome, `[${name}] JS sync != Lean stepFn`);
    assert.deepEqual(jsAsync1.outcome, wasmEval.outcome, `[${name}] JS async(gas=1) != Lean stepFn`);
    assert.deepEqual(jsAsync5.outcome, wasmEval.outcome, `[${name}] JS async(gas=5) != Lean stepFn`);
    if (jsSync.checkResults) {
      assert.equal(jsSync.checkResults.failed, 0, `[${name}] Check block had failures: ${jsSync.checkResults.message}`);
    }
  }
}

function runDiagnosticAndNegativeTests() {
  const negCases = [
    [
      'incompatible-late-self-after-type-changing-override',
      'use context static-pyret\no = { y: 1, method m(self): self.y + 1 end }\no.{ y: "bad" }.m()',
      /method|Type mismatch|self/i,
    ],
    [
      'brown-jellybeans-missing-column-with-available-list',
      [
        'use context static-pyret',
        'jelly = table: get-acne, brown, orange',
        '  row: true, false, true',
        'end',
        'fun count-consumers(t, color):',
        '  t.filter(lam(r): r["color"] end).length()',
        'end',
        'count-consumers(jelly, "brown")',
      ].join('\n'),
      /color[\s\S]*get-acne/i,
    ],
    [
      'unshadowed-duplicate-let-rejected',
      'use context static-pyret\nscore = 10\nscore = 20\nscore',
      /shadows a previous declaration of 'score'/i,
    ],
    [
      'adt-dot-brace-friendly-diagnostic',
      'use context static-pyret\ndata Game: | game(x :: Number, score :: Number) end\ng = game(1, 0)\ng.{ x: 2 }',
      /Game[\s\S]*game/i,
    ],
    [
      'typo-unbound-identifier-did-you-mean',
      'use context starter2024\ncirlce(20, "solid", "red")',
      /did you mean 'circle'/i,
    ],
    [
      'named-function-arity-diagnostic',
      'use context starter2024\ncircle(20, "solid")',
      /'circle' expects 3 arguments, got 2/i,
    ],
    [
      'parse-single-equals-in-if-hint',
      'use context starter2024\nx = 5\nif x = 5: "five" else: "other" end',
      /==/,
    ],
    [
      'binding-context-type-mismatch',
      'use context static-pyret\ny :: String = 42',
      /Type mismatch for 'y': expected String, got Number/,
    ],
    [
      'function-arg-context-type-mismatch',
      'use context static-pyret\nfun greet(n :: Number, s :: String) -> String: s end\ngreet(1, 2)',
      /Type mismatch in argument 2 of 'greet': expected String, got Number/,
    ],
    [
      'function-return-context-type-mismatch',
      'use context static-pyret\nfun bad-ret(x :: Number) -> String: x + 1 end\nbad-ret(1)',
      /Type mismatch in return value of 'bad-ret': expected String, got Number/,
    ],
    [
      'operator-plus-incompatible-types',
      'use context static-pyret\n1 + "hello"',
      /Type mismatch in '\+' operands: incompatible types Number and String/,
    ],
    [
      'deferred-adt-dot-typo-suggestion',
      'use context static-pyret\ndata World: world(cat-x :: Number, score :: Number) end\nfun gx(w): w.catx end\ngx(world(1, 2))',
      /Type 'World' has no field or method 'catx'[\s\S]*did you mean 'cat-x'\?/,
    ],
    [
      'row-column-typo-suggestion',
      'use context static-pyret\nt = table: species :: String, pounds :: Number\n  row: "cat", 9\nend\nt.row-n(0)["poundz"]',
      /Row does not have column 'poundz'[\s\S]*did you mean 'pounds'\?/,
    ],
    [
      'non-function-call-shows-actual-type',
      'use context static-pyret\nx = 5\nx(1)',
      /Attempted to call a non-function value of type Number/,
    ],
    [
      'reactor-handler-missing-field-annotated-explains-init-state',
      [
        'use context starter2024',
        'include image',
        'include reactors',
        'type State = { vy :: Number, y :: Number, color :: String }',
        'fun draw(state :: State): circle(state.y, "solid", state.color) end',
        'r = reactor:',
        '  init: { vy: 0, y: 100 },',
        '  to-draw: draw',
        'end',
      ].join('\n'),
      /Reactor 'to-draw' handler is incompatible with state type[\s\S]*from 'init' at line 7[\s\S]*Record is missing required field 'color' \(available fields: vy, y\)/,
    ],
    [
      'reactor-handler-missing-field-unannotated-uses-fields-not-columns',
      [
        'use context starter2024',
        'include image',
        'include reactors',
        'fun draw(state): circle(state.y, "solid", state.color) end',
        'r = reactor:',
        '  init: { vy: 0, y: 100 },',
        '  to-draw: draw',
        'end',
      ].join('\n'),
      /Reactor 'to-draw' handler is incompatible with state type[\s\S]*Record is missing required field 'color' \(available fields: vy, y\)/,
    ],
  ];

  for (const [name, src, expectedPattern] of negCases) {
    let caught = null;
    try {
      SP.compileStatic(src, { uri: `${name}.arr` });
    } catch (e) {
      caught = e;
    }
    assert.notEqual(caught, null, `[${name}] expected compile failure`);
    if (caught instanceof SP.StaticTypeError) {
      assert.equal(typeof caught.rawMessage, 'string', `[${name}] expected StaticTypeError.rawMessage`);
      assert.ok(caught.rawMessage.length > 0, `[${name}] expected non-empty rawMessage`);
    }
    assert.doesNotMatch(caught.message, /\b(open_rec|uvar|ruvar|kuvar|sing_str|\$__sp_k)\b/, `[${name}] leaked internal tag: ${caught.message}`);
    assert.match(caught.message, expectedPattern, `[${name}] diagnostic mismatch: ${caught.message}`);
  }

  const allowedShadow = SP.compileStatic('use context static-pyret\nscore = 10\nscore = 20\nscore', {
    uri: 'allow-shadow.arr',
    allowShadow: true,
  });
  const shOut = SP.evalStaticProgramSync(allowedShadow.ir, undefined, allowedShadow.js);
  assert.equal(shOut.outcome.status, 'val');

  const qMap = SP.queryStaticType('use context starter2024\nmap');
  assert.equal(qMap.kind, 'value');
  assert.equal(qMap.formatted, '<A, B>((A -> B), List<A> -> List<B>)');

  const qId = SP.queryStaticType('use context static-pyret\nlam(x): x end');
  assert.equal(qId.kind, 'value');
  assert.equal(qId.formatted, '<A>(A -> A)');

  const qListType = SP.queryStaticType('use context starter2024\nList');
  assert.equal(qListType.kind, 'type');
  assert.equal(qListType.formatted, 'data List<A>: empty | link(first :: A, rest :: List<A>)');

  const qNestedTbl = SP.queryStaticType([
    'use context static-pyret',
    't = table: species :: String, pounds :: Number',
    '  row: "cat", 8',
    'end',
    'sub = table: label :: String, subtable',
    '  row: "cats", t',
    'end',
    'sub.row-n(0)["subtable"].row-n(0)["pounds"]',
  ].join('\n'));
  assert.equal(qNestedTbl.kind, 'value');
  assert.equal(qNestedTbl.formatted, 'Number');
}

async function runRuntimeTraceAndTopOutputsTests() {
  const divSrc = [
    'use context starter2024',
    'fun inner-div(a :: Number, b :: Number) -> Number:',
    '  a / b',
    'end',
    'fun outer-calc(x :: Number) -> Number:',
    '  inner-div(x + 10, x - x)',
    'end',
    'outer-calc(7)',
  ].join('\n');
  const divComp = SP.compileStatic(divSrc, { uri: 'trace-test.arr' });
  const rt = SP.createRuntime();
  const entry = SP.instantiateProgram(divComp.js, rt);
  let rtErr = null;
  try {
    await rt.runAsync(entry, { gasPerSlice: 2 });
  } catch (e) {
    rtErr = e;
  }
  assert.notEqual(rtErr, null, 'Expected div-by-zero runtime error');
  assert.ok(rtErr.loc && rtErr.loc.includes('trace-test.arr:3:'), `Expected loc at line 3, got ${rtErr.loc}`);
  assert.ok(Array.isArray(rtErr.pyretStack) && rtErr.pyretStack.length >= 1, `Expected non-empty pyretStack, got ${fmt(rtErr.pyretStack)}`);

  const reprSrc = [
    'use context starter2024',
    'import matrices as M',
    'fun my-double(x :: Number) -> Number: x * 2 end',
    'mat = [M.matrix(2, 2): 1, 2, 3, 4]',
    'img = circle(10, "solid", "red")',
    '{ to-repr(my-double); to-repr(img); to-repr(mat) }',
  ].join('\n');
  const reprComp = SP.compileStatic(reprSrc, { uri: 'repr-ux.arr' });
  const reprSync = SP.evalStaticProgramSync(reprComp.ir, undefined, reprComp.js);
  const reprGas1 = await SP.evalStaticProgramAsync(reprComp.ir, { gasPerSlice: 1 }, reprComp.js);
  assert.equal(SP.outcomesMatch(reprSync.outcome, reprGas1.outcome), true);
  assert.equal(reprSync.outcome.status, 'val');
  assert.deepEqual(
    reprSync.outcome.value.elems.map((e) => e.val),
    ['<function:my-double>', '<image>', '[matrix(2, 2): 1, 2, 3, 4]']
  );

  const topSrc = [
    'use context starter2024',
    '10 + 5',
    'circle(12, "solid", "blue")',
    'examples:',
    '  (2 + 2) is 4',
    'end',
  ].join('\n');
  const topComp = SP.compileStatic(topSrc, { uri: 'top-outputs.arr', emitTopLevelOutputs: true });
  const rtTop = SP.createRuntime();
  await rtTop.runAsync(SP.instantiateProgram(topComp.js, rtTop), { gasPerSlice: 10 });
  const outs = SP.extractTopOutputsFromRuntime(rtTop);
  assert.equal(outs.length, 2, `Expected 2 top-level outputs before examples:, got ${outs.length}`);
  assert.equal(String(outs[0]), '15');
  assert.equal(rtTop.isImageVal(outs[1]), true);
}

async function runUnmodeledHostChartBoundaryTests() {
  const preBoundaryValidationSrc = [
    'use context starter2024',
    'include charts',
    'from-list.bar-chart([list: "a", "b"], [list: 1])',
  ].join('\n');
  const preComp = SP.compileStatic(preBoundaryValidationSrc, { uri: 'chart-pre-boundary.arr' });
  assert.equal(SP.checkProgramWasm(preComp.ir).ok, true);
  assert.equal(SP.checkProgramCli(preComp.ir).ok, true);
  const preWasm = SP.evalProgramWasm(preComp.ir, 300000);
  const preCli = SP.evalProgramCli(preComp.ir, 300000);
  const preJs = SP.evalStaticProgramSync(preComp.ir, undefined, preComp.js);
  assert.equal(preWasm.kind, 'done');
  assert.deepEqual(preWasm, preCli);
  assert.equal(preWasm.outcome.status, 'dyn-err');
  assert.equal(preWasm.outcome.err, 'user-raise');
  SP.assertCorrespondenceOutcomes(preWasm.outcome, preJs.outcome, 'chart-pre-boundary');

  const specBoundarySrc = [
    'use context starter2024',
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

  const specJsSync = SP.evalStaticProgramSync(specComp.ir, undefined, specComp.js);
  const specJsAsync = await SP.evalStaticProgramAsync(specComp.ir, { gasPerSlice: 5 }, specComp.js);
  assert.deepEqual(specJsSync.outcome, { status: 'val', value: { kind: 'bool', val: true } });
  assert.equal(SP.outcomesMatch(specJsSync.outcome, specJsAsync.outcome), true);

  assert.throws(
    () => SP.assertCorrespondenceOutcomes(specWasm.outcome, specJsSync.outcome, 'chart-spec-boundary'),
    /unmodeled-host/
  );

  const tryCatchEscapeSrc = [
    'use context starter2024',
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

  const tryJsSync = SP.evalStaticProgramSync(tryComp.ir, undefined, tryComp.js);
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
    'use context essentials2024',
    'include either',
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

  const textJsSync = SP.evalStaticProgramSync(textComp.ir, undefined, textComp.js);
  const textJsAsync = await SP.evalStaticProgramAsync(textComp.ir, { gasPerSlice: 5 }, textComp.js);
  assert.deepEqual(textJsSync.outcome, { status: 'val', value: { kind: 'bool', val: true } });
  assert.equal(SP.outcomesMatch(textJsSync.outcome, textJsAsync.outcome), true);

  const sheetsDcicSrc = [
    'use context dcic2024',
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
    '  is-Color(tan) is true',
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

  assert.throws(
    () =>
      SP.compileStatic(
        [
          'use context dcic2024',
          't = table: name :: String, age :: Number row: "Rex", 4 end',
          'scatter-plot(t, "name", "age")',
        ].join('\n'),
        { uri: 'bad-dcic-col.arr' }
      ),
    /Number[\s\S]*String/
  );

  const worldSrc = [
    'use context starter2024',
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
}

function runTamperTests() {
  const cases = buildPhase6TamperCases();
  for (const [name, badProg] of cases) {
    const wRes = SP.checkProgramWasm(badProg);
    const cRes = SP.checkProgramCli(badProg);
    assert.equal(wRes.ok, false, `[tamper:${name}] WASM accepted forged IR`);
    assert.equal(cRes.ok, false, `[tamper:${name}] CLI accepted forged IR`);
  }
  return cases.length;
}

(async () => {
  await SP.initLeanWasm();
  await run6WayPositive();
  runDiagnosticAndNegativeTests();
  await runRuntimeTraceAndTopOutputsTests();
  await runUnmodeledHostChartBoundaryTests();
  await runImageTextSheetsDcicAndReactorTests();
  const tamperCount = runTamperTests();
  console.log(
    `PHASE6_SUITE_OK: positive=${POSITIVE_6WAY_CASES.length} negative=14 runtime_ux=ok unmodeled_host=ok tamper=${tamperCount}`
  );
})().catch((err) => {
  console.error('PHASE6_SUITE_FAILED:', err);
  process.exit(1);
});
