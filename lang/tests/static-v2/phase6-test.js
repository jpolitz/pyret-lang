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
  ];

  for (const [name, src, expectedPattern] of negCases) {
    let caught = null;
    try {
      SP.compileStatic(src, { uri: `${name}.arr` });
    } catch (e) {
      caught = e;
    }
    assert.notEqual(caught, null, `[${name}] expected compile failure`);
    assert.doesNotMatch(caught.message, /\b(open_rec|uvar|ruvar|kuvar|sing_str)\b/, `[${name}] leaked internal tag: ${caught.message}`);
    assert.match(caught.message, expectedPattern, `[${name}] diagnostic mismatch: ${caught.message}`);
  }

  const allowedShadow = SP.compileStatic('use context static-pyret\nscore = 10\nscore = 20\nscore', {
    uri: 'allow-shadow.arr',
    allowShadow: true,
  });
  const shOut = SP.evalStaticProgramSync(allowedShadow.ir, undefined, allowedShadow.js);
  assert.equal(shOut.outcome.status, 'val');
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
  const tamperCount = runTamperTests();
  console.log(
    `PHASE6_SUITE_OK: positive=${POSITIVE_6WAY_CASES.length} negative=7 runtime_ux=ok tamper=${tamperCount}`
  );
})().catch((err) => {
  console.error('PHASE6_SUITE_FAILED:', err);
  process.exit(1);
});
