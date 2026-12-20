const assert = require('node:assert/strict');
const { SP, fmt, runMain } = require('./harness');
const runtimePkg = require('../../src/js/static/static-runtime.js');
const { jsnums } = require('../../build/ts-compiler/interop/js-numbers.js');

async function testOutputEventOrderAndCheckSummary() {
  await SP.initLeanWasm();

  const src = [
    'use context static-pyret',
    'include image',
    'include chart',
    'data Pt2D:',
    '  | pt(px :: Number, py :: Number)',
    'end',
    'p = pt(10, 20)',
    '"top-1"',
    '_ = print("print-1\\n")',
    '_ = display(p)',
    'spy "trace-pt":',
    '  p-val: p,',
    '  sum-xy: p.px + p.py',
    'end',
    '"top-2"',
    'img = render-chart(from-list.bar-chart([list: "A", "B"], [list: 3, 5])).get-image()',
    'check "ui-meta-checks":',
    '  is-image(img) is true',
    '  3 is 3 because 99',
    '  ~3 is ~4',
    '  is-number is is-string',
    'end',
  ].join('\n');

  const compiled = SP.compileStatic(src, {
    uri: 'definitions',
    checkMode: true,
    emitTopLevelOutputs: true,
  });

  const events = [];
  let rtRef = null;
  const rt = runtimePkg.createStaticRuntime(jsnums, {
    stdout: (s) => events.push('stdout:' + s.trim()),
    onTopOutput: (v) => events.push('top:' + rtRef.toReprVal(v)),
    onDisplay: (v) => {
      events.push('display:' + rtRef.toReprVal(v));
    },
    onSpy: (msg, items) => {
      events.push('spy:' + msg + ':' + items.map((i) => i.name + '=' + rtRef.toReprVal(i.val)).join(','));
    },
  });
  rtRef = rt;

  const entry = SP.instantiateCompiledStatic(compiled, rt);
  await rt.runAsync(entry);

  assert.deepEqual(events, [
    'top:"top-1"',
    'stdout:print-1',
    'display:pt(10, 20)',
    'spy:trace-pt:p-val=pt(10, 20),sum-xy=30',
    'top:"top-2"',
  ]);

  const ptAdt = rt.adts.find((a) => a && a.name === 'Pt2D' && a.variants[0] && a.variants[0].name === 'pt');
  assert.ok(ptAdt, 'Expected Pt2D ADT metadata in rt.adts');
  assert.deepEqual(ptAdt.variants[0].fields, ['px', 'py']);

  const summary = SP.extractCheckResultsFromRuntime(rt, 'text');
  assert.ok(summary);
  assert.equal(summary.total, 4);
  assert.equal(summary.passed, 1);
  assert.equal(summary.failed, 3);
  assert.equal(summary.blocks[0].tests[1].opTag, 'because-fail:bin:is');
  assert.equal(summary.blocks[0].tests[2].opTag, 'exn:eq:is');
  assert.equal(summary.blocks[0].tests[3].opTag, 'exn:eq:is');

  let cliOut = '';
  const cliRt = runtimePkg.createStaticRuntime(jsnums, {
    stdout: (s) => { cliOut += s; },
  });
  const cliEntry = SP.instantiateCompiledStatic(compiled, cliRt);
  await cliRt.runAsync(cliEntry);
  assert.ok(cliOut.includes('trace-pt:\nSpying p-val: pt(10, 20)\nSpying sum-xy: 30\n'));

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
  const reprDefault = await SP.evalStaticProgramAsync(reprComp.ir, undefined, reprComp.js);
  const reprGas1 = await SP.evalStaticProgramAsync(reprComp.ir, { gasPerSlice: 1 }, reprComp.js);
  assert.equal(SP.outcomesMatch(reprDefault.outcome, reprGas1.outcome), true);
  assert.equal(reprDefault.outcome.status, 'val');
  assert.deepEqual(
    reprDefault.outcome.value.elems.map((e) => e.val),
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

async function testOutputSkeletonSideEffectCapture() {
  const treeSrc = [
    'use context starter2024',
    'include image',
    'import valueskeleton as VS',
    'data MiniTree:',
    '  | mt-leaf(lbl :: String)',
    '  | mt-node(q :: String, yes :: MiniTree, no :: MiniTree)',
    'sharing:',
    '  method _output(self) -> VS.ValueSkeleton block:',
    '    fun render(t :: MiniTree) -> String:',
    '      cases (MiniTree) t:',
    '        | mt-leaf(l) => [string: "-> ", l]',
    '        | mt-node(q, y, n) => [string: q, "?\\n  T: ", render(y), "\\n  F: ", render(n)]',
    '      end',
    '    end',
    '    _ = print(render(self))',
    '    VS.vs-value(circle(1, "solid", "transparent"))',
    '  end',
    'end',
    '{ mt-node("tail", mt-leaf("cat"), mt-leaf("snail")); mt-node("swims", mt-leaf("dog"), mt-leaf("cat")) }',
  ].join('\n');
  const comp = SP.compileStatic(treeSrc, { uri: 'tree-output-hook.arr' });
  const rt = SP.createRuntime();
  const tup = await rt.runAsync(SP.instantiateProgram(comp.js, rt), { gasPerSlice: 3 });
  const t1 = tup.elems[0];
  const t2 = tup.elems[1];
  assert.equal(rt.hasOutputHook(t1), true);
  assert.equal(rt.hasOutputHook(t2), true);

  const p1 = [];
  const p2 = [];
  const [sk1, sk2] = await Promise.all([
    rt.evalOutputSkeletonAsync(t1, (s) => p1.push(s)),
    rt.evalOutputSkeletonAsync(t2, (s) => p2.push(s)),
  ]);
  assert.equal(sk1.$name, 'vs-value');
  assert.equal(sk2.$name, 'vs-value');
  assert.equal(p1.join(''), 'tail?\n  T: -> cat\n  F: -> snail');
  assert.equal(p2.join(''), 'swims?\n  T: -> dog\n  F: -> cat');
}

async function testStringCtorOutputHookCbvOrder() {
  const src = [
    'import valueskeleton as VS',
    'var log = ""',
    'fun push-log(s :: String) -> String block:',
    '  log := string-append(log, s)',
    '  s',
    'end',
    'data OutItem:',
    '  | out-item(lbl :: String)',
    'sharing:',
    '  method _output(self) -> VS.ValueSkeleton block:',
    '    _ = push-log(string-append("O:", self.lbl))',
    '    VS.vs-str(self.lbl)',
    '  end',
    'end',
    's-out = [string:',
    '  (block:',
    '    _ = push-log("1:")',
    '    out-item("x")',
    '  end),',
    '  (block:',
    '    _ = push-log("2:")',
    '    out-item("y")',
    '  end)]',
    '{ s-out; log }',
  ].join('\n');
  const comp = SP.compileStatic(src, { uri: 'string-ctor-output-order.arr' });
  const res = await SP.evalStaticProgramAsync(comp.ir, { gasPerSlice: 2 }, comp.js);
  assert.equal(res.outcome.status, 'val');
  assert.equal(res.rawValue.elems[0], 'xy');
  assert.equal(res.rawValue.elems[1], '1:2:O:xO:y');
}

runMain(async () => {
  await testOutputEventOrderAndCheckSummary();
  await runRuntimeTraceAndTopOutputsTests();
  await testOutputSkeletonSideEffectCapture();
  await testStringCtorOutputHookCbvOrder();
  console.log('OUTPUT_EVENTS_OK');
});
