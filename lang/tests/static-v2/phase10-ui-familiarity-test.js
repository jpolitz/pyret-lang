const assert = require('node:assert/strict');
const SP = require('../../build/ts-compiler/static/index.js');
const runtimePkg = require('../../src/js/static/static-runtime.js');
const { jsnums } = require('../../build/ts-compiler/interop/js-numbers.js');

async function main() {
  await SP.initLeanWasm();

  const src = [
    'use context static-pyret',
    'include image',
    'include chart',
    'data Point:',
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

  const ptAdt = rt.adts.find((a) => a && a.name === 'Point' && a.variants[0] && a.variants[0].name === 'pt');
  assert.ok(ptAdt, 'Expected Point ADT metadata in rt.adts');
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

  console.log('PHASE10_UI_FAMILIARITY_OK');
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
