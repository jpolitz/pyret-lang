const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const PAUSE_SCHED_DIR = path.resolve(__dirname, '..', 'pause-schedules');
const ALL_SCHEDULES = [
  'const-small',
  'const-medium',
  'alternate',
  'sawtooth',
  'rand-small',
  'rand-wide',
];

const PHASE8_CASES = [
  [
    'flat-leaf-iife-and-self-tail-loop',
    [
      'use context static-pyret',
      'sqr = num-expt(_, 2)',
      'fun hyp2(dx :: Number, dy :: Number) -> Number:',
      '  (sqr(dx) + sqr(dy)) ^ (lam(v :: Number): v + 1 end)',
      'end',
      'fun tail-acc(n :: Number, acc :: Number) -> Number:',
      '  if n <= 0: acc',
      '  else: tail-acc(n - 1, acc + hyp2(n, 2))',
      '  end',
      'end',
      'tail-acc(250, 0)',
    ].join('\n'),
  ],
  [
    'unboxed-local-refs-across-suspend-points',
    [
      'use context static-pyret',
      'fun rec-ping(k :: Number) -> Number:',
      '  if k <= 0: 1 else: rec-ping(k - 1) + 1 end',
      'end',
      'fun compute-with-unboxed-vars(steps :: Number) -> Number:',
      '  block:',
      '    var a :: Number = 10',
      '    var b :: Number = 20',
      '    p1 = rec-ping(steps)',
      '    a := a + p1',
      '    b := b * 2',
      '    p2 = rec-ping(steps + 2)',
      '    a := a + (b - p2)',
      '    a + b',
      '  end',
      'end',
      'compute-with-unboxed-vars(12) + compute-with-unboxed-vars(5)',
    ].join('\n'),
  ],
  [
    'captured-init-refs-in-nested-closures-under-each',
    [
      'use context static-pyret',
      'import lists as L',
      'fun pair-sweep(xs :: List<Number>) -> { Number; Number }:',
      '  block:',
      '    var i :: Number = 0',
      '    var total :: Number = 0',
      '    fun outer(x :: Number) -> Number:',
      '      block:',
      '        var j :: Number = 0',
      '        var sub :: Number = 0',
      '        fun inner(y :: Number) -> Nothing:',
      '          block:',
      '            when j <> i:',
      '              sub := sub + (x * y)',
      '            end',
      '            j := j + 1',
      '          end',
      '        end',
      '        L.each(inner, xs)',
      '        total := total + sub',
      '        i := i + 1',
      '        sub',
      '      end',
      '    end',
      '    mapped = xs.map(outer)',
      '    { total; mapped.length() + i }',
      '  end',
      'end',
      'pair-sweep([list: 2, 3, 5, 7, 11, 13])',
    ].join('\n'),
  ],
  [
    'adt-arities-0-to-6-hooks-and-escaping-ref-fields',
    [
      'use context static-pyret',
      'data Shapes:',
      '  | sh0',
      '  | sh1(a :: Number)',
      '  | sh2(a :: Number, b :: Number)',
      '  | sh3(a :: Number, b :: Number, c :: Number)',
      '  | sh4(a :: Number, b :: Number, c :: Number, d :: Number)',
      '  | sh5(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number)',
      '  | sh6(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number, f :: Number)',
      'end',
      'data MutCell:',
      '  | mut-cell(ref v :: Number)',
      'end',
      'fun score-shape(s :: Shapes) -> Number:',
      '  cases (Shapes) s:',
      '    | sh0 => 1',
      '    | sh1(a) => a',
      '    | sh2(a, b) => a + b',
      '    | sh3(a, b, c) => a + b + c',
      '    | sh4(a, b, c, d) => a + b + c + d',
      '    | sh5(a, b, c, d, e) => a + b + c + d + e',
      '    | sh6(a, b, c, d, e, f) => a + b + c + d + e + f',
      '  end',
      'end',
      'mc = mut-cell(100)',
      'mc!{ v: mc!v + 25 }',
      'items = [list: sh0, sh1(2), sh2(3, 4), sh3(5, 6, 7), sh4(1, 2, 3, 4), sh5(1, 2, 3, 4, 5), sh6(1, 2, 3, 4, 5, 6)]',
      'check "adt-equality-and-repr":',
      '  sh4(1, 2, 3, 4) is sh4(1, 2, 3, 4)',
      '  sh5(1, 2, 3, 4, 5) is sh5(1, 2, 3, 4, 5)',
      '  to-repr(sh2(3, 4)) is "sh2(3, 4)"',
      '  to-repr(sh5(1, 2, 3, 4, 5)) is "sh5(1, 2, 3, 4, 5)"',
      'end',
      'items.foldl(lam(el, acc): acc + score-shape(el) end, mc!v)',
    ].join('\n'),
  ],
];

async function verifyCaseAcrossAllPauseSchedules(name, src, wasm) {
  const compiled = SP.compileStatic(src, { uri: `${name}.arr`, checkMode: true, skipLeanCheck: true });

  const wChk = SP.checkDagWasm(compiled.dag, wasm);
  assert.equal(wChk.ok, true, `[${name}] checkDagWasm failed: ${fmt(wChk)}`);
  const cChk = SP.checkDagCli(compiled.dag);
  assert.equal(cChk.ok, true, `[${name}] checkDagCli failed: ${fmt(cChk)}`);

  const wEval = SP.evalDagWasm(compiled.dag, 900000, wasm);
  assert.equal(wEval.kind, 'done', `[${name}] evalDagWasm did not finish: ${fmt(wEval)}`);
  const cEval = SP.evalDagCli(compiled.dag, 900000);
  assert.equal(cEval.kind, 'done', `[${name}] evalDagCli did not finish: ${fmt(cEval)}`);
  assert.equal(SP.outcomesMatch(wEval.outcome, cEval.outcome), true);

  const syncRes = SP.evalStaticProgramSync(compiled.ir);
  assert.equal(SP.outcomesMatch(wEval.outcome, syncRes.outcome), true, `[${name}] sync mismatch`);
  if (syncRes.checkResults) {
    assert.equal(syncRes.checkResults.failed, 0);
  }

  for (const gas of [1, 2, 5]) {
    const gRes = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: gas });
    assert.equal(SP.outcomesMatch(wEval.outcome, gRes.outcome), true, `[${name}] gas=${gas} mismatch`);
    if (gRes.checkResults) {
      assert.equal(gRes.checkResults.failed, 0);
    }
  }

  for (const schedName of ALL_SCHEDULES) {
    const schedSrc = fs.readFileSync(path.join(PAUSE_SCHED_DIR, `${schedName}.js`), 'utf8');
    const sRes = await SP.evalStaticProgramAsync(compiled.ir, { pauseSchedule: schedSrc });
    assert.equal(
      SP.outcomesMatch(wEval.outcome, sRes.outcome),
      true,
      `[${name}] pauseSchedule=${schedName} mismatch: expected ${fmt(wEval.outcome)}, got ${fmt(sRes.outcome)}`
    );
    if (sRes.checkResults) {
      assert.equal(sRes.checkResults.failed, 0);
    }
  }
}

async function testDeepSelfTailAndCancellation() {
  const deepTailSrc = [
    'use context static-pyret',
    'fun sum-tail(n :: Number, acc :: Number) -> Number:',
    '  if n <= 0: acc',
    '  else: sum-tail(n - 1, acc + n)',
    '  end',
    'end',
    'sum-tail(100000, 0)',
  ].join('\n');
  const compDeep = SP.compileStatic(deepTailSrc, { uri: 'deep-tail.arr' });
  const rSync = SP.evalStaticProgramSync(compDeep.ir);
  assert.deepEqual(rSync.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 5000050000n, den: 1n } },
  });
  const randSmallSrc = fs.readFileSync(path.join(PAUSE_SCHED_DIR, 'rand-small.js'), 'utf8');
  const rRand = await SP.evalStaticProgramAsync(compDeep.ir, { pauseSchedule: randSmallSrc });
  assert.deepEqual(rRand.outcome, rSync.outcome);

  const infTailSrc = [
    'use context static-pyret',
    'fun spin(n :: Number) -> Number:',
    '  spin(n + 1)',
    'end',
    'spin(0)',
  ].join('\n');
  const compSpin = SP.compileStatic(infTailSrc, { uri: 'spin-tail.arr' });
  let yields = 0;
  await assert.rejects(
    async () => {
      await SP.evalStaticProgramAsync(compSpin.ir, {
        gasPerSlice: 5,
        onYield: () => {
          yields++;
        },
        shouldStop: () => yields >= 4,
      });
    },
    (err) => err && err.tag === 'user-break'
  );
  assert.equal(yields >= 4, true);
}

async function testCrossModuleFlatAndBoidsSpeedGate() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p8-xmod-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, 'math-util.arr'),
      [
        'use context static-pyret',
        'provide: sqr-fn, dot2 end',
        'sqr-fn = num-expt(_, 2)',
        'fun dot2(x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number) -> Number:',
        '  (x1 * x2) + (y1 * y2)',
        'end',
      ].join('\n'),
      'utf8'
    );
    const mainPath = path.join(tmpDir, 'main.arr');
    const mainSrc = [
      'use context static-pyret',
      'import file("math-util.arr") as MU',
      'fun loop(n :: Number, acc :: Number) -> Number:',
      '  if n <= 0: acc',
      '  else: loop(n - 1, acc + MU.sqr-fn(n) + MU.dot2(n, 2, 3, 4))',
      '  end',
      'end',
      'loop(500, 0)',
    ].join('\n');
    const session = new SP.StaticModuleSession();
    const c1 = SP.compileStatic(mainSrc, { uri: mainPath, baseDir: tmpDir, session });
    const c1Loop = c1.leafJs.slice(0, c1.leafJs.indexOf('function $main()'));
    assert.equal(c1Loop.includes('$loop: for (;;)'), true, 'Expected loop in leafJs to use $loop self-tail loop');
    assert.equal(c1Loop.includes('=== $SUSPEND'), false, 'Expected calls to cross-module flat helpers to omit $SUSPEND checks');
    const c2 = SP.compileStatic(mainSrc, { uri: mainPath, baseDir: tmpDir, session });
    const c2Loop = c2.leafJs.slice(0, c2.leafJs.indexOf('function $main()'));
    assert.equal(c2Loop.includes('=== $SUSPEND'), false, 'Expected warm session leafJs to preserve cross-module flat metadata');

    const constSmallSrc = fs.readFileSync(path.join(PAUSE_SCHED_DIR, 'const-small.js'), 'utf8');
    const rSync = SP.evalStaticProgramSync(c2.ir);
    const rPaused = await SP.evalStaticProgramAsync(c2.ir, { pauseSchedule: constSmallSrc });
    assert.equal(SP.outcomesMatch(rSync.outcome, rPaused.outcome), true);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  const h2hHtmlPath = path.resolve(__dirname, '..', '..', '..', '..', 'showcase', '06-head-to-head-comparison.html');
  if (!fs.existsSync(h2hHtmlPath)) {
    return 'skipped-no-showcase';
  }
  const html = fs.readFileSync(h2hHtmlPath, 'utf8');
  const fnStart = html.indexOf('function makeBoidsProgram(');
  const fnEnd = html.indexOf('function makeTablePipelineProgram(');
  const makeBoidsFn = new Function('return (' + html.slice(fnStart, fnEnd) + ')')();
  const boidsSrc = makeBoidsFn({ isStatic: true, birds: 50, interactive: false, frames: 250 });
  const cBoids = SP.compileStatic(boidsSrc, { uri: 'boids-gate.arr' });
  SP.evalStaticProgramSync(cBoids.ir);
  const t0 = performance.now();
  const rBoids = await SP.evalStaticProgramAsync(cBoids.ir);
  const elapsed = performance.now() - t0;
  assert.equal(rBoids.exitCode, 0);
  assert.equal(rBoids.checkResults.passed, 1);
  assert.equal(elapsed < 750, true, `Expected 250-frame Boids async < 750ms, got ${elapsed.toFixed(1)}ms`);
  return `ok(${elapsed.toFixed(1)}ms)`;
}

async function main() {
  const wasm = await SP.initLeanWasm();
  for (const [name, src] of PHASE8_CASES) {
    await verifyCaseAcrossAllPauseSchedules(name, src, wasm);
  }
  await testDeepSelfTailAndCancellation();
  const boidsGate = await testCrossModuleFlatAndBoidsSpeedGate();
  console.log(
    `PHASE8_SUITE_OK: cases=${PHASE8_CASES.length} schedules=${ALL_SCHEDULES.length + 3} deep_tail=ok boids=${boidsGate}`
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
