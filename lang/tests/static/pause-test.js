const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { SP, fmt, runMain } = require('./harness');

const PAUSE_SCHED_DIR = path.resolve(__dirname, '..', 'pause-schedules');
const ALL_SCHEDULES = [
  'const-small',
  'const-medium',
  'alternate',
  'sawtooth',
  'rand-small',
  'rand-wide',
];

const TIER_MATRIX_MODES = [
  {
    label: 'no-flat',
    disabledTiers: ['flat'],
    runOpts: { gasPerSlice: 3, maxDepth: 4 },
    session: new SP.StaticModuleSession(),
  },
  {
    label: 'no-flat-no-few',
    disabledTiers: ['flat', 'few-suspend'],
    runOpts: { gasPerSlice: 3, maxDepth: 4 },
    session: new SP.StaticModuleSession(),
  },
  {
    label: 'async-leaves',
    disabledTiers: ['flat', 'tail-flat'],
    runOpts: {},
    session: new SP.StaticModuleSession(),
  },
  {
    label: 'all-async',
    disabledTiers: ['flat', 'tail-flat', 'few-suspend', 'hybrid'],
    runOpts: {},
    session: new SP.StaticModuleSession(),
  },
];

const PAUSE_CASES = [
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
  [
    'unboxed-vs-captured-var-pair-v2',
    [
      "use context static-pyret",
      "fun pause-step(n :: Number) -> Number:",
      "  if n <= 0:",
      "    0",
      "  else:",
      "    1 + pause-step(n - 1)",
      "  end",
      "end",
      "",
      "fun test-vars(n :: Number) -> Number:",
      "  block:",
      "    var unboxed = 10",
      "    var boxed = 100",
      "    bump = lam() -> Number:",
      "      block:",
      "        boxed := boxed + 7",
      "        boxed",
      "      end",
      "    end",
      "    unboxed := unboxed + 3",
      "    ig1 = bump()",
      "    p = pause-step(n)",
      "    unboxed := (unboxed * 2) + p",
      "    ig2 = bump()",
      "    unboxed + boxed + (ig1 - ig1) + (ig2 - ig2)",
      "  end",
      "end",
      "",
      "test-vars(6)",
    ].join('\n'),
  ],
  [
    'unboxed-var-across-paused-recursion',
    [
      "use context static-pyret",
      "fun rec-frames(n :: Number) -> Number:",
      "  if n <= 0:",
      "    1",
      "  else:",
      "    block:",
      "      var loc = n * 10",
      "      loc := loc + 1",
      "      sub = rec-frames(n - 1)",
      "      loc := loc + sub",
      "      loc",
      "    end",
      "  end",
      "end",
      "",
      "rec-frames(6)",
    ].join('\n'),
  ],
  [
    'tail-self-loop-arg-alias-v2',
    [
      "use context static-pyret",
      "arr = [raw-array: 0]",
      "fun loop-swap(n :: Number, a :: Number, b :: Number) -> Number:",
      "  if n <= 0:",
      "    (a * 1000) + b + raw-array-get(arr, 0)",
      "  else:",
      "    loop-swap(",
      "      n - 1,",
      "      block:",
      "        ig = raw-array-set(arr, 0, raw-array-get(arr, 0) + a)",
      "        b + 1",
      "      end,",
      "      a + raw-array-get(arr, 0))",
      "  end",
      "end",
      "",
      "loop-swap(7, 2, 5)",
    ].join('\n'),
  ],
  [
    'tail-self-loop-with-prior-call',
    [
      "use context static-pyret",
      "fun slow-id(x :: Number) -> Number:",
      "  block:",
      "    ig = to-string(x)",
      "    x",
      "  end",
      "end",
      "",
      "fun mixed-tail(n :: Number, acc :: Number) -> Number:",
      "  block:",
      "    v = slow-id(n)",
      "    if v <= 0:",
      "      acc",
      "    else:",
      "      mixed-tail(v - 1, acc + v)",
      "    end",
      "  end",
      "end",
      "",
      "mixed-tail(8, 0)",
    ].join('\n'),
  ],
  [
    'local-rec-tail-self-bvar-v2',
    [
      "use context static-pyret",
      "fun outer(limit :: Number) -> Number:",
      "  block:",
      "    var count = 0",
      "    fun inner(k :: Number, acc :: Number) -> Number:",
      "      if k <= 0:",
      "        acc + count",
      "      else:",
      "        block:",
      "          count := count + 1",
      "          inner(k - 1, acc + (k * 2))",
      "        end",
      "      end",
      "    end",
      "    inner(limit, 0)",
      "  end",
      "end",
      "",
      "outer(9)",
    ].join('\n'),
  ],
  [
    'pause-rec-extend-order',
    [
      "use context static-pyret",
      "fun pause-n(n :: Number) -> Number:",
      "  if n <= 0: 0 else: 1 + pause-n(n - 1) end",
      "end",
      "",
      "arr = [raw-array: 1]",
      "fun bump(delta :: Number) -> Number:",
      "  block:",
      "    old = raw-array-get(arr, 0)",
      "    ig = raw-array-set(arr, 0, (old * 10) + delta)",
      "    raw-array-get(arr, 0)",
      "  end",
      "end",
      "",
      "base = { a: 0, b: 0 }",
      "ext = block:",
      "  ig = bump(2)",
      "  base",
      "end.{",
      "  a: block:",
      "    p = pause-n(3)",
      "    bump(3) + p",
      "  end,",
      "  b: block:",
      "    p = pause-n(2)",
      "    bump(4) + p",
      "  end",
      "}",
      "{ ext.a; ext.b; raw-array-get(arr, 0) }",
    ].join('\n'),
  ],
  [
    'deep-paused-try-catch-multi-frame',
    [
      "use context static-pyret",
      "fun deep-throw(n :: Number, msg :: String) -> Number:",
      "  if n <= 0:",
      "    raise(msg)",
      "  else:",
      "    10 + deep-throw(n - 1, msg)",
      "  end",
      "end",
      "",
      "fun run-after(n :: Number) -> Number:",
      "  if n <= 0: 7 else: 2 + run-after(n - 1) end",
      "end",
      "",
      "var acc = 0",
      "check:",
      "  deep-throw(8, \"err-one\") raises \"err-one\"",
      "  acc := acc + run-after(4)",
      "  deep-throw(6, \"err-two\") raises \"err-two\"",
      "  acc := (acc * 10) + run-after(3)",
      "end",
      "acc",
    ].join('\n'),
  ],
  [
    'unboxed-var-across-check-is',
    [
      "use context static-pyret",
      "var g = 0",
      "check:",
      "  var x = 10",
      "  block:",
      "    x := x + 5",
      "    g := x",
      "    x",
      "  end is 15",
      "  g := g + x",
      "end",
      "g",
    ].join('\n'),
  ],
  [
    'cbv-unboxed-var-binop-and-tuple-clobber',
    [
      "use context static-pyret",
      "fun test-binop() -> Number:",
      "  block:",
      "    var x = 10",
      "    a = x + block:",
      "      x := 100",
      "      1",
      "    end",
      "    var y = 5",
      "    tup = { y; block:",
      "      y := 50",
      "      2",
      "    end }",
      "    a + tup.{0} + tup.{1}",
      "  end",
      "end",
      "test-binop()",
    ].join('\n'),
  ],
  [
    'eval-order-side-effects-and-exns',
    [
      "use context static-pyret",
      "include builtin-prims",
      "var trace = \"\"",
      "fun step(lbl :: String, v :: Number) -> Number block:",
      "  _ = to-string(v)",
      "  trace := string-append(trace, lbl)",
      "  v",
      "end",
      "fun fail-step(lbl :: String) -> Number block:",
      "  _ = to-string(lbl)",
      "  trace := string-append(trace, lbl)",
      "  1 / 0",
      "end",
      "arr = [raw-array: 10, 20, 30]",
      "_ = raw-array-set(",
      "  block:",
      "    _ = step(\"A\", 1)",
      "    arr",
      "  end,",
      "  step(\"B\", 1),",
      "  step(\"C\", 99)",
      ")",
      "t1 = prim-try-catch(",
      "  lam() -> String:",
      "    _ = raw-array-set(",
      "      arr,",
      "      step(\"D\", -1),",
      "      fail-step(\"E\")",
      "    )",
      "    \"ok\"",
      "  end,",
      "  lam(tag :: String, _payload :: Any) -> String:",
      "    tag",
      "  end",
      ")",
      "t2 = prim-try-catch(",
      "  lam() -> String:",
      "    _ = raw-array-of(fail-step(\"F\"), step(\"G\", -5))",
      "    \"ok\"",
      "  end,",
      "  lam(tag :: String, _payload :: Any) -> String:",
      "    tag",
      "  end",
      ")",
      "tbl = table: c1 :: Number, c2 :: Number",
      "  row: step(\"H\", 1), step(\"I\", 2)",
      "  row: step(\"J\", 3), step(\"K\", 4)",
      "end",
      "{ trace; t1; t2; raw-array-get(arr, 1); tbl.length() }",
    ].join('\n'),
  ],
  [
    'nested-prim-try-catch-tch-pause-reraise',
    [
      "use context static-pyret",
      "include builtin-prims",
      "fun run-nested(seed :: Number) -> { String; Number }:",
      "  var state = seed",
      "  outer-res = prim-try-catch(",
      "    lam() -> String:",
      "      inner-res = prim-try-catch(",
      "        lam() -> Number block:",
      "          state := state + string-length(to-string(seed * 111))",
      "          raise({ \"boom\"; state })",
      "        end,",
      "        block:",
      "          _ = to-repr(seed)",
      "          lam(tag :: String, payload :: Any) -> Number block:",
      "            state := (state * 10) + string-length(to-string(tag))",
      "            raise([string: tag, \":\", payload])",
      "          end",
      "        end",
      "      )",
      "      to-string(inner-res)",
      "    end,",
      "    lam(tag2 :: String, payload2 :: Any) -> String block:",
      "      state := state + 1",
      "      [string: tag2, \"|\", payload2]",
      "    end",
      "  )",
      "  { outer-res; state }",
      "end",
      "run-nested(4)",
    ].join('\n'),
  ],
  [
    'rec-extend-multi-hop-override-and-pause',
    [
      "use context static-pyret",
      "var seq-log = \"\"",
      "fun mark(tag :: String, n :: Number) -> Number block:",
      "  _ = to-repr(n)",
      "  seq-log := [string: seq-log, tag]",
      "  n",
      "end",
      "base = {",
      "  x: mark(\"1\", 10),",
      "  y: mark(\"2\", 5),",
      "  method calc(self, k :: Number) -> Number:",
      "    _ = to-string(k)",
      "    (self.x * 10) + self.y + k",
      "  end",
      "}",
      "ext1 = (block:",
      "  _ = mark(\"3\", 0)",
      "  base",
      "end).{",
      "  x: mark(\"4\", 20),",
      "  z: mark(\"5\", 7)",
      "}",
      "ext2 = ext1.{",
      "  y: mark(\"6\", 9),",
      "  z: mark(\"7\", 8)",
      "}",
      "ext3 = ext2.{",
      "  calc: lam(k :: Number) -> Number: k + 700 end",
      "}",
      "{ seq-log; base.calc(1); ext1.calc(1); ext2.calc(1); ext3.calc(1); ext2.z }",
    ].join('\n'),
  ],
  [
    'local-letrec-self-bvar-and-adtn-cyclic-eq',
    [
      "use context static-pyret",
      "data Wide:",
      "  | wide6(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number, f :: Number)",
      "  | narrow2(x :: Number, y :: Number)",
      "end",
      "data CycNode:",
      "  | cnode(v :: Number, links :: RawArray<CycNode>)",
      "  | cseed",
      "end",
      "fun mk-cyc() -> RawArray<CycNode>:",
      "  arr = raw-array-of(cseed, 1)",
      "  _ = raw-array-set(arr, 0, cnode(7, arr))",
      "  arr",
      "end",
      "fun compute(limit :: Number) -> { Number; Boolean; String }:",
      "  var bumps = 0",
      "  step-flat = lam(v :: Number) -> Number: v + 3 end",
      "  rec walk = lam(n :: Number, acc :: Number) -> Number:",
      "    if n <= 0:",
      "      acc",
      "    else:",
      "      w = if num-modulo(n, 2) == 0:",
      "        wide6(n, n + 1, n + 2, n + 3, n + 4, step-flat(n))",
      "      else:",
      "        narrow2(n, step-flat(n))",
      "      end",
      "      delta = cases (Wide) w:",
      "        | wide6(a, b, c, d, e, f) => block:",
      "          bumps := bumps + 1",
      "          (a + f) - c",
      "        end",
      "        | narrow2(x, y) =>",
      "          _ = to-string(x)",
      "          x + y",
      "      end",
      "      walk(n - 1, acc + delta)",
      "    end",
      "  end",
      "  total = walk(limit, 0)",
      "  a1 = mk-cyc()",
      "  a2 = mk-cyc()",
      "  eq = equal-now(a1, a2)",
      "  rep = to-repr(a1)",
      "  { total + bumps; eq; rep }",
      "end",
      "compute(9)",
    ].join('\n'),
  ],
  [
    'self-tail-call-pc-machine-and-flat-dag',
    [
      "use context static-pyret",
      "fun flat1(x :: Number) -> Number:",
      "  x + 1",
      "end",
      "fun flat2(x :: Number) -> Number:",
      "  flat1(x) * 2",
      "end",
      "fun loop-mix(n :: Number, acc :: Number) -> Number:",
      "  if n == 7:",
      "    s = to-string(acc)",
      "    loop-mix(n - 1, acc + string-length(s))",
      "  else:",
      "    if n <= 0:",
      "      acc",
      "    else:",
      "      fn = lam(y :: Number) -> Number: flat2(y) - y end",
      "      loop-mix(n - 1, acc + fn(n))",
      "    end",
      "  end",
      "end",
      "loop-mix(15, 0)",
    ].join('\n'),
  ],
  [
    'imu-obj-poly-meth-higher-order-pause-stress',
    [
      'use context static-pyret',
      'fun mk-stepper(n0 :: Number):',
      '  {',
      '    n: n0,',
      '    method next(self):',
      '      mk-stepper(self.n + 1)',
      '    end,',
      '    method me(self): self end,',
      '    method fold-k<Acc>(self, steps :: Number, acc :: Acc, step-fn :: (Number, Acc -> Acc)) -> Acc:',
      '      if steps <= 0:',
      '        acc',
      '      else:',
      '        nxt = self.me().next()',
      '        nxt.fold-k<Acc>(steps - 1, step-fn(self.n, acc), step-fn)',
      '      end',
      '    end',
      '  }',
      'end',
      's = mk-stepper(1)',
      's.fold-k<Number>(5, 0, lam(i :: Number, total :: Number) -> Number: total + (i * 10) end)',
    ].join('\n'),
  ],
  [
    'perf-persistent-table-branching-and-pipeline',
    [
      'use context static-pyret',
      't0 = table: k :: String, v :: Number',
      '  row: "a", 10',
      'end',
      'r1 = t0.row("b", 25)',
      'r2a = t0.row("c", 5)',
      'r2b = t0.row("d", 40)',
      't1 = t0.add-row(r1)',
      't2a = t1.add-row(r2a)',
      't2b = t1.add-row(r2b)',
      'rep2a = to-repr(t2a)',
      't3a = t2a.add-row(t0.row("e", 15))',
      'piped = t3a.stack(t2b).build-column("d2", lam(r): (r["v"] - 10) * 3 end).filter(lam(r): r["d2"] >= 0 end).order-by("d2", false)',
      '{ t0.length(); t1.length(); t2a.length(); t2b.length(); t3a.length(); t2b.row-n(2)["k"]; piped.length(); piped.row-n(0)["d2"]; string-contains(rep2a, "\\"c\\"") }',
    ].join('\n'),
  ],
  [
    'perf-structured-fast-path-nontail-fib-and-mutual-rec',
    [
      'use context static-pyret',
      'fun fib(n :: Number) -> Number:',
      '  if n <= 1: n',
      '  else: fib(n - 1) + fib(n - 2)',
      '  end',
      'end',
      'fun mut-a(n :: Number) -> Number:',
      '  if n <= 0: 1',
      '  else if n == 1: 2 + mut-b(0)',
      '  else: mut-b(n - 1) + mut-a(n - 2)',
      '  end',
      'end',
      'fun mut-b(n :: Number) -> Number:',
      '  if n <= 0: 3',
      '  else: mut-a(n - 1) + 1',
      '  end',
      'end',
      'big = 3000000000',
      'rat = 1 / 3',
      '{ fib(9); mut-a(6); (big + big) - big; (5 - 5); (0 * -3); rat + 2 }',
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

  const syncRes = await SP.evalStaticProgramAsync(compiled.ir);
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

  for (const tm of TIER_MATRIX_MODES) {
    const tComp = SP.compileStatic(src, {
      uri: `${name}-${tm.label}.arr`,
      checkMode: true,
      skipLeanCheck: true,
      session: tm.session,
      disabledTiers: tm.disabledTiers,
    });
    const tRes = await SP.evalStaticProgramAsync(tComp.ir, tm.runOpts, tComp.js);
    assert.equal(
      SP.outcomesMatch(wEval.outcome, tRes.outcome),
      true,
      `[${name}] tierMode=${tm.label} mismatch: expected ${fmt(wEval.outcome)}, got ${fmt(tRes.outcome)}`
    );
    if (tRes.checkResults) {
      assert.equal(tRes.checkResults.failed, 0);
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
  const rSync = await SP.evalStaticProgramAsync(compDeep.ir);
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

async function testCrossModuleFlatCalls() {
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
    assert.equal(c1Loop.includes('$isP('), false, 'Expected calls to cross-module flat helpers to omit Promise checks');
    const c2 = SP.compileStatic(mainSrc, { uri: mainPath, baseDir: tmpDir, session });
    const c2Loop = c2.leafJs.slice(0, c2.leafJs.indexOf('function $main()'));
    assert.equal(c2Loop.includes('$isP('), false, 'Expected warm session leafJs to preserve cross-module flat metadata');

    const constSmallSrc = fs.readFileSync(path.join(PAUSE_SCHED_DIR, 'const-small.js'), 'utf8');
    const rSync = await SP.evalStaticProgramAsync(c2.ir);
    const rPaused = await SP.evalStaticProgramAsync(c2.ir, { pauseSchedule: constSmallSrc });
    assert.equal(SP.outcomesMatch(rSync.outcome, rPaused.outcome), true);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testScalarEqNoGasLivePruningAndModulo(wasm) {
  const scalarEqSrc = [
    'use context static-pyret',
    'fun post-uvar-num(x, y):',
    '  eq = (x == y)',
    '  neq = (x <> y)',
    '  _ = x + 0',
    '  _ = y + 0',
    '  eq and not(neq)',
    'end',
    'fun post-uvar-bool(x, y):',
    '  eq = (x == y)',
    '  neq = (x <> y)',
    '  _ = x and true',
    '  _ = y or false',
    '  { eq; neq }',
    'end',
    'fun eq-nothing(a :: Nothing, b :: Nothing):',
    '  { a == b; a <> b }',
    'end',
    '{ post-uvar-num(12, 12); post-uvar-num(12, 13); post-uvar-bool(true, false); eq-nothing(nothing, nothing) }',
  ].join('\n');
  const cEq = SP.compileStatic(scalarEqSrc, { uri: 'scalar-eq.arr', checks: 'none', checkMode: false });
  assert.equal(cEq.leafJs.includes('equal-always'), false, 'Scalar == / <> must not emit equal-always');
  assert.equal(SP.checkDagWasm(cEq.dag, wasm).ok, true);
  const rEq = await SP.evalStaticProgramAsync(cEq.ir);
  assert.equal(rEq.outcome.status, 'val');
  assert.equal(rEq.outcome.value.elems[0].val, true);
  assert.equal(rEq.outcome.value.elems[1].val, false);
  assert.equal(rEq.outcome.value.elems[2].elems[0].val, false);
  assert.equal(rEq.outcome.value.elems[2].elems[1].val, true);
  assert.equal(rEq.outcome.value.elems[3].elems[0].val, true);
  assert.equal(rEq.outcome.value.elems[3].elems[1].val, false);

  const roughBoth = await SP.evalStaticString('use context static-pyret\n~1.5 == ~1.5\n', { checks: 'none', checkMode: false });
  assert.equal(roughBoth.outcome.status, 'dyn-err');
  assert.equal(roughBoth.outcome.err, 'equality-failure');
  assert.equal(roughBoth.errorMessage.includes('Roughnums cannot be compared for equality'), true);

  const roughMix = await SP.evalStaticString('use context static-pyret\n~1.5 == 1.5\n', { checks: 'none', checkMode: false });
  assert.equal(roughMix.outcome.status, 'dyn-err');
  assert.equal(roughMix.outcome.err, 'equality-failure');
  assert.equal(roughMix.errorMessage.includes('Roughnums cannot be compared for equality'), true);

  const modRes = await SP.evalStaticString(
    [
      'use context static-pyret',
      '{ num-modulo(7, 3); num-modulo(-7, 3); num-modulo(7, -3); num-modulo(-7, -3); num-modulo(-6, -3); num-modulo(100000000000000000007, 10) }',
    ].join('\n'),
    { checks: 'none', checkMode: false }
  );
  assert.equal(modRes.outcome.status, 'val');
  const mElems = modRes.outcome.value.elems.map((e) => e.val.num);
  assert.deepEqual(mElems, [1n, 2n, -2n, -1n, 0n, 7n]);

  const noGasSrc = [
    'use context static-pyret',
    'fun sum-inner(n :: Number) -> Number:',
    '  fun loop(i :: Number, acc :: Number) -> Number:',
    '    if i > n: acc',
    '    else: loop(i + 1, acc + i)',
    '    end',
    '  end',
    '  loop(1, 0)',
    'end',
    'fun caller(k :: Number) -> Number:',
    '  sum-inner(k) + sum-inner(10)',
    'end',
    'fun deep-nontail(n :: Number) -> Number:',
    '  if n <= 0: 0',
    '  else:',
    '    d1 = n + 1',
    '    d2 = d1 + 2',
    '    d3 = d2 + 3',
    '    d4 = d3 + 4',
    '    1 + deep-nontail(n - 1)',
    '  end',
    'end',
    '{ caller(100); deep-nontail(2500) }',
  ].join('\n');
  const cNoGas = SP.compileStatic(noGasSrc, { uri: 'no-gas-opt.arr', noGas: true, checks: 'none', checkMode: false });
  assert.equal(cNoGas.leafJs.includes('--$rt.gas'), false, 'noGas build must omit gas decrements');
  assert.equal(cNoGas.leafJs.includes('_e('), false, '4-tier lowering must not emit duplicate _e state-machine clones');
  const suspendChecks = cNoGas.leafJs.match(/if \(\$isP\(/g) || [];
  assert.equal(suspendChecks.length, 2, 'Only deep-nontail and $main calling deep-nontail should have suspend checks; sum-inner and caller must be flat');
  const rNoGasSync = await SP.evalStaticProgramAsync(cNoGas.ir, { maxDepth: 16 });
  assert.equal(rNoGasSync.outcome.status, 'val');
  assert.deepEqual(
    rNoGasSync.outcome.value.elems.map((e) => e.val.num),
    [5105n, 2500n]
  );
  const rNoGasAsync = await SP.evalStaticProgramAsync(cNoGas.ir, { maxDepth: 16 });
  assert.equal(SP.outcomesMatch(rNoGasSync.outcome, rNoGasAsync.outcome), true);

  const livePruneSrc = [
    'use context static-pyret',
    'fun many-dead-locals(x :: Number) -> Number:',
    '  t1 = x + 1',
    '  t2 = t1 + 2',
    '  t3 = t2 + 3',
    '  t4 = t3 + 4',
    '  t5 = t4 + 5',
    '  t6 = t5 + 6',
    '  t7 = t6 + 7',
    '  t8 = t7 + 8',
    '  keep = x * 10',
    '  s = to-string(t8)',
    '  keep + string-length(s)',
    'end',
    'many-dead-locals(5)',
  ].join('\n');
  const cLive = SP.compileStatic(livePruneSrc, { uri: 'live-prune.arr', checks: 'none', checkMode: false });
  assert.equal(cLive.leafJs.includes('_e('), false, 'few-suspend lowering must not emit _e state-machine clones');
  assert.equal(cLive.leafJs.includes('$rt.thenLoc('), true, 'single-suspend function must lower to few-suspend thenLoc tier');
  await verifyCaseAcrossAllPauseSchedules('live-prune-schedules', livePruneSrc, wasm);
}

async function testInternedLocsAndTempInlining(wasm) {
  const locSrc = [
    'use context static-pyret',
    'fun inner-boom(x :: Number) -> Number:',
    '  s = to-string(x)',
    '  if x > 0: raise([string: "kaboom-", s])',
    '  else: x',
    '  end',
    'end',
    'fun mid-call(y :: Number) -> Number:',
    '  1 + inner-boom(y + 1)',
    'end',
    'fun outer-call(z :: Number) -> Number:',
    '  mid-call(z * 2)',
    'end',
    'outer-call(3)',
  ].join('\n');
  const cLoc = SP.compileStatic(locSrc, { uri: '/virtual/loc-intern-check.arr', checks: 'none', checkMode: false });
  assert.equal(cLoc.leafJs.includes('$rt.regLocs('), true);
  assert.equal(cLoc.leafJs.includes('"/virtual/loc-intern-check.arr:'), false);
  const rtDefault = SP.createRuntime();
  const entryDefault = SP.instantiateProgram(cLoc.js, rtDefault);
  let errSync = null;
  try {
    await rtDefault.runAsync(entryDefault);
  } catch (e) {
    errSync = e;
  }
  assert.notEqual(errSync, null);
  assert.equal(String(errSync.value || errSync.message).includes('kaboom-7'), true);
  assert.equal(String(errSync.loc).includes('/virtual/loc-intern-check.arr:4:'), true);
  assert.equal(Array.isArray(errSync.pyretStack) && errSync.pyretStack.some((s) => s.includes('/virtual/loc-intern-check.arr:9:')), true);
  assert.equal(Array.isArray(errSync.pyretStack) && errSync.pyretStack.some((s) => s.includes('/virtual/loc-intern-check.arr:12:')), true);

  const rtAsync = SP.createRuntime();
  const entryAsync = SP.instantiateProgram(cLoc.js, rtAsync);
  let errAsync = null;
  try {
    await rtAsync.runAsync(entryAsync, { gasPerSlice: 2 });
  } catch (e) {
    errAsync = e;
  }
  assert.notEqual(errAsync, null);
  assert.equal(String(errAsync.value || errAsync.message).includes('kaboom-7'), true);
  assert.equal(String(errAsync.loc).includes('/virtual/loc-intern-check.arr:4:'), true);
  assert.equal(Array.isArray(errAsync.pyretStack) && errAsync.pyretStack.some((s) => s.includes('/virtual/loc-intern-check.arr:9:')), true);
  assert.equal(Array.isArray(errAsync.pyretStack) && errAsync.pyretStack.some((s) => s.includes('/virtual/loc-intern-check.arr:12:')), true);
  assert.equal(cLoc.js.includes('unwindFlatCall'), false);
  assert.equal(cLoc.leafJs.includes('try {'), false);

  const replFlat = SP.createStaticRepl();
  const defsFlat = await replFlat.restart(
    [
      'use context static-pyret',
      'include image',
      'fun draw(pos :: Number):',
      '  put-image(circle(10, "solid", "red"), 15, pos,',
      '    rectangle(30, 200, "outline", "blac"))',
      'end',
    ].join('\n'),
    { uri: 'definitions' }
  );
  assert.equal(defsFlat.ok, true);
  const interFlat = await replFlat.runInteraction('draw(50)', { uri: 'interactions://1' });
  assert.equal(interFlat.ok, false);
  assert.equal(Array.isArray(interFlat.pyretStack) && interFlat.pyretStack.some((s) => s.includes('color.arr:')), true);
  assert.equal(Array.isArray(interFlat.pyretStack) && interFlat.pyretStack.some((s) => s.includes('image.arr:')), true);
  assert.equal(Array.isArray(interFlat.pyretStack) && interFlat.pyretStack.some((s) => s.includes('definitions:5:')), true);
  assert.equal(Array.isArray(interFlat.pyretStack) && interFlat.pyretStack.some((s) => s.includes('interactions://1:1:')), true);

  const inlineHazardSrc = [
    'use context static-pyret',
    'data Quad:',
    '  | quad(a :: Number, b :: Number, c :: Number, d :: Number)',
    'end',
    'fun pick-second(q :: Quad) -> Number:',
    '  cases (Quad) q:',
    '    | quad(_, b, _, _) => b + 10',
    '  end',
    'end',
    'fun swap-loop(n :: Number, a :: Number, b :: Number) -> Number:',
    '  if n <= 0: (a * 100) + b',
    '  else: swap-loop(n - 1, b, a)',
    '  end',
    'end',
    'fun sum-thunks(ts :: List<( -> Number)>, acc :: Number) -> Number:',
    '  cases (List<( -> Number)>) ts:',
    '    | empty => acc',
    '    | link(f, r) => sum-thunks(r, acc + f())',
    '  end',
    'end',
    'fun make-thunks(i :: Number, acc :: List<( -> Number)>) -> List<( -> Number)>:',
    '  if i <= 0: acc',
    '  else: make-thunks(i - 1, link(lam(): i end, acc))',
    '  end',
    'end',
    'fun ref-order-check() -> Number:',
    '  var box = 10',
    '  bump = lam():',
    '    box := box + 50',
    '  end',
    '  snap = box',
    '  _ = bump()',
    '  (snap * 1000) + box',
    'end',
    '{ pick-second(quad(1, 2, 3, 4)); swap-loop(3, 7, 9); sum-thunks(make-thunks(4, empty), 0); ref-order-check() }',
  ].join('\n');
  const cHaz = SP.compileStatic(inlineHazardSrc, { uri: 'inline-hazards.arr', checks: 'none', checkMode: false });
  const pickIdxMatch = cHaz.leafJs.match(/\$defs\[(\d+)\]\.\$name = "pick-second"/);
  assert.notEqual(pickIdxMatch, null);
  const pickFnRe = new RegExp(`function \\$def${pickIdxMatch[1]}\\(l0\\) \\{[\\s\\S]*?\\n\\}`);
  const pickMatch = cHaz.leafJs.match(pickFnRe);
  assert.notEqual(pickMatch, null);
  assert.equal(pickMatch[0].includes('.f0'), false);
  assert.equal(pickMatch[0].includes('.f2'), false);
  assert.equal(pickMatch[0].includes('.f3'), false);
  await verifyCaseAcrossAllPauseSchedules('inline-hazards-schedules', inlineHazardSrc, wasm);
  const rHaz = await SP.evalStaticProgramAsync(cHaz.ir);
  assert.equal(rHaz.outcome.status, 'val');
  assert.deepEqual(
    rHaz.outcome.value.elems.map((e) => e.val.num),
    [12n, 907n, 10n, 10060n]
  );
}

async function testDeepRecursionAndUserBreak() {
  const deepSrc = `use context static-pyret
fun sum-to(n :: Number) -> Number:
  if n <= 0: 0 else: n + sum-to(n - 1) end
end
sum-to(20000)`;
  const deepSync = await SP.evalStaticString(deepSrc);
  assert.deepEqual(deepSync.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 200010000n, den: 1n } },
  });
  const deepAsync = await SP.evalStaticString(deepSrc, { gasPerSlice: 150 });
  assert.deepEqual(deepAsync.outcome, deepSync.outcome);

  const carLoopSrc = `use context static-pyret
data Pt:
  | pt(x :: Number, y :: Number)
end
RENDER = false
fun step-pt(p :: Pt) -> Pt:
  if p.x < -100:
    pt(step-pt(pt(p.x + 1, p.y)).x, p.y)
  else:
    pt(p.x + 1, p.y + 2)
  end
end
fun heavy(p :: Pt) -> Number:
  a = step-pt(p)
  b = step-pt(a)
  c = step-pt(b)
  d = step-pt(c)
  d.x + d.y
end
fun run-frames(n :: Number, p :: Pt, acc :: Number) -> Number:
  if n == 0:
    acc
  else:
    p2 = step-pt(p)
    if RENDER:
      h = heavy(p2)
      run-frames(n - 1, p2, acc + h)
    else:
      run-frames(n - 1, p2, acc + p2.x + p2.y)
    end
  end
end
run-frames(22000, pt(0, 0), 0)`;
  const carDefaultGas = await SP.evalStaticString(carLoopSrc);
  assert.deepEqual(carDefaultGas.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 726033000n, den: 1n } },
  });
  const carSliced = await SP.evalStaticString(carLoopSrc, { gasPerSlice: 400 });
  assert.deepEqual(carSliced.outcome, carDefaultGas.outcome);

  let yields = 0;
  const rt = SP.createRuntime();
  const infSrc = `use context static-pyret
fun spin(n :: Number) -> Number:
  spin(n + 1)
end
spin(0)`;
  await assert.rejects(
    async () => {
      await SP.evalStaticString(infSrc, {
        runtime: rt,
        gasPerSlice: 25,
        onYield: () => {
          yields++;
          if (yields >= 4) rt.breakAll();
        },
      });
    },
    (err) => err && err.tag === 'user-break'
  );
  assert.equal(yields >= 4, true);
}

async function testTierMatrixDispatchersAndStackTraces() {
  const dispSrc = [
    'use context static-pyret',
    'data Op:',
    '  | op_lit(n :: Number)',
    '  | op_step(x :: Op)',
    '  | op_pair(a :: Op, b :: Op)',
    'end',
    'fun leaf_inc(v :: Number) -> Number:',
    '  v + 1',
    'end',
    'fun eval_op(o :: Op) -> Number:',
    '  cases (Op) o:',
    '    | op_lit(n) => n * 2',
    '    | op_step(x) => leaf_inc(eval_op(x)) * 2',
    '    | op_pair(a, b) => (eval_op(a) + eval_op(b)) * 2',
    '  end',
    'end',
    'eval_op(op_pair(op_step(op_lit(3)), op_step(op_step(op_lit(4)))))',
  ].join('\n');

  const cDef = SP.compileStatic(dispSrc, { uri: 'tier-disp-def.arr', skipLeanCheck: true });
  const rDef = await SP.evalStaticProgramAsync(cDef.ir, {}, cDef.js);

  const cHyb = SP.compileStatic(dispSrc, {
    uri: 'tier-disp-hyb.arr',
    skipLeanCheck: true,
    disabledTiers: ['flat', 'few-suspend'],
  });
  assert.equal(cHyb.leafJs.includes('return (async function()'), true);
  assert.equal(cHyb.leafJs.includes('$rt.thenLoc('), false);
  const rHyb = await SP.evalStaticProgramAsync(cHyb.ir, { gasPerSlice: 2, maxDepth: 3 }, cHyb.js);
  assert.deepEqual(rHyb.outcome, rDef.outcome);

  const cAsyncLeaves = SP.compileStatic(dispSrc, {
    uri: 'tier-disp-aleaves.arr',
    skipLeanCheck: true,
    disabledTiers: ['flat', 'tail-flat'],
  });
  assert.equal(cAsyncLeaves.leafJs.includes('$rt.thenLoc('), true);
  let leafThenCount = 0;
  const rtLeaves = SP.createRuntime();
  const origThen = rtLeaves.thenLoc.bind(rtLeaves);
  rtLeaves.thenLoc = function (...args) {
    leafThenCount++;
    return origThen(...args);
  };
  const rLeaves = await SP.evalStaticProgramAsync(cAsyncLeaves.ir, { runtime: rtLeaves }, cAsyncLeaves.js);
  assert.deepEqual(rLeaves.outcome, rDef.outcome);
  assert.equal(leafThenCount > 0, true);

  const cAllAsync = SP.compileStatic(dispSrc, {
    uri: 'tier-disp-allasync.arr',
    skipLeanCheck: true,
    disabledTiers: ['flat', 'tail-flat', 'few-suspend', 'hybrid'],
  });
  assert.equal(cAllAsync.leafJs.includes('$rt.thenLoc('), false);
  let allAwaitCount = 0;
  const rtAll = SP.createRuntime();
  const origAwait = rtAll.awaitLoc.bind(rtAll);
  rtAll.awaitLoc = function (...args) {
    allAwaitCount++;
    return origAwait(...args);
  };
  const rAll = await SP.evalStaticProgramAsync(cAllAsync.ir, { runtime: rtAll }, cAllAsync.js);
  assert.deepEqual(rAll.outcome, rDef.outcome);
  assert.equal(allAwaitCount > 0, true);

  const traceSrc = [
    'use context static-pyret',
    'fun leaf_fail(x :: Number) -> Number:',
    '  100 / x',
    'end',
    'fun mid_dispatch(k :: Number, x :: Number) -> Number:',
    '  if k <= 0:',
    '    x + 1',
    '  else:',
    '    leaf_fail(x) + 1',
    '  end',
    'end',
    'fun outer_run(n :: Number) -> Number:',
    '  if n <= 0:',
    '    mid_dispatch(1, 0)',
    '  else:',
    '    1 + outer_run(n - 1)',
    '  end',
    'end',
    'outer_run(4)',
  ].join('\n');

  const traceModes = [
    { disabledTiers: [], runOpts: {} },
    { disabledTiers: ['flat'], runOpts: { gasPerSlice: 2, maxDepth: 3 } },
    { disabledTiers: ['flat', 'few-suspend'], runOpts: { gasPerSlice: 2, maxDepth: 3 } },
    { disabledTiers: ['flat', 'tail-flat'], runOpts: {} },
    { disabledTiers: ['flat', 'tail-flat', 'few-suspend', 'hybrid'], runOpts: {} },
  ];
  const expectedStack = [
    'tier-trace.arr:3:2-3:9',
    'tier-trace.arr:9:4-9:16',
    'tier-trace.arr:14:4-14:22',
    'tier-trace.arr:16:8-16:24',
    'tier-trace.arr:16:8-16:24',
    'tier-trace.arr:16:8-16:24',
    'tier-trace.arr:16:8-16:24',
    'tier-trace.arr:19:0-19:12',
  ];
  for (const tm of traceModes) {
    const cTrace = SP.compileStatic(traceSrc, {
      uri: 'tier-trace.arr',
      skipLeanCheck: true,
      disabledTiers: tm.disabledTiers,
    });
    const rtTrace = SP.createRuntime();
    const entry = SP.instantiateProgram(cTrace.js, rtTrace);
    let caughtErr = null;
    try {
      await rtTrace.runAsync(entry, tm.runOpts);
    } catch (err) {
      caughtErr = err;
    }
    assert.equal(Boolean(caughtErr), true);
    assert.equal(caughtErr.tag, 'div-by-zero');
    assert.deepEqual(caughtErr.pyretStack, expectedStack);
  }
}

runMain(async () => {
  const wasm = await SP.initLeanWasm();
  for (const [name, src] of PAUSE_CASES) {
    await verifyCaseAcrossAllPauseSchedules(name, src, wasm);
  }
  await testDeepRecursionAndUserBreak();
  await testDeepSelfTailAndCancellation();
  await testCrossModuleFlatCalls();
  await testScalarEqNoGasLivePruningAndModulo(wasm);
  await testInternedLocsAndTempInlining(wasm);
  await testTierMatrixDispatchersAndStackTraces();
  console.log(`PAUSE_OK: cases=${PAUSE_CASES.length} schedules=${ALL_SCHEDULES.length + 3} tierModes=${TIER_MATRIX_MODES.length}`);
});
