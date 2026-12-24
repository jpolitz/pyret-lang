'use strict';

const assert = require('assert');
const fs = require('fs');
const path = require('path');
const util = require('util');

const LANG_DIR = path.resolve(__dirname, '../..');
const SP = require(path.join(LANG_DIR, 'build/ts-compiler/static/index.js'));

function makeRng(seed) {
  let s = seed >>> 0;
  return {
    nextU32() {
      s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
      return s;
    },
    int(lo, hi) {
      return lo + (this.nextU32() % (hi - lo + 1));
    },
    pick(arr) {
      return arr[this.nextU32() % arr.length];
    },
    bool(probTrue = 0.5) {
      return (this.nextU32() / 0x100000000) < probTrue;
    },
  };
}

function genNumExpr(rng, depth, env) {
  if (depth <= 0 || rng.bool(0.3)) {
    const numVars = env.vars.filter((v) => v.ty === 'Num');
    if (numVars.length > 0 && rng.bool(0.65)) {
      return rng.pick(numVars).name;
    }
    return String(rng.int(-12, 25));
  }
  const choice = rng.int(0, 11);
  switch (choice) {
    case 0: {
      const op = rng.pick(['+', '-', '*']);
      return `(${genNumExpr(rng, depth - 1, env)} ${op} ${genNumExpr(rng, depth - 1, env)})`;
    }
    case 1: {
      const c = genBoolExpr(rng, depth - 1, env);
      const t = genNumExpr(rng, depth - 1, env);
      const e = genNumExpr(rng, depth - 1, env);
      return `(if ${c}: ${t} else: ${e} end)`;
    }
    case 2: {
      const id = `x_${env.gensym()}`;
      const rhs = genNumExpr(rng, depth - 1, env);
      const inner = genNumExpr(rng, depth - 1, {
        ...env,
        vars: [{ name: id, ty: 'Num', mutable: false }, ...env.vars],
      });
      return `block:\n  ${id} = ${rhs}\n  ${inner}\nend`;
    }
    case 3: {
      const mv = `m_${env.gensym()}`;
      const init = genNumExpr(rng, depth - 1, env);
      const step1 = genNumExpr(rng, depth - 1, env);
      const step2 = genNumExpr(rng, depth - 1, env);
      const captureBump = rng.bool(0.5)
        ? `  bump_${mv} = lam(d :: Number) -> Number: block:\n    ${mv} := ${mv} + d\n    ${mv}\n  end end\n  _ = apply1(bump_${mv}, ${step1})\n`
        : `  ${mv} := ${mv} + ${step1}\n`;
      const body = genNumExpr(rng, depth - 1, {
        ...env,
        vars: [{ name: mv, ty: 'Num', mutable: true }, ...env.vars],
      });
      return `block:\n  var ${mv} = ${init}\n${captureBump}  ${mv} := ${mv} + (${step2})\n  ${mv} + (${body})\nend`;
    }
    case 4: {
      const fn = rng.pick(['step1', 'pause_id', 'rec_down', 'even_step', 'odd_step']);
      return `${fn}(${genNumExpr(rng, depth - 1, env)})`;
    }
    case 5: {
      const k = rng.int(1, 4);
      const calls = [];
      for (let i = 0; i < k; i++) {
        calls.push(`s${i}_${env.gensym()} = apply1(lam(z :: Number) -> Number: z + ${i + 1} end, ${genNumExpr(rng, depth - 1, env)})`);
      }
      const vars = calls.map((c) => c.split(' = ')[0]);
      return `block:\n  ${calls.join('\n  ')}\n  ${vars.join(' + ')}\nend`;
    }
    case 6: {
      const cid = env.gensym();
      const va = `va_${cid}`;
      const p0 = `p0_${cid}`;
      const p1 = `p1_${cid}`;
      const p2 = `p2_${cid}`;
      const p3 = `p3_${cid}`;
      const p4 = `p4_${cid}`;
      const tree = genBoxExpr(rng, depth - 1, env);
      const b1 = genNumExpr(rng, depth - 1, {
        ...env,
        vars: [{ name: va, ty: 'Num', mutable: false }, ...env.vars],
      });
      const b2 = genNumExpr(rng, depth - 1, {
        ...env,
        vars: [
          { name: p0, ty: 'Num', mutable: false },
          { name: p1, ty: 'Num', mutable: false },
          { name: p2, ty: 'Num', mutable: false },
          { name: p3, ty: 'Num', mutable: false },
          { name: p4, ty: 'Num', mutable: false },
          ...env.vars,
        ],
      });
      return `(cases (PBox) ${tree}:\n  | p_empty => 7\n  | p_one(${va}) => ${b1}\n  | p_five(${p0}, ${p1}, ${p2}, ${p3}, ${p4}) => (${b2}) + ${p0} + ${p4}\nend)`;
    }
    case 7: {
      const a = genNumExpr(rng, depth - 1, env);
      const b = genNumExpr(rng, depth - 1, env);
      return `{ ${a}; ${b} }.{${rng.int(0, 1)}}`;
    }
    case 8: {
      const a = genNumExpr(rng, depth - 1, env);
      const b = genNumExpr(rng, depth - 1, env);
      return `({ base_x: ${a}, method m(self, y :: Number) -> Number: self.base_x + y end }.{ base_x: ${b} }).m(${genNumExpr(rng, depth - 1, env)})`;
    }
    case 9: {
      const inner = genNumExpr(rng, depth - 1, env);
      const denom = rng.pick([0, 0, 2, 3, -1]);
      return `prim-try-catch(lam() -> Number: num-floor(${inner} / ${denom}) end, lam(_k :: String, _m :: Any) -> Number: 42 end)`;
    }
    case 10: {
      const av = `av_${env.gensym()}`;
      const v = rng.bool(0.6) ? `to_any(${genNumExpr(rng, depth - 1, env)})` : `to_any("str")`;
      return `block:\n  ${av} = ${v}\n  if is-number(${av}): ${av} + 1 else: ${genNumExpr(rng, depth - 1, env)} end\nend`;
    }
    default: {
      const n = rng.int(0, 5);
      return `tail_sum(${n}, ${genNumExpr(rng, depth - 1, env)})`;
    }
  }
}

function genBoolExpr(rng, depth, env) {
  if (depth <= 0 || rng.bool(0.35)) {
    const op = rng.pick(['<', '<=', '==', '<>']);
    return `(${genNumExpr(rng, 0, env)} ${op} ${genNumExpr(rng, 0, env)})`;
  }
  const a = genNumExpr(rng, depth - 1, env);
  const b = genNumExpr(rng, depth - 1, env);
  return rng.bool(0.5) ? `(${a} <= ${b})` : `not(${a} == ${b})`;
}

function genBoxExpr(rng, depth, env) {
  const kind = rng.int(0, 2);
  if (kind === 0) return 'p_empty';
  if (kind === 1) return `p_one(${genNumExpr(rng, Math.max(0, depth - 1), env)})`;
  return `p_five(${genNumExpr(rng, 0, env)}, ${genNumExpr(rng, 0, env)}, 3, 4, ${genNumExpr(rng, 0, env)})`;
}

function generateRandomProgram(seed) {
  const rng = makeRng(seed);
  let sym = 0;
  const env = {
    vars: [],
    gensym: () => ++sym,
  };
  const expr1 = genNumExpr(rng, 3, env);
  const expr2 = genNumExpr(rng, 3, env);
  return [
    'use static prelude',
    'include builtin-prims',
    'data PBox:',
    '  | p_empty',
    '  | p_one(a :: Number)',
    '  | p_five(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number)',
    'end',
    'fun to_any(x :: Any) -> Any: x end',
    'fun apply1(f :: (Number -> Number), x :: Number) -> Number: f(x) end',
    'fun step1(x :: Number) -> Number: x + 1 end',
    'fun pause_id(x :: Number) -> Number block:',
    '  _ = equal-always([raw-array: x], [raw-array: x])',
    '  x',
    'end',
    'fun tail_sum(n :: Number, acc :: Number) -> Number:',
    '  if n <= 0: acc else: tail_sum(n - 1, acc + n) end',
    'end',
    'fun rec_down(n :: Number) -> Number:',
    '  c = if n < 0: 0 - n else: n end',
    '  b = num-modulo(c, 5)',
    '  if b <= 0: 1 else: 1 + rec_down(b - 1) end',
    'end',
    'fun even_step(n :: Number) -> Number:',
    '  c = num-modulo(if n < 0: 0 - n else: n end, 6)',
    '  if c <= 0: 0 else: 1 + odd_step(c - 1) end',
    'end',
    'fun odd_step(n :: Number) -> Number:',
    '  if n <= 0: 1 else: 2 + even_step(n - 1) end',
    'end',
    `r1 = ${expr1}`,
    `r2 = ${expr2}`,
    'print([string: r1, ":", r2])',
    '{ r1; r2 }',
  ].join('\n');
}

const TIER_SESSIONS = new Map();
function getSessionForTiers(disabledTiers) {
  const key = SP.normalizeDisabledTiersKey(disabledTiers);
  let s = TIER_SESSIONS.get(key);
  if (!s) {
    s = new SP.StaticModuleSession();
    TIER_SESSIONS.set(key, s);
  }
  return s;
}

const NON_DEFAULT_TIER_MATRIX = [
  { label: 'no-flat', disabledTiers: ['flat'] },
  { label: 'no-flat-no-few', disabledTiers: ['flat', 'few-suspend'] },
  { label: 'async-leaves', disabledTiers: ['flat', 'tail-flat'] },
  { label: 'all-async', disabledTiers: ['flat', 'tail-flat', 'few-suspend', 'hybrid'] },
];

async function assertVmMatchesCodegen(label, src, compileOpts, runConfigs) {
  const session = compileOpts && compileOpts.session ? compileOpts.session : getSessionForTiers(compileOpts && compileOpts.disabledTiers);
  const compiled = SP.compileStatic(src, {
    uri: `vm-oracle://${label}.arr`,
    baseDir: LANG_DIR,
    checkMode: true,
    checks: 'main',
    session,
    ...compileOpts,
  });
  for (const cfg of runConfigs) {
    const cgRes = await SP.evalStaticProgramAsync(compiled.ir, { baseDir: LANG_DIR, ...cfg }, compiled.js);
    const vmRes = await SP.evalStaticProgramVmAsync(compiled.dag, { baseDir: LANG_DIR, ...cfg });
    if (!util.isDeepStrictEqual(vmRes.outcome, cgRes.outcome)) {
      assert.fail(
        `[${label}] outcome mismatch under ${util.inspect(cfg)}:\nVM=${util.inspect(vmRes.outcome, { depth: 6 })}\nCG=${util.inspect(cgRes.outcome, { depth: 6 })}`
      );
    }
    if (vmRes.stdout !== cgRes.stdout) {
      assert.fail(
        `[${label}] stdout mismatch under ${util.inspect(cfg)}:\nVM=${vmRes.stdout}\nCG=${cgRes.stdout}`
      );
    }
    assert.strictEqual(vmRes.exitCode, cgRes.exitCode, `[${label}] exitCode mismatch`);
    if (cgRes.checkResults || vmRes.checkResults) {
      assert.strictEqual(vmRes.checkResults?.total, cgRes.checkResults?.total, `[${label}] check total mismatch`);
      assert.strictEqual(vmRes.checkResults?.passed, cgRes.checkResults?.passed, `[${label}] check passed mismatch`);
      assert.strictEqual(vmRes.checkResults?.failed, cgRes.checkResults?.failed, `[${label}] check failed mismatch`);
    }
  }
}

async function main() {
  await SP.initLeanWasm();

  {
    const rt = SP.createRuntime({ stdout: () => {} });
    const sampleNums = [
      0,
      -1,
      42,
      rt.exactLit('100000000000000000000', '3'),
      rt.roughLit(SP.floatToBits(3.14).toString()),
      rt.roughLit(SP.floatToBits(-0.0).toString()),
    ];
    const sampleStrs = ['', 'abc', '1/0', '~1e9999', 'ÄÖÜß'];
    const sampleBools = [true, false];
    const sampleTops = [
      ...sampleNums,
      ...sampleStrs,
      ...sampleBools,
      rt.NOTHING,
      function () {},
      rt.mkTuple([1, 'a']),
      rt.mkRecord(['x'], { x: 1 }),
      rt.allocRef(5),
      rt.rawArrayOf(1, 2),
      rt.mkRow(['a'], [1]),
      rt.mkTable(['a'], [[1]]),
    ];
    const domainFor = (ty) => {
      if (ty.tag === 'num') return sampleNums;
      if (ty.tag === 'str') return sampleStrs;
      if (ty.tag === 'bool') return sampleBools;
      return sampleTops;
    };
    for (const [prim, sig] of Object.entries(SP.PRIM_TYPES)) {
      assert.strictEqual(typeof rt.prims[prim], 'function', `Missing runtime prim '${prim}'`);
      if (sig.exec === 'pure-total') {
        const pools = sig.params.map(domainFor);
        const maxChecks = pools.reduce((m, p) => Math.max(m, p.length), 1);
        for (let i = 0; i < maxChecks; i++) {
          const args = pools.map((p, k) => p[(i + k) % p.length]);
          const out = rt.prims[prim](...args);
          assert.strictEqual(rt.isPromise(out), false, `pure-total prim '${prim}' returned a Promise`);
        }
      }
    }
  }

  const constSmallSrc = fs.readFileSync(path.join(LANG_DIR, 'tests/pause-schedules/const-small.js'), 'utf8');
  const randSmallSrc = fs.readFileSync(path.join(LANG_DIR, 'tests/pause-schedules/rand-small.js'), 'utf8');

  const thoroughConfigs = [
    {},
    { gasPerSlice: 1, maxDepth: 2 },
    { gasPerSlice: 3, maxDepth: 4 },
    { pauseSchedule: constSmallSrc },
    { pauseSchedule: randSmallSrc },
  ];

  const stressOneSrc = [
    'use static starter2024',
    'include tables',
    'import arrays as A',
    'import string-dict as SD',
    'import image as I',
    '',
    'var handler_evals = 0',
    'fun make_handler() block:',
    '  handler_evals := handler_evals + 1',
    '  lam(k :: String, _m :: Any) -> Number:',
    '    string-length(k) + 100',
    '  end',
    'end',
    '',
    't = table: name :: String, score :: Number',
    '  row: "ada", 95',
    '  row: "grace", 88',
    '  row: "alan", 92',
    'end',
    'hi = t.filter(lam(r) -> Boolean: r["score"] >= 90 end).build-column("bonus", lam(r) -> Number: r["score"] + 5 end)',
    '',
    'arr = A.array-of(10, 4)',
    '_ = arr.set-now(2, 77)',
    'd = [SD.mutable-string-dict: "k", 19]',
    '_ = d.set-now("k2", arr.get-now(2))',
    'img = I.overlay(I.circle(10, "solid", "red"), I.rectangle(30, 20, "solid", "blue"))',
    '',
    'obj = { x: 10, method add(self, y :: Number) -> Number: self.x + y end }.{ x: 25 }',
    '',
    'check:',
    '  hi.length() is 2',
    '  hi.row-n(0)["bonus"] is 100',
    '  d.get-value-now("k2") is 77',
    '  I.image-width(img) is 30',
    '  obj.add(5) is 30',
    'end',
    '{ hi.length(); handler_evals; obj.add(7) }',
  ].join('\n');

  await assertVmMatchesCodegen('ffi-tables-methods-try-lazy', stressOneSrc, {}, thoroughConfigs);
  for (const tm of NON_DEFAULT_TIER_MATRIX) {
    await assertVmMatchesCodegen(
      `ffi-tables-methods-try-lazy-${tm.label}`,
      stressOneSrc,
      { disabledTiers: tm.disabledTiers, skipLeanCheck: true },
      [{}, { gasPerSlice: 5, maxDepth: 4 }]
    );
  }

  const stressTwoSrc = [
    'use static prelude',
    'include builtin-prims',
    'var lazy_h = 0',
    'fun mk_h() block:',
    '  lazy_h := lazy_h + 1',
    '  lam(k :: String, _m :: Any) -> Number:',
    '    if k == "div-by-zero": 999 else: 111 end',
    '  end',
    'end',
    'fun deep_nontail(n :: Number) -> Number:',
    '  if n <= 0: 0 else: 1 + deep_nontail(n - 1) end',
    'end',
    'fun ping(n :: Number, acc :: Number) -> Number:',
    '  if n <= 0: acc else: pong(n - 1, acc + 1) end',
    'end',
    'fun pong(n :: Number, acc :: Number) -> Number:',
    '  if n <= 0: acc else: ping(n - 1, acc + 2) end',
    'end',
    'ok_val = prim-try-catch(lam() -> Number: deep_nontail(220) end, mk_h())',
    'after_ok = lazy_h',
    'caught_val = prim-try-catch(lam() -> Number: deep_nontail(40) + (1 / 0) end, mk_h())',
    'after_caught = lazy_h',
    'mut_tail = ping(800, 0)',
    '{ ok_val; after_ok; caught_val; after_caught; mut_tail }',
  ].join('\n');

  await assertVmMatchesCodegen(
    'deep-tail-and-nontail-and-try',
    stressTwoSrc,
    {},
    [
      {},
      { gasPerSlice: 7, maxDepth: 6 },
      { pauseSchedule: constSmallSrc },
    ]
  );
  for (const tm of NON_DEFAULT_TIER_MATRIX) {
    await assertVmMatchesCodegen(
      `deep-tail-and-nontail-and-try-${tm.label}`,
      stressTwoSrc,
      { disabledTiers: tm.disabledTiers, skipLeanCheck: true },
      [{ gasPerSlice: 7, maxDepth: 6 }]
    );
  }

  const stressThreeSrc = [
    'use static prelude',
    'data Expr4:',
    '  | e4_lit(n :: Number)',
    '  | e4_add(l :: Expr4, r :: Expr4)',
    '  | e4_mul(l :: Expr4, r :: Expr4)',
    '  | e4_neg(x :: Expr4)',
    'end',
    'fun pause_bump(x :: Number) -> Number block:',
    '  _ = equal-always([raw-array: x], [raw-array: x])',
    '  x + 1',
    'end',
    'fun four_suspends(x :: Number) -> Number block:',
    '  a = pause_bump(x)',
    '  b = pause_bump(a)',
    '  c = pause_bump(b)',
    '  d = pause_bump(c)',
    '  a + b + c + d',
    'end',
    'fun eval_e4(e :: Expr4) -> Number:',
    '  cases (Expr4) e:',
    '    | e4_lit(n) => pause_bump(n) - 1',
    '    | e4_add(l, r) => eval_e4(l) + eval_e4(r)',
    '    | e4_mul(l, r) => eval_e4(l) * eval_e4(r)',
    '    | e4_neg(x) => 0 - eval_e4(x)',
    '  end',
    'end',
    'fun loop_with_inner_suspend(n :: Number, acc :: Number) -> Number:',
    '  if n <= 0:',
    '    acc',
    '  else:',
    '    step = pause_bump(n)',
    '    loop_with_inner_suspend(n - 1, acc + step)',
    '  end',
    'end',
    'fun async_deep(n :: Number) -> Number:',
    '  if n <= 0:',
    '    0',
    '  else:',
    '    a = pause_bump(0)',
    '    b = pause_bump(1)',
    '    c = async_deep(n - 1)',
    '    ((a + b) - 2) + c',
    '  end',
    'end',
    'tree = e4_mul(e4_add(e4_lit(3), e4_neg(e4_lit(-4))), e4_add(e4_lit(2), e4_lit(5)))',
    '{ four_suspends(10); eval_e4(tree); loop_with_inner_suspend(45, 0); async_deep(320) }',
  ].join('\n');

  await assertVmMatchesCodegen('four-tier-async-residue-and-loop-await', stressThreeSrc, {}, thoroughConfigs);
  for (const tm of NON_DEFAULT_TIER_MATRIX) {
    await assertVmMatchesCodegen(
      `four-tier-async-residue-and-loop-await-${tm.label}`,
      stressThreeSrc,
      { disabledTiers: tm.disabledTiers, skipLeanCheck: true },
      [{ gasPerSlice: 3, maxDepth: 4 }]
    );
  }

  const PBT_COUNT = 120;
  for (let i = 1; i <= PBT_COUNT; i++) {
    const seed = (0x9e3779b9 ^ (i * 2654435761)) >>> 0;
    const prog = generateRandomProgram(seed);
    const rng = makeRng(seed ^ 0x55aa55aa);
    const gas = rng.pick([1, 2, 3, 5, 9]);
    const depth = rng.pick([2, 3, 5, 8]);
    await assertVmMatchesCodegen(
      `pbt-${i}`,
      prog,
      { checks: 'none', checkMode: false },
      [{}, { gasPerSlice: gas, maxDepth: depth }]
    );
    const tm = NON_DEFAULT_TIER_MATRIX[(i - 1) % NON_DEFAULT_TIER_MATRIX.length];
    await assertVmMatchesCodegen(
      `pbt-${i}-${tm.label}`,
      prog,
      { checks: 'none', checkMode: false, disabledTiers: tm.disabledTiers, skipLeanCheck: true },
      [{ gasPerSlice: gas, maxDepth: depth }]
    );
  }

  const suiteFiles = [
    'test-booleans.arr',
    'test-array.arr',
    'test-string-dict.arr',
    'test-equality.arr',
    'test-tables.arr',
    'test-tuple.arr',
    'test-refs.arr',
  ];
  const staticTestsDir = path.join(LANG_DIR, 'tests/pyret/static-tests');
  for (const rel of suiteFiles) {
    const full = path.join(staticTestsDir, rel);
    if (!fs.existsSync(full)) continue;
    const src = fs.readFileSync(full, 'utf8');
    await assertVmMatchesCodegen(`suite-${rel}`, src, { filePath: full, uri: full }, [
      {},
      { pauseSchedule: constSmallSrc },
    ]);
    await assertVmMatchesCodegen(
      `suite-${rel}-async-leaves`,
      src,
      { filePath: full, uri: full, disabledTiers: ['flat', 'tail-flat'], skipLeanCheck: true },
      [{}]
    );
    await assertVmMatchesCodegen(
      `suite-${rel}-no-flat-no-few`,
      src,
      { filePath: full, uri: full, disabledTiers: ['flat', 'few-suspend'], skipLeanCheck: true },
      [{ gasPerSlice: 25, maxDepth: 8 }]
    );
  }

  console.log(`VM oracle + ${PBT_COUNT} randomized PBT programs + ${suiteFiles.length} conformance suites passed!`);

  const directSrc = [
    'use static prelude',
    'fun sum-pt(p :: { x :: Number, cat-y :: Number }) -> Number:',
    '  p.x + p.cat-y',
    'end',
    'sum-pt({ x: 3, cat-y: 4 })',
  ].join('\n');
  const directCompiled = SP.compileStatic(directSrc, { uri: 'vm-oracle://direct.arr', baseDir: LANG_DIR });
  const leafWire = SP.encodeModuleUnit(directCompiled.dag.leaf);
  assert.ok(leafWire.includes('(get-field-direct '), `expected get-field-direct in Core IR, got ${leafWire}`);
  assert.ok(!leafWire.includes('(get-field '), `expected no indirect get-field in sum-pt Core IR, got ${leafWire}`);
  assert.ok(directCompiled.js.includes('.dict.x'), 'expected direct .dict.x lookup in generated JS');
  assert.ok(directCompiled.js.includes('.dict["cat-y"]'), 'expected direct .dict["cat-y"] lookup in generated JS');

  const adtPayloadSrc = [
    'use static prelude',
    'include builtin-prims',
    'import error as E',
    'data Item:',
    '  | full-item(x :: Number) with:',
    '    method only-full(self) -> Number: self.x end',
    '  | empty-item',
    'end',
    'fun catch-field(thk :: ( -> String)) -> String:',
    '  prim-try-catch(',
    '    thk,',
    '    lam(tag :: String, payload :: Any):',
    '      cases (E.RuntimeError) E.runtime-error-from-catch(tag, payload):',
    '        | field-not-found(_, _, f) => string-append(tag, string-append(":", f))',
    '        | else => "other"',
    '      end',
    '    end',
    '  )',
    'end',
    'block:',
    '  e :: Item = empty-item',
    '  { catch-field(lam(): num-to-string(e.x) end); catch-field(lam(): num-to-string(e.only-full()) end) }',
    'end',
  ].join('\n');
  await assertVmMatchesCodegen('adt-field-not-found-payload', adtPayloadSrc, {}, [{}]);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
