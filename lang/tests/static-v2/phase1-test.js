const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const cp = require('node:child_process');
const util = require('node:util');
const fmt = (x) => util.inspect(x, { depth: 6 });

const SP = require('../../build/ts-compiler/static/index.js');

const POSITIVE_CASES = [
  ['int-literal', '42'],
  ['neg-int-literal', '-17'],
  ['zero-literal', '0'],
  ['bignum-add', '100000000000000000000000000 + 23456789012345678901234567'],
  ['rational-sum', '1/3 + 1/6'],
  ['rational-mul-div', '(3/7 * 14/9) / (2/3)'],
  ['rough-arith', '(~1.5 + ~2.25) * ~2.0'],
  ['mixed-exact-rough-add', '1/2 + ~0.25'],
  ['num-cmp-exact', '1/3 < 2/5'],
  ['num-cmp-rough', '~1.5 >= 3/2'],
  ['str-concat-op', '"hello, " + "pyret"'],
  ['str-cmp-op', '"apple" < "banana"'],
  ['bool-short-circuit-and', 'false and ((1 / 0) == 0)'],
  ['bool-short-circuit-or', 'true or ((1 / 0) == 0)'],
  ['bool-and-true', 'true and ((2 + 2) == 4)'],
  ['bool-not', 'not(false)'],
  ['nothing-lit', 'nothing'],
  ['if-elseif-else', 'if 1 > 2: 10 else if 2 == 2: 20 else: 30 end'],
  ['if-union-join', 'block:\n  x :: Union<Number, String> = if true: 42 else: "no" end\n  to-repr(x)\nend'],
  ['ask-pipe-branch', 'ask:\n  | 1 == 2 then: "a"\n  | 3 < 5 then: "b"\n  | otherwise: "c"\nend'],
  ['when-stmt', 'block:\n  when true:\n    1 + 2\n  end\nend'],
  ['block-seq-let', 'block:\n  x = 10\n  y = x * 3\n  y + 5\nend'],
  ['let-expr-shadow', 'let x = 5: (let shadow x = x + 3: x * 2 end) + x end'],
  ['lam-multi-arg', 'block:\n  f = lam(a, b, c): (a - b) * c end\n  f(10, 3, 4)\nend'],
  ['higher-order-unannotated', 'block:\n  apply2 = lam(f, x): f(f(x)) end\n  apply2(lam(n): n + 5 end, 7)\nend'],
  ['arrow-contravariant-sub', 'block:\n  fun takes-num-fn(g :: (Number -> String)) -> String: g(99) end\n  fun any-to-str(x :: Any) -> String: to-string(x) end\n  takes-num-fn(any-to-str)\nend'],
  ['Dead-branch-raise-bot-sub', 'if true: 123 else: raise("unreachable") end'],
  ['top-level-recursion-fact', 'use context static-pyret\nfun fact(n :: Number) -> Number:\n  if n <= 1: 1 else: n * fact(n - 1) end\nend\nfact(10)'],
  ['top-level-mutual-even-odd', 'use context static-pyret\nfun is-ev(n :: Number) -> Boolean:\n  if n == 0: true else: is-od(n - 1) end\nend\nfun is-od(n :: Number) -> Boolean:\n  if n == 0: false else: is-ev(n - 1) end\nend\nis-ev(18) and is-od(17)'],
  ['local-mutual-closure', 'block:\n  offset = 100\n  fun ping(n :: Number) -> Number:\n    if n <= 0: offset else: pong(n - 1) + 1 end\n  end\n  fun pong(n :: Number) -> Number:\n    if n <= 0: offset else: ping(n - 1) + 2 end\n  end\n  ping(5)\nend'],
  ['explicit-letrec', 'letrec f = lam(n :: Number) -> Number: if n == 0: 1 else: g(n - 1) * 2 end end, g = lam(n :: Number) -> Number: if n == 0: 3 else: f(n - 1) + 1 end end: f(4) end'],
  ['type-alias-union-arrow', 'block:\n  type NumOrStr = Union<Number, String>\n  type Mapper = (Number -> NumOrStr)\n  m :: Mapper = lam(x): if x > 0: x else: "non-pos" end end\n  to-string(m(-3))\nend'],
  ['num-abs-max-min-sqr', 'num-abs(-7/2) + num-max(3, 9) + num-min(4, 2) + num-sqr(5)'],
  ['num-sqrt-exact-and-rough', 'num-to-string(num-sqrt(9/4)) + ":" + to-string(num-is-roughnum(num-sqrt(2)))'],
  ['num-trig-zero-identities', 'num-sin(0) + num-cos(0) + num-tan(0) + num-asin(0) + num-acos(1) + num-atan(0) + num-exp(0) + num-log(1)'],
  ['num-trig-rough', 'num-sin(~0.5) + num-cos(~0.5) + num-atan2(~1.0, ~1.0)'],
  ['num-modulo-remainder', 'to-string(num-modulo(-7, 3)) + ":" + to-string(num-remainder(-7, 3))'],
  ['num-rounding-suite', 'to-string(num-floor(7/2)) + "," + to-string(num-ceiling(-7/2)) + "," + to-string(num-truncate(-7/2)) + "," + to-string(num-round(-5/2)) + "," + to-string(num-round-even(-5/2))'],
  ['num-rounding-rough-exact-int', 'num-is-integer(num-floor(~3.7)) and num-is-integer(num-round-even(~2.5)) and (num-round-even(~2.5) == 2)'],
  ['num-digits-and-place', 'to-string(num-round-digits(314159/100000, 2)) + ":" + to-string(num-floor-place(1234, 2))'],
  ['num-exact-roundtrip', 'num-exact(~0.1) + 9/10'],
  ['num-predicates', 'num-is-integer(42) and num-is-rational(3/7) and num-is-roughnum(~1.2) and num-is-fixnum(100) and not(num-is-fixnum(100000000000000000000)) and num-is-positive(1) and num-is-negative(-1) and num-is-non-positive(0) and num-is-non-negative(0)'],
  ['num-expt-exact', 'num-expt(2, 10) + num-expt(2, -2)'],
  ['num-to-string-digits', 'num-to-string-digits(1/3, 4) + "|" + num-to-string-digits(-7/4, -1)'],
  ['within-curried-suite', 'within(0.01)(~1.0, ~1.005) and within-abs(0.5)(10, ~10.4) and within-rel(0.1)(100, 105) and num-within(0.01)(~2.0, ~2.001) and num-within-abs(1)(5, 6) and num-within-rel(0.2)(10, 11)'],
  ['roughly-equal-op', '(~1.0 =~ 1.0000001) and not("a" =~ "b")'],
  ['equal-and-identical-edge', 'not(identical(~1.5, 1.5)) and not(equal-always(~1.5, "x")) and (1/2 == 2/4) and (1/2 <> 3/4)'],
  ['string-ops-suite', 'block:\n  s = string-append("Abc", "Def")\n  string-tolower(s) + ":" + string-toupper("hi") + ":" + string-substring(s, 1, 4) + ":" + string-char-at(s, 2) + ":" + string-replace("banana", "na", "NA")\nend'],
  ['string-search-and-preds', 'to-string(string-length("hello")) + ":" + to-string(string-index-of("hello", "ll")) + ":" + to-string(string-index-of("hello", "zz")) + ":" + to-string(string-find("hello", "lo")) + ":" + to-string(string-contains("hello", "ell") and string-starts-with("hello", "he") and string-ends-with("hello", "lo") and string-is-number("-3/5"))'],
  ['string-code-points-utf16', 'string-from-code-point(65) + to-string(string-to-code-point("Z")) + ":" + to-string(string-length("\\uD83D\\uDE00"))'],
  ['to-string-vs-to-repr', 'to-string("a\\nb") + "|" + to-repr("a\\nb") + "|" + to-repr(nothing) + "|" + to-repr(lam(x): x end)'],
  ['type-predicates', 'is-boolean(true) and is-number(3/4) and is-string("s") and is-nothing(nothing) and is-function(lam(): 1 end) and not(is-number("3"))'],
  ['first-class-builtins', 'block:\n  f = num-abs\n  g = string-toupper\n  w = within-abs(0.25)\n  to-string(f(-12)) + g("ok") + to-string(w(1.0, ~1.2))\nend'],
  ['print-polymorphic-return', 'print(40) + print(2)'],
  ['starter2024-context', 'use context starter2024\nnum-sqr(6) + 6'],
  ['dyn-err-div-zero-exact', '10 / 0'],
  ['dyn-err-div-zero-rough', '~5.0 / ~0.0'],
  ['dyn-err-remainder-zero', 'num-remainder(5, 0)'],
  ['dyn-err-modulo-zero-domain', 'num-modulo(5, 0)'],
  ['dyn-err-sqrt-neg', 'num-sqrt(-4)'],
  ['dyn-err-log-nonpos', 'num-log(0)'],
  ['dyn-err-acos-domain', 'num-acos(2)'],
  ['dyn-err-eq-rough-rough', '~1.5 == ~1.5'],
  ['dyn-err-eq-rough-exact', '~1.5 == 1.5'],
  ['dyn-err-identical-rough-rough', '~1.5 <=> ~1.5'],
  ['dyn-err-eq-functions', '(lam(x): x end) == (lam(x): x end)'],
  ['dyn-err-char-at-oob', 'string-char-at("abc", 3)'],
  ['dyn-err-substring-oob', 'string-substring("abc", 2, 1)'],
  ['dyn-err-string-find-missing', 'string-find("abc", "z")'],
  ['dyn-err-neg-tol-eager', 'num-within-abs(-1)'],
  ['dyn-err-neg-tol-lazy', 'within(-0.1)(1, 1)'],
  ['dyn-err-user-raise', 'raise("custom failure")'],
  ['eval-order-left-to-right-err', 'block:\n  f = lam(a :: Number, b :: Number): a + b end\n  f(1 / 0, raise("second"))\nend'],
  ['eval-order-fn-before-arg', '(if true: raise("fn-first") else: lam(x :: Number): x end end)(1 / 0)'],
];

const NEGATIVE_STATIC_CASES = [
  ['add-num-str', '1 + "two"'],
  ['add-bool-bool', 'true + false'],
  ['cmp-num-str', '1 < "two"'],
  ['cmp-bool-bool', 'true < false'],
  ['mixed-unparenthesized-binop', '1 + 2 * 3'],
  ['if-without-else', 'if true: 1 end'],
  ['if-non-bool-cond', 'if 1: 2 else: 3 end'],
  ['when-non-bool-cond', 'when "yes": 1 end'],
  ['and-non-bool-left', '1 and true'],
  ['or-non-bool-right', 'false or 2'],
  ['literal-frac-zero-den', '1/0'],
  ['literal-rfrac-zero-den', '~1/0'],
  ['wrong-arity-user-fn', 'block:\n  fun f(x :: Number, y :: Number) -> Number: x + y end\n  f(1)\nend'],
  ['wrong-arity-builtin', 'num-abs(1, 2)'],
  ['wrong-arg-type-builtin', 'string-length(42)'],
  ['bad-return-annotation', 'block:\n  fun f(x :: Number) -> String: x + 1 end\n  f(1)\nend'],
  ['bad-let-annotation', 'block:\n  x :: Boolean = "not-a-bool"\n  x\nend'],
  ['contravariant-arrow-violation', 'block:\n  fun takes-any-fn(g :: (Any -> Number)) -> Number: g("hi") end\n  fun num-only(x :: Number) -> Number: x + 1 end\n  takes-any-fn(num-only)\nend'],
  ['union-not-subtype-of-member', 'block:\n  u :: Union<Number, String> = if true: 1 else: "a" end\n  num-abs(u)\nend'],
  ['unbound-identifier', 'missing-var + 1'],
  ['letrec-non-function-rhs', 'letrec x = 1 + 2: x end'],
  ['unknown-type-annotation', 'block:\n  x :: NonExistentType = 1\n  x\nend'],
  ['var-init-type-mismatch', 'block:\n  var x :: Number = "bad"\n  x\nend'],
  ['let-expr-type-mismatch', 'let x :: Number = true: x end'],
  ['fun-body-arg-mismatch', 'block:\n  fun f(x :: String) -> Number: x end\n  f("a")\nend'],
];

function buildTamperCases() {
  const base = SP.compileStatic('1 + 2', { skipLeanCheck: true }).ir;
  return [
    ['unbound-bvar', { adts: [], defs: [], main: { tag: 'bvar', idx: 0 }, mainTy: SP.tyNum }],
    ['unbound-gvar', { adts: [], defs: [], main: { tag: 'gvar', idx: 0 }, mainTy: SP.tyNum }],
    [
      'non-value-def-body',
      {
        adts: [],
        defs: [{ ty: SP.tyNum, body: { tag: 'prim', prim: 'num-add', args: [{ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } }, { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 2n, den: 1n } } }] } }],
        main: { tag: 'gvar', idx: 0 },
        mainTy: SP.tyNum,
      },
    ],
    [
      'invalid-sub-str-to-num',
      {
        adts: [],
        defs: [],
        main: { tag: 'sub', expr: { tag: 'lit', lit: { tag: 'str', val: 'bad' } }, ty: SP.tyNum },
        mainTy: SP.tyNum,
      },
    ],
    [
      'invalid-contravariant-arrow-sub',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: { tag: 'lam', params: [SP.tyNum], body: { tag: 'bvar', idx: 0 } },
          ty: SP.tyArrow([SP.tyTop], SP.tyNum),
        },
        mainTy: SP.tyArrow([SP.tyTop], SP.tyNum),
      },
    ],
    [
      'prim-wrong-arg-type',
      {
        adts: [],
        defs: [],
        main: { tag: 'prim', prim: 'num-abs', args: [{ tag: 'lit', lit: { tag: 'str', val: 'oops' } }] },
        mainTy: SP.tyNum,
      },
    ],
    [
      'prim-wrong-arity',
      {
        adts: [],
        defs: [],
        main: { tag: 'prim', prim: 'num-add', args: [{ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } }] },
        mainTy: SP.tyNum,
      },
    ],
    [
      'if-non-bool-cond',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'if',
          cond: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
          thenBranch: base.main,
          elseBranch: base.main,
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'if-branch-type-mismatch-without-sub',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'if',
          cond: { tag: 'lit', lit: { tag: 'bool', val: true } },
          thenBranch: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
          elseBranch: { tag: 'lit', lit: { tag: 'str', val: 'no' } },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'letrec-mismatched-sigs-bodies',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'letrec',
          sigs: [{ params: [SP.tyNum], ret: SP.tyNum }],
          bodies: [],
          body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'rec-lam-out-of-bounds-idx',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-lam',
          sigs: [{ params: [SP.tyNum], ret: SP.tyNum }],
          bodies: [{ tag: 'bvar', idx: 0 }],
          idx: 3,
        },
        mainTy: SP.tyArrow([SP.tyNum], SP.tyNum),
      },
    ],
    [
      'app-non-arrow-callee',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'app',
          fn: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 5n, den: 1n } } },
          args: [],
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'main-ty-mismatch',
      {
        adts: [],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'bool', val: true } },
        mainTy: SP.tyNum,
      },
    ],
  ];
}

const RAW_WIRE_TAMPER_CASES = [
  ['zero-denominator-exact', '(check (program () (lit (lnum (exact 5 0))) num))'],
  ['nan-rough-bits', '(check (program () (lit (lnum (rough 9221120237041090560))) num))'],
  ['inf-rough-bits', '(check (program () (lit (lnum (rough 9218868437227405312))) num))'],
  ['unknown-prim-name', '(check (program () (prim forged-prim ()) num))'],
  ['malformed-sexp', '(check (program () (lit (lnothing))'],
];

async function main() {
  const wasm = await SP.initLeanWasm();

  let posCount = 0;
  for (const [name, src] of POSITIVE_CASES) {
    const compiled = SP.compileStatic(src, { uri: `${name}.arr`, skipLeanCheck: true });

    const wasmChk = SP.checkProgramWasm(compiled.ir, wasm);
    assert.equal(wasmChk.ok, true, `[${name}] checker.wasm rejected IR: ${fmt(wasmChk)}`);

    const cliChk = SP.checkProgramCli(compiled.ir);
    assert.equal(cliChk.ok, true, `[${name}] sp-cli rejected IR: ${fmt(cliChk)}`);

    const wasmEval = SP.evalProgramWasm(compiled.ir, 300000, wasm);
    assert.equal(wasmEval.kind, 'done', `[${name}] checker.wasm eval did not finish: ${fmt(wasmEval)}`);

    const cliEval = SP.evalProgramCli(compiled.ir, 300000);
    assert.equal(cliEval.kind, 'done', `[${name}] sp-cli eval did not finish: ${fmt(cliEval)}`);

    assert.equal(
      SP.outcomesMatch(wasmEval.outcome, cliEval.outcome),
      true,
      `[${name}] Lean WASM vs CLI mismatch: ${fmt(wasmEval.outcome)} vs ${fmt(cliEval.outcome)}`
    );

    const jsSync = SP.evalStaticProgramSync(compiled.ir, undefined, compiled.js);
    assert.equal(
      SP.outcomesMatch(wasmEval.outcome, jsSync.outcome),
      true,
      `[${name}] Lean vs JS sync mismatch: ${fmt(wasmEval.outcome)} vs ${fmt(jsSync.outcome)}`
    );

    const jsPaused1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 }, compiled.js);
    assert.equal(
      SP.outcomesMatch(wasmEval.outcome, jsPaused1.outcome),
      true,
      `[${name}] Lean vs JS gas=1 mismatch: ${fmt(wasmEval.outcome)} vs ${fmt(jsPaused1.outcome)}`
    );

    const jsPaused5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 }, compiled.js);
    assert.equal(
      SP.outcomesMatch(wasmEval.outcome, jsPaused5.outcome),
      true,
      `[${name}] Lean vs JS gas=5 mismatch: ${fmt(wasmEval.outcome)} vs ${fmt(jsPaused5.outcome)}`
    );

    assert.equal(jsSync.stdout, jsPaused1.stdout, `[${name}] stdout mismatch under gas=1`);
    posCount++;
  }

  let negCount = 0;
  for (const [name, src] of NEGATIVE_STATIC_CASES) {
    let threw = false;
    try {
      SP.compileStatic(src, { uri: `${name}.arr` });
    } catch (err) {
      threw = true;
      assert.equal(
        err instanceof SP.StaticTypeError || err.name === 'PyretParseError',
        true,
        `[${name}] unexpected error type: ${err && err.stack ? err.stack : err}`
      );
    }
    assert.equal(threw, true, `[${name}] expected static rejection but compiled cleanly`);
    negCount++;
  }

  let tamperCount = 0;
  for (const [name, badIr] of buildTamperCases()) {
    const wasmRes = SP.checkProgramWasm(badIr, wasm);
    const cliRes = SP.checkProgramCli(badIr);
    assert.equal(wasmRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR`);
    assert.equal(cliRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR`);
    tamperCount++;
  }

  for (const [name, rawWire] of RAW_WIRE_TAMPER_CASES) {
    const wRaw = SP.callLeanWasmRaw(rawWire, wasm);
    const cRaw = SP.callSpCliRaw(rawWire);
    assert.equal(wRaw.startsWith('(ok)'), false, `[wire-tamper:${name}] checker.wasm accepted bad wire`);
    assert.equal(cRaw.startsWith('(ok)'), false, `[wire-tamper:${name}] sp-cli accepted bad wire`);
    tamperCount++;
  }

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

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p1-'));
  try {
    const arrFile = path.join(tmpDir, 'prog.arr');
    const outFile = path.join(tmpDir, 'prog.jarr');
    fs.writeFileSync(
      arrFile,
      'use context static-pyret\nfun fib(n :: Number) -> Number:\n  if n <= 1: n else: fib(n - 1) + fib(n - 2) end\nend\nprint(fib(10))\n',
      'utf8'
    );
    const pyretCli = path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'pyret.js');
    const runOut = cp.execFileSync(process.execPath, [pyretCli, '-static', '--run', arrFile], { encoding: 'utf8' });
    assert.equal(runOut.trim(), '55');
    cp.execFileSync(process.execPath, [pyretCli, '-static', '--build-runnable', arrFile, '--outfile', outFile], { encoding: 'utf8' });
    const standaloneOut = cp.execFileSync(process.execPath, [outFile], { encoding: 'utf8' });
    assert.equal(standaloneOut.trim(), '55');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  console.log(
    `PHASE1_SUITE_OK: positive=${posCount} negative=${negCount} tamper=${tamperCount} deep_stack=ok cancel=ok cli=ok`
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
