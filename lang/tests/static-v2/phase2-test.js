const assert = require('node:assert/strict');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const POSITIVE_CASES = [
  ['tuple-basic-proj', 'block:\n  t = {10; "hi"; true}\n  to-string(t.{0}) + ":" + t.{1} + ":" + to-string(t.{2})\nend'],
  ['tuple-destructure-nested', 'block:\n  {{a; b}; c} = {{3; 4}; 5}\n  fun sum-pair({x :: Number; y :: Number}) -> Number: x + y end\n  sum-pair({a; b}) * c\nend'],
  ['tuple-covariant-sub', 'block:\n  t :: {Any; Union<Number, String>} = {42; "ok"}\n  to-repr(t)\nend'],
  ['tuple-kleene-eq-false-beats-rough', 'not({~1.5; 1} == {~1.5; 2}) and ({1; "a"} == {1; "a"})'],
  ['tuple-identical-alloc', 'block:\n  a = {1; 2}\n  (a <=> a) and not({1; 2} <=> {1; 2}) and is-tuple(a)\nend'],
  ['record-width-depth-sub', 'block:\n  fun read-x(r :: { x :: Union<Number, String> }) -> String: to-string(r.x) end\n  o = { x: 99, y: "extra", z: true }\n  read-x(o) + ":" + to-string(builtins.has-field(o, "y")) + ":" + to-string(builtins.has-field(o, "nope"))\nend'],
  ['record-meth-erase-upcast-private-state', 'block:\n  o = { secret: 40, method add-secret(self, k :: Number) -> Number: self.secret + k end }\n  up :: { add-secret :: (Number -> Number) } = o\n  up.add-secret(2)\nend'],
  ['standalone-first-class-method', 'block:\n  m = method(self :: { base :: Number }, dx :: Number) -> Number: self.base + dx end\n  o = { base: 100, step: m }\n  to-repr(m) + ":" + to-string(o.step(23))\nend'],
  ['mu-self-returning-object-identity', 'block:\n  o = { count: 10, method me(self): self end, method next-val(self) -> Number: self.me().count + 1 end }\n  (o <=> o.me()) and (o.next-val() == 11)\nend'],
  ['mu-mutual-object-methods', 'block:\n  parity = {\n    method is-ev(self, n :: Number) -> Boolean:\n      if n == 0: true else: self.is-od(n - 1) end\n    end,\n    method is-od(self, n :: Number) -> Boolean:\n      if n == 0: false else: self.is-ev(n - 1) end\n    end\n  }\n  parity.is-ev(12) and parity.is-od(11)\nend'],
  ['hm-let-poly-unannotated', 'block:\n  fun id(x): x end\n  fun const-first(a, _): a end\n  const-first(id(77), id("ignored")) + (if id(true): 1 else: 0 end)\nend'],
  ['explicit-type-params-and-inst', 'block:\n  fun pair-up<A, B>(a :: A, b :: B) -> {A; B}: {a; b} end\n  p = pair-up<Number, String>(8, "eight")\n  to-string(p.{0}) + p.{1}\nend'],
  ['local-poly-letrec', 'block:\n  fun count-down<A>(n :: Number, v :: A) -> A:\n    if n <= 0: v else: count-down<A>(n - 1, v) end\n  end\n  to-string(count-down<Number>(5, 42)) + count-down<String>(3, "ok")\nend'],
  ['custom-adt-tree-cases', 'block:\n  data BinTree<A>:\n    | leaf\n    | branch(val :: A, left :: BinTree<A>, right :: BinTree<A>)\n  end\n  fun tree-sum(t :: BinTree<Number>) -> Number:\n    cases (BinTree) t:\n      | leaf => 0\n      | branch(v, l, r) => v + tree-sum(l) + tree-sum(r)\n    end\n  end\n  tr = branch(10, branch(5, leaf, leaf), branch(7, leaf, branch(3, leaf, leaf)))\n  to-string(tree-sum(tr)) + ":" + to-string(is-BinTree(tr) and is-branch(tr) and is-leaf(leaf) and is-object(tr))\nend'],
  ['adt-with-and-sharing-methods', 'block:\n  data Shape:\n    | circle(r :: Number) with:\n      method area2(self :: Shape) -> Number: 3 * self.r * self.r end\n    | rect(w :: Number, h :: Number) with:\n      method area2(self :: Shape) -> Number: self.w * self.h end\n  sharing:\n    method doubled(self :: Shape) -> Number: self.area2() * 2 end\n  end\n  circle(4).doubled() + rect(3, 5).doubled()\nend'],
  ['adt-variance-cov-and-contra', 'block:\n  data Sink<A>:\n    | sink(accept :: (A -> String))\n  end\n  s-any :: Sink<Any> = sink(lam(x :: Any): to-string(x) end)\n  s-num :: Sink<Number> = s-any\n  xs :: List<Union<Number, String>> = [list: 1, 2, 3]\n  cases (Sink) s-num:\n    | sink(fn) => fn(xs.length())\n  end\nend'],
  ['adt-singleton-vs-ctor-identity', '(empty <=> empty) and (none <=> none) and not(some(1) <=> some(1)) and (let s = some(1): s <=> s end)'],
  ['adt-missing-variant-field-dyn-err', 'block:\n  xs :: List<Number> = empty\n  xs.first\nend'],
  ['list-literal-and-combinators', 'block:\n  xs = [list: 5, 1, 4, 2, 3]\n  sorted = xs.sort()\n  doubled = sorted.map(lam(n): n * 2 end)\n  evens = xs.filter(lam(n): num-modulo(n, 2) == 0 end)\n  doubled.join-str(",") + "|" + to-string(evens.foldl(lam(el, acc): acc + el end, 0))\nend'],
  ['for-sugar-map-fold-filter', 'block:\n  nums = range(1, 6)\n  sq = for map(x from nums): x * x end\n  total = for fold(acc from 0, x from sq): acc + x end\n  big = for filter(x from sq): x >= 9 end\n  {total; big.length()}\nend'],
  ['option-stdlib', 'block:\n  a = some(10).and-then(lam(x): x + 5 end).or-else(0)\n  n :: Option<Number> = none\n  b = n.and-then(lam(x): x + 5 end).or-else(99)\n  a + b\nend'],
  ['either-and-pick-stdlib', 'import either as E\nimport pick as P\nblock:\n  e1 :: E.Either<Number, String> = E.left(12)\n  p1 :: P.Pick<Number, String> = P.pick-some(3, "rest")\n  n1 = cases (E.Either) e1:\n    | left(v) => v\n    | right(_) => 0\n  end\n  n2 = cases (P.Pick) p1:\n    | pick-none => 0\n    | pick-some(elt, _) => elt\n  end\n  n1 + n2\nend'],
  ['constants-and-math-stdlib', 'import constants as C\nimport math as M\nblock:\n  xs = [list: 8, 3, 12, 1, 9]\n  {M.sum(xs); M.min(xs); M.max(xs); M.arg-min(xs); M.arg-max(xs); C.PI > 3}\nend'],
  ['srcloc-plus-and-methods', 'import srcloc as S\nblock:\n  l1 = S.srcloc("a.arr", 1, 0, 0, 1, 5, 5)\n  l2 = S.srcloc("a.arr", 2, 0, 6, 2, 4, 10)\n  merged = l1 + l2\n  merged.format(true) + "|" + to-string(l1.before(l2)) + "|" + to-string(l2.after(l1))\nend'],
  ['color-and-valueskeleton-and-equality-stdlib', 'import color as C\nimport valueskeleton as VS\nimport equality as EQ\nblock:\n  sk = VS.vs-str("ok")\n  comb = EQ.equal-and(EQ.Unknown("r", 1, 2), EQ.NotEqual("n", 3, 4))\n  {C.rebecca-purple.red; C.is-Color(C.crimson); VS.is-vs-str(sk); EQ.is-NotEqual(comb)}\nend'],
  ['format-stdlib', 'import format as F\nF.format("num=~a str=~s tilde=~~ nl=~n!", [list: 42, "hi"])'],
  ['prelude-string-list-option-fns', 'block:\n  n1 = string-to-number("3/4").or-else(0)\n  n2 = string-to-number("bad").or-else(-1)\n  chars = string-explode("xyz").join-str("-")\n  sp1 = string-split("a:b:c", ":").join-str("|")\n  sp2 = string-split-all("a:b:c", ":").join-str("|")\n  f1 = string-find-opt("bananas", "na").or-else(-1)\n  cps = string-to-code-points("AB")\n  rebuilt = string-from-code-points(cps)\n  to-string(n1 + n2 + f1) + "/" + chars + "/" + sp1 + "/" + sp2 + "/" + rebuilt\nend'],
];

const NEGATIVE_STATIC_CASES = [
  ['tuple-oob-proj', 'block:\n  t = {1; 2}\n  t.{2}\nend'],
  ['tuple-arity-mismatch', 'block:\n  t :: {Number; Number; Number} = {1; 2}\n  t\nend'],
  ['record-missing-field', 'block:\n  o = { a: 1 }\n  o.b\nend'],
  ['record-duplicate-field', '{ a: 1, a: 2 }'],
  ['call-unbound-method-directly', 'block:\n  m = method(self :: { x :: Number }) -> Number: self.x end\n  m(1)\nend'],
  ['non-exhaustive-cases', 'block:\n  xs = [list: 1, 2]\n  cases (List) xs:\n    | empty => 0\n  end\nend'],
  ['cases-wrong-variant-arity', 'block:\n  xs = [list: 1, 2]\n  cases (List) xs:\n    | empty => 0\n    | link(a) => a\n  end\nend'],
  ['adt-invariant-violation', 'block:\n  data CellLike<A>:\n    | cell-like(f :: (A -> A))\n  end\n  c1 :: CellLike<Number> = cell-like(lam(x :: Number): x + 1 end)\n  c2 :: CellLike<Any> = c1\n  c2\nend'],
  ['adt-contravariant-wrong-way', 'block:\n  data Sink<A>:\n    | sink(f :: (A -> Boolean))\n  end\n  s1 :: Sink<Number> = sink(lam(x :: Number): x > 0 end)\n  s2 :: Sink<Any> = s1\n  s2\nend'],
  ['explicit-tyapp-wrong-arity', 'block:\n  fun id<A>(x :: A) -> A: x end\n  id<Number, String>(1)\nend'],
];

function buildPhase2TamperCases() {
  return [
    [
      'pre-allocated-tuple-in-input',
      {
        adts: [],
        defs: [],
        main: { tag: 'tuple', allocId: 0, elems: [{ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } }] },
        mainTy: SP.tyTuple([SP.tyNum]),
      },
    ],
    [
      'pre-allocated-record-in-input',
      {
        adts: [],
        defs: [],
        main: { tag: 'record', allocId: 0, fields: [{ name: 'x', expr: { tag: 'lit', lit: { tag: 'bool', val: true } } }] },
        mainTy: SP.tyRecord([{ name: 'x', ty: SP.tyBool }]),
      },
    ],
    [
      'tylam-non-polysafe-body',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: {
            tag: 'prim',
            prim: 'num-add',
            args: [
              { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
              { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 2n, den: 1n } } },
            ],
          },
        },
        mainTy: SP.tyForall(SP.tyNum),
      },
    ],
    [
      'unbound-tvar-in-main-ty',
      {
        adts: [],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
        mainTy: SP.tyVar(0),
      },
    ],
    [
      'adt-wrong-claimed-variance',
      {
        adts: [
          {
            name: 'BadCov',
            variances: ['cov'],
            variants: [
              {
                name: 'mk',
                isSingleton: false,
                fields: [{ name: 'fn', ty: SP.tyArrow([SP.tyVar(0)], SP.tyBool) }],
              },
            ],
          },
        ],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'nothing' } },
        mainTy: SP.tyNothing,
      },
    ],
    [
      'invalid-meth-erase-bad-self',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'get-field',
          expr: {
            tag: 'sub',
            expr: {
              tag: 'record',
              fields: [
                {
                  name: 'm',
                  expr: {
                    tag: 'meth-val',
                    selfTy: SP.tyRecord([{ name: 'missing', ty: SP.tyNum }]),
                    params: [],
                    body: { tag: 'get-field', expr: { tag: 'bvar', idx: 0 }, field: 'missing' },
                  },
                },
              ],
            },
            ty: SP.tyRecord([{ name: 'm', ty: SP.tyArrow([], SP.tyNum) }]),
          },
          field: 'm',
        },
        mainTy: SP.tyArrow([], SP.tyNum),
      },
    ],
    [
      'non-exhaustive-cases-ir',
      {
        adts: [
          {
            name: 'Opt',
            variances: ['cov'],
            variants: [
              { name: 'n', isSingleton: true, fields: [] },
              { name: 's', isSingleton: false, fields: [{ name: 'v', ty: SP.tyVar(0) }] },
            ],
          },
        ],
        defs: [],
        main: {
          tag: 'cases',
          adtId: 0,
          tyArgs: [SP.tyNum],
          retTy: SP.tyNum,
          scrut: { tag: 'adt-ctor', adtId: 0, varIdx: 0, tyArgs: [SP.tyNum], allocId: 0, args: [] },
          branches: [{ varIdx: 0, body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } } }],
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'fold-non-mu-target',
      {
        adts: [],
        defs: [],
        main: { tag: 'fold', ty: SP.tyNum, expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } },
        mainTy: SP.tyNum,
      },
    ],
    [
      'tuple-get-oob-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'tuple-get',
          tup: { tag: 'tuple', elems: [{ tag: 'lit', lit: { tag: 'bool', val: true } }] },
          idx: 1,
        },
        mainTy: SP.tyBool,
      },
    ],
  ];
}

async function main() {
  const wasm = await SP.initLeanWasm();

  let posCount = 0;
  for (const [name, src] of POSITIVE_CASES) {
    const compiled = SP.compileStatic(src, { uri: `${name}.arr`, skipLeanCheck: true });

    const wasmChk = SP.checkProgramWasm(compiled.ir, wasm);
    assert.equal(wasmChk.ok, true, `[${name}] checker.wasm rejected IR: ${fmt(wasmChk)}`);

    const cliChk = SP.checkProgramCli(compiled.ir);
    assert.equal(cliChk.ok, true, `[${name}] sp-cli rejected IR: ${fmt(cliChk)}`);

    const wasmEval = SP.evalProgramWasm(compiled.ir, 500000, wasm);
    assert.equal(wasmEval.kind, 'done', `[${name}] checker.wasm eval did not finish: ${fmt(wasmEval)}`);

    const cliEval = SP.evalProgramCli(compiled.ir, 500000);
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
  for (const [name, badIr] of buildPhase2TamperCases()) {
    const wasmRes = SP.checkProgramWasm(badIr, wasm);
    const cliRes = SP.checkProgramCli(badIr);
    assert.equal(wasmRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR`);
    assert.equal(cliRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR`);
    tamperCount++;
  }

  console.log(`PHASE2_SUITE_OK: positive=${posCount} negative=${negCount} tamper=${tamperCount}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
