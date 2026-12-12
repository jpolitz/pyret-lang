const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const cp = require('node:child_process');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const POSITIVE_6WAY_CASES = [
  [
    'check-block-operators-comprehensive',
    [
      'import error as E',
      'fun approx-mod10(a :: Number, b :: Number) -> Boolean:',
      '  num-modulo(a, 10) == num-modulo(b, 10)',
      'end',
      'data Box:',
      '  | box(ref v :: Number)',
      'end',
      'b1 = box(7)',
      'b2 = box(7)',
      'check "all operators":',
      '  (2 + 3) is 5 because ((1 + 4) == 5)',
      '  b1 is b2',
      '  b1 is=~ b2',
      '  b1 is-not== b2',
      '  b1 is== b1',
      '  b1 is<=> b1',
      '  b1 is-not<=> b2',
      '  ~3.14159 is-roughly ~3.141592',
      '  ~3.14 is-not-roughly ~9.99',
      '  27 is%(approx-mod10) 7',
      '  28 is-not%(approx-mod10) 7',
      '  10 satisfies num-is-positive',
      '  -5 violates num-is-positive',
      '  raise("kaboom-error") raises "kaboom"',
      '  raise("kaboom-error") raises-other-than "different"',
      '  (10 + 20) does-not-raise',
      '  (1 / 0) raises ""',
      '  [list: 1, 2].get(9) raises ""',
      '  raise("custom-msg") raises-satisfies E.is-message-exception',
      '  raise("custom-msg") raises-violates E.is-equality-failure',
      'end',
      'examples "sanity examples":',
      '  (6 * 7) is 42',
      'end',
      'b1!v + 35',
    ].join('\n'),
  ],
  [
    'run-task-catches-user-and-div-errors',
    [
      'block:',
      '  r1 = run-task(lam(): 100 + 23 end)',
      '  r2 = run-task(lam(): raise("boom-payload") end)',
      '  r3 = run-task(lam(): 1 / 0 end)',
      '  {is-left(r1); is-right(r2); is-right(r3)}',
      'end',
    ].join('\n'),
  ],
  [
    'starter2024-context-and-template-dots',
    [
      'use context starter2024',
      'fun unfinished-model(x :: Number) -> Number:',
      '  (... * x) + ...',
      'end',
      'c = circle(15, "solid", "red")',
      'check:',
      '  image-width(c) is 30',
      '  unfinished-model(5) raises "template"',
      'end',
      'image-height(c)',
    ].join('\n'),
  ],
  [
    'kleene-three-valued-equality-helpers',
    [
      'import equality as EQ',
      'block:',
      '  a = equal-always3(1, 1)',
      '  b = equal-always3(~1, ~1)',
      '  c = identical3(~2, ~2)',
      '  d = within3(0.1)(~1.0, ~1.05)',
      '  {EQ.is-Equal(a); EQ.is-Unknown(b); EQ.is-Unknown(c); EQ.is-Equal(d)}',
      'end',
    ].join('\n'),
  ],
  [
    'rt-w1-poly-mutual-rec-under-outer-tylam',
    [
      "use context static-pyret",
      "",
      "fun outer<A>(a :: A) -> {A; String}:",
      "  block:",
      "    fun even-step<B>(b :: B, n :: Number) -> {A; B}:",
      "      if n == 0:",
      "        {a; b}",
      "      else:",
      "        odd-step<B>(b, n - 1)",
      "      end",
      "    end",
      "    fun odd-step<C>(c :: C, n :: Number) -> {A; C}:",
      "      if n == 0:",
      "        {a; c}",
      "      else:",
      "        even-step<C>(c, n - 1)",
      "      end",
      "    end",
      "    even-step<String>(\"done\", 4)",
      "  end",
      "end",
      "",
      "res = outer<Number>(99)",
      "res.{0}",
    ].join('\n'),
  ],
  [
    'rt-w1-local-poly-rec-captured-in-inner-poly',
    [
      "use context static-pyret",
      "",
      "ans = block:",
      "  fun id-rec(x):",
      "    block:",
      "      pair-with = lam(y):",
      "        if false:",
      "          { a: y, b: id-rec(x) }",
      "        else:",
      "          { a: y, b: x }",
      "        end",
      "      end",
      "      p1 = pair-with(10)",
      "      p2 = pair-with(\"tag\")",
      "      if p1.a == 10: p2.b else: x end",
      "    end",
      "  end",
      "  n = id-rec(42)",
      "  s = id-rec(\"ok\")",
      "  if s == \"ok\": n else: 0 end",
      "end",
      "",
      "ans",
    ].join('\n'),
  ],
  [
    'rt-w2-poly-rec-to-mono-valid-meth-missing-sub',
    [
      "use context static-pyret",
      "",
      "good-obj = {",
      "  x: 42,",
      "  id: lam<A>(v :: A) -> A: v end,",
      "  method get-x(self) -> Number:",
      "    self.x",
      "  end",
      "}",
      "",
      "coerced :: { id :: (Number -> Number), get-x :: ( -> Number) } = good-obj",
      "coerced.id(coerced.get-x())",
    ].join('\n'),
  ],
  [
    'rt-w2-rec-extend-chain-late-vs-eager-self',
    [
      "use context static-pyret",
      "",
      "o1 = {",
      "  x: 1,",
      "  y: 10,",
      "  method sum(self) -> Number: self.x + self.y end",
      "}",
      "o1b = o1.{ x: 2, z: 100 }",
      "o2 :: { x :: Number, sum :: ( -> Number) } = o1b",
      "o3 = o2.{ y: \"shadowed-by-string\", x: 999 }",
      "o3.sum() + o1b.sum()",
    ].join('\n'),
  ],
  [
    'rt-w2-mu-obj-extend-extra-field-and-override',
    [
      "use context static-pyret",
      "",
      "base = {",
      "  x: 3,",
      "  f: lam() -> Number: 10 end,",
      "  method a(self) -> Number: self.b() + self.f() end,",
      "  method b(self) -> Number: self.x end",
      "}",
      "",
      "ext = base.{",
      "  x: 20,",
      "  extra: \"hello\",",
      "  f: lam() -> Number: 5 end,",
      "  method b(self) -> Number: self.x * 2 end",
      "}",
      "",
      "ext.a()",
    ].join('\n'),
  ],
  [
    'rt-w3-row-poly-extend-closed-meth-obj-fixed',
    [
      "use context static-pyret",
      "",
      "fun bump-x<R>(o :: { x :: Number | R }) -> { x :: Number | R }:",
      "  o.{ x: o.x + 1 }",
      "end",
      "",
      "base = {",
      "  x: 10,",
      "  method orig-x(self) -> Number: self.x end",
      "}",
      "bumped = bump-x(base)",
      "(bumped.x * 100) + bumped.orig-x()",
    ].join('\n'),
  ],
  [
    'rt-w3-adt-contra-variance-subtyping-and-sharing',
    [
      "use context static-pyret",
      "",
      "data Sink<A>:",
      "  | fn-sink(eat :: (A -> Number))",
      "  | const-sink(k :: Number)",
      "sharing:",
      "  method send(self, v :: A) -> Number:",
      "    cases (Sink) self:",
      "      | fn-sink(eat) => eat(v)",
      "      | const-sink(k) => k",
      "    end",
      "  end",
      "end",
      "",
      "any-sink :: Sink<Any> = fn-sink(lam(x :: Any) -> Number:",
      "  if is-number(x): 100 else: 5 end",
      "end)",
      "num-sink :: Sink<Number> = any-sink",
      "send-fn = num-sink.send",
      "send-fn(42) + const-sink(7).send(99)",
    ].join('\n'),
  ],
  [
    'rt-fix-poly-meth-project-extend-open-coerce',
    [
      "use context static-pyret",
      "obj = {",
      "  x: 10,",
      "  method m<A>(self, y :: A) -> Number: self.x end,",
      "  method id<A>(self, y :: A) -> A: y end",
      "}",
      "f = obj.m<Number>",
      "ext = obj.{ x: 99 }",
      "fun pass-open<R>(r :: { x :: Number | R }) -> { x :: Number | R }: r end",
      "opened = pass-open(ext)",
      "coerced :: { id :: (Number -> Number), m :: (String -> Number) } = ext",
      "f(1) + ext.m<Boolean>(true) + opened.m<String>(\"hi\") + coerced.id(5) + coerced.m(\"ok\")",
    ].join('\n'),
  ],
  [
    'rt-fix-poly-fun-returning-nested-mu-obj',
    [
      "use context static-pyret",
      "fun mk-cell<A>(x :: A):",
      "  {",
      "    val: x,",
      "    method me(self): self end,",
      "    method get(self) -> A: self.me().val end",
      "  }",
      "end",
      "c1 = mk-cell<Number>(42)",
      "c2 = mk-cell(c1)",
      "c2.get().get()",
    ].join('\n'),
  ],
  [
    'rt-fix-poly-mu-obj-with-poly-method',
    [
      "use context static-pyret",
      "fun mk-box<A>(a :: A):",
      "  {",
      "    val: a,",
      "    method self-val(self) -> A: self.helper() end,",
      "    method helper(self) -> A: self.val end,",
      "    method pair-with<B>(self, b :: B) -> { A; B }: { self.self-val(); b } end",
      "  }",
      "end",
      "b = mk-box<Number>(77)",
      "p = b.pair-with<String>(\"ok\")",
      "p.{0}",
    ].join('\n'),
  ],
  [
    'rt2-w1-forall-db-wrapping-imu-obj-subst',
    [
      "use context static-pyret",
      "holder = {",
      "  method wrap<T>(self, x :: T):",
      "    {",
      "      item: x,",
      "      method again(s): s end,",
      "      method pair<U>(s, y :: U) -> { T; U }: { s.item; y } end",
      "    }",
      "  end",
      "}",
      "fn = holder.wrap",
      "w = fn(99)",
      "w.again().pair(\"hi\")",
    ].join('\n'),
  ],
  [
    'rt2-w1-sextend-override-poly-meth-with-mono',
    [
      "use context static-pyret",
      "base = {",
      "  n: 5,",
      "  method id<T>(self, x :: T) -> T: x end",
      "}",
      "ext = base.{",
      "  method id(self, x :: Number) -> Number: x + self.n end",
      "}",
      "{ base.id(\"keep\"); ext.id(10) }",
    ].join('\n'),
  ],
  [
    'rt2-w1-adt-with-sharing-poly-meth-override',
    [
      "use context static-pyret",
      "data Box<A>:",
      "  | full(v :: A) with:",
      "    method tag<B>(self, b :: B) -> { Number; B }:",
      "      { 1; b }",
      "    end",
      "  | empty-box",
      "sharing:",
      "  method tag<B>(self, b :: B) -> { Number; B }:",
      "    { 0; b }",
      "  end",
      "end",
      "{ full(\"x\").tag(true); empty-box.tag(false) }",
    ].join('\n'),
  ],
  [
    'rt2-w3-poly-meth-row-key-reordered-infer',
    [
      "use context static-pyret",
      "tbl = table: a, b",
      "  row: 42, \"hi\"",
      "end",
      "reader = {",
      "  method cell<R, K>(self, t :: Table<{ [K] :: Number | R }>, k :: K) -> Number:",
      "    t.row-n(0)[k]",
      "  end",
      "}",
      "reader.cell(tbl, \"a\")",
    ].join('\n'),
  ],
  [
    'rt2-w3-adt-mutual-rec-flipped-contra-variance',
    [
      "use context static-pyret",
      "data Ping<A, B>:",
      "  | ping-done(val :: A)",
      "  | ping-more(next :: Pong<B, A>)",
      "end",
      "data Pong<X, Y>:",
      "  | pong-fn(consume :: (X -> Number), back :: Ping<Y, X>)",
      "end",
      "p0 :: Ping<Number, Any> = ping-more(",
      "  pong-fn(",
      "    lam(_x :: Any) -> Number: 10 end,",
      "    ping-done(32)",
      "  )",
      ")",
      "p-widened :: Ping<Any, Number> = p0",
      "cases (Ping) p-widened:",
      "  | ping-done(_) => 0",
      "  | ping-more(pg) =>",
      "    cases (Pong) pg:",
      "      | pong-fn(f, rest) =>",
      "        cases (Ping) rest:",
      "          | ping-done(v) =>",
      "            if is-number(v): f(99) else: 0 end",
      "          | ping-more(_) => 0",
      "        end",
      "    end",
      "end",
    ].join('\n'),
  ],
  [
    'rt2-w3-adt-poly-sharing-and-poly-record-coercion',
    [
      "use context static-pyret",
      "data Tree<A>:",
      "  | leaf(v :: A)",
      "  | node(l :: Tree<A>, r :: Tree<A>)",
      "sharing:",
      "  method fold-tree<B>(self, on-leaf :: (A -> B), on-node :: (B, B -> B)) -> B:",
      "    cases (Tree) self:",
      "      | leaf(v) => on-leaf(v)",
      "      | node(l, r) => on-node(l.fold-tree<B>(on-leaf, on-node), r.fold-tree<B>(on-leaf, on-node))",
      "    end",
      "  end",
      "end",
      "t = node(leaf(10), node(leaf(12), leaf(20)))",
      "toolkit = {",
      "  tree: t,",
      "  method run<R>(self, f :: (Number -> R), combine :: (R, R -> R)) -> R:",
      "    self.tree.fold-tree<R>(f, combine)",
      "  end",
      "}",
      "mono-kit :: { run :: ((Number -> Number), (Number, Number -> Number) -> Number) } = toolkit",
      "mono-kit.run(lam(x :: Number): x end, lam(a :: Number, b :: Number): a + b end)",
    ].join('\n'),
  ],
  [
    'rt2-w3-poly-rec-scc-row-poly-open-extend',
    [
      "use context static-pyret",
      "fun attach-sum<R>(o :: { a :: Number, b :: Number | R }) -> { a :: Number, b :: Number | R }:",
      "  o.{ a: o.a + o.b }",
      "end",
      "fun loop-even<T>(tag :: T, n :: Number, st :: { a :: Number, b :: Number, extra :: T }) -> { Number; T }:",
      "  if n <= 0:",
      "    { st.a; st.extra }",
      "  else:",
      "    loop-odd<T>(tag, n - 1, attach-sum(st))",
      "  end",
      "end",
      "fun loop-odd<U>(tag :: U, n :: Number, st :: { a :: Number, b :: Number, extra :: U }) -> { Number; U }:",
      "  if n <= 0:",
      "    { st.a; st.extra }",
      "  else:",
      "    loop-even<U>(tag, n - 1, attach-sum(st))",
      "  end",
      "end",
      "loop-even<String>(\"ok\", 4, { a: 1, b: 3, extra: \"ok\" })",
    ].join('\n'),
  ],
  [
    'rt2-fix-numeric-and-unicode-runtime-confluence',
    [
      'use context static-pyret',
      'hi = string-from-code-point(55357)',
      'lo = string-from-code-point(56832)',
      'pair = hi + lo',
      'c1 = string-to-code-points(hi)',
      'c2 = string-to-code-points(pair)',
      'r-expt = num-expt(-8, 2 / 3)',
      'r-big = string-to-number("1e10001")',
      'r-huge = string-to-number("1e1000001")',
      'z-sub = 1 / (0 - ~0)',
      'z-add = 1 / (0 + (0 - ~0))',
      'w-rel = within-rel(2)(~0, 0)',
      'w-min = prim-try-catch(',
      '  lam(): within-abs(~5e-324)(~12e-324, ~5e-324) end,',
      '  lam(tag :: String, _m :: Any): tag == "domain-error" end',
      ')',
      'rem = num-remainder(~1e23, ~3)',
      'u1 = string-tolower("ΣΟΣ")',
      'u2 = string-toupper(string-from-code-point(66600))',
      '{ c1; c2; r-expt; is-some(r-big); is-none(r-huge); z-sub < 0; z-add < 0; w-rel; w-min; rem; u1; string-to-code-points(u2) }',
    ].join('\n'),
  ],
];

function buildPhase5TamperCases() {
  return [
    [
      'try-catch-wrong-handler-arity-1',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'try-catch',
          body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
          handler: {
            tag: 'lam',
            params: [SP.tyStr],
            body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } },
          },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'try-catch-narrow-payload-param-str',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'try-catch',
          body: {
            tag: 'seq',
            first: { tag: 'raise', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 99n, den: 1n } } } },
            second: { tag: 'lit', lit: { tag: 'str', val: 'ok' } },
          },
          handler: {
            tag: 'lam',
            params: [SP.tyStr, SP.tyStr],
            body: { tag: 'bvar', idx: 1 },
          },
        },
        mainTy: SP.tyStr,
      },
    ],
    [
      'tylam-wrapping-try-catch-not-polysafe',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: {
            tag: 'try-catch',
            body: { tag: 'lit', lit: { tag: 'nothing' } },
            handler: {
              tag: 'lam',
              params: [SP.tyStr, SP.tyTop],
              body: { tag: 'lit', lit: { tag: 'nothing' } },
            },
          },
        },
        mainTy: SP.tyForall(SP.tyNothing),
      },
    ],
  ];
}

function runPyretCli(args, cwd) {
  const pyretJs = path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'pyret.js');
  return cp.spawnSync(process.execPath, [pyretJs, ...args], {
    cwd,
    encoding: 'utf8',
    timeout: 60000,
  });
}

function testMultiModuleDagAndCli() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p5-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, 'base-state.arr'),
      [
        'use context static-pyret',
        'provide: counter, bump, data Token, type TokAlias end',
        'data Token:',
        '  | tok(n :: Number)',
        'end',
        'type TokAlias = Token',
        'var counter :: Number = 10',
        'fun bump(delta :: Number) -> Number block:',
        '  counter := counter + delta',
        '  counter',
        'end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'reexport.arr'),
      [
        'use context static-pyret',
        'import file("base-state.arr") as B',
        'provide from B: counter, bump, data Token, type TokAlias as SharedTok end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'custom-ctx.arr'),
      [
        'use context static-pyret',
        'import file("reexport.arr") as R',
        'provide: magic-offset, module R end',
        'provide from R: type SharedTok, data Token end',
        'magic-offset = 100',
      ].join('\n'),
      'utf8'
    );

    const mainFile = path.join(tmpDir, 'main-dag.arr');
    fs.writeFileSync(
      mainFile,
      [
        'use context file("custom-ctx.arr")',
        'import file("base-state.arr") as B',
        'fun unwrap-tok(t :: SharedTok) -> Number:',
        '  cases (Token) t:',
        '    | tok(n) => n + magic-offset',
        '  end',
        'end',
        'check "diamond dag shared var and nominal adt":',
        '  R.counter is 10',
        '  B.bump(5) is 15',
        '  R.counter is 15',
        '  R.bump(7) is 22',
        '  B.counter is 22',
        '  unwrap-tok(B.tok(8)) is 108',
        'end',
      ].join('\n'),
      'utf8'
    );

    const cacheDir = path.join(tmpDir, 'compiled-cache');
    const r1 = runPyretCli(['-static', '--compiled-dir', cacheDir, '--run', mainFile], tmpDir);
    assert.equal(r1.status, 0, `CLI diamond DAG run failed: ${r1.stdout}\n${r1.stderr}`);

    const outJarr = path.join(tmpDir, 'bundle.jarr');
    const schedPath = path.resolve(__dirname, '..', 'pause-schedules', 'sawtooth.js');
    const b1 = runPyretCli(
      ['-static', '--compiled-dir', cacheDir, '--pause-schedule', schedPath, '--build-runnable', mainFile, '--outfile', outJarr],
      tmpDir
    );
    assert.equal(b1.status, 0, `CLI build-runnable failed: ${b1.stdout}\n${b1.stderr}`);
    const execOut = cp.spawnSync(process.execPath, [outJarr], { cwd: tmpDir, encoding: 'utf8', timeout: 60000 });
    assert.equal(execOut.status, 0, `Standalone bundle failed under sawtooth pause schedule: ${execOut.stdout}\n${execOut.stderr}`);

    const dynGate = runPyretCli(['--run', path.join(tmpDir, 'base-state.arr')], tmpDir);
    assert.notEqual(dynGate.status, 0, 'Dynamic compiler without -static must reject use context static-pyret');

    fs.writeFileSync(path.join(tmpDir, 'm1.arr'), 'use context static-pyret\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    fs.writeFileSync(path.join(tmpDir, 'm2.arr'), 'use context static-pyret\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    const nomBad = path.join(tmpDir, 'nominal-bad.arr');
    fs.writeFileSync(
      nomBad,
      'use context static-pyret\nimport file("m1.arr") as M1\nimport file("m2.arr") as M2\nbad :: M1.Foo = M2.foo(1)\n',
      'utf8'
    );
    const rNom = runPyretCli(['-static', '--run', nomBad], tmpDir);
    assert.notEqual(rNom.status, 0, 'Distinct modules defining data Foo must have distinct nominal types');

    const unresExport = path.join(tmpDir, 'unresolved-export.arr');
    fs.writeFileSync(unresExport, 'use context static-pyret\nprovide: xs end\nvar xs = empty\n', 'utf8');
    const rUnres = runPyretCli(['-static', '--run', unresExport], tmpDir);
    assert.notEqual(rUnres.status, 0, 'Unannotated polymorphic mutable export must be rejected (no cross-module inference)');

    const failingCheck = path.join(tmpDir, 'failing-check.arr');
    fs.writeFileSync(failingCheck, 'use context static-pyret\ncheck:\n  (2 + 2) is 5\nend\n', 'utf8');
    const rFail = runPyretCli(['-static', '--run', failingCheck], tmpDir);
    assert.notEqual(rFail.status, 0, 'Failing check block must exit non-zero');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const baseDir = path.resolve(__dirname, '..', '..');

  let posCount = 0;
  for (const [name, src] of POSITIVE_6WAY_CASES) {
    const compiled = SP.compileStatic(src, {
      uri: path.join(baseDir, `${name}.arr`),
      baseDir,
      checkMode: true,
      skipLeanCheck: true,
    });

    const wasmChk = SP.checkProgramWasm(compiled.ir, wasm);
    assert.equal(wasmChk.ok, true, `[${name}] checker.wasm rejected IR: ${fmt(wasmChk)}`);

    const cliChk = SP.checkProgramCli(compiled.ir);
    assert.equal(cliChk.ok, true, `[${name}] sp-cli rejected IR: ${fmt(cliChk)}`);

    const wasmEval = SP.evalProgramWasm(compiled.ir, 800000, wasm);
    assert.equal(wasmEval.kind, 'done', `[${name}] checker.wasm eval did not finish: ${fmt(wasmEval)}`);

    const cliEval = SP.evalProgramCli(compiled.ir, 800000);
    assert.equal(cliEval.kind, 'done', `[${name}] sp-cli eval did not finish: ${fmt(cliEval)}`);

    assert.equal(SP.outcomesMatch(wasmEval.outcome, cliEval.outcome), true);

    const jsSync = SP.evalStaticProgramSync(compiled.ir, undefined, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsSync.outcome), true);

    const jsPaused1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 }, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsPaused1.outcome), true);

    const jsPaused5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 }, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsPaused5.outcome), true);

    posCount++;
  }

  testMultiModuleDagAndCli();

  let tamperCount = 0;
  for (const [name, forgedIr] of buildPhase5TamperCases()) {
    const wRes = SP.checkProgramWasm(forgedIr, wasm);
    const cRes = SP.checkProgramCli(forgedIr);
    assert.equal(wRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR!`);
    tamperCount++;
  }

  console.log(`PHASE5_SUITE_OK: positive=${posCount} dag_cli=ok tamper=${tamperCount}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
