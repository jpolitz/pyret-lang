const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

function buildMultiModuleWorkloads() {
  return [
    {
      name: 'diamond-shared-val-and-ref',
      files: {
        'base.arr': [
          'use context static-pyret',
          'provide: bump, read-count, init-stamp end',
          'var counter :: Number = 10',
          'fun bump(delta :: Number) -> Number:',
          '  block:',
          '    counter := counter + delta',
          '    counter',
          '  end',
          'end',
          'fun read-count() -> Number:',
          '  counter',
          'end',
          'init-stamp = bump(5)',
        ].join('\n'),
        'left.arr': [
          'use context static-pyret',
          'provide: left-step end',
          'import file("base.arr") as B',
          'left-init = B.bump(2)',
          'fun left-step() -> Number:',
          '  left-init + B.bump(1)',
          'end',
        ].join('\n'),
        'right.arr': [
          'use context static-pyret',
          'provide: right-step end',
          'import file("base.arr") as B',
          'right-init = B.bump(3)',
          'fun right-step() -> Number:',
          '  right-init + B.read-count()',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("base.arr") as B',
        'import file("left.arr") as L',
        'import file("right.arr") as R',
        'a = B.init-stamp',
        'b = L.left-step()',
        'c = R.right-step()',
        'd = B.read-count()',
        '{ a; b; c; d }',
      ].join('\n'),
    },
    {
      name: 'cross-module-poly-adt-hooks-and-checks',
      files: {
        'poly-box.arr': [
          'use context static-pyret',
          'provide *',
          'provide-types *',
          'data TagBox<A>:',
          '  | tag-box(label :: String, val :: A)',
          'sharing:',
          '  method describe(self) -> String:',
          '    self.label + ":" + to-repr(self.val)',
          '  end',
          'end',
          'id-val = lam<T>(x :: T) -> T: x end',
          'fun wrap-pair<X, Y>(a :: X, b :: Y) -> { X; Y }:',
          '  { id-val(a); id-val(b) }',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("poly-box.arr") as PB',
        'b1 = PB.tag-box("num", 42)',
        'b2 = PB.tag-box("str", "ok")',
        'p = PB.wrap-pair(b1.describe(), b2.describe())',
        'check "box checks":',
        '  b1 is PB.tag-box("num", 42)',
        '  b1 is-not PB.tag-box("num", 99)',
        '  p.{0} is "num:42"',
        '  p.{1} is "str:\\"ok\\""',
        'end',
        'p',
      ].join('\n'),
    },
    {
      name: 'mutual-fun-groups-interleaved-with-val-decls',
      files: {
        'parity.arr': [
          'use context static-pyret',
          'provide: tag-even, base-offset end',
          'var calls :: Number = 0',
          'fun is-ev(n :: Number) -> Boolean:',
          '  block:',
          '    calls := calls + 1',
          '    if n == 0: true else: is-od(n - 1) end',
          '  end',
          'end',
          'fun is-od(n :: Number) -> Boolean:',
          '  if n == 0: false else: is-ev(n - 1) end',
          'end',
          'warm = is-ev(4)',
          'base-offset = if warm: calls * 10 else: 0 end',
          'fun tag-even(n :: Number) -> Number:',
          '  if is-ev(n): base-offset + calls else: 0 - calls end',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("parity.arr") as P',
        'x = P.base-offset',
        'y = P.tag-even(6)',
        '{ x; y }',
      ].join('\n'),
    },
    {
      name: 'rt-w2-diamond-adt-reexport-fixed',
      files: {
        'base.arr': [
          "",
          "provide:",
          "  data Token,",
          "  data Tree",
          "end",
          "",
          "data Token<A>:",
          "  | tok-a(x :: A)",
          "  | tok-b(label :: String, x :: A)",
          "end",
          "",
          "data Tree<A>:",
          "  | leaf(val :: A)",
          "  | branch(left :: Tree<A>, right :: Tree<A>)",
          "sharing:",
          "  method size(self) -> Number:",
          "    cases (Tree) self:",
          "      | leaf(_) => 1",
          "      | branch(l, r) => l.size() + r.size()",
          "    end",
          "  end",
          "end",
        ].join('\n'),
        'left.arr': [
          "",
          "provide from B:",
          "  data Tree,",
          "  data Token",
          "end",
          "provide:",
          "  data LeftWrap,",
          "  sum-tree,",
          "  make-left-tree,",
          "  wrap-tree,",
          "  unwrap-lw,",
          "  left-tok",
          "end",
          "import file(\"base.arr\") as B",
          "",
          "data LeftWrap:",
          "  | lw-one(t :: B.Tree<Number>, tag :: Number)",
          "  | lw-empty",
          "end",
          "",
          "fun sum-tree(t :: B.Tree<Number>) -> Number:",
          "  cases (B.Tree) t:",
          "    | leaf(v) => v",
          "    | branch(l, r) => sum-tree(l) + sum-tree(r)",
          "  end",
          "end",
          "",
          "fun make-left-tree(n :: Number) -> B.Tree<Number>:",
          "  B.branch(B.leaf(n), B.leaf(n + 1))",
          "end",
          "",
          "fun wrap-tree(t :: B.Tree<Number>) -> LeftWrap:",
          "  lw-one(t, 7)",
          "end",
          "",
          "fun unwrap-lw(w :: LeftWrap) -> Number:",
          "  cases (LeftWrap) w:",
          "    | lw-one(t, tag) => sum-tree(t) + tag",
          "    | lw-empty => 0",
          "  end",
          "end",
          "",
          "fun left-tok() -> B.Token<Number>:",
          "  B.tok-b(\"hi\", 9)",
          "end",
        ].join('\n'),
        'right.arr': [
          "",
          "provide:",
          "  make-right-tree,",
          "  check-token",
          "end",
          "import file(\"base.arr\") as B",
          "",
          "data R1:",
          "  | r1-a(n :: Number)",
          "end",
          "",
          "data R2:",
          "  | r2-a(s :: String)",
          "  | r2-b(r :: R1)",
          "end",
          "",
          "fun local-bonus(x :: R2) -> Number:",
          "  cases (R2) x:",
          "    | r2-a(_) => 1",
          "    | r2-b(inner) =>",
          "      cases (R1) inner:",
          "        | r1-a(n) => n",
          "      end",
          "  end",
          "end",
          "",
          "fun make-right-tree(n :: Number) -> B.Tree<Number>:",
          "  bonus = local-bonus(r2-b(r1-a(3)))",
          "  B.branch(B.leaf(n + bonus), B.branch(B.leaf(1), B.leaf(2)))",
          "end",
          "",
          "fun check-token(tk :: B.Token<Number>) -> Boolean:",
          "  cases (B.Token) tk:",
          "    | tok-a(x) => x > 0",
          "    | tok-b(_, x) => x == 9",
          "  end",
          "end",
        ].join('\n'),
      },
      main: [
        "",
        "import file(\"left.arr\") as L",
        "import file(\"right.arr\") as R",
        "",
        "data MainBox:",
        "  | mbox(v :: Number)",
        "end",
        "",
        "fun eval-both() -> Number:",
        "  t1 = L.make-left-tree(10)",
        "  t2 = R.make-right-tree(20)",
        "  s1 = cases (L.Tree) t2:",
        "    | leaf(x) => x",
        "    | branch(l, r) => L.sum-tree(l) + L.sum-tree(r)",
        "  end",
        "  pred-score =",
        "    (if L.is-branch(t2): 100 else: 0 end) +",
        "    (if L.is-leaf(t1): 1000 else: 5 end) +",
        "    (if R.check-token(L.left-tok()): 50 else: 0 end) +",
        "    t2.size()",
        "  mb = mbox(s1 + pred-score + L.unwrap-lw(L.wrap-tree(t1)))",
        "  cases (MainBox) mb:",
        "    | mbox(v) => v",
        "  end",
        "end",
        "",
        "eval-both()",
      ].join('\n'),
    },
    {
      name: 'rt-w2-diamond-mut-var-init-fixed',
      files: {
        'base.arr': [
          "",
          "provide:",
          "  bump,",
          "  read-log,",
          "  seed-val",
          "end",
          "",
          "var counter :: Number = 100",
          "var trace :: String = \"init\"",
          "",
          "fun rec-work(k :: Number) -> Number:",
          "  if k <= 0:",
          "    0",
          "  else:",
          "    1 + rec-work(k - 1)",
          "  end",
          "end",
          "",
          "seed-val = block:",
          "  counter := counter + rec-work(6)",
          "  trace := trace + \":base\"",
          "  counter",
          "end",
          "",
          "fun bump(delta :: Number) -> Number:",
          "  block:",
          "    counter := counter + delta + rec-work(3)",
          "    trace := trace + \":b\"",
          "    counter",
          "  end",
          "end",
          "",
          "mid-val = bump(10)",
          "",
          "fun read-log() -> String:",
          "  trace + \"=\" + num-to-string((counter + mid-val) - seed-val)",
          "end",
        ].join('\n'),
        'left.arr': [
          "",
          "provide:",
          "  left-snap",
          "end",
          "import file(\"base.arr\") as B",
          "",
          "left-snap = B.bump(20)",
        ].join('\n'),
        'right.arr': [
          "",
          "provide:",
          "  right-snap",
          "end",
          "import file(\"base.arr\") as B",
          "",
          "right-snap = B.bump(300)",
        ].join('\n'),
      },
      main: [
        "",
        "import file(\"left.arr\") as L",
        "import file(\"right.arr\") as R",
        "import file(\"base.arr\") as B",
        "",
        "{ l: L.left-snap, r: R.right-snap, final: B.read-log(), bumps: B.bump(5) }",
      ].join('\n'),
    },
    {
      name: 'rt-w2-selective-export-hidden-adt-closure',
      files: {
        'vault.arr': [
          "",
          "provide:",
          "  mint-ticket,",
          "  open-ticket",
          "end",
          "provide-types {",
          "  Ticket :: SecretTicket",
          "}",
          "",
          "data SecretSalt:",
          "  | salt(k :: Number)",
          "end",
          "",
          "data SecretTicket:",
          "  | ticket(amount :: Number, s :: SecretSalt)",
          "end",
          "",
          "var next-salt :: Number = 3",
          "",
          "fun parity-bonus(n :: Number) -> Number:",
          "  if is-even-n(n): 10 else: 20 end",
          "end",
          "",
          "fun is-even-n(n :: Number) -> Boolean:",
          "  if n <= 0: true else: is-odd-n(n - 1) end",
          "end",
          "",
          "fun is-odd-n(n :: Number) -> Boolean:",
          "  if n <= 0: false else: is-even-n(n - 1) end",
          "end",
          "",
          "fun mint-ticket(amount :: Number) -> SecretTicket:",
          "  block:",
          "    next-salt := next-salt + 1",
          "    ticket(amount + parity-bonus(next-salt), salt(next-salt))",
          "  end",
          "end",
          "",
          "fun open-ticket(t :: SecretTicket) -> Number:",
          "  cases (SecretTicket) t:",
          "    | ticket(a, s) =>",
          "      cases (SecretSalt) s:",
          "        | salt(k) => a + k",
          "      end",
          "  end",
          "end",
        ].join('\n'),
        'wallet.arr': [
          "",
          "provide:",
          "  * hiding (secret-fee)",
          "end",
          "import file(\"vault.arr\") as V",
          "",
          "secret-fee = 2",
          "",
          "fun build-wallet(base :: Number) -> List<V.Ticket>:",
          "  [list: V.mint-ticket(base), V.mint-ticket(base + secret-fee)]",
          "end",
          "",
          "fun redeem-all(ts :: List<V.Ticket>) -> Number:",
          "  cases (List) ts:",
          "    | empty => 0",
          "    | link(first, rest) => V.open-ticket(first) + redeem-all(rest)",
          "  end",
          "end",
        ].join('\n'),
      },
      main: [
        "",
        "import file(\"vault.arr\") as V",
        "import file(\"wallet.arr\") as W",
        "",
        "w = W.build-wallet(5)",
        "W.redeem-all(w) + V.open-ticket(V.mint-ticket(10))",
      ].join('\n'),
    },
    {
      name: 'rt-w2-empty-context-shadow-builtin-names',
      files: {
        'shadow_defs.arr': [
          "",
          "use context empty-context",
          "provide:",
          "  data AltOpt,",
          "  list",
          "end",
          "",
          "data AltOpt<A>:",
          "  | none",
          "  | some(val :: A)",
          "end",
          "",
          "fun list(n :: Number) -> Number:",
          "  n * 10",
          "end",
        ].join('\n'),
      },
      main: [
        "",
        "import file(\"shadow_defs.arr\") as S",
        "",
        "std-opt :: Option<Number> = some(12)",
        "alt-opt :: S.AltOpt<Number> = S.some(30)",
        "",
        "n1 = cases (Option) std-opt:",
        "  | none => 0",
        "  | some(v) => v",
        "end",
        "",
        "n2 = cases (S.AltOpt) alt-opt:",
        "  | none => 0",
        "  | some(v) => v",
        "end",
        "",
        "xs = [list: n1, n2, S.list(4)]",
        "(if is-some(std-opt) and S.is-some(alt-opt) and S.is-none(S.none): 1000 else: 0 end) +",
        "  xs.foldl(lam(x, acc): x + acc end, 0)",
      ].join('\n'),
    },
    {
      name: 'rt-w1-cross-mod-obj-method-extend',
      files: {
        'base_obj.arr': [
          "",
          "provide:",
          "  make-base,",
          "  shift-x",
          "end",
          "",
          "fun make-base(x0 :: Number):",
          "  {",
          "    x: x0,",
          "    y: 2,",
          "    method scale(self, k :: Number) -> Number:",
          "      (self.x * k) + self.y",
          "    end",
          "  }",
          "end",
          "",
          "fun shift-x(r, dx :: Number):",
          "  r.{ x: r.x + dx }",
          "end",
        ].join('\n'),
        'ext_obj.arr': [
          "",
          "provide:",
          "  make-ext",
          "end",
          "import file(\"base_obj.arr\") as B",
          "",
          "fun make-ext(n :: Number):",
          "  b = B.make-base(n)",
          "  b.{",
          "    x: n + 10,",
          "    z: 50,",
          "    method total(self) -> Number:",
          "      self.scale(3) + self.z",
          "    end",
          "  }",
          "end",
        ].join('\n'),
      },
      main: [
        "",
        "import file(\"base_obj.arr\") as B",
        "import file(\"ext_obj.arr\") as E",
        "",
        "o1 = E.make-ext(7)",
        "o2 = B.shift-x(o1, 3)",
        "o1.total() + o2.scale(4) + o2.z",
      ].join('\n'),
    },
    {
      name: 'rt-fix-provide-deferred-dot-and-empty-ctx-template',
      files: {
        'empty_todo.arr': [
          "use context empty-context",
          "provide {",
          "  todo: lam(x :: Number) -> Number: ... end,",
          "  k: 8",
          "} end",
        ].join('\n'),
        'deferred_prov.arr': [
          "use context static-pyret",
          "provide {",
          "  res: block:",
          "    p = { { value: 42 }; 0 }",
          "    x = p.{0}",
          "    x.value",
          "  end",
          "} end",
        ].join('\n'),
      },
      main: [
        "import file(\"empty_todo.arr\") as ET",
        "import file(\"deferred_prov.arr\") as DP",
        "ET.k + DP.res",
      ].join('\n'),
    },
    {
      name: 'rt2-w1-custom-use-context-diamond',
      files: {
        'ctx.arr': [
          "provide:",
          "  data Outcome,",
          "  wrap-ok",
          "end",
          "data Outcome<T>:",
          "  | ok-val(v :: T)",
          "  | err-msg(msg :: String)",
          "end",
          "fun wrap-ok<A>(x :: A) -> Outcome<A>:",
          "  ok-val(x)",
          "end",
        ].join('\n'),
        'worker.arr': [
          "use context file(\"ctx.arr\")",
          "provide: compute end",
          "fun compute(n :: Number) -> Outcome<Number>:",
          "  if n > 0:",
          "    wrap-ok(n * 2)",
          "  else:",
          "    err-msg(\"neg\")",
          "  end",
          "end",
        ].join('\n'),
      },
      main: [
        "use context file(\"ctx.arr\")",
        "import file(\"worker.arr\") as W",
        "cases (Outcome<Number>) W.compute(21):",
        "  | ok-val(n) => wrap-ok(n + 1)",
        "  | err-msg(s) => err-msg(s)",
        "end",
      ].join('\n'),
    },
    {
      name: 'rt2-w2-nested-submodule-reexport-hiding',
      files: {
        'a.arr': [
          "provide:",
          "  data Vault,",
          "  pub-fn,",
          "  secret-fn",
          "end",
          "data Vault:",
          "  | vault(code :: Number)",
          "end",
          "fun pub-fn(v :: Vault) -> Number:",
          "  cases (Vault) v:",
          "    | vault(c) => c + 1",
          "  end",
          "end",
          "fun secret-fn() -> Number: 999 end",
        ].join('\n'),
        'mid.arr': [
          "import file(\"a.arr\") as A",
          "provide from A:",
          "  * hiding (secret-fn),",
          "  data Vault hiding (vault)",
          "end",
          "provide:",
          "  make-v",
          "end",
          "fun make-v(n :: Number) -> A.Vault:",
          "  A.vault(n * 2)",
          "end",
        ].join('\n'),
        'b.arr': [
          "import file(\"mid.arr\") as M",
          "provide:",
          "  module M as Inner,",
          "  safe-make",
          "end",
          "fun safe-make(n :: Number) -> M.Vault:",
          "  M.make-v(n)",
          "end",
        ].join('\n'),
      },
      main: [
        "import file(\"b.arr\") as B",
        "include from B.Inner: pub-fn, data Vault end",
        "v :: Vault = B.safe-make(19)",
        "{ is-Vault(v); pub-fn(v) }",
      ].join('\n'),
    },
    {
      name: 'rt2-w3-crossmod-reordered-poly-key-row-explicit',
      files: {
        'a.arr': [
          "provide:",
          "  pick-col,",
          "  type ExtendRec",
          "end",
          "type ExtendRec<R, K> = { [K] :: Number | R }",
          "fun pick-col<R, K>(r :: Row<{ [K] :: Number | R }>, k :: K) -> Number:",
          "  r[k]",
          "end",
        ].join('\n'),
        'b.arr': [
          "import file(\"a.arr\") as A",
          "provide from A:",
          "  pick-col as p,",
          "  type ExtendRec as Ext",
          "end",
        ].join('\n'),
      },
      main: [
        "import tables as TS",
        "import file(\"b.arr\") as B",
        "raw-row = TS.raw-row",
        "r = [raw-row: {\"a\"; 10}, {\"b\"; \"hi\"}]",
        "my-rec :: B.Ext<{ b :: String }, \"a\"> = { a: 32, b: \"ok\" }",
        "B.p(r, \"a\") + B.p<{ b :: String }, \"a\">(r, \"a\") + my-rec.a",
      ].join('\n'),
    },
    {
      name: 'rt2-w3-crossmod-poly-record-coercion-diamond',
      files: {
        'poly.arr': [
          "provide: toolkit end",
          "toolkit = {",
          "  id: lam<T>(x :: T) -> T: x end,",
          "  pair: lam<A, B>(a :: A, b :: B) -> { A; B }: { a; b } end",
          "}",
        ].join('\n'),
        'mid.arr': [
          "provide: as-num-ops, as-str-ops end",
          "type NumOps = {",
          "  id :: (Number -> Number),",
          "  pair :: (Number, String -> { Number; String })",
          "}",
          "type StrOps = {",
          "  id :: (String -> String),",
          "  pair :: (String, Boolean -> { String; Boolean })",
          "}",
          "fun as-num-ops(tk :: NumOps) -> NumOps:",
          "  tk",
          "end",
          "fun as-str-ops(tk :: StrOps) -> StrOps:",
          "  tk",
          "end",
        ].join('\n'),
      },
      main: [
        "import file(\"mid.arr\") as M",
        "import file(\"poly.arr\") as P",
        "num-ops = M.as-num-ops(P.toolkit)",
        "str-ops = M.as-str-ops(P.toolkit)",
        "p1 = num-ops.pair(num-ops.id(21), \"ok\")",
        "{ p1.{0}; p1.{1}; str-ops.id(\"hello\") }",
      ].join('\n'),
    },
    {
      name: 'rt2-w3-cross-module-imported-obj-poly-meth',
      files: {
        'mod-poly.arr': [
          "provide:",
          "  poly-obj",
          "end",
          "poly-obj = {",
          "  base: 100,",
          "  method tag<T>(self, x :: T) -> { Number; T }:",
          "    { self.base; x }",
          "  end",
          "}",
        ].join('\n'),
      },
      main: [
        "import file(\"mod-poly.arr\") as M",
        "M.poly-obj.tag(\"across\")",
      ].join('\n'),
    },
    {
      name: 'rt2-fix-empty-ctx-tbl-col-and-builtin-reexport-and-data-alias-checker',
      files: {
        'empty-tbl.arr': [
          'use context empty-context',
          'provide: get-xs end',
          'fun get-xs(t :: Table<{ x :: Number }>):',
          '  t.column("x")',
          'end',
        ].join('\n'),
        'ren-builtin.arr': [
          'provide: num-tostring as fmt-num end',
        ].join('\n'),
        'd-orig.arr': [
          'provide: d, is-d, is-D, type D as Q end',
          'data D:',
          '  | d',
          'end',
        ].join('\n'),
        'd-re.arr': [
          'import file("d-orig.arr") as A',
          'include from A: data Q end',
          'provide: data Q end',
        ].join('\n'),
        'k-mod.arr': [
          'provide: f, with-k end',
          'fun f<K>(k :: K, r :: { "$k0" :: Number, [K] :: String }) -> String:',
          '  k',
          'end',
          'fun with-k<K>(cb :: (Table<{ [K] :: String }> -> Number)) -> Number:',
          '  0',
          'end',
        ].join('\n'),
      },
      main: [
        'import file("empty-tbl.arr") as ET',
        'import file("ren-builtin.arr") as RB',
        'import file("d-re.arr") as DR',
        'import file("k-mod.arr") as KM',
        'include from DR: data Q end',
        'm = KM',
        'k-res = KM.with-k(lam(t): block:',
        '  _ = t.add-column("$k0", [list: 1])',
        '  5',
        'end end)',
        '{ ET.get-xs(table: x row: 9 end).length(); RB.fmt-num(42); is-Q(d); k-res }',
      ].join('\n'),
    },
  ];
}

async function verifyWorkloadAllWays(workload, wasm) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `sp-p7-${workload.name}-`));
  try {
    for (const [rel, content] of Object.entries(workload.files)) {
      fs.writeFileSync(path.join(tmpDir, rel), content, 'utf8');
    }
    const mainPath = path.join(tmpDir, 'main.arr');
    fs.writeFileSync(mainPath, workload.main, 'utf8');

    const session = new SP.StaticModuleSession();
    const compiled = SP.compileStatic(workload.main, {
      uri: mainPath,
      filePath: mainPath,
      baseDir: tmpDir,
      checkMode: true,
      session,
      skipLeanCheck: true,
    });

    const resetRes = SP.resetModulesWasm(wasm);
    assert.equal(resetRes.ok, true, `[${workload.name}] resetModulesWasm failed: ${fmt(resetRes)}`);
    for (let i = 0; i < compiled.dag.modules.length; i++) {
      const regRes = SP.registerModuleWasm(compiled.dag.modules[i], wasm);
      assert.equal(regRes.ok, true, `[${workload.name}] registerModuleWasm(${i}) failed: ${fmt(regRes)}`);
      assert.equal(regRes.index, i);
    }
    const leafChk = SP.checkLeafWasm(compiled.dag.leaf, wasm);
    assert.equal(leafChk.ok, true, `[${workload.name}] checkLeafWasm failed: ${fmt(leafChk)}`);
    const leafEval = SP.evalLeafWasm(compiled.dag.leaf, 800000, wasm);
    assert.equal(leafEval.kind, 'done', `[${workload.name}] evalLeafWasm did not finish: ${fmt(leafEval)}`);

    const dagChkWasm = SP.checkDagWasm(compiled.dag, wasm);
    assert.equal(dagChkWasm.ok, true, `[${workload.name}] checkDagWasm failed: ${fmt(dagChkWasm)}`);
    const dagEvalWasm = SP.evalDagWasm(compiled.dag, 800000, wasm);
    assert.equal(dagEvalWasm.kind, 'done', `[${workload.name}] evalDagWasm did not finish: ${fmt(dagEvalWasm)}`);
    assert.equal(SP.outcomesMatch(leafEval.outcome, dagEvalWasm.outcome), true);

    const dagChkCli = SP.checkDagCli(compiled.dag);
    assert.equal(dagChkCli.ok, true, `[${workload.name}] checkDagCli failed: ${fmt(dagChkCli)}`);
    const dagEvalCli = SP.evalDagCli(compiled.dag, 800000);
    assert.equal(dagEvalCli.kind, 'done', `[${workload.name}] evalDagCli did not finish: ${fmt(dagEvalCli)}`);
    assert.equal(SP.outcomesMatch(leafEval.outcome, dagEvalCli.outcome), true);

    const jsCachedSync = SP.evalStaticProgramSync(compiled.ir);
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsCachedSync.outcome), true);
    if (jsCachedSync.checkResults) {
      assert.equal(jsCachedSync.checkResults.failed, 0, `[${workload.name}] check failures: ${fmt(jsCachedSync.checkResults)}`);
    }

    const jsBundleSync = SP.evalStaticProgramSync(compiled.dag, undefined, compiled.js);
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsBundleSync.outcome), true);

    const jsPaused1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 });
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsPaused1.outcome), true);

    const jsPaused5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 });
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsPaused5.outcome), true);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testSessionCachingInvalidationAndIsolation(wasm) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p7-session-'));
  try {
    const baseFile = path.join(tmpDir, 'base.arr');
    const midFile = path.join(tmpDir, 'mid.arr');
    const sideFile = path.join(tmpDir, 'side.arr');
    const mainA = path.join(tmpDir, 'main-a.arr');
    const mainB = path.join(tmpDir, 'main-b.arr');

    fs.writeFileSync(
      baseFile,
      ['use context static-pyret', 'provide: k end', 'k = 100'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      midFile,
      ['use context static-pyret', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: B.k + x end'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      sideFile,
      ['use context static-pyret', 'provide: tag end', 's = print("SIDE_RAN\\n")', 'tag = 7'].join('\n'),
      'utf8'
    );

    const session = new SP.StaticModuleSession();
    const srcA1 = ['use context static-pyret', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(5) + S.tag'].join('\n');
    const c1 = SP.compileStatic(srcA1, { uri: mainA, baseDir: tmpDir, session });
    const r1 = SP.evalStaticProgramSync(c1.ir);
    assert.deepEqual(r1.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 112n, den: 1n } } });
    assert.equal(r1.stdout, 'SIDE_RAN\n');

    const snapRefs1 = session.modules.slice();
    const baseIdx = session.modules.findIndex((m) => m.key.includes('base.arr'));
    const midIdx = session.modules.findIndex((m) => m.key.includes('mid.arr'));
    const sideIdx = session.modules.findIndex((m) => m.key.includes('side.arr'));
    assert.equal(baseIdx >= 0 && midIdx > baseIdx && sideIdx > midIdx, true);

    const srcA2 = ['use context static-pyret', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(20) + S.tag'].join('\n');
    const c2 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    assert.equal(session.modules.length, snapRefs1.length);
    for (let i = 0; i < snapRefs1.length; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Expected cached module ${i} to be reused identically`);
      assert.equal(c2.jsModuleFactories[i], c1.jsModuleFactories[i], `Expected cached JS factory ${i} to be reused`);
    }
    const r2 = SP.evalStaticProgramSync(c2.ir);
    assert.deepEqual(r2.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 127n, den: 1n } } });
    assert.equal(r2.stdout, 'SIDE_RAN\n');

    fs.writeFileSync(
      midFile,
      ['use context static-pyret', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: (B.k * 2) + x end'].join('\n'),
      'utf8'
    );
    const c3 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    for (let i = 0; i <= baseIdx; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Prefix module ${i} up to base.arr must remain cached`);
    }
    assert.notEqual(session.modules[midIdx], snapRefs1[midIdx], 'Edited mid.arr must be recompiled');
    const r3 = SP.evalStaticProgramSync(c3.ir);
    const r3Wasm = SP.evalLeafWasm(c3.dag.leaf, 400000, wasm);
    assert.equal(r3Wasm.kind, 'done');
    assert.equal(SP.outcomesMatch(r3Wasm.outcome, r3.outcome), true);
    assert.deepEqual(r3.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 227n, den: 1n } } });

    const srcNoSide = ['use context static-pyret', 'import file("mid.arr") as M', 'M.compute(1)'].join('\n');
    const c4 = SP.compileStatic(srcNoSide, { uri: mainB, baseDir: tmpDir, session });
    assert.equal(session.modules.some((m) => m.key.includes('side.arr')), false, 'Unimported user module side.arr must be truncated');
    const r4 = SP.evalStaticProgramSync(c4.ir);
    assert.equal(r4.stdout, '', 'Unimported side.arr must not execute or print');
    assert.deepEqual(r4.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 201n, den: 1n } } });

    const subDir = path.join(tmpDir, 'virt-sub');
    fs.mkdirSync(subDir, { recursive: true });
    fs.writeFileSync(path.join(subDir, 'disk_dep.arr'), 'use context static-pyret\nprovide *\nh = 123\n', 'utf8');
    const cVirt = SP.compileStatic('use context static-pyret\nimport file("virt.arr") as V\nV.ans\n', {
      baseDir: subDir,
      modules: {
        'virt.arr': 'use context static-pyret\nprovide *\nimport file("disk_dep.arr") as D\nans = D.h + 1\n',
      },
    });
    assert.equal(SP.evalStaticProgramSync(cVirt.ir, undefined, cVirt.js).outcome.value.val.num, 124n);

    const diskCacheDir = path.join(tmpDir, 'disk-cache');
    const cachedEntry = path.join(tmpDir, 'cached_entry.arr');
    fs.writeFileSync(cachedEntry, 'use context static-pyret\n10\n', 'utf8');
    const dc1 = SP.compileStatic(fs.readFileSync(cachedEntry, 'utf8'), { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal(SP.evalStaticProgramSync(dc1.ir, undefined, dc1.js).outcome.value.val.num, 10n);
    const dcMem = SP.compileStatic('use context static-pyret\n99\n', { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal(SP.evalStaticProgramSync(dcMem.ir, undefined, dcMem.js).outcome.value.val.num, 99n);
    const origSt = fs.statSync(cachedEntry);
    fs.writeFileSync(cachedEntry, 'use context static-pyret\n20\n', 'utf8');
    fs.utimesSync(cachedEntry, origSt.atime, origSt.mtime);
    const dc2 = SP.compileStatic(fs.readFileSync(cachedEntry, 'utf8'), { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal(SP.evalStaticProgramSync(dc2.ir, undefined, dc2.js).outcome.value.val.num, 20n);

    const virtMain = path.join(tmpDir, 'virt_cache_main.arr');
    fs.writeFileSync(virtMain, 'use context static-pyret\nimport virtdep as V\nV.x + 1\n', 'utf8');
    const vc1 = SP.evalStaticStringSync(fs.readFileSync(virtMain, 'utf8'), {
      uri: virtMain,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
      modules: { virtdep: 'use context static-pyret\nprovide: x end\nx = 10\n' },
    });
    assert.equal(vc1.outcome.value.val.num, 11n);
    const vc2 = SP.evalStaticStringSync(fs.readFileSync(virtMain, 'utf8'), {
      uri: virtMain,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
      modules: { virtdep: 'use context static-pyret\nprovide: x end\nx = 50\n' },
    });
    assert.equal(vc2.outcome.value.val.num, 51n);

    const csvFile = path.join(tmpDir, 'scores.csv');
    const csvEntry = path.join(tmpDir, 'csv_cache_main.arr');
    fs.writeFileSync(csvFile, 'pts\n11\n', 'utf8');
    fs.writeFileSync(
      csvEntry,
      'use context static-pyret\nresource csv-file(".", "scores.csv") as scores\nscores.row-n(0)["pts"]\n',
      'utf8'
    );
    const cc1 = SP.evalStaticStringSync(fs.readFileSync(csvEntry, 'utf8'), {
      uri: csvEntry,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
    });
    assert.equal(cc1.outcome.value.val.num, 11n);
    fs.writeFileSync(csvFile, 'pts\n88\n', 'utf8');
    const cc2 = SP.evalStaticStringSync(fs.readFileSync(csvEntry, 'utf8'), {
      uri: csvEntry,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
    });
    assert.equal(cc2.outcome.value.val.num, 88n);

    const mutVarMod = path.join(tmpDir, 'mut_var_mod.arr');
    fs.writeFileSync(
      mutVarMod,
      'use context static-pyret\nprovide { secret: secret, read-secret: read-secret } end\nvar secret :: Number = 10\nfun read-secret() -> Number: secret end\n',
      'utf8'
    );
    assert.throws(() => {
      SP.compileStatic(
        'use context static-pyret\ninclude file("mut_var_mod.arr")\nblock:\n  secret := 999\n  read-secret()\nend\n',
        { baseDir: tmpDir }
      );
    });

    const vaultMod = path.join(tmpDir, 'vault_mod.arr');
    fs.writeFileSync(
      vaultMod,
      'use context static-pyret\nprovide: mint end\nprovide-types { Secret :: PrivateVault }\ndata PrivateVault: | private-vault(k :: String) end\nfun mint() -> PrivateVault: private-vault("tok") end\n',
      'utf8'
    );
    assert.throws(() => {
      SP.compileStatic(
        'use context static-pyret\nimport file("vault_mod.arr") as V\ns :: V.Secret = V.mint()\ncases (V.Secret) s:\n  | private-vault(k) => k\nend\n',
        { baseDir: tmpDir }
      );
    });
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function testModuleDagTamperRejection(wasm) {
  const numLit = (n) => ({ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: BigInt(n), den: 1n } } });
  const strLit = (s) => ({ tag: 'lit', lit: { tag: 'str', val: s } });

  const validMod0 = {
    name: 'mod0',
    baseAdts: 0,
    baseDefs: 0,
    adts: [],
    decls: [
      {
        tag: 'fun-group',
        defs: [
          {
            name: 'inc',
            ty: SP.tyArrow([SP.tyNum], SP.tyNum),
            body: {
              tag: 'lam',
              params: [SP.tyNum],
              body: { tag: 'prim', prim: 'num-add', args: [{ tag: 'bvar', idx: 0 }, numLit(1)] },
            },
          },
        ],
      },
      {
        tag: 'val-decl',
        name: 'seed',
        ty: SP.tyNum,
        init: { tag: 'app', fn: { tag: 'gvar', idx: 0 }, args: [numLit(41)] },
      },
    ],
  };

  const dagForgedCases = [
    [
      'forged-base-adts-mismatch',
      {
        modules: [{ ...validMod0, baseAdts: 3 }],
        leaf: {
          name: 'leaf',
          baseAdts: 3,
          baseDefs: 2,
          adts: [],
          decls: [],
          main: numLit(0),
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'forged-leaf-base-defs-mismatch',
      {
        modules: [validMod0],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 99,
          adts: [],
          decls: [],
          main: numLit(0),
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'forward-gvar-from-mod0-into-leaf',
      {
        modules: [
          {
            name: 'mod0-bad-ref',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'val-decl',
                name: 'bad',
                ty: SP.tyNum,
                init: { tag: 'gvar', idx: 1 },
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [{ tag: 'val-decl', name: 'later', ty: SP.tyNum, init: numLit(7) }],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'ill-typed-val-decl-init',
      {
        modules: [
          {
            name: 'mod-bad-val',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'val-decl',
                name: 'not-a-num',
                ty: SP.tyNum,
                init: strLit('oops'),
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'non-value-body-inside-fun-group',
      {
        modules: [
          {
            name: 'mod-nonval-fun',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'fun-group',
                defs: [
                  {
                    name: 'not-a-val',
                    ty: SP.tyNum,
                    body: { tag: 'prim', prim: 'num-add', args: [numLit(1), numLit(2)] },
                  },
                ],
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'cross-module-type-mismatch-in-leaf',
      {
        modules: [validMod0],
        leaf: {
          name: 'leaf-bad-call',
          baseAdts: 0,
          baseDefs: 2,
          adts: [],
          decls: [],
          main: { tag: 'app', fn: { tag: 'gvar', idx: 0 }, args: [strLit('wrong-arg-ty')] },
          mainTy: SP.tyNum,
        },
      },
    ],
  ];

  let count = 0;
  for (const [name, forgedDag] of dagForgedCases) {
    const wRes = SP.checkDagWasm(forgedDag, wasm);
    const cRes = SP.checkDagCli(forgedDag);
    assert.equal(wRes.ok, false, `[tamper:${name}] checkDagWasm accepted forged DAG!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] checkDagCli accepted forged DAG!`);
    count++;
  }

  assert.equal(SP.resetModulesWasm(wasm).ok, true);
  const okReg = SP.registerModuleWasm(validMod0, wasm);
  assert.equal(okReg.ok, true);
  const badRegBase = SP.registerModuleWasm({ ...validMod0, baseDefs: 0 }, wasm);
  assert.equal(badRegBase.ok, false, 'Stateful registerModuleWasm must reject wrong baseDefs');
  const badLeaf = SP.checkLeafWasm(
    {
      name: 'bad-leaf',
      baseAdts: 0,
      baseDefs: 2,
      adts: [],
      decls: [],
      main: { tag: 'gvar', idx: 1 },
      mainTy: SP.tyStr,
    },
    wasm
  );
  assert.equal(badLeaf.ok, false, 'Stateful checkLeafWasm must reject cross-module type mismatch');
  count += 2;

  return count;
}

function testSlmZeroCopyAndWarmLatencyGate() {
  const sfAiDir = path.resolve(__dirname, '..', '..', '..', '..', 'starter-files', 'ai');
  if (!fs.existsSync(sfAiDir)) {
    return 'skipped-no-starter-files';
  }
  const slmSrc = [
    'use context url-file("/starter-files/ai", "../libraries/core.arr")',
    'corpus = "she swallowed the cat to catch the bird she swallowed the bird to catch the spider"',
    'model = stat-lang-model(corpus)',
    'next-words = completions(model, "she swallowed")',
    'next-words',
    'examples:',
    '  next-words.get-column("next-word") is [list: "the"]',
    '  next-words.get-column("probability") is [list: 1]',
    'end',
  ].join('\n');
  const uri = path.join(sfAiDir, 'slm-gate.arr');
  const session = new SP.StaticModuleSession();

  const coldComp = SP.compileStatic(slmSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });
  const totalDagWireBytes = coldComp.wire.length;
  const leafWireBytes = SP.encodeModuleUnit(coldComp.dag.leaf).length;
  const leafJsBytes = Buffer.byteLength(coldComp.leafJs, 'utf8');

  assert.equal(
    totalDagWireBytes < 2 * 1024 * 1024,
    true,
    `Expected zero-copy total DAG wire < 2MB, got ${totalDagWireBytes} bytes`
  );
  assert.equal(
    leafWireBytes < 30 * 1024,
    true,
    `Expected leaf wire < 30KB, got ${leafWireBytes} bytes`
  );
  assert.equal(
    leafJsBytes < 100 * 1024,
    true,
    `Expected leaf JS < 100KB, got ${leafJsBytes} bytes`
  );

  SP.compileStatic(slmSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });

  const replSrc = slmSrc + '\ncompletions(model, "she swallowed the").get-column("next-word")';
  const t0 = performance.now();
  const warmComp = SP.compileStatic(replSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });
  const warmMs = performance.now() - t0;
  assert.equal(
    warmMs < 100,
    true,
    `Expected warm compile+checkLeaf+codegen < 100ms, got ${warmMs.toFixed(1)}ms`
  );

  const warmRes = SP.evalStaticProgramSync(warmComp.ir);
  assert.equal(warmRes.exitCode, 0);
  assert.equal(warmRes.checkResults.passed, 2);
  assert.equal(warmRes.checkResults.failed, 0);
  return `ok(dagWire=${(totalDagWireBytes / 1024).toFixed(1)}KB,leafJs=${(leafJsBytes / 1024).toFixed(1)}KB,warm=${warmMs.toFixed(1)}ms)`;
}

async function testTypedJsFfiAndTypescriptBoundary(wasm) {
  const cp = require('child_process');
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-ffi-ts-'));
  try {
    const ffiDtsPath = path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'static', 'ffi.d.ts');
    const tscBin = path.resolve(__dirname, '..', '..', 'src', 'ts-compiler', 'node_modules', '.bin', 'tsc');
    assert.equal(fs.existsSync(ffiDtsPath), true);
    assert.equal(fs.existsSync(tscBin), true);

    const nmDir = path.join(tmpDir, 'node_modules', 'static-pyret');
    fs.mkdirSync(nmDir, { recursive: true });
    fs.copyFileSync(ffiDtsPath, path.join(nmDir, 'ffi.d.ts'));
    fs.writeFileSync(
      path.join(nmDir, 'package.json'),
      JSON.stringify({
        name: 'static-pyret',
        version: '0.0.1',
        exports: { './ffi': { types: './ffi.d.ts', default: './ffi.js' } },
      }),
      'utf8'
    );

    const goodTsPath = path.join(tmpDir, 'user-lib.ts');
    fs.writeFileSync(
      goodTsPath,
      [
        "import { Awaitable, definePyretModule, PNumber, POpaque, t } from 'static-pyret/ffi';",
        '',
        "interface AccState { total: number; readonly label: string }",
        "const Acc = t.opaque<'Acc', AccState>('Acc');",
        "const Color = t.imported({ builtin: 'color' }, 'Color');",
        '',
        'export default definePyretModule({',
        "  requires: { lists: { builtin: 'lists' } },",
        '  provides: {',
        '    types: {',
        '      Acc,',
        '      NumPair: t.tuple([t.num, t.num]),',
        '    },',
        '    values: {',
        "      'make-acc': t.fn([t.str, t.num], Acc),",
        "      'add-acc': t.fn([Acc, t.num], t.num),",
        "      'acc-summary': t.fn([Acc], t.record({ label: t.str, total: t.num })),",
        "      'async-fold-with-delay': t.forall(['A', 'B'], ([A, B]) =>",
        '        t.fn([t.fn([B, A], B), B, t.list(A)], B)',
        '      ),',
        "      'maybe-red': t.fn([Color, t.bool], t.option(t.num)),",
        "      'split-pair': t.pyret('(Number -> { Number; Number })'),",
        '    },',
        '  },',
        '  setup(rt, deps) {',
        '    void deps;',
        '    return {',
        "      'make-acc': (label, init): POpaque<'Acc', AccState> =>",
        "        rt.opaque('Acc', { total: rt.toFloat(init), label }),",
        "      'add-acc': (acc, delta): PNumber => {",
        "        const st = rt.unwrapOpaque(acc, 'Acc');",
        '        st.total += rt.toFloat(delta);',
        '        return rt.int(st.total);',
        '      },',
        "      'acc-summary': (acc) => {",
        "        const st = rt.unwrapOpaque(acc, 'Acc');",
        '        return rt.record({ label: st.label, total: rt.int(st.total) });',
        '      },',
        "      'async-fold-with-delay': async (stepFn, initVal, xs) => {",
        '        let cur = initVal;',
        '        for (const item of rt.toArray(xs)) {',
        '          await new Promise((r) => setTimeout(r, 1));',
        '          cur = await stepFn(cur, item);',
        '        }',
        '        return cur;',
        '      },',
        "      'maybe-red': (col, keep) => (keep ? rt.some(col.fields[0] as PNumber) : rt.none()),",
        "      'split-pair': (n: PNumber): Awaitable<any> => rt.tuple([n, rt.numMul(n, rt.int(2))]),",
        '    };',
        '  },',
        '});',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'tsconfig.good.json'),
      JSON.stringify({
        compilerOptions: {
          target: 'ES2020',
          module: 'node16',
          moduleResolution: 'node16',
          strict: true,
          outDir: tmpDir,
          skipLibCheck: true,
        },
        files: ['user-lib.ts'],
      }),
      'utf8'
    );

    cp.execFileSync(tscBin, ['-p', path.join(tmpDir, 'tsconfig.good.json')], {
      cwd: tmpDir,
      encoding: 'utf8',
    });
    assert.equal(fs.existsSync(path.join(tmpDir, 'user-lib.js')), true);

    const badCases = [
      [
        'raw-js-number-returned-as-PNumber',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          'export default definePyretModule({',
          '  provides: { values: { bad: t.fn([t.num], t.num) } },',
          '  setup(_rt) { return { bad: (_x) => 42 }; },',
          '});',
        ].join('\n'),
      ],
      [
        'undefined-returned-as-PNothing',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          'export default definePyretModule({',
          '  provides: { values: { bad: t.fn([], t.nothing) } },',
          '  setup(_rt) { return { bad: () => undefined }; },',
          '});',
        ].join('\n'),
      ],
      [
        'wrong-opaque-tag-returned',
        [
          "import { definePyretModule, t } from 'static-pyret/ffi';",
          "const Right = t.opaque<'Right', number>('Right');",
          'export default definePyretModule({',
          '  provides: { types: { Right }, values: { bad: t.fn([], Right) } },',
          "  setup(rt) { return { bad: () => rt.opaque('Wrong', 1) }; },",
          '});',
        ].join('\n'),
      ],
    ];

    for (const [bName, bSrc] of badCases) {
      const bFile = path.join(tmpDir, `bad-${bName}.ts`);
      const bCfg = path.join(tmpDir, `tsconfig.${bName}.json`);
      fs.writeFileSync(bFile, bSrc, 'utf8');
      fs.writeFileSync(
        bCfg,
        JSON.stringify({
          compilerOptions: {
            target: 'ES2020',
            module: 'node16',
            moduleResolution: 'node16',
            strict: true,
            noEmit: true,
            skipLibCheck: true,
          },
          files: [path.basename(bFile)],
        }),
        'utf8'
      );
      let rejectedOut = '';
      try {
        cp.execFileSync(tscBin, ['-p', bCfg], { cwd: tmpDir, encoding: 'utf8', stdio: 'pipe' });
      } catch (e) {
        rejectedOut = String((e && e.stdout) || (e && e.stderr) || e);
      }
      assert.equal(
        rejectedOut.includes('TS2322'),
        true,
        `Expected TS2322 FFI boundary rejection for '${bName}', got: ${rejectedOut}`
      );
    }

    const appPath = path.join(tmpDir, 'app.arr');
    const appSrc = [
      'use context static-pyret',
      'import js-file("./user-lib") as U',
      'import color as C',
      '',
      'fun deep-step(acc :: Number, x :: Number) -> Number:',
      '  fun countdown(k :: Number) -> Number:',
      '    if k <= 0: 0',
      '    else: 1 + countdown(k - 1)',
      '    end',
      '  end',
      '  acc + countdown(x)',
      'end',
      '',
      'block:',
      '  h :: U.Acc = U.make-acc("score", 10)',
      '  t1 = U.add-acc(h, 5)',
      '  t2 = U.add-acc(h, 25)',
      '  sumRec = U.acc-summary(h)',
      '  folded = U.async-fold-with-delay(deep-step, 0, [list: 4, 250, 6])',
      '  optR = U.maybe-red(C.red, true)',
      '  optN = U.maybe-red(C.blue, false)',
      '  pr :: U.NumPair = U.split-pair(21)',
      '  {t1; t2; sumRec.label; sumRec.total; folded; is-some(optR); is-none(optN); pr.{1}; to-repr(h)}',
      'end',
    ].join('\n');
    fs.writeFileSync(appPath, appSrc, 'utf8');

    const session = new SP.StaticModuleSession();
    const compiled = SP.compileStatic(appSrc, {
      uri: appPath,
      filePath: appPath,
      baseDir: tmpDir,
      session,
    });
    assert.equal(SP.checkDagWasm(compiled.dag, wasm).ok, true);
    assert.equal(SP.checkDagCli(compiled.dag).ok, true);

    const leanRes = SP.evalProgramWasm(compiled.ir, 100000, wasm);
    assert.equal(leanRes.kind, 'done');
    assert.equal(leanRes.outcome.status, 'dyn-err');
    assert.equal(leanRes.outcome.err, 'unmodeled-host');

    const badOpaqueTypeSrc = [
      'use context static-pyret',
      'import js-file("./user-lib") as U',
      'U.add-acc(42, 1)',
    ].join('\n');
    assert.throws(() => {
      SP.compileStatic(badOpaqueTypeSrc, { uri: path.join(tmpDir, 'bad-opaque.arr'), baseDir: tmpDir });
    });

    const jsRes = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 3 }, compiled.js);
    assert.equal(jsRes.outcome.status, 'val');
    const el = jsRes.outcome.value.elems;
    assert.equal(el[0].val.num, 15n);
    assert.equal(el[1].val.num, 40n);
    assert.equal(el[2].val, 'score');
    assert.equal(el[3].val.num, 40n);
    assert.equal(el[4].val.num, 260n);
    assert.equal(el[5].val, true);
    assert.equal(el[6].val, true);
    assert.equal(el[7].val.num, 42n);
    assert.equal(el[8].val, '<opaque:Acc>');

    const outBundle = path.join(tmpDir, 'standalone-app.js');
    SP.buildStaticStandaloneFile(appPath, outBundle);
    const cliOut = cp.execFileSync(process.execPath, [outBundle], { cwd: tmpDir, encoding: 'utf8' });
    assert.equal(typeof cliOut, 'string');

    const vscodeSampleDir = path.resolve(__dirname, '..', '..', '..', 'vscode', 'sampleFiles');
    if (fs.existsSync(path.join(vscodeSampleDir, 'jsfile-importer.arr'))) {
      const leg1 = await SP.compileStaticFile(path.join(vscodeSampleDir, 'jsfile-importer.arr'), {
        requireContextHeader: false,
      });
      assert.equal(SP.checkDagWasm(leg1.dag, wasm).ok, true);
      const leg1Val = await SP.evalStaticProgramAsync(leg1.ir, {}, leg1.js);
      assert.equal(leg1Val.outcome.status, 'val');
      assert.equal(leg1Val.outcome.value.val.num, 42n);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testExtractedTroveFfiLibraries(wasm) {
  const csvAndImageSrc = [
    'use context static-pyret',
    'import csv as CSV',
    'import csv-lib as CL',
    'import gdrive-sheets as GS',
    'import image as I',
    'import reactors as R',
    'import option as O',
    'import either as E',
    '',
    'block:',
    '  rawCsv = "\\uFEFF# leading comment\\r\\nname;note;qty\\r\\n\\r\\n  \\"Ada\\"\\"L.\\"  ; \\"line1\\nline2\\" ; 12 \\r\\n# mid comment\\r\\nGrace;hopper;7\\r\\nExtra;ignored;99"',
    '  rows = CL.parse-string(rawCsv, { delimiter: ";", trim: true, comment: "#", ignore-empty: true, max-rows: 3 })',
    '  t1 = load-table: label :: String, score :: Number',
    '    source: CSV.csv-table-str("header-row: false,10\\nalpha,25", { header-row: false, infer-content: true, orig-headers: O.some([raw-array: "header-row: false", "score"]) })',
    '  end',
    '  tUrl = load-table: k :: String, v :: Number',
    '    source: CSV.csv-table-url("https://example.test/data.csv", { header-row: true, infer-content: true })',
    '  end',
    '  ss = GS.load-spreadsheet("MOCK_SHEET_ID")',
    '  names = ss.sheet-names()',
    '  ws = ss.sheet-by-index(1, false)',
    '  tSheet = load-table: team :: String, pts :: Number',
    '    source: ws',
    '  end',
    '  c1 = I.circle(16, "solid", "red")',
    '  c2 = I.circle(16, "solid", "red")',
    '  c3 = I.circle(16, "solid", "blue")',
    '  eqSame = (c1 == c2) and equal-always(c1, c2)',
    '  neqDiff = (c1 <> c3)',
    '  pxMid = I.color-at-position(c1, 16, 16)',
    '  diffZero = E.is-right(I.images-difference(c1, c2))',
    '  txtImg = I.text("Pyret", 18, "black")',
    '  rc = reactor:',
    '    init: 0,',
    '    on-tick: lam(n): n + 1 end,',
    '    stop-when: lam(n): n >= 3 end',
    '  end',
    '  tr = R.simulate-trace(rc, 10)',
    '  {',
    '    raw-array-length(rows);',
    '    raw-array-get(raw-array-get(rows, 1), 0);',
    '    raw-array-get(raw-array-get(rows, 1), 1);',
    '    t1.length();',
    '    t1.row-n(1)["score"];',
    '    tUrl.length();',
    '    tSheet.length();',
    '    eqSame;',
    '    neqDiff;',
    '    I.image-width(txtImg) > 0;',
    '    diffZero;',
    '    tr.length()',
    '  }',
    'end',
  ].join('\n');

  const compiled = SP.compileStatic(csvAndImageSrc, { uri: 'trove-ffi-check.arr' });
  assert.equal(SP.checkDagWasm(compiled.dag, wasm).ok, true);
  assert.equal(SP.checkDagCli(compiled.dag).ok, true);

  const mockHtmlView =
    '<html><body><script>items.push({name: "Overview", gid: "0"}); items.push({name: "Scores", gid: "42"})</script></body></html>';
  const urlFiles = {
    'https://example.test/data.csv': 'k,v\nx,1\ny,2\nz,3\n',
    'https://docs.google.com/spreadsheets/d/MOCK_SHEET_ID/htmlview': mockHtmlView,
    'https://docs.google.com/spreadsheets/d/MOCK_SHEET_ID/export?format=csv&gid=42': 'Alpha,100\nBeta,200\n',
  };

  const res = await SP.evalStaticProgramAsync(compiled.ir, { urlFiles }, compiled.js);
  assert.equal(res.outcome.status, 'val');
  const elems = res.outcome.value.elems;
  assert.equal(elems[0].val.num, 3n);
  assert.equal(elems[1].val, 'Ada"L.');
  assert.equal(elems[2].val, 'line1\nline2');
  assert.equal(elems[3].val.num, 2n);
  assert.equal(elems[4].val.num, 25n);
  assert.equal(elems[5].val.num, 3n);
  assert.equal(elems[6].val.num, 2n);
  assert.equal(elems[7].val, true);
  assert.equal(elems[8].val, true);
  assert.equal(elems[9].val, true);
  assert.equal(elems[10].val, true);
  assert.equal(elems[11].val.num, 4n);

  const badCsvSrc = [
    'use context static-pyret',
    'import csv-lib as CL',
    'CL.parse-string("a,\\"unterminated\\nb,c", {})',
  ].join('\n');
  const badCsvComp = SP.compileStatic(badCsvSrc, { uri: 'bad-csv-quote.arr' });
  assert.equal(SP.checkDagWasm(badCsvComp.dag, wasm).ok, true);
  const badCsvRes = await SP.evalStaticProgramAsync(badCsvComp.ir, {}, badCsvComp.js);
  assert.equal(badCsvRes.outcome.status, 'dyn-err');
}

async function testSessionTransitiveReachabilityAndStandaloneRequire(wasm) {
  SP.compileStatic(
    ['use context static-pyret', 'import filesystem as FS', 'import csv-lib as CL', 'CL.parse-string("a,b\\n1,2", {})'].join('\n'),
    { uri: 'default-sess-host.arr' }
  );
  const emptyAfterHost = SP.compileStatic(
    ['use context empty-context', '1 + 2'].join('\n'),
    { uri: 'default-sess-empty.arr' }
  );
  assert.equal(emptyAfterHost.dag.modules.length, 0);
  const emptyWasm = SP.evalDagWasm(emptyAfterHost.dag, 50000, wasm);
  assert.equal(emptyWasm.kind, 'done');
  assert.deepEqual(emptyWasm.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 3n, den: 1n } },
  });

  const sharedSess = new SP.StaticModuleSession();
  SP.compileStatic(
    ['use context starter2024', 'import filesystem as FS', 'import csv-lib as CL', '[list: 1, 2].length()'].join('\n'),
    { uri: 'shared-with-fs.arr', session: sharedSess }
  );
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove:filesystem'), true);
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove-js:csv-lib'), true);
  const starterModRef = sharedSess.modules.find((m) => m.key === 'trove:starter2024');
  assert.equal(Boolean(starterModRef), true);

  const afterEvict = SP.compileStatic(
    ['use context starter2024', '[list: 10, 20, 30].length()'].join('\n'),
    { uri: 'shared-without-fs.arr', session: sharedSess }
  );
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove:filesystem'), false);
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove-js:csv-lib'), false);
  assert.equal(sharedSess.modules.find((m) => m.key === 'trove:starter2024'), starterModRef);
  const afterEvictWasm = SP.evalDagWasm(afterEvict.dag, 200000, wasm);
  assert.equal(afterEvictWasm.kind, 'done');
  assert.equal(afterEvictWasm.outcome.value.val.num, 3n);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p7-req-'));
  try {
    const ffiPath = path.join(tmpDir, 'node-path-ffi.js');
    fs.writeFileSync(
      ffiPath,
      [
        'const { definePyretModule, t } = require("static-pyret/ffi");',
        'const nodePath = require("path");',
        'module.exports = definePyretModule({',
        '  provides: { values: { base: t.fn([t.String], t.String) } },',
        '  setup() { return { base: function(p) { return nodePath.basename(p); } }; }',
        '});',
      ].join('\n'),
      'utf8'
    );
    const appPath = path.join(tmpDir, 'app.arr');
    fs.writeFileSync(
      appPath,
      [
        'use context static-pyret',
        'import js-file("node-path-ffi.js") as NP',
        'print(NP.base("/alpha/beta/standalone-ok.arr"))',
      ].join('\n'),
      'utf8'
    );
    const outBundle = path.join(tmpDir, 'app.jarr');
    SP.buildStaticStandaloneFile(appPath, outBundle, { checks: 'none', checkMode: false });
    const cp = require('child_process');
    const stdout = cp.execFileSync(process.execPath, [outBundle], { encoding: 'utf8' });
    assert.equal(stdout.trim(), 'standalone-ok.arr');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  const lezerSyntaxComp = SP.compileStatic(
    [
      'use context static-pyret',
      'include tables',
      'type Fill = "solid"',
      'fun get-k<R, C>(t0 :: Table<{ [C] :: Number, "a b" :: Fill | R }>, key :: C) -> Number:',
      '  t0.row-n(0)[key]',
      'end',
      't = table: x :: Number, "a b" :: Fill, "col 1" :: Number',
      '  row: 35, "solid", 7',
      'end',
      't2 = select "col 1" from t end',
      'get-k(t, "x") + (extract "col 1" from t2 end).first',
    ].join('\n'),
    { uri: 'lezer-static-syntax.arr' }
  );
  const lezerSyntaxRes = SP.evalStaticProgramSync(lezerSyntaxComp.ir);
  assert.equal(lezerSyntaxRes.outcome.value.val.num, 42n);

  assert.throws(
    () => SP.compileStatic('use context static-pyret\nif x = 1:\n  2\nelse:\n  3\nend\n', { uri: 'bad-if.arr' }),
    (err) => err && typeof err.message === 'string' && err.message.includes("use '=='")
  );
  assert.throws(
    () => SP.compileStatic('use context static-pyret\n"unterminated', { uri: 'bad-str.arr' }),
    (err) => err && err.name === 'PyretParseError'
  );
}

function testTroveExportSemanticsParity(wasm) {
  assert.throws(() => SP.compileStatic('use context empty-context\nimport lists as L\nL.some(1)\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport lists as L\nL.left(1)\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport sets as S\nS.pick-none\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport sets as S\nS.set-elem-lt\n'));
  assert.throws(() => SP.compileStatic('use context empty-context\nimport world as W\nW.circle\n'));
  assert.throws(() =>
    SP.compileStatic('use context empty-context\ninclude mymod\ncircle(10, "solid", "red")\n', {
      modules: {
        mymod: 'use context empty-context\nprovide *\nprovide-types *\ninclude image\n',
      },
    })
  );
  const imgTypedComp = SP.compileStatic(
    'use context empty-context\ninclude image-typed\nimage-width(circle(10, "solid", "red"))\n'
  );
  assert.equal(SP.checkDagWasm(imgTypedComp.dag, wasm).ok, true);
  assert.equal(SP.evalStaticProgramSync(imgTypedComp.ir).outcome.value.val.num, 20n);
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const workloads = buildMultiModuleWorkloads();
  for (const w of workloads) {
    await verifyWorkloadAllWays(w, wasm);
  }
  await testSessionCachingInvalidationAndIsolation(wasm);
  const tamperCount = testModuleDagTamperRejection(wasm);
  const slmStatus = testSlmZeroCopyAndWarmLatencyGate();
  await testTypedJsFfiAndTypescriptBoundary(wasm);
  await testExtractedTroveFfiLibraries(wasm);
  await testSessionTransitiveReachabilityAndStandaloneRequire(wasm);
  testTroveExportSemanticsParity(wasm);
  console.log(
    `PHASE7_SUITE_OK: dag_6way=${workloads.length} session_cache=ok tamper=${tamperCount} js_ffi=ok trove_ffi=ok slm=${slmStatus}`
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
