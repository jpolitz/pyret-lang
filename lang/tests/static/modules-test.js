const assert = require('node:assert/strict');
const cp = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const { SP, fmt, runPyretCli, runMain } = require('./harness');

function buildMultiModuleWorkloads() {
  return [
    {
      name: 'diamond-shared-val-and-ref',
      files: {
        'base.arr': [
          'use static prelude',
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
          'use static prelude',
          'provide: left-step end',
          'import file("base.arr") as B',
          'left-init = B.bump(2)',
          'fun left-step() -> Number:',
          '  left-init + B.bump(1)',
          'end',
        ].join('\n'),
        'right.arr': [
          'use static prelude',
          'provide: right-step end',
          'import file("base.arr") as B',
          'right-init = B.bump(3)',
          'fun right-step() -> Number:',
          '  right-init + B.read-count()',
          'end',
        ].join('\n'),
      },
      main: [
        'use static prelude',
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
          'use static prelude',
          'provide *',
          'provide-types *',
          'data TagBox<A>:',
          '  | tag-box(label :: String, val :: A)',
          'sharing:',
          '  method describe(self) -> String:',
          '    [string: self.label, ":", to-repr(self.val)]',
          '  end',
          'end',
          'id-val = lam<T>(x :: T) -> T: x end',
          'fun wrap-pair<X, Y>(a :: X, b :: Y) -> { X; Y }:',
          '  { id-val(a); id-val(b) }',
          'end',
        ].join('\n'),
      },
      main: [
        'use static prelude',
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
      name: 'cross-module-refinements-phase1-and-phase2',
      files: {
        'ref-defs.arr': [
          'use static prelude',
          'provide:',
          '  by-len,',
          '  nth-safe,',
          '  mk-meters,',
          '  type Pos,',
          '  type Meters,',
          '  type SortedBy,',
          '  type ValidIdx',
          'end',
          'refine Pos from Number(n): n > 0 end',
          'refine Meters from Number',
          'fun mk-meters(n :: Number) -> Meters: n as Meters end',
          'fun is-sorted-by<A>(k :: (A -> Number), xs :: List<A>) -> Boolean:',
          '  cases (List) xs:',
          '    | empty => true',
          '    | link(a, r) =>',
          '      cases (List) r:',
          '        | empty => true',
          '        | link(b, _) => (k(a) <= k(b)) and is-sorted-by(k, r)',
          '      end',
          '  end',
          'end',
          'refine SortedBy<A>(key :: (A -> Number)) from List<A>(xs):',
          '  is-sorted-by(key, xs)',
          'end',
          'refine ValidIdx<A>(xs :: List<A>) from Number(i):',
          '  (0 <= i) and (i < xs.length())',
          'end',
          'fun by-len(s :: String) -> Number: string-length(s) end',
          'fun nth-safe<A>(xs :: List<A>, i :: ValidIdx(xs)) -> A:',
          '  xs.get(i)',
          'end',
        ].join('\n'),
      },
      main: [
        'use static prelude',
        'import file("ref-defs.arr") as RD',
        'p :: RD.Pos = 7',
        'm :: RD.Meters = RD.mk-meters(12)',
        'words :: RD.SortedBy(RD.by-len) = [list: "a", "hi", "pyret"]',
        'picked = RD.nth-safe(words, 2)',
        'check "cross-module refine checks":',
        '  (p + m) is 19',
        '  picked is "pyret"',
        '  (0 as RD.Pos) raises "Pos"',
        '  ([list: "long", "x"] as RD.SortedBy(RD.by-len)) raises "SortedBy"',
        '  RD.nth-safe(words, 9) raises "ValidIdx"',
        'end',
        '{ p + m; picked }',
      ].join('\n'),
    },
    {
      name: 'mutual-fun-groups-interleaved-with-val-decls',
      files: {
        'parity.arr': [
          'use static prelude',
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
        'use static prelude',
        'import file("parity.arr") as P',
        'x = P.base-offset',
        'y = P.tag-even(6)',
        '{ x; y }',
      ].join('\n'),
    },
    {
      name: 'diamond-adt-reexport-fixed',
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
      name: 'diamond-mut-var-init-fixed',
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
          "  trace := string-append(trace, \":base\")",
          "  counter",
          "end",
          "",
          "fun bump(delta :: Number) -> Number:",
          "  block:",
          "    counter := counter + delta + rec-work(3)",
          "    trace := string-append(trace, \":b\")",
          "    counter",
          "  end",
          "end",
          "",
          "mid-val = bump(10)",
          "",
          "fun read-log() -> String:",
          "  [string: trace, \"=\", (counter + mid-val) - seed-val]",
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
      name: 'selective-export-hidden-adt-closure',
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
      name: 'empty-context-shadow-builtin-names',
      files: {
        'shadow_defs.arr': [
          "",
          "use static empty-context",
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
      name: 'cross-mod-obj-method-extend',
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
      name: 'provide-deferred-dot-and-empty-ctx-template',
      files: {
        'empty_todo.arr': [
          "use static empty-context",
          "provide {",
          "  todo: lam(x :: Number) -> Number: ... end,",
          "  k: 8",
          "} end",
        ].join('\n'),
        'deferred_prov.arr': [
          "use static prelude",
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
      name: 'custom-use-context-diamond',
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
          "use static context file(\"ctx.arr\")",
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
        "use static file(\"ctx.arr\")",
        "import file(\"worker.arr\") as W",
        "cases (Outcome<Number>) W.compute(21):",
        "  | ok-val(n) => wrap-ok(n + 1)",
        "  | err-msg(s) => err-msg(s)",
        "end",
      ].join('\n'),
    },
    {
      name: 'nested-submodule-reexport-hiding',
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
      name: 'crossmod-reordered-poly-key-row-explicit',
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
      name: 'crossmod-poly-record-coercion-diamond',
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
      name: 'cross-module-imported-obj-poly-meth',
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
      name: 'empty-ctx-tbl-col-and-builtin-reexport-and-data-alias-checker',
      files: {
        'empty-tbl.arr': [
          'use static empty-context',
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
  const ensureStaticHdr = (s) => (/^\s*use\s+/.test(s) ? s : `use static prelude\n${s}`);
  const mainSrc = ensureStaticHdr(workload.main);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `sp-p7-${workload.name}-`));
  try {
    for (const [rel, content] of Object.entries(workload.files)) {
      fs.writeFileSync(path.join(tmpDir, rel), ensureStaticHdr(content), 'utf8');
    }
    const mainPath = path.join(tmpDir, 'main.arr');
    fs.writeFileSync(mainPath, mainSrc, 'utf8');

    const session = new SP.StaticModuleSession();
    const compiled = SP.compileStatic(mainSrc, {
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

    const jsCachedSync = await SP.evalStaticProgramAsync(compiled.ir);
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsCachedSync.outcome), true);
    if (jsCachedSync.checkResults) {
      assert.equal(jsCachedSync.checkResults.failed, 0, `[${workload.name}] check failures: ${fmt(jsCachedSync.checkResults)}`);
    }

    const jsBundleSync = await SP.evalStaticProgramAsync(compiled.dag, undefined, compiled.js);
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
      ['use static prelude', 'provide: k end', 'k = 100'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      midFile,
      ['use static prelude', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: B.k + x end'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      sideFile,
      ['use static prelude', 'provide: tag end', 's = print("SIDE_RAN\\n")', 'tag = 7'].join('\n'),
      'utf8'
    );

    const session = new SP.StaticModuleSession();
    const srcA1 = ['use static prelude', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(5) + S.tag'].join('\n');
    const c1 = SP.compileStatic(srcA1, { uri: mainA, baseDir: tmpDir, session });
    const r1 = await SP.evalStaticProgramAsync(c1.ir);
    assert.deepEqual(r1.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 112n, den: 1n } } });
    assert.equal(r1.stdout, 'SIDE_RAN\n');

    const snapRefs1 = session.modules.slice();
    const baseIdx = session.modules.findIndex((m) => m.key.includes('base.arr'));
    const midIdx = session.modules.findIndex((m) => m.key.includes('mid.arr'));
    const sideIdx = session.modules.findIndex((m) => m.key.includes('side.arr'));
    assert.equal(baseIdx >= 0 && midIdx > baseIdx && sideIdx > midIdx, true);

    const srcA2 = ['use static prelude', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(20) + S.tag'].join('\n');
    const c2 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    assert.equal(session.modules.length, snapRefs1.length);
    for (let i = 0; i < snapRefs1.length; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Expected cached module ${i} to be reused identically`);
      assert.equal(c2.jsModuleFactories[i], c1.jsModuleFactories[i], `Expected cached JS factory ${i} to be reused`);
    }
    const r2 = await SP.evalStaticProgramAsync(c2.ir);
    assert.deepEqual(r2.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 127n, den: 1n } } });
    assert.equal(r2.stdout, 'SIDE_RAN\n');

    fs.writeFileSync(
      midFile,
      ['use static prelude', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: (B.k * 2) + x end'].join('\n'),
      'utf8'
    );
    const c3 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    for (let i = 0; i <= baseIdx; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Prefix module ${i} up to base.arr must remain cached`);
    }
    assert.notEqual(session.modules[midIdx], snapRefs1[midIdx], 'Edited mid.arr must be recompiled');
    const r3 = await SP.evalStaticProgramAsync(c3.ir);
    const r3Wasm = SP.evalLeafWasm(c3.dag.leaf, 400000, wasm);
    assert.equal(r3Wasm.kind, 'done');
    assert.equal(SP.outcomesMatch(r3Wasm.outcome, r3.outcome), true);
    assert.deepEqual(r3.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 227n, den: 1n } } });

    const srcNoSide = ['use static prelude', 'import file("mid.arr") as M', 'M.compute(1)'].join('\n');
    const c4 = SP.compileStatic(srcNoSide, { uri: mainB, baseDir: tmpDir, session });
    assert.equal(session.modules.some((m) => m.key.includes('side.arr')), false, 'Unimported user module side.arr must be truncated');
    const r4 = await SP.evalStaticProgramAsync(c4.ir);
    assert.equal(r4.stdout, '', 'Unimported side.arr must not execute or print');
    assert.deepEqual(r4.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 201n, den: 1n } } });

    const subDir = path.join(tmpDir, 'virt-sub');
    fs.mkdirSync(subDir, { recursive: true });
    fs.writeFileSync(path.join(subDir, 'disk_dep.arr'), 'use static prelude\nprovide *\nh = 123\n', 'utf8');
    const cVirt = SP.compileStatic('use static prelude\nimport file("virt.arr") as V\nV.ans\n', {
      baseDir: subDir,
      modules: {
        'virt.arr': 'use static prelude\nprovide *\nimport file("disk_dep.arr") as D\nans = D.h + 1\n',
      },
    });
    assert.equal((await SP.evalStaticProgramAsync(cVirt.ir, undefined, cVirt.js)).outcome.value.val.num, 124n);

    const diskCacheDir = path.join(tmpDir, 'disk-cache');
    const cachedEntry = path.join(tmpDir, 'cached_entry.arr');
    fs.writeFileSync(cachedEntry, 'use static prelude\n10\n', 'utf8');
    const dc1 = SP.compileStatic(fs.readFileSync(cachedEntry, 'utf8'), { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal((await SP.evalStaticProgramAsync(dc1.ir, undefined, dc1.js)).outcome.value.val.num, 10n);
    const dcMem = SP.compileStatic('use static prelude\n99\n', { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal((await SP.evalStaticProgramAsync(dcMem.ir, undefined, dcMem.js)).outcome.value.val.num, 99n);
    const origSt = fs.statSync(cachedEntry);
    fs.writeFileSync(cachedEntry, 'use static prelude\n20\n', 'utf8');
    fs.utimesSync(cachedEntry, origSt.atime, origSt.mtime);
    const dc2 = SP.compileStatic(fs.readFileSync(cachedEntry, 'utf8'), { filePath: cachedEntry, compiledDir: diskCacheDir });
    assert.equal((await SP.evalStaticProgramAsync(dc2.ir, undefined, dc2.js)).outcome.value.val.num, 20n);

    const virtMain = path.join(tmpDir, 'virt_cache_main.arr');
    fs.writeFileSync(virtMain, 'use static prelude\nimport virtdep as V\nV.x + 1\n', 'utf8');
    const vc1 = await SP.evalStaticString(fs.readFileSync(virtMain, 'utf8'), {
      uri: virtMain,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
      modules: { virtdep: 'use static prelude\nprovide: x end\nx = 10\n' },
    });
    assert.equal(vc1.outcome.value.val.num, 11n);
    const vc2 = await SP.evalStaticString(fs.readFileSync(virtMain, 'utf8'), {
      uri: virtMain,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
      modules: { virtdep: 'use static prelude\nprovide: x end\nx = 50\n' },
    });
    assert.equal(vc2.outcome.value.val.num, 51n);

    const relocBody = [
      'import image as I',
      'fun bad-dot(r :: Number): I.circle(r, "solid", "blac") end',
      'bad-dot(10)',
    ].join('\n');
    const relA = SP.compileStatic(`use static prelude\n\n${relocBody}`, {
      uri: '/alpha/one/reloc-unit.arr',
      checks: 'none',
      checkMode: false,
    });
    const relB = SP.compileStatic(`use static prelude\nimport file("extra.arr") as EX\n${relocBody}`, {
      uri: '/beta/two/completely-different.arr',
      checks: 'none',
      checkMode: false,
      modules: {
        '/beta/two/extra.arr': [
          'use static prelude',
          'provide *',
          'provide-types *',
          'data PadA: | pa1 | pa2(v :: Number) end',
          'data PadB: | pb1 end',
          'fun pad-fn(x :: Number): x + 99 end',
        ].join('\n'),
      },
    });
    assert.equal(relA.leafJs.includes('reloc-unit.arr'), false);
    assert.notEqual(relA.dag.leaf.baseDefs, relB.dag.leaf.baseDefs);
    assert.notEqual(relA.dag.leaf.baseAdts, relB.dag.leaf.baseAdts);
    assert.equal(relA.leafJs, relB.leafJs);
    const relRt = SP.createRuntime();
    const relocatedOverrides = [...relA.jsModuleFactories.map(() => undefined), '/moved/custom/location.arr'];
    const relocatedEntries = SP.instantiateLinkedFactories(
      [...relA.jsModuleFactories, relA.leafFactory],
      relRt,
      relocatedOverrides
    );
    let relErr = null;
    try {
      await relRt.runAsync(relocatedEntries);
    } catch (e) {
      relErr = e;
    }
    assert.notEqual(relErr, null);
    assert.equal(
      Array.isArray(relErr.pyretStack) && relErr.pyretStack.some((s) => s.includes('/moved/custom/location.arr:4:')),
      true
    );

    const csvFile = path.join(tmpDir, 'scores.csv');
    const csvEntry = path.join(tmpDir, 'csv_cache_main.arr');
    fs.writeFileSync(csvFile, 'pts\n11\n', 'utf8');
    fs.writeFileSync(
      csvEntry,
      'use static prelude\nresource csv-file(".", "scores.csv") as scores\nscores.row-n(0)["pts"]\n',
      'utf8'
    );
    const cc1 = await SP.evalStaticString(fs.readFileSync(csvEntry, 'utf8'), {
      uri: csvEntry,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
    });
    assert.equal(cc1.outcome.value.val.num, 11n);
    fs.writeFileSync(csvFile, 'pts\n88\n', 'utf8');
    const cc2 = await SP.evalStaticString(fs.readFileSync(csvEntry, 'utf8'), {
      uri: csvEntry,
      baseDir: tmpDir,
      compiledDir: diskCacheDir,
    });
    assert.equal(cc2.outcome.value.val.num, 88n);

    const mutVarMod = path.join(tmpDir, 'mut_var_mod.arr');
    fs.writeFileSync(
      mutVarMod,
      'use static prelude\nprovide { secret: secret, read-secret: read-secret } end\nvar secret :: Number = 10\nfun read-secret() -> Number: secret end\n',
      'utf8'
    );
    assert.throws(() => {
      SP.compileStatic(
        'use static prelude\ninclude file("mut_var_mod.arr")\nblock:\n  secret := 999\n  read-secret()\nend\n',
        { baseDir: tmpDir }
      );
    });

    const vaultMod = path.join(tmpDir, 'vault_mod.arr');
    fs.writeFileSync(
      vaultMod,
      'use static prelude\nprovide: mint end\nprovide-types { Secret :: PrivateVault }\ndata PrivateVault: | private-vault(k :: String) end\nfun mint() -> PrivateVault: private-vault("tok") end\n',
      'utf8'
    );
    assert.throws(() => {
      SP.compileStatic(
        'use static prelude\nimport file("vault_mod.arr") as V\ns :: V.Secret = V.mint()\ncases (V.Secret) s:\n  | private-vault(k) => k\nend\n',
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

async function testSessionTransitiveReachabilityAndStandaloneRequire(wasm) {
  SP.compileStatic(
    ['use static prelude', 'import filesystem as FS', 'import csv-lib as CL', 'CL.parse-string("a,b\\n1,2", {})'].join('\n'),
    { uri: 'default-sess-host.arr' }
  );
  const emptyAfterHost = SP.compileStatic(
    ['use static empty-context', '1 + 2'].join('\n'),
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
    ['use static starter2024', 'import filesystem as FS', 'import csv-lib as CL', '[list: 1, 2].length()'].join('\n'),
    { uri: 'shared-with-fs.arr', session: sharedSess }
  );
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove:filesystem'), true);
  assert.equal(sharedSess.modules.some((m) => m.key === 'trove-js:csv-lib'), true);
  const starterModRef = sharedSess.modules.find((m) => m.key === 'trove:starter2024');
  assert.equal(Boolean(starterModRef), true);

  const afterEvict = SP.compileStatic(
    ['use static starter2024', '[list: 10, 20, 30].length()'].join('\n'),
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
        'use static prelude',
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
      'use static prelude',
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
  const lezerSyntaxRes = await SP.evalStaticProgramAsync(lezerSyntaxComp.ir);
  assert.equal(lezerSyntaxRes.outcome.value.val.num, 42n);

  assert.throws(
    () => SP.compileStatic('use static prelude\nif x = 1:\n  2\nelse:\n  3\nend\n', { uri: 'bad-if.arr' }),
    (err) => err && typeof err.message === 'string' && err.message.includes("use '=='")
  );
  assert.throws(
    () => SP.compileStatic('use static prelude\n"unterminated', { uri: 'bad-str.arr' }),
    (err) => err && err.name === 'PyretParseError'
  );
}

function testMultiModuleDagAndCli() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p5-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, 'base-state.arr'),
      [
        'use static prelude',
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
        'use static prelude',
        'import file("base-state.arr") as B',
        'provide from B: counter, bump, data Token, type TokAlias as SharedTok end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'custom-ctx.arr'),
      [
        'use static prelude',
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
        'use static file("custom-ctx.arr")',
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
    assert.notEqual(dynGate.status, 0, 'Dynamic compiler without -static must reject use static prelude');

    const staticCtxFile = path.join(tmpDir, 'explicit-static-ctx.arr');
    fs.writeFileSync(
      staticCtxFile,
      'use static context starter2024\nimport image as I\ncheck:\n  I.image-width(circle(5, "solid", "red")) is 10\nend\n',
      'utf8'
    );
    const dynGate4 = runPyretCli(['--run', staticCtxFile], tmpDir);
    assert.notEqual(dynGate4.status, 0, 'Dynamic compiler without -static must reject use static context starter2024');
    const staticOk4 = runPyretCli(['-static', '--run', staticCtxFile], tmpDir);
    assert.equal(staticOk4.status, 0, `Static CLI should run use static context starter2024: ${staticOk4.stderr}`);

    const legacyDep = path.join(tmpDir, 'legacy-dep.arr');
    fs.writeFileSync(legacyDep, 'use context starter2024\nprovide: k end\nk = 7\n', 'utf8');
    const badImpLegacy = path.join(tmpDir, 'imports-legacy.arr');
    fs.writeFileSync(badImpLegacy, 'use static starter2024\nimport file("legacy-dep.arr") as L\nL.k\n', 'utf8');
    const rImpLegacy = runPyretCli(['-static', '--run', badImpLegacy], tmpDir);
    assert.notEqual(rImpLegacy.status, 0, 'Static module importing non-static use context module must be rejected');

    const unmarkedDep = path.join(tmpDir, 'unmarked-dep.arr');
    fs.writeFileSync(unmarkedDep, 'provide: k end\nk = 7\n', 'utf8');
    const badImpUnmarked = path.join(tmpDir, 'imports-unmarked.arr');
    fs.writeFileSync(badImpUnmarked, 'use static starter2024\nimport file("unmarked-dep.arr") as L\nL.k\n', 'utf8');
    const rImpUnmarked = runPyretCli(['-static', '--run', badImpUnmarked], tmpDir);
    assert.notEqual(rImpUnmarked.status, 0, 'Static module importing unmarked headerless module must be rejected');

    fs.writeFileSync(path.join(tmpDir, 'm1.arr'), 'use static prelude\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    fs.writeFileSync(path.join(tmpDir, 'm2.arr'), 'use static prelude\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    const nomBad = path.join(tmpDir, 'nominal-bad.arr');
    fs.writeFileSync(
      nomBad,
      'use static prelude\nimport file("m1.arr") as M1\nimport file("m2.arr") as M2\nbad :: M1.Foo = M2.foo(1)\n',
      'utf8'
    );
    const rNom = runPyretCli(['-static', '--run', nomBad], tmpDir);
    assert.notEqual(rNom.status, 0, 'Distinct modules defining data Foo must have distinct nominal types');

    const unresExport = path.join(tmpDir, 'unresolved-export.arr');
    fs.writeFileSync(unresExport, 'use static prelude\nprovide: xs end\nvar xs = empty\n', 'utf8');
    const rUnres = runPyretCli(['-static', '--run', unresExport], tmpDir);
    assert.notEqual(rUnres.status, 0, 'Unannotated polymorphic mutable export must be rejected (no cross-module inference)');

    const failingCheck = path.join(tmpDir, 'failing-check.arr');
    fs.writeFileSync(failingCheck, 'use static prelude\ncheck:\n  (2 + 2) is 5\nend\n', 'utf8');
    const rFail = runPyretCli(['-static', '--run', failingCheck], tmpDir);
    assert.notEqual(rFail.status, 0, 'Failing check block must exit non-zero');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testTrimmedEmptyContextAndContextExports(wasm) {
  for (const badSrc of [
    'use static empty-context\nnum-sqrt(16)\n',
    'use static empty-context\nstring-length("abc")\n',
    'use static empty-context\nprint(1)\n',
    'use static empty-context\nraw-array-of(0, 3)\n',
    'use static empty-context\nis-number(1)\n',
    'use static empty-context\nabs(-1)\n',
    'use static empty-context\nPI\n',
    'use static empty-context\nprim-try-catch(lam(): 1 end, lam(t, p): 0 end)\n',
    'use static empty-context\nx :: NumInteger = 5\nx\n',
    'use static empty-context\nimport global as G\nG.some(1)\n',
    'use static empty-context\nimport global as G\nG.PI\n',
    'use static essentials2020\nPI\n',
    'use static essentials2020\nE\n',
    'use static essentials2020\npi\n',
    'use static essentials2020\ne\n',
    'use static essentials2020\nabove\n',
    'use static essentials2020\nbelow\n',
    'use static starter2024\nhas-field({ x: 1 }, "x")\n',
    'use static starter2024\nprim-time-now()\n',
    'use static empty-context\ninclude empty-context\nnum-sqrt(16)\n',
    'use static builtin-prims\n1\n',
    'use context starter2024\n1\n',
    'use context static-pyret\n1\n',
    'use language static-pyret\n1\n',
    'use static static-pyret\n1\n',
    'use static context static-pyret\n1\n',
  ]) {
    assert.throws(() => SP.compileStatic(badSrc), `Expected rejection for:\n${badSrc}`);
  }

  const restrictedVfs = {
    'restricted-ctx.arr': [
      'use static empty-context',
      'provide: double-it end',
      'fun double-it(n :: Number) -> Number: n * 2 end',
    ].join('\n'),
  };
  const restrictedOk = SP.compileStatic(
    [
      'use static context file("restricted-ctx.arr")',
      'circle = 8',
      'double-it(circle)',
    ].join('\n'),
    { uri: 'restricted-consumer.arr', modules: restrictedVfs }
  );
  const restrictedRes = await SP.evalStaticProgramAsync(restrictedOk.ir, undefined, restrictedOk.js);
  assert.deepEqual(restrictedRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 16n, den: 1n } },
  });
  assert.throws(
    () =>
      SP.compileStatic('use static context file("restricted-ctx.arr")\nprint(1)\n', {
        uri: 'restricted-leak-print.arr',
        modules: restrictedVfs,
      }),
    /Unbound identifier 'print'/
  );
  assert.throws(
    () =>
      SP.compileStatic('use static context file("restricted-ctx.arr")\nnum-sqrt(9)\n', {
        uri: 'restricted-leak-sqrt.arr',
        modules: restrictedVfs,
      }),
    /Unbound identifier 'num-sqrt'/
  );

  const pureEmpty = SP.compileStatic(
    [
      'use static empty-context',
      'fun id-nothing(x :: Nothing) -> Nothing:',
      '  x',
      'end',
      'id-nothing(nothing)',
    ].join('\n'),
    { uri: 'pure-empty.arr' }
  );
  assert.equal(pureEmpty.dag.modules.length, 0);
  const pureEmptyWasm = SP.evalDagWasm(pureEmpty.dag, 50000, wasm);
  assert.deepEqual(pureEmptyWasm.outcome, { status: 'val', value: { kind: 'nothing' } });

  const viaGlobal = SP.compileStatic(
    [
      'use static empty-context',
      'import global as G',
      'import num-floor, string-length from global',
      'n :: G.NumInteger = num-floor(3.9) + G.num-sqrt(25) + string-length("abcd")',
      'n',
    ].join('\n'),
    { uri: 'empty-via-global.arr' }
  );
  const viaGlobalRes = await SP.evalStaticProgramAsync(viaGlobal.ir, undefined, viaGlobal.js);
  assert.deepEqual(viaGlobalRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 12n, den: 1n } },
  });

  const viaIncludeGlobal = SP.compileStatic(
    [
      'use static empty-context',
      'include global',
      'a = raw-array-of(7, 3)',
      'raw-array-get(a, 1) + string-length(to-string(num-abs(-42)))',
    ].join('\n'),
    { uri: 'empty-inc-global.arr' }
  );
  const viaIncGlobalRes = await SP.evalStaticProgramAsync(viaIncludeGlobal.ir, undefined, viaIncludeGlobal.js);
  assert.deepEqual(viaIncGlobalRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 9n, den: 1n } },
  });

  const viaStarter = SP.compileStatic(
    [
      'use static empty-context',
      'import starter2024 as S',
      'import prelude as P',
      'S.abs(-10) + S.num-sqrt(9) + P.string-length("hello")',
    ].join('\n'),
    { uri: 'empty-via-starter.arr' }
  );
  const viaStarterRes = await SP.evalStaticProgramAsync(viaStarter.ir, undefined, viaStarter.js);
  assert.deepEqual(viaStarterRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 18n, den: 1n } },
  });

  const essentialsStudentVars = SP.compileStatic(
    [
      'use static context essentials2020',
      'above = 10',
      'below = 20',
      'beside = 5',
      'var acc = 0',
      'each4_n(lam(i, a, b, c, d): acc := acc + i + a + b + c + d end, 1, [list: 1], [list: 2], [list: 3], [list: 4])',
      'above + below + beside + acc + lists.length([list: some(1)])',
    ].join('\n'),
    { uri: 'essentials2020-student-vars.arr' }
  );
  const essentialsRes = await SP.evalStaticProgramAsync(
    essentialsStudentVars.ir,
    undefined,
    essentialsStudentVars.js
  );
  assert.deepEqual(essentialsRes.outcome, {
    status: 'val',
    value: { kind: 'num', val: { tag: 'exact', num: 47n, den: 1n } },
  });
}

runMain(async () => {
  const wasm = await SP.initLeanWasm();
  const workloads = buildMultiModuleWorkloads();
  for (const w of workloads) {
    await verifyWorkloadAllWays(w, wasm);
  }
  await testSessionCachingInvalidationAndIsolation(wasm);
  const forged = testModuleDagTamperRejection(wasm);
  await testSessionTransitiveReachabilityAndStandaloneRequire(wasm);
  await testTrimmedEmptyContextAndContextExports(wasm);
  testMultiModuleDagAndCli();
  console.log(`MODULES_OK: workloads=${workloads.length} forged=${forged}`);
});
