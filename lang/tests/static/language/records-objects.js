const { SP } = require('../harness');

const accepts = [
  ['tuple-basic-proj', 'block:\n  t = {10; "hi"; true}\n  [string: t.{0}, ":", t.{1}, ":", t.{2}]\nend'],
  ['tuple-destructure-nested', 'block:\n  {{a; b}; c} = {{3; 4}; 5}\n  fun sum-pair({x :: Number; y :: Number}) -> Number: x + y end\n  sum-pair({a; b}) * c\nend'],
  ['tuple-covariant-sub', 'block:\n  t :: {Any; Union<Number, String>} = {42; "ok"}\n  to-repr(t)\nend'],
  ['tuple-kleene-eq-false-beats-rough', 'not({~1.5; 1} == {~1.5; 2}) and ({1; "a"} == {1; "a"})'],
  ['tuple-identical-alloc', 'block:\n  a = {1; 2}\n  (a <=> a) and not({1; 2} <=> {1; 2}) and is-tuple(a)\nend'],
  ['record-width-depth-sub', 'block:\n  fun read-x(r :: { x :: Union<Number, String> }) -> String: to-string(r.x) end\n  o = { x: 99, y: "extra", z: true }\n  [string: read-x(o), ":", builtins.has-field(o, "y"), ":", builtins.has-field(o, "nope")]\nend'],
  ['record-meth-erase-upcast-private-state', 'block:\n  o = { secret: 40, method add-secret(self, k :: Number) -> Number: self.secret + k end }\n  up :: { add-secret :: (Number -> Number) } = o\n  up.add-secret(2)\nend'],
  ['standalone-first-class-method', 'block:\n  m = method(self :: { base :: Number }, dx :: Number) -> Number: self.base + dx end\n  o = { base: 100, step: m }\n  o.step(23)\nend'],
  ['mu-self-returning-object-identity', 'block:\n  o = { count: 10, method me(self): self end, method next-val(self) -> Number: self.me().count + 1 end }\n  (o <=> o.me()) and (o.next-val() == 11)\nend'],
  ['mu-mutual-object-methods', 'block:\n  parity = {\n    method is-ev(self, n :: Number) -> Boolean:\n      if n == 0: true else: self.is-od(n - 1) end\n    end,\n    method is-od(self, n :: Number) -> Boolean:\n      if n == 0: false else: self.is-ev(n - 1) end\n    end\n  }\n  parity.is-ev(12) and parity.is-od(11)\nend'],
  [
    'closed-rec-extend-type-change-and-identity',
    'block:\n  base = { x: 1, y: 2 }\n  upd = base.{ y: "two", z: true }\n  same = base.{ y: 3 }\n  {upd.x; upd.y; upd.z; same == { x: 1, y: 3 }; not(same <=> { x: 1, y: 3 })}\nend',
  ],
  [
    'rec-extend-with-method',
    'block:\n  o = { m: 50, x: 100 }\n  merged = o.{ method m(self): self.x + 1 end, x: 99 }\n  merged.m()\nend',
  ],
  [
    'tuple-self-eq-roughnum-identical',
    'block:\n  t = { ~1.5; 2 }\n  r = { a: ~1.5 }\n  { equal-always(t, t); equal-now(r, r) }\nend',
  ],
  [
    'nested-closed-open-rec-subtyping-and-deep-fuel',
    [
      'use static prelude',
      'fun take-nested<R>(x :: { inner :: { a :: Number | R } }) -> { inner :: { a :: Number } }:',
      '  x',
      'end',
      'v = take-nested({ inner: { a: 42, b: "extra", method m(self): self.a end } })',
      'd = { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: 7 } } } } } } } } } } } } } } } } } }',
      'v.inner.a + d.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a',
    ].join('\n'),
  ],
  [
    'rec-extend-chain-always-rebind-self',
    [
      'use static prelude',
      '',
      'o1 = {',
      '  x: 1,',
      '  y: 10,',
      '  method sum(self) -> Number: self.x + self.y end',
      '}',
      'o1b = o1.{ x: 2, z: 100 }',
      'o2 :: { x :: Number, sum :: ( -> Number) } = o1b',
      'o3 = o2.{ x: 999 }',
      '(o3.sum() == 1009) and (o1b.sum() == 12)',
    ].join('\n'),
    { value: true },
  ],
  [
    'mu-obj-extend-extra-field-and-override',
    [
      "use static prelude",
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
    { compile: { checkMode: true } },
  ],
  [
    'late-bound-self-chained-override',
    [
      'use static prelude',
      'o = { y: 1, method add(self, dx :: Number): self.y + dx end }',
      'o.{ y: 10 }.{ y: 90 }.add(9)',
    ].join('\n'),
    { value: true },
  ],
  [
    'late-bound-self-mutual-method-override',
    [
      'use static prelude',
      'o = { method f(self): self.g() + 1 end, method g(self): 10 end }',
      'o.{ g: method(self): 100 end }.f()',
    ].join('\n'),
    { value: true },
  ],
  [
    'late-bound-self-incomplete-object-completion',
    [
      'use static prelude',
      'm1 = method(self :: { y :: Number }): self.y * 3 end',
      'o = { x: 1, m: m1 }',
      'o.{ y: 7 }.m()',
    ].join('\n'),
    { value: true },
  ],
  [
    'width-dropped-incomplete-method-rec-extend-sound',
    [
      'use static prelude',
      'm1 = method(self :: { y :: Number }): self.y * 3 end',
      'o = { x: 1, m: m1 }',
      'p :: { x :: Number } = o',
      'fun bump-x<R>(r :: { x :: Number | R }): r.{ x: r.x + 10 } end',
      '{ p.{ x: 2 }.x; bump-x(p).x }',
    ].join('\n'),
    { value: true },
  ],
  [
    'yigit-coherence-p-q-and-update',
    [
      'use static prelude',
      'o = { x: 1, method readX(self): self.x end }',
      'fun keep-untyped(v): v end',
      'fun keep-typed(v :: { x :: Number, readX :: ( -> Number) }): v end',
      'fun update(v): v.{ x: 2 } end',
      'res-p = keep-untyped(o).{ x: 2 }.readX()',
      'res-q = keep-typed(o).{ x: 2 }.readX()',
      'res-upd = update(o).readX()',
      'res-chained = update(keep-typed(o)).readX()',
      '(res-p == 2) and (res-q == 2) and (res-upd == 2) and (res-chained == 2)',
    ].join('\n'),
    { value: true },
  ],
  [
    'mini-compiler-visitor-and-context-update',
    [
      'use static prelude',
      '',
      'data MiniExpr:',
      '  | e-num(n :: Number)',
      '  | e-id(name :: String)',
      '  | e-app(fn :: MiniExpr, arg :: MiniExpr)',
      '  | e-tail-app(fn :: MiniExpr, arg :: MiniExpr)',
      '  | e-let(name :: String, val :: MiniExpr, body :: MiniExpr)',
      'sharing:',
      '  method visit(self, v :: {',
      '    s-num :: (Number -> MiniExpr),',
      '    s-id :: (String -> MiniExpr),',
      '    s-app :: (MiniExpr, MiniExpr -> MiniExpr),',
      '    s-let :: (String, MiniExpr, MiniExpr -> MiniExpr)',
      '  }) -> MiniExpr:',
      '    cases(MiniExpr) self:',
      '      | e-num(n) => v.s-num(n)',
      '      | e-id(name) => v.s-id(name)',
      '      | e-app(fn, arg) => v.s-app(fn, arg)',
      '      | e-tail-app(fn, arg) => v.s-app(fn, arg)',
      '      | e-let(name, val, body) => v.s-let(name, val, body)',
      '    end',
      '  end',
      'end',
      '',
      'type ExprVisitor = {',
      '  option :: (Option<MiniExpr> -> Option<MiniExpr>),',
      '  s-num :: (Number -> MiniExpr),',
      '  s-id :: (String -> MiniExpr),',
      '  s-app :: (MiniExpr, MiniExpr -> MiniExpr),',
      '  s-let :: (String, MiniExpr, MiniExpr -> MiniExpr)',
      '}',
      '',
      'fun run-visitor(v :: ExprVisitor, e :: MiniExpr) -> MiniExpr:',
      '  e.visit(v)',
      'end',
      '',
      'default-map-visitor = {',
      '  method option(self, opt :: Option<MiniExpr>) -> Option<MiniExpr>:',
      '    cases(Option) opt:',
      '      | none => none',
      '      | some(e) => some(e.visit(self))',
      '    end',
      '  end,',
      '  method s-num(self, n :: Number) -> MiniExpr: e-num(n) end,',
      '  method s-id(self, name :: String) -> MiniExpr: e-id(name) end,',
      '  method s-app(self, fn :: MiniExpr, arg :: MiniExpr) -> MiniExpr:',
      '    e-app(fn.visit(self), arg.visit(self))',
      '  end,',
      '  method s-let(self, name :: String, val :: MiniExpr, body :: MiniExpr) -> MiniExpr:',
      '    e-let(name, val.visit(self), body.visit(self))',
      '  end',
      '}',
      '',
      'set-tail-visitor = default-map-visitor.{',
      '  is-tail: true,',
      '  method s-app(self, fn, arg):',
      '    non-tail = self.{ is-tail: false }',
      '    if self.is-tail:',
      '      e-tail-app(fn.visit(non-tail), arg.visit(non-tail))',
      '    else:',
      '      e-app(fn.visit(non-tail), arg.visit(non-tail))',
      '    end',
      '  end,',
      '  method s-let(self, name, val, body):',
      '    non-tail = self.{ is-tail: false }',
      '    e-let(name, val.visit(non-tail), body.visit(self))',
      '  end',
      '}',
      '',
      'fun lookup-renaming(pairs :: List<{ String; String }>, target :: String) -> String:',
      '  cases(List) pairs:',
      '    | empty => target',
      '    | link(p, rest) =>',
      '      if p.{0} == target: p.{1} else: lookup-renaming(rest, target) end',
      '  end',
      'end',
      '',
      'env-map-visitor = default-map-visitor.{',
      '  env: [list: ],',
      '  method s-id(self, name):',
      '    e-id(lookup-renaming(self.env, name))',
      '  end,',
      '  method s-let(self, name, val, body):',
      '    fresh = string-append(name, "_1")',
      '    ext-self = self.{ env: link({ name; fresh }, self.env) }',
      '    e-let(fresh, val.visit(self), body.visit(ext-self))',
      '  end',
      '}',
      '',
      'scaled-env-visitor = env-map-visitor.{',
      '  factor: 10,',
      '  method s-num(self, n): e-num(n * self.factor) end',
      '}',
      '',
      'type MiniCompiler = {',
      '  allow-tco :: Boolean,',
      '  current-fun-name :: Option<String>,',
      '  compile-expr :: (MiniExpr -> String)',
      '}',
      '',
      'fun render-expr(e :: MiniExpr) -> String:',
      '  cases(MiniExpr) e:',
      '    | e-num(n) => num-to-string(n)',
      '    | e-id(nm) => nm',
      '    | e-app(f, a) => [string: "call(", render-expr(f), ",", render-expr(a), ")"]',
      '    | e-tail-app(f, a) => [string: "tcall(", render-expr(f), ",", render-expr(a), ")"]',
      '    | e-let(nm, v, b) => [string: "let ", nm, "=", render-expr(v), " in ", render-expr(b)]',
      '  end',
      'end',
      '',
      'fun make-compiler() -> MiniCompiler:',
      '  {',
      '    allow-tco: false,',
      '    current-fun-name: none,',
      '    method compile-expr(self, body :: MiniExpr) -> String:',
      '      tag = cases(Option) self.current-fun-name:',
      '        | none => "TOP"',
      '        | some(fnm) => fnm',
      '      end',
      '      lowered = if self.allow-tco: body.visit(set-tail-visitor) else: body end',
      '      [string: tag, ":", render-expr(lowered)]',
      '    end',
      '  }',
      'end',
      '',
      'fun compile-fun-body(target :: String, compiler :: MiniCompiler, body :: MiniExpr) -> String:',
      '  compiler.{ allow-tco: true, current-fun-name: some(target) }.compile-expr(body)',
      'end',
      '',
      'sample = e-let("x", e-app(e-id("g"), e-num(3)), e-app(e-id("fact"), e-app(e-id("h"), e-id("x"))))',
      'c0 = make-compiler()',
      'top-out = c0.compile-expr(sample)',
      'fun-out = compile-fun-body("fact", c0, sample)',
      'xformed = run-visitor(scaled-env-visitor, sample)',
      'opt-xformed = scaled-env-visitor.option(some(e-num(4)))',
      '(top-out == "TOP:let x=call(g,3) in call(fact,call(h,x))") and',
      '  (fun-out == "fact:let x=call(g,3) in tcall(fact,call(h,x))") and',
      '  (render-expr(xformed) == "let x_1=call(g,30) in call(fact,call(h,x_1))") and',
      '  (opt-xformed == some(e-num(40)))',
    ].join('\n'),
    { value: true },
  ],
  [
    'mini-compiler-locator-interface-and-with-uri',
    [
      'use static prelude',
      '',
      'data PyretCode:',
      '  | pyret-string(src :: String)',
      '  | pyret-ast(summary :: String)',
      'end',
      '',
      'type Locator = {',
      '  needs-compile :: (List<String> -> Boolean),',
      '  get-module :: ( -> PyretCode),',
      '  get-dependencies :: ( -> List<String>),',
      '  get-compiled :: ( -> Option<String>),',
      '  uri :: ( -> String),',
      '  name :: ( -> String)',
      '}',
      '',
      'fun file-locator(path :: String, content :: String):',
      '  {',
      '    disk-path: path,',
      '    method needs-compile(self, provs :: List<String>) -> Boolean: is-empty(provs) end,',
      '    method get-module(self) -> PyretCode:',
      '      pyret-string([string: content, " @ ", self.uri()])',
      '    end,',
      '    method get-dependencies(self) -> List<String>:',
      '      cases(PyretCode) self.get-module():',
      '        | pyret-string(s) => [list: [string: "deps(", s, ")"]]',
      '        | pyret-ast(a) => [list: a]',
      '      end',
      '    end,',
      '    method get-compiled(self) -> Option<String>: none end,',
      '    method uri(self) -> String: string-append("file://", self.disk-path) end,',
      '    method name(self) -> String: self.disk-path end',
      '  }',
      'end',
      '',
      'fun string-locator(label :: String, raw :: String):',
      '  {',
      '    raw-src: raw,',
      '    cached-js: some(string-append("js:", label)),',
      '    method needs-compile(self, provs :: List<String>) -> Boolean: false end,',
      '    method get-module(self) -> PyretCode: pyret-ast([string: self.raw-src, " @ ", self.uri()]) end,',
      '    method get-dependencies(self) -> List<String>:',
      '      cases(PyretCode) self.get-module():',
      '        | pyret-string(s) => [list: s]',
      '        | pyret-ast(a) => [list: [string: "ast-deps(", a, ")"]]',
      '      end',
      '    end,',
      '    method get-compiled(self) -> Option<String>: self.cached-js end,',
      '    method uri(self) -> String: string-append("str://", label) end,',
      '    method name(self) -> String: label end',
      '  }',
      'end',
      '',
      'fun with-uri(locator :: Locator, u :: Option<String>) -> Locator:',
      '  cases(Option) u:',
      '    | none => locator',
      '    | some(ur) =>',
      '      locator.{',
      '        method uri(self): ur end',
      '      }',
      '  end',
      'end',
      '',
      'locs = [list: file-locator("/a.arr", "parse(/a.arr)"), string-locator("repl", "1+2")]',
      'typed-locs :: List<Locator> = locs',
      'first-loc = cases(List) typed-locs:',
      '  | empty => string-locator("fallback", "")',
      '  | link(f, _) => f',
      'end',
      'orig-deps = first-loc.get-dependencies()',
      'reloc = with-uri(first-loc, some("pkg://a"))',
      'reloc-deps = reloc.get-dependencies()',
      '(orig-deps == [list: "deps(parse(/a.arr) @ file:///a.arr)"]) and',
      '  (reloc.uri() == "pkg://a") and',
      '  (reloc.get-compiled() == none) and',
      '  (reloc-deps == [list: "deps(parse(/a.arr) @ pkg://a)"])',
    ].join('\n'),
    { value: true },
  ],
  [
    'get-field-direct-and-erased-meth-coercions',
    [
      'use static prelude',
      'fun head-plus-count<A>(r :: { items :: List<A>, count :: Number, cat-x :: Number }) -> Number:',
      '  r.count + r.cat-x',
      'end',
      'fun read-open<R>(r :: { x :: Number | R }) -> Number:',
      '  r.x',
      'end',
      'fun proj-generic<A>(r :: { m :: A }) -> A:',
      '  r.m',
      'end',
      'o = { x: 10, method m(self): self.x + 5 end }',
      'as-fn :: { m :: ( -> Number) } = o',
      'as-any :: { m :: Any } = o',
      'g-fn = proj-generic<( -> Number)>(as-fn)',
      'u :: { v :: Union<Number, String> } = { v: 7 }',
      'n1 = head-plus-count<String>({ items: [list: "a"], count: 3, cat-x: 4 })',
      'n2 = read-open({ x: 20, extra: true })',
      '{n1; n2; as-fn.m(); g-fn(); is-function(as-any.m); u.v}',
    ].join('\n'),
    { value: true },
  ],
  [
    'plain-object-new-row-constructor-not-rewritten-to-row-method',
    [
      'var recv-evals = 0',
      'r = {',
      '  new-row: {',
      '    make1: lam(x :: Number) -> Number: 100 + x end,',
      '    make: lam(arr :: RawArray<Number>) -> Number: raw-array-length(arr) * 10 end',
      '  },',
      '  method row(self, _x :: Number) -> Number: 42 end',
      '}',
      'fun get-r() block:',
      '  recv-evals := recv-evals + 1',
      '  r',
      'end',
      'fun via-param(obj): [obj.new-row: 1] end',
      'v1 = [r.new-row: 1]',
      'v2 = [get-r().new-row: 5]',
      'v3 = via-param(r)',
      'v6 = [get-r().new-row: 1, 2, 3, 4, 5, 6]',
      '{ v1; v2; v3; v6; recv-evals; r.row(1) }',
    ].join('\n'),
    { value: true },
  ],
];

const rejects = [
  ['tuple-oob-proj', 'block:\n  t = {1; 2}\n  t.{2}\nend'],
  ['tuple-arity-mismatch', 'block:\n  t :: {Number; Number; Number} = {1; 2}\n  t\nend'],
  ['record-missing-field', 'block:\n  o = { a: 1 }\n  o.b\nend'],
  ['record-duplicate-field', '{ a: 1, a: 2 }'],
  ['call-unbound-method-directly', 'block:\n  m = method(self :: { x :: Number }) -> Number: self.x end\n  m(1)\nend'],
  [
    'methods-contested-extension-rejected',
    'block:\n  r = {\n    a: 1,\n    method b(self): self.{d: 1}.{method e(self2): self2.d + 1 end} end,\n    method c(self): self.{d: "one"} end\n  }\n  r.b().c().e()\nend',
  ],
  [
    'rec-extend-on-non-record-rejected',
    '"hello".{ x: 1 }',
  ],
  [
    'sextend-imu-obj-incompat-self-no-stackoverflow',
    [
      'use static prelude',
      'base = {',
      '  n: 5,',
      '  method self-ref(self): self end,',
      '  method f(self, x :: Number) -> Number: x + self.n end',
      '}',
      'ext = base.{',
      '  method f<T>(self, x :: T) -> { Number; T }: { self.n; x } end',
      '}',
      'ext.f("abc")',
    ].join('\n'),
  ],
  [
    'bare-method-to-any-rejected',
    'to-repr(method(self): 1 end)',
  ],
  [
    'bare-method-any-output-smuggle-rejected',
    [
      'use static prelude',
      'm = method(self :: { missing :: String }): string-append(self.missing, "!") end',
      'm-any :: Any = m',
      'o = { _output: m-any }',
      'to-repr(o)',
    ].join('\n'),
  ],
  [
    'poly-tvar-method-self-rejected',
    [
      'use static prelude',
      'fun mk-bad<S>():',
      '  method(self :: S): 1 end',
      'end',
      '1',
    ].join('\n'),
  ],
  [
    'record-custom-equals-method-rejected',
    [
      'use static prelude',
      'import equality as EQ',
      '{ method _equals(self, other, eq, mode): EQ.Equal end }',
    ].join('\n'),
  ],
  [
    'record-equals-data-field-rejected',
    '{ _equals: 42 }',
  ],
  [
    'record-extend-equals-field-rejected',
    '{ x: 1 }.{ _equals: 42 }',
  ],
  [
    'width-subtyped-undeclared-field-extend-rejected',
    [
      'use static prelude',
      'o = { secret: "hi", method m(self): string-length(self.secret) end }',
      'p :: { m :: ( -> Number) } = o',
      'p.{ secret: 999 }.m()',
    ].join('\n'),
  ],
  [
    'encapsulated-hidden-field-shadow-rejected',
    [
      'use static prelude',
      'o1 = { x: 1, y: 10, method sum(self) -> Number: self.x + self.y end }',
      'o2 :: { x :: Number, sum :: ( -> Number) } = o1',
      'o2.{ y: "shadowed-by-string", x: 999 }',
    ].join('\n'),
  ],
  [
    'yigit-encapsulated-type-clobber-via-update-rejected',
    [
      'use static prelude',
      'o = { secret: "hi", method m(self): string-length(self.secret) end }',
      'fun clobber(v): v.{ secret: 999 } end',
      'clobber(o)',
    ].join('\n'),
  ],
  [
    'yigit-open-rec-depth-widen-with-method-rejected',
    [
      'use static prelude',
      'o = { x: 1, method m(self): self.x + 1 end }',
      'bad :: { x :: Any, m :: ( -> Number) } = o',
      'bad',
    ].join('\n'),
  ],
  [
    'adt-box-open-rec-invariance-rejected',
    [
      'use static prelude',
      'data Box<A>: box(o :: { x :: A, f :: ( -> Number) }) end',
      'b1 = box({ x: "hi", method f(self): string-length(self.x) end })',
      'b2 :: Box<Any> = b1',
      'b2',
    ].join('\n'),
  ],
];

function forgedPhase2() {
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
                    fnBody: {
                      tag: 'lam',
                      params: [],
                      body: { tag: 'get-field', expr: { tag: 'bvar', idx: 0 }, field: 'missing' },
                    },
                  },
                },
              ],
            },
            ty: SP.tyOpenRec({
              entries: [{ key: { tag: 'lit', name: 'm' }, ty: SP.tyArrow([], SP.tyNum) }],
              tail: { tag: 'closed' },
              ordered: false,
            }),
          },
          field: 'm',
        },
        mainTy: SP.tyArrow([], SP.tyNum),
      },
    ],
    [
      'forged-record-to-record-meth-erase-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'record',
            fields: [
              {
                name: 'm',
                expr: {
                  tag: 'meth-val',
                  selfTy: SP.tyRecord([]),
                  fnBody: {
                    tag: 'lam',
                    params: [],
                    body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
                  },
                },
              },
            ],
          },
          ty: SP.tyRecord([{ name: 'm', ty: SP.tyArrow([], SP.tyNum) }]),
        },
        mainTy: SP.tyRecord([{ name: 'm', ty: SP.tyArrow([], SP.tyNum) }]),
      },
    ],
    [
      'forged-get-field-meth-bad-self-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'get-field',
          expr: {
            tag: 'record',
            fields: [
              {
                name: 'm',
                expr: {
                  tag: 'meth-val',
                  selfTy: SP.tyRecord([{ name: 'missing', ty: SP.tyNum }]),
                  fnBody: {
                    tag: 'lam',
                    params: [],
                    body: { tag: 'get-field', expr: { tag: 'bvar', idx: 0 }, field: 'missing' },
                  },
                },
              },
            ],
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

function forgedPhase6() {
  const num1 = { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } };
  const closedOpenX = SP.tyOpenRec({
    entries: [{ key: { tag: 'lit', name: 'x' }, ty: SP.tyNum }],
    tail: { tag: 'closed' },
    ordered: false,
  });

  return [
    [
      'forged-rec-extend-open-undeclared-field-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-extend',
          base: {
            tag: 'sub',
            expr: { tag: 'record', fields: [{ name: 'x', expr: num1 }] },
            ty: closedOpenX,
          },
          updates: [{ name: 'undeclared', expr: num1 }],
        },
        mainTy: closedOpenX,
      },
    ],
    [
      'forged-rec-extend-open-undeclared-field-on-rvar-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-lam',
          avoid: [{ tag: 'lit', name: 'y' }],
          body: {
            tag: 'lam',
            params: [
              {
                tag: 'open-rec',
                schema: { entries: [], tail: { tag: 'rvar', idx: 0 }, ordered: false },
              },
            ],
            body: {
              tag: 'rec-extend',
              base: { tag: 'bvar', idx: 0 },
              updates: [{ name: 'y', expr: num1 }],
            },
          },
        },
        mainTy: {
          tag: 'forall-row',
          avoid: [{ tag: 'lit', name: 'y' }],
          body: SP.tyArrow(
            [{ tag: 'open-rec', schema: { entries: [], tail: { tag: 'rvar', idx: 0 }, ordered: false } }],
            {
              tag: 'open-rec',
              schema: {
                entries: [{ key: { tag: 'lit', name: 'y' }, ty: SP.tyNum }],
                tail: { tag: 'rvar', idx: 0 },
                ordered: false,
              },
            }
          ),
        },
      },
    ],
    [
      'forged-open-rec-covariant-depth-with-arrow-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'sub',
            expr: {
              tag: 'record',
              fields: [
                { name: 'x', expr: num1 },
                { name: 'm', expr: { tag: 'lam', params: [], body: num1 } },
              ],
            },
            ty: SP.tyOpenRec({
              entries: [
                { key: { tag: 'lit', name: 'x' }, ty: SP.tyNum },
                { key: { tag: 'lit', name: 'm' }, ty: SP.tyArrow([], SP.tyNum) },
              ],
              tail: { tag: 'closed' },
              ordered: false,
            }),
          },
          ty: SP.tyOpenRec({
            entries: [
              { key: { tag: 'lit', name: 'x' }, ty: SP.tyTop },
              { key: { tag: 'lit', name: 'm' }, ty: SP.tyArrow([], SP.tyNum) },
            ],
            tail: { tag: 'closed' },
            ordered: false,
          }),
        },
        mainTy: SP.tyOpenRec({
          entries: [
            { key: { tag: 'lit', name: 'x' }, ty: SP.tyTop },
            { key: { tag: 'lit', name: 'm' }, ty: SP.tyArrow([], SP.tyNum) },
          ],
          tail: { tag: 'closed' },
          ordered: false,
        }),
      },
    ],
    [
      'forged-open-to-rec-with-arrow-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'sub',
            expr: {
              tag: 'record',
              fields: [{ name: 'f', expr: { tag: 'lam', params: [], body: num1 } }],
            },
            ty: SP.tyOpenRec({
              entries: [{ key: { tag: 'lit', name: 'f' }, ty: SP.tyArrow([], SP.tyNum) }],
              tail: { tag: 'closed' },
              ordered: false,
            }),
          },
          ty: SP.tyRecord([{ name: 'f', ty: SP.tyArrow([], SP.tyNum) }]),
        },
        mainTy: SP.tyRecord([{ name: 'f', ty: SP.tyArrow([], SP.tyNum) }]),
      },
    ],
    [
      'forged-adt-covariant-open-rec-variance-rejected',
      {
        adts: [
          {
            name: 'BadOpenCov',
            variances: ['cov'],
            variants: [
              {
                name: 'mk',
                isSingleton: false,
                fields: [
                  {
                    name: 'o',
                    ty: SP.tyOpenRec({
                      entries: [{ key: { tag: 'lit', name: 'x' }, ty: SP.tyVar(0) }],
                      tail: { tag: 'closed' },
                      ordered: false,
                    }),
                  },
                ],
              },
            ],
          },
        ],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'nothing' } },
        mainTy: SP.tyNothing,
      },
    ],
  ];
}

function forged() {
  const num1 = { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } };
  const forgedDirect = [
    [
      'get-field-direct-on-arrow-field-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'get-field-direct',
          expr: {
            tag: 'record',
            fields: [{ name: 'f', expr: { tag: 'lam', params: [], body: num1 } }],
          },
          field: 'f',
        },
        mainTy: SP.tyArrow([], SP.tyNum),
      },
    ],
    [
      'get-field-direct-on-top-field-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'get-field-direct',
          expr: {
            tag: 'sub',
            expr: { tag: 'record', fields: [{ name: 'x', expr: num1 }] },
            ty: SP.tyRecord([{ name: 'x', ty: SP.tyTop }]),
          },
          field: 'x',
        },
        mainTy: SP.tyTop,
      },
    ],
    [
      'get-field-direct-on-meth-field-rejected',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'get-field-direct',
          expr: {
            tag: 'record',
            fields: [
              {
                name: 'm',
                expr: {
                  tag: 'meth-val',
                  selfTy: SP.tyRecord([]),
                  fnBody: { tag: 'lam', params: [], body: num1 },
                },
              },
            ],
          },
          field: 'm',
        },
        mainTy: SP.tyArrow([], SP.tyNum),
      },
    ],
      [
        'get-field-direct-on-tvar-field-rejected',
        {
          adts: [],
          defs: [],
          main: {
            tag: 'ty-lam',
            body: {
              tag: 'lam',
              params: [SP.tyRecord([{ name: 'x', ty: SP.tyVar(0) }])],
              body: {
                tag: 'get-field-direct',
                expr: { tag: 'bvar', idx: 0 },
                field: 'x',
              },
            },
          },
          mainTy: SP.tyForall(SP.tyArrow([SP.tyRecord([{ name: 'x', ty: SP.tyVar(0) }])], SP.tyVar(0))),
        },
      ],
      [
        'forged-meth-sub-top-rejected',
        {
          adts: [],
          defs: [],
          main: {
            tag: 'sub',
            expr: {
              tag: 'meth-val',
              selfTy: SP.tyRecord([]),
              fnBody: { tag: 'lam', params: [], body: num1 },
            },
            ty: SP.tyTop,
          },
          mainTy: SP.tyTop,
        },
      ],
      [
        'forged-meth-tvar-self-rejected',
        {
          adts: [],
          defs: [],
          main: {
            tag: 'ty-lam',
            body: {
              tag: 'meth-val',
              selfTy: SP.tyVar(0),
              fnBody: { tag: 'lam', params: [], body: num1 },
            },
          },
          mainTy: SP.tyForall(SP.tyMeth(SP.tyVar(0), SP.tyArrow([], SP.tyNum))),
        },
      ],
      [
        'forged-raise-bare-meth-rejected',
        {
          adts: [],
          defs: [],
          main: {
            tag: 'raise',
            expr: {
              tag: 'meth-val',
              selfTy: SP.tyRecord([]),
              fnBody: { tag: 'lam', params: [], body: num1 },
            },
          },
          mainTy: SP.tyBot,
        },
      ],
      [
        'forged-is-adt-bare-meth-rejected',
        {
          adts: [
            {
              name: 'Box',
              variances: [],
              variants: [{ name: 'box', isSingleton: true, fields: [] }],
            },
          ],
          defs: [],
          main: {
            tag: 'is-adt',
            adtId: 0,
            expr: {
              tag: 'meth-val',
              selfTy: SP.tyRecord([]),
              fnBody: { tag: 'lam', params: [], body: num1 },
            },
          },
          mainTy: SP.tyBool,
        },
      ],
    ];
  return [...forgedPhase2(), ...forgedPhase6(), ...forgedDirect];
}

module.exports = { accepts, rejects, forged };
