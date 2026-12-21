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
    'rec-extend-chain-late-vs-eager-self',
    [
      "use static prelude",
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
    { compile: { checkMode: true } },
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
    'width-subtyped-erased-method-stays-sound',
    [
      'use static prelude',
      'o = { secret: "hi", method m(self): string-length(self.secret) end }',
      'p :: { m :: ( -> Number) } = o',
      'p.{ secret: 999 }.m()',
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

function forgedPhase6() {
  const baseRecExpr = {
    tag: 'record',
    fields: [
      { name: 'y', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } },
      {
        name: 'm',
        expr: {
          tag: 'meth-val',
          selfTy: SP.tyRecord([{ name: 'y', ty: SP.tyNum }]),
          params: [],
          body: { tag: 'get-field', expr: { tag: 'bvar', idx: 0 }, field: 'y' },
        },
      },
    ],
  };
  const updY10 = [{ name: 'y', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 10n, den: 1n } } } }];
  const outRecTy = SP.tyRecord([
    { name: 'y', ty: SP.tyNum },
    { name: 'm', ty: SP.tyMeth(SP.tyRecord([{ name: 'y', ty: SP.tyNum }]), [], SP.tyNum) },
  ]);

  return [
    [
      'rec-extend-missing-kept-meth-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'seq',
          first: { tag: 'rec-extend', lateMeths: [], base: baseRecExpr, updates: updY10 },
          second: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'rec-extend-non-meth-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-extend',
          lateMeths: ['y', 'm'],
          base: baseRecExpr,
          updates: [{ name: 'z', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 2n, den: 1n } } } }],
        },
        mainTy: SP.tyRecord([
          { name: 'y', ty: SP.tyNum },
          { name: 'm', ty: SP.tyMeth(SP.tyRecord([{ name: 'y', ty: SP.tyNum }]), [], SP.tyNum) },
          { name: 'z', ty: SP.tyNum },
        ]),
      },
    ],
    [
      'rec-extend-overridden-field-in-lateMeths',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'rec-extend',
          lateMeths: ['m'],
          base: baseRecExpr,
          updates: [
            {
              name: 'm',
              expr: {
                tag: 'meth-val',
                selfTy: SP.tyRecord([{ name: 'y', ty: SP.tyNum }]),
                params: [],
                body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 5n, den: 1n } } },
              },
            },
          ],
        },
        mainTy: outRecTy,
      },
    ],
    [
      'rec-extend-nonempty-lateMeths-on-open-rec',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-lam',
          avoid: [{ tag: 'lit', name: 'x' }],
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
              lateMeths: ['m'],
              base: { tag: 'bvar', idx: 0 },
              updates: [{ name: 'x', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } }],
            },
          },
        },
        mainTy: {
          tag: 'forall-row',
          avoid: [{ tag: 'lit', name: 'x' }],
          body: SP.tyArrow(
            [{ tag: 'open-rec', schema: { entries: [], tail: { tag: 'rvar', idx: 0 }, ordered: false } }],
            {
              tag: 'open-rec',
              schema: {
                entries: [{ key: { tag: 'lit', name: 'x' }, ty: SP.tyNum }],
                tail: { tag: 'rvar', idx: 0 },
                ordered: false,
              },
            }
          ),
        },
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
                  params: [],
                  body: num1,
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
              params: [],
              body: num1,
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
              params: [],
              body: num1,
            },
          },
          mainTy: SP.tyForall(SP.tyMeth(SP.tyVar(0), [], SP.tyNum)),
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
              params: [],
              body: num1,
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
              params: [],
              body: num1,
            },
          },
          mainTy: SP.tyBool,
        },
      ],
    ];
  return [...forgedPhase2(), ...forgedPhase6(), ...forgedDirect];
}

module.exports = { accepts, rejects, forged };
