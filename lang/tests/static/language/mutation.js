const { SP } = require('../harness');

const accepts = [
  [
    'var-basic-assign-and-capture',
    'block:\n  var count :: Number = 0\n  fun bump(d :: Number) -> Number block:\n    count := count + d\n    count\n  end\n  {bump(3); bump(7); count}\nend',
  ],
  [
    'var-loop-accumulator-for-each',
    'block:\n  var total = 0\n  for each(x from range(1, 11)):\n    total := total + (x * x)\n  end\n  total\nend',
  ],
  [
    'forward-binding-initialized-ok',
    'block:\n  fun read-later() -> Number: later + 2 end\n  rec later = 40\n  read-later()\nend',
  ],
  [
    'forward-binding-premature-read-uninitialized-err',
    'block:\n  fun read-early() -> Number: later end\n  rec bad = read-early()\n  rec later = 10\n  bad\nend',
  ],
  [
    'adt-ref-fields-bang-update-and-equality',
    'data Box<A>:\n  | box(ref v :: A)\nend\nb1 = box(5)\nb2 = box(5)\nv0 = b1!v\n_ = b1!{ v: 10 }\nv1 = ref-get(b1.v)\n_ = ref-set(b1.v, 20)\nrc = { ref x: 7 }\n{v0; v1; b1!v; b1 == b1; not(b1 == b2); equal-now(b1, box(20)); b1 =~ box(20); not(b1 =~ box(99)); is-ref(b1.v); rc!x; to-repr(b1.v); to-repr(b1); to-string(b1.v)}',
  ],
  [
    'adt-multi-ref-cases-pattern',
    'data MultiBox:\n  | mbox(ref v1 :: String, ref v2 :: Number, imm :: Boolean)\nend\nm = mbox("init", 1, true)\n_ = m!{ v1: "updated", v2: 99 }\ncases (MultiBox) m:\n  | mbox(ref s, ref n, flag) => {s; n; flag; m.imm}\nend',
  ],
  [
    'get-bang-on-joined-ref-record',
    'block:\n  o = { ref x: 1 }\n  fun f(v): v end\n  not(is-ref((if true: o else: f(o) end)!x))\nend',
    { value: true },
  ],
  [
    'cyclic-ref-equal-now-and-torepr',
    'data Node:\n  | rnode(ref link-ref :: Any)\nend\nb = rnode("seed")\n_ = ref-set(b.link-ref, b.link-ref)\nc = rnode("seed")\n_ = ref-set(c.link-ref, c.link-ref)\n{to-repr(rnode(5)); to-repr(b); equal-now(b, c); b =~ c; not(b == c)}',
  ],
  [
    'raw-array-primitives-and-canonical-val',
    'block:\n  a = raw-array-of(10, 4)\n  s = raw-array-set(a, 1, 99)\n  {s <=> a; raw-array-length(a); raw-array-get(a, 1); is-raw-array(a); a}\nend',
  ],
  [
    'raw-array-equal-always-vs-equal-now-and-within',
    'block:\n  a1 = [raw-array: 1, 2, 3]\n  a2 = [raw-array: 1, 2, 3]\n  r1 = [raw-array: ~1.0, ~2.0]\n  r2 = [raw-array: ~1.02, ~1.99]\n  {not(a1 == a2); equal-now(a1, a2); a1 =~ a2; not(within-abs(0.05)(r1, r2)); within-abs-now(0.05)(r1, r2); to-repr(a1); raw-array-to-list(a1)}\nend',
  ],
  [
    'raw-array-oob-dyn-err',
    'raw-array-get([raw-array: 10, 20], 5)',
  ],
  [
    'to-repr-nested-cyclic-array-id',
    'block:\n  inner :: RawArray<Any> = [raw-array: 0]\n  _ = raw-array-set(inner, 0, inner)\n  outer :: RawArray<Any> = [raw-array: inner]\n  to-repr(outer)\nend',
  ],
  [
    'runtime-method-self-store-ref-arr-table-ops',
    [
      'use static prelude',
      'block:',
      '  var count :: Number = 5',
      '  arr = [raw-array: 10, 20]',
      '  o = {',
      '    arr: arr,',
      '    method bump(self) -> Number:',
      '      raw-array-get(self.arr, 0) + count',
      '    end',
      '  }',
      '  t0 = table: item row: o end',
      '  t1 = t0.select-columns([list: "item"])',
      '  t2 = t1.transform-column("item", lam(x): x end)',
      '  { t2.row-n(0)["item"].bump(); t1.empty().length() }',
      'end',
    ].join('\n'),
  ],
];

const rejects = [
  [
    'value-restriction-mutable-var-empty-list',
    'block:\n  var xs = empty\n  xs := [list: 1]\n  xs := [list: "bad"]\n  xs\nend',
  ],
  [
    'raw-array-invariance-rejected',
    'block:\n  a1 :: RawArray<"a"> = [raw-array: "a"]\n  a2 :: RawArray<String> = a1\n  a2\nend',
  ],
  [
    'array-invariance-rejected',
    'import arrays as A\nblock:\n  a1 :: A.Array<"a"> = [A.array: "a"]\n  a2 :: A.Array<String> = a1\n  a2\nend',
  ],
  [
    'adt-ref-field-invariance-rejected',
    'data Box<A>:\n  | box(ref v :: A)\nend\nb1 :: Box<"a"> = box("a")\nb2 :: Box<String> = b1\nb2',
  ],
  [
    'mutable-string-dict-invariance-rejected',
    'import string-dict as SD\nblock:\n  d1 :: SD.MutableStringDict<"a"> = [SD.mutable-string-dict: "k", "a"]\n  d2 :: SD.MutableStringDict<String> = d1\n  d2\nend',
  ],
  [
    'assign-to-immutable-let-rejected',
    'block:\n  x = 10\n  x := 20\nend',
  ],
  [
    'assign-wrong-type-to-var-rejected',
    'block:\n  var x :: Number = 10\n  x := "bad"\nend',
  ],
  [
    'update-non-ref-adt-field-rejected',
    'data Pair:\n  | pair(ref a :: Number, b :: Number)\nend\np = pair(1, 2)\np!{ b: 3 }',
  ],
  [
    'cases-missing-ref-keyword-on-ref-field',
    'data Box:\n  | box(ref v :: Number)\nend\ncases (Box) box(1):\n  | box(x) => x\nend',
  ],
  [
    'cases-spurious-ref-keyword-on-imm-field',
    'data Box:\n  | box(v :: Number)\nend\ncases (Box) box(1):\n  | box(ref x) => x\nend',
  ],
  [
    'bare-method-in-var-ref',
    'block:\n  var m = method(self :: { x :: Number }) -> Number: self.x end\n  1\nend',
  ],
  [
    'bare-method-in-mutable-obj-field',
    'block:\n  o = {\n    ref m: method(self :: { x :: Number }) -> Number: self.x end\n  }\n  o\nend',
  ],
  [
    'bare-method-in-raw-array',
    'block:\n  arr = [raw-array: method(self :: { x :: Number }) -> Number: self.x end]\n  arr\nend',
  ],
  [
    'get-bang-on-non-ref-record-field',
    'block:\n  rc = { x: 7 }\n  rc!x\nend',
  ],
  [
    'get-bang-on-non-ref-adt-field',
    'data MultiBox:\n  | mbox(ref v1 :: String, imm :: Boolean)\nend\nmbox("init", true)!imm',
  ],
  [
    'get-bang-on-widened-any-field',
    'block:\n  o = { ref x: 1 }\n  fun keep(v :: { x :: Any }): v end\n  (if true: o else: keep(o) end)!x\nend',
  ],
];

function forgedPhase4() {
  return [
    [
      'forged-ref-val-in-input',
      {
        adts: [],
        defs: [],
        main: { tag: 'ref-val', locIdx: 0 },
        mainTy: SP.tyRef(SP.tyNum),
      },
    ],
    [
      'forged-arr-val-in-input',
      {
        adts: [],
        defs: [],
        main: { tag: 'arr-val', locIdx: 0 },
        mainTy: SP.tyRawArray(SP.tyNum),
      },
    ],
    [
      'value-restriction-bypass-tylam-alloc-ref',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: { tag: 'alloc-uninit', ty: SP.tyVar(0) },
        },
        mainTy: SP.tyForall(SP.tyRef(SP.tyVar(0))),
      },
    ],
    [
      'value-restriction-bypass-tylam-raw-array-lit',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: { tag: 'raw-array-lit', elemTy: SP.tyVar(0), elems: [] },
        },
        mainTy: SP.tyForall(SP.tyRawArray(SP.tyVar(0))),
      },
    ],
    [
      'covariant-ref-coercion-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'alloc-ref',
            ty: SP.tySingStr(SP.colKeyLit('a')),
            init: { tag: 'lit', lit: { tag: 'str', val: 'a' } },
          },
          ty: SP.tyRef(SP.tyStr),
        },
        mainTy: SP.tyRef(SP.tyStr),
      },
    ],
    [
      'covariant-raw-array-coercion-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'raw-array-lit',
            elemTy: SP.tySingStr(SP.colKeyLit('a')),
            elems: [{ tag: 'lit', lit: { tag: 'str', val: 'a' } }],
          },
          ty: SP.tyRawArray(SP.tyStr),
        },
        mainTy: SP.tyRawArray(SP.tyStr),
      },
    ],
    [
      'adt-false-covariant-ref-field-ir',
      {
        adts: [
          {
            name: 'BadRefBox',
            variances: ['cov'],
            variants: [
              {
                name: 'mk',
                isSingleton: false,
                fields: [{ name: 'r', ty: SP.tyRef(SP.tyVar(0)) }],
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
      'set-ref-wrong-value-type-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'set-ref',
          refExpr: {
            tag: 'alloc-ref',
            ty: SP.tyNum,
            init: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
          },
          val: { tag: 'lit', lit: { tag: 'str', val: 'wrong' } },
        },
        mainTy: SP.tyNothing,
      },
    ],
    [
      'as-tag-poly-adt-rejected-ir',
      {
        adts: [
          {
            name: 'PolyBox',
            variances: ['cov'],
            variants: [
              {
                name: 'pbox',
                isSingleton: false,
                fields: [{ name: 'v', ty: SP.tyVar(0) }],
              },
            ],
          },
        ],
        defs: [],
        main: {
          tag: 'as-tag',
          groundTag: { kind: 'adt0', adtId: 0 },
          scrut: { tag: 'sub', expr: { tag: 'lit', lit: { tag: 'nothing' } }, ty: SP.tyTop },
          elseBranch: { tag: 'raise', expr: { tag: 'lit', lit: { tag: 'str', val: 'bad' } } },
        },
        mainTy: SP.tyData(0, []),
      },
    ],
  ];
}

function forged() {
  return [...forgedPhase4()];
}

module.exports = { accepts, rejects, forged };
