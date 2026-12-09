const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const POSITIVE_6WAY_CASES = [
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
    'data Box<A>:\n  | box(ref v :: A)\nend\nb1 = box(5)\nb2 = box(5)\nv0 = b1!v\n_ = b1!{ v: 10 }\nv1 = ref-get(b1.v)\n_ = ref-set(b1.v, 20)\nrc = { x: 7 }\n{v0; v1; b1!v; b1 == b1; not(b1 == b2); equal-now(b1, box(20)); is-ref(b1.v); rc!x}',
  ],
  [
    'adt-multi-ref-cases-pattern',
    'data MultiBox:\n  | mbox(ref v1 :: String, ref v2 :: Number, imm :: Boolean)\nend\nm = mbox("init", 1, true)\n_ = m!{ v1: "updated", v2: 99 }\ncases (MultiBox) m:\n  | mbox(ref s, ref n, flag) => {s; n; flag; m.imm; m!imm}\nend',
  ],
  [
    'cyclic-ref-equal-now-and-torepr',
    'data Node:\n  | rnode(ref link-ref :: Any)\nend\nb = rnode("seed")\n_ = ref-set(b.link-ref, b.link-ref)\nc = rnode("seed")\n_ = ref-set(c.link-ref, c.link-ref)\n{to-repr(rnode(5)); to-repr(b); equal-now(b, c); not(b == c)}',
  ],
  [
    'raw-array-primitives-and-canonical-val',
    'block:\n  a = raw-array-of(10, 4)\n  s = raw-array-set(a, 1, 99)\n  {s <=> a; raw-array-length(a); raw-array-get(a, 1); is-raw-array(a); a}\nend',
  ],
  [
    'raw-array-equal-always-vs-equal-now-and-within',
    'block:\n  a1 = [raw-array: 1, 2, 3]\n  a2 = [raw-array: 1, 2, 3]\n  r1 = [raw-array: ~1.0, ~2.0]\n  r2 = [raw-array: ~1.02, ~1.99]\n  {not(a1 == a2); equal-now(a1, a2); not(within-abs(0.05)(r1, r2)); within-abs-now(0.05)(r1, r2); to-repr(a1); raw-array-to-list(a1)}\nend',
  ],
  [
    'raw-array-oob-dyn-err',
    'raw-array-get([raw-array: 10, 20], 5)',
  ],
  [
    'arrays-stdlib-suite',
    'import arrays as A\nblock:\n  arr = [A.array: 30, 10, 20]\n  _ = arr.set-now(1, 5)\n  mapped = arr.map(lam(x): x * 2 end)\n  flt = mapped.filter(lam(x): x >= 40 end)\n  folded = arr.fold(lam(acc, el, idx): acc + el + idx end, 0, 0)\n  _ = arr.sort-nums(true)\n  {A.is-array(arr); arr.length(); arr.get-now(0); arr.to-list-now(); flt.to-list-now(); folded}\nend',
  ],
  [
    'sets-stdlib-suite',
    'import sets as S\nblock:\n  s1 = [S.set: 3, 1, 2, 1]\n  s2 = [S.tree-set: 2, 3, 4]\n  u = s1.union(s2)\n  inter = s1.intersect(s2)\n  diff = s1.difference(s2)\n  sym = s1.symmetric-difference(s2)\n  {s1.size(); s1.member(2); not(s1.member(9)); u.size(); inter.size(); diff.to-list(); sym.size()}\nend',
  ],
  [
    's-exp-stdlib-suite',
    'import s-exp as SE\nblock:\n  sx = SE.read-s-exp("(define (add2 x) (+ x 2 \\"ok\\"))")\n  cases (SE.S-Exp) sx:\n    | s-list(items) => items.length()\n    | else => -1\n  end\nend',
  ],
  [
    'pprint-stdlib-suite',
    'import pprint as PP\nblock:\n  doc = PP.surround-separate(2, 1, PP.braces(PP.mt-doc), PP.str("{"), PP.str(","), PP.str("}"), [list: PP.str("alpha: 1"), PP.str("beta: 2"), PP.str("gamma: 3")])\n  {doc.pretty(80); doc.pretty(18)}\nend',
  ],
  [
    'image-pure-scene-graph-and-bitmap-pixels',
    'import image as I\nimport color as C\nblock:\n  c = I.circle(10, "solid", C.red)\n  r = I.rectangle(30, 15, "outline", C.blue)\n  comp = I.above(I.beside(c, r), I.empty-scene(50, 20))\n  bmp = I.color-list-to-bitmap([list: C.red, C.green, C.blue, C.black], 2, 2)\n  px = I.image-to-color-list(bmp)\n  {I.is-image(comp); I.image-width(c); I.image-width(comp); I.image-height(comp); px.length(); px.get(0) == C.red}\nend',
  ],
  [
    'charts-pure-series-and-window',
    'import charts as CH\nblock:\n  bar = CH.from-list.bar-chart([list: "A", "B", "C"], [list: 10, 25, 15]).sort()\n  win = CH.render-chart(bar).title("Quarterly").width(600).height(400)\n  {CH.is-DataSeries(bar); CH.is-ChartWindow(win); to-string(win._output())}\nend',
  ],
  [
    'reactor-pure-react-and-simulate-trace',
    'import reactors as R\nimport image as I\nimport color as C\nblock:\n  w = reactor:\n    init: 0,\n    on-tick: lam(n :: Number) -> Number: n + 2 end,\n    on-key: lam(n :: Number, k :: String) -> Number: if k == "r": 0 else: n + 10 end end,\n    to-draw: lam(n :: Number) -> I.Image: I.circle(10 + n, "solid", C.blue) end,\n    stop-when: lam(n :: Number) -> Boolean: n >= 6 end\n  end\n  w2 = R.react(R.react(w, R.time-tick), R.keypress("x"))\n  trace-tbl = R.simulate-trace(w, 5)\n  {R.get-value(w2); R.is-stopped(w2); I.image-width(R.draw(w2)); trace-tbl}\nend',
  ],
  [
    'b2t2-stateful-sample-rows',
    'block:\n  fun sample-rows<R>(t :: Table<{ | R }>, k :: Number) -> Table<{ | R }>:\n    var count = 0\n    t.filter(lam(_r) block:\n      keep = count < k\n      count := count + 1\n      keep\n    end)\n  end\n  tbl = table: name, score\n    row: "Ada", 95\n    row: "Grace", 98\n    row: "Alan", 92\n  end\n  sample-rows(tbl, 2)\nend',
  ],
  [
    'rt-fix-tuple-self-eq-roughnum-identical',
    'block:\n  t = { ~1.5; 2 }\n  r = { a: ~1.5 }\n  { equal-always(t, t); equal-now(r, r) }\nend',
  ],
  [
    'rt-fix-to-string-named-fun-and-unicode-case',
    'block:\n  fun alpha(x :: Number) -> Number: x + 1 end\n  { to-string(alpha); string-toupper("ﬁﬂßéΩ"); string-tolower("ÉΩİ") }\nend',
  ],
  [
    'rt-fix-to-repr-nested-cyclic-array-id',
    'block:\n  inner :: RawArray<Any> = [raw-array: 0]\n  _ = raw-array-set(inner, 0, inner)\n  outer :: RawArray<Any> = [raw-array: inner]\n  to-repr(outer)\nend',
  ],
  [
    'rt2-w1-num-expt-rat-nthroot-bits',
    'num-expt(2 / 3, 1 / 3)',
  ],
  [
    'rt2-w3-num-log-bigint-gt-1e308',
    'num-log(num-expt(2, 1025))',
  ],
  [
    'rt2-fix-runtime-method-self-store-ref-arr-table-ops',
    [
      'use context static-pyret',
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
  [
    'rt2-fix-nested-closed-open-rec-subtyping-and-deep-fuel',
    [
      'use context static-pyret',
      'fun take-nested<R>(x :: { inner :: { a :: Number | R } }) -> { inner :: { a :: Number } }:',
      '  x',
      'end',
      'v = take-nested({ inner: { a: 42, b: "extra", method m(self): self.a end } })',
      'd = { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: { a: 7 } } } } } } } } } } } } } } } } } }',
      'v.inner.a + d.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a.a',
    ].join('\n'),
  ],
  [
    'rt2-fix-deferred-dot-and-mu-poly-meth-coercions',
    [
      'use context static-pyret',
      'base = {',
      '  n: 7,',
      '  method me(self): self end,',
      '  method tag<T>(self, x :: T) -> { Number; T }: { self.n; x } end',
      '}',
      'f = lam(o):',
      '  r = o.tag("ok")',
      '  _ = if true: o else: base end',
      '  r',
      'end',
      'consume = lam(r :: { tag :: (String -> { Number; String }) }):',
      '  r.tag("coerced")',
      'end',
      'fun mk<T>(x :: T):',
      '  { val: x, method clone(self): self end, method get(self) -> T: self.val end }',
      'end',
      'block:',
      '  var slot = mk(1)',
      '  slot := mk(9)',
      '  box = { base: 10, method _plus<T>(self, other :: T) -> { Number; T }: { self.base; other } end }',
      '  u = if true: { a: 1, method id<T>(self, x :: T) -> T: x end } else: { b: "two", method id<T>(self, x :: T) -> T: x end } end',
      '  { f(base).{0}; consume(base).{1}; slot.clone().get(); (box + "hi").{1}; u.id(33) }',
      'end',
    ].join('\n'),
  ],
  [
    'ground-as-tag-adt0-and-union-narrowing',
    [
      'import image as I',
      'import color as C',
      'data Tok:',
      '  | tok-num(n :: Number)',
      '  | tok-eof',
      'end',
      'fun unpack-tok(x :: Union<Tok, Union<String, Number>>) -> Number:',
      '  if is-Tok(x):',
      '    cases (Tok) x:',
      '      | tok-num(n) => n',
      '      | tok-eof => 0',
      '    end',
      '  else if is-string(x):',
      '    string-length(x)',
      '  else:',
      '    x + 100',
      '  end',
      'end',
      'fun pick-color(x :: Any) -> C.Color:',
      '  if C.is-Color(x): x else: C.black end',
      'end',
      'block:',
      '  r0 = C.color(200, 100, 50, 1)',
      '  r1 = I.coerce-color(r0)',
      '  r2 = pick-color(r0)',
      '  circ = I.circle(12, I.mode-fade(0.5), r0)',
      '  { r1 <=> r0; r2 <=> r0; I.image-width(circ); unpack-tok(tok-num(42)); unpack-tok("hello"); unpack-tok(7) }',
      'end',
    ].join('\n'),
  ],
];

const NEGATIVE_STATIC_CASES = [
  [
    'image-color-rejects-non-color-non-string',
    'import image as I\nI.circle(10, "solid", 42)',
  ],
  [
    'starter2024-image-color-rejects-boolean',
    'use context starter2024\nrectangle(20, 30, "outline", true)',
  ],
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
    'record-extend-on-adt-rejected',
    'data Box:\n  | box(ref v :: Number)\nend\nb = box(1)\nb.{ v: 2 }',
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
    'reactor-on-tick-state-mismatch',
    'reactor:\n  init: 0,\n  on-tick: lam(s :: String) -> String: s end\nend',
  ],
  [
    'reactor-to-draw-non-image-rejected',
    'reactor:\n  init: 0,\n  to-draw: lam(n :: Number) -> Number: n end\nend',
  ],
  [
    'reactor-stop-when-non-bool-rejected',
    'reactor:\n  init: 0,\n  stop-when: lam(n :: Number) -> Number: n end\nend',
  ],
  [
    'rt-fix-poly-rec-to-mono-unsound-self-bypass',
    'block:\n  bad-obj = {\n    id: lam<A>(x :: A) -> A: x end,\n    method boom(self :: { missing :: String }) -> String:\n      self.missing\n    end\n  }\n  coerced :: { id :: (Number -> Number), boom :: ( -> String) } = bad-obj\n  coerced.boom()\nend',
  ],
  [
    'rt-fix-imu-record-pingpong-occurs-check',
    'block:\n  boom = lam(x, y):\n    block:\n      obj1 = { inner: x, method me(self): self end }\n      rec1 = { a: obj1, me: 0 }\n      _ = if false: x else: rec1 end\n      obj2 = { a: { inner: y }, method me(self): self end }\n      _ = if false: y else: obj2 end\n      var box = y\n      box := x\n      0\n    end\n  end\n  boom\nend',
  ],
  [
    'rt-fix-row-poly-smuggle-poly-meth-incompat-extend',
    'block:\n  obj = {\n    x: 10,\n    method m<A>(self :: { x :: Number }, y :: A) -> Number: self.x end\n  }\n  bad = obj.{ x: "not-a-num" }\n  bad.m<Boolean>(true)\nend',
  ],
  [
    'rt-fix-local-adt-capturing-outer-typaram-ann',
    'block:\n  fun outer<T>(x :: T) -> T:\n    block:\n      data Box:\n        | mk-box(val :: T)\n      end\n      cases (Box) mk-box(x):\n        | mk-box(v) => v\n      end\n    end\n  end\n  outer<Number>(42)\nend',
  ],
  [
    'rt-fix-local-adt-capturing-outer-typaram-blank',
    'block:\n  fun outer<T>(x :: T) -> T:\n    block:\n      data Box:\n        | mk-box(val)\n      end\n      cases (Box) mk-box(x):\n        | mk-box(v) => v\n      end\n    end\n  end\n  outer<Number>(42)\nend',
  ],
  [
    'rt-fix-blank-adt-field-bare-method-smuggle',
    'data Box:\n  | mk-box(x)\nend\nb = mk-box(method(self :: { a :: Number }) -> Number: self.a end)\ncases (Box) b:\n  | mk-box(_) => 1\nend',
  ],
  [
    'rt2-w2-bare-method-in-var-ref',
    'block:\n  var m = method(self :: { x :: Number }) -> Number: self.x end\n  1\nend',
  ],
  [
    'rt2-w2-bare-method-in-mutable-obj-field',
    'block:\n  o = {\n    ref m: method(self :: { x :: Number }) -> Number: self.x end\n  }\n  o\nend',
  ],
  [
    'rt2-w2-bare-method-in-raw-array',
    'block:\n  arr = [raw-array: method(self :: { x :: Number }) -> Number: self.x end]\n  arr\nend',
  ],
  [
    'rt2-fix-neg-sextend-imu-obj-incompat-self-no-stackoverflow',
    [
      'use context static-pyret',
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
    'union-adt0-or-string-non-member-rejected',
    'import color as C\nfun take-col(c :: Union<C.Color, String>) -> C.Color:\n  if C.is-Color(c): c else: C.color-named(c) end\nend\ntake-col(42)',
  ],
  [
    'poly-adt-is-pred-not-unsafely-narrowed',
    'block:\n  x :: Any = [list: "hi"]\n  if is-List(x): x.first + 1 else: 0 end\nend',
  ],
];

function buildPhase4TamperCases() {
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

async function runHostIoTests(wasm, baseDir) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p4-'));
  try {
    const filePath = path.join(tmpDir, 'notes.txt');
    const csvPath = path.join(tmpDir, 'items.csv');
    fs.writeFileSync(csvPath, 'item,price\napple,3\npear,5\n', 'utf8');

    const fsSrc = [
      'import filesystem as FS',
      'import file as F',
      'import pathlib as P',
      'import timing as T',
      'import csv as CSV',
      'import data-source as DS',
      'block:',
      `  p = ${JSON.stringify(filePath)}`,
      `  cp = ${JSON.stringify(csvPath)}`,
      '  _ = FS.write-file-string(p, "hello-fs")',
      '  ex = FS.exists(p) and FS.is-file(p)',
      '  txt = F.file-to-string(p)',
      '  bn = P.basename(p, ".txt")',
      '  t0 = T.time-now()',
      '  loaded = load-table: item :: String, price :: Number',
      '    source: CSV.csv-table-file(cp, { header-row: true })',
      '    sanitize item using DS.string-sanitizer',
      '    sanitize price using DS.num-sanitizer',
      '  end',
      '  {ex; txt; bn; t0 > 0; loaded.length(); loaded.row-n(1)["price"]}',
      'end',
    ].join('\n');

    const compiledFs = SP.compileStatic(fsSrc, { uri: 'host-fs.arr', baseDir, skipLeanCheck: true });
    assert.equal(SP.checkProgramWasm(compiledFs.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledFs.ir).ok, true);
    const leanSandboxFs = SP.evalProgramWasm(compiledFs.ir, 200000, wasm);
    assert.equal(leanSandboxFs.kind, 'done');
    assert.equal(leanSandboxFs.outcome.status, 'dyn-err');
    assert.equal(leanSandboxFs.outcome.err, 'host-io');

    const jsFsAsync = await SP.evalStaticProgramAsync(compiledFs.ir, { gasPerSlice: 3 }, compiledFs.js);
    assert.equal(jsFsAsync.outcome.status, 'val');
    assert.equal(jsFsAsync.outcome.value.kind, 'tuple');
    assert.equal(jsFsAsync.outcome.value.elems[0].val, true);
    assert.equal(jsFsAsync.outcome.value.elems[1].val, 'hello-fs');
    assert.equal(jsFsAsync.outcome.value.elems[2].val, 'notes');
    assert.equal(jsFsAsync.outcome.value.elems[3].val, true);
    assert.equal(jsFsAsync.outcome.value.elems[4].val.num, 2n);
    assert.equal(jsFsAsync.outcome.value.elems[5].val.num, 5n);

    const promptsSeen = [];
    const ioSrc = [
      'import iolib as IO',
      'block:',
      '  fun ask-twice(n :: Number) -> String:',
      '    if n <= 0: ""',
      '    else: IO.prompt("Q" + to-string(n)) + ":" + ask-twice(n - 1)',
      '    end',
      '  end',
      '  ask-twice(2) + IO.input()',
      'end',
    ].join('\n');
    const compiledIo = SP.compileStatic(ioSrc, { uri: 'host-io.arr', baseDir, skipLeanCheck: true });
    assert.equal(SP.checkProgramWasm(compiledIo.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledIo.ir).ok, true);
    const answers = ['ans2', 'ans1', 'tail'];
    let ansIdx = 0;
    const jsIo = await SP.evalStaticProgramAsync(
      compiledIo.ir,
      {
        gasPerSlice: 2,
        promptHandler: (promptMsg) =>
          new Promise((resolve) => {
            promptsSeen.push(promptMsg);
            setTimeout(() => resolve(answers[ansIdx++]), 2);
          }),
        stdin: () =>
          new Promise((resolve) => {
            setTimeout(() => resolve(answers[ansIdx++]), 2);
          }),
      },
      compiledIo.js
    );
    assert.equal(jsIo.outcome.status, 'val');
    assert.equal(jsIo.outcome.value.val, 'ans2:ans1:tail');
    assert.deepEqual(promptsSeen, ['Q2', 'Q1']);

    const chartHostSrc = [
      'import charts as CH',
      'import image as I',
      'block:',
      '  bar = CH.from-list.bar-chart([list: "A", "B", "C"], [list: 10, 25, 15])',
      '  win = CH.render-chart(bar).title("Quarterly")',
      '  img = win.get-image()',
      '  {I.is-image(img); I.image-width(img) == 800; I.image-height(img) == 600}',
      'end',
    ].join('\n');
    const compiledChart = SP.compileStatic(chartHostSrc, {
      uri: 'host-chart.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledChart.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledChart.ir).ok, true);
    const leanChart = SP.evalProgramWasm(compiledChart.ir, 300000, wasm);
    const leanChartCli = SP.evalProgramCli(compiledChart.ir, 300000);
    assert.equal(leanChart.kind, 'done');
    assert.deepEqual(leanChart, leanChartCli);
    assert.equal(leanChart.outcome.status, 'dyn-err');
    assert.equal(leanChart.outcome.err, 'unmodeled-host');
    const jsChartAsync = await SP.evalStaticProgramAsync(compiledChart.ir, { gasPerSlice: 5 }, compiledChart.js);
    assert.equal(jsChartAsync.outcome.status, 'val');
    assert.deepEqual(
      jsChartAsync.outcome.value.elems.map((e) => e.val),
      [true, true, true]
    );

    const sdHostSrc = [
      'import string-dict as SD',
      'data Cyc: | cyc-d(d :: SD.MutableStringDict<Cyc>) end',
      'block:',
      '  d1 = [SD.string-dict: "a", 15, "b", 10]',
      '  d2 = [SD.string-dict: "b", 10, "a", 15]',
      '  d3 = d1.set("c", 99).remove("a")',
      '  msd = [SD.mutable-string-dict: "a", 1, "b", 2]',
      '  frz = msd.freeze()',
      '  sealed = msd.seal()',
      '  _ = msd.set-now("b", 20)',
      '  c1 :: SD.MutableStringDict<Cyc> = [SD.mutable-string-dict:]',
      '  c2 :: SD.MutableStringDict<Cyc> = [SD.mutable-string-dict:]',
      '  _ = c1.set-now("self", cyc-d(c1))',
      '  _ = c2.set-now("self", cyc-d(c2))',
      '  {d1 == d2; d3.count(); d3.get-value("c"); is-none(d3.get("a")); sealed.get-value-now("b"); frz.get-value("b"); equal-now(msd, [SD.mutable-string-dict: "b", 20, "a", 1]); not(msd <=> [SD.mutable-string-dict: "b", 20, "a", 1]); equal-now(c1, c2)}',
      'end',
    ].join('\n');
    const compiledSd = SP.compileStatic(sdHostSrc, {
      uri: 'host-sd.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledSd.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledSd.ir).ok, true);
    const leanSd = SP.evalProgramWasm(compiledSd.ir, 300000, wasm);
    assert.equal(leanSd.kind, 'done');
    assert.equal(leanSd.outcome.status, 'dyn-err');
    assert.equal(leanSd.outcome.err, 'unmodeled-host');
    const jsSdSync = SP.evalStaticProgramSync(compiledSd.ir, undefined, compiledSd.js);
    const jsSdP1 = await SP.evalStaticProgramAsync(compiledSd.ir, { gasPerSlice: 1 }, compiledSd.js);
    const jsSdP5 = await SP.evalStaticProgramAsync(compiledSd.ir, { gasPerSlice: 5 }, compiledSd.js);
    assert.equal(jsSdSync.outcome.status, 'val');
    assert.equal(SP.outcomesMatch(jsSdSync.outcome, jsSdP1.outcome), true);
    assert.equal(SP.outcomesMatch(jsSdSync.outcome, jsSdP5.outcome), true);
    assert.deepEqual(
      jsSdSync.outcome.value.elems.map((e) => (e.kind === 'num' ? e.val.num : e.val)),
      [true, 2n, 99n, true, 20n, 2n, true, true, true]
    );

    const sealedErrSrc = 'import string-dict as SD\nblock:\n  s = [SD.mutable-string-dict: "a", 1].seal()\n  s.set-now("a", 2)\nend';
    const compiledSealed = SP.compileStatic(sealedErrSrc, {
      uri: 'host-sd-sealed.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledSealed.ir, wasm).ok, true);
    const jsSealedSync = SP.evalStaticProgramSync(compiledSealed.ir, undefined, compiledSealed.js);
    const jsSealedP1 = await SP.evalStaticProgramAsync(compiledSealed.ir, { gasPerSlice: 1 }, compiledSealed.js);
    assert.equal(jsSealedSync.outcome.status, 'dyn-err');
    assert.equal(jsSealedSync.outcome.err, 'user-raise');
    assert.equal(SP.outcomesMatch(jsSealedSync.outcome, jsSealedP1.outcome), true);

    const jsonHostSrc =
      'import json as J\nblock:\n  parsed = J.read-json("{\\"name\\": \\"Ada\\", \\"nums\\": [10, 20], \\"ok\\": true, \\"nil\\": null}")\n  ser1 = parsed.serialize()\n  re = J.read-json(ser1)\n  j2 = J.tojson({ a: 1, b: [list: true, "hi"] })\n  {parsed == re; j2.serialize()}\nend';
    const compiledJson = SP.compileStatic(jsonHostSrc, {
      uri: 'host-json.arr',
      baseDir,
      skipLeanCheck: true,
      session: new SP.StaticModuleSession(),
    });
    assert.equal(SP.checkProgramWasm(compiledJson.ir, wasm).ok, true);
    assert.equal(SP.checkProgramCli(compiledJson.ir).ok, true);
    const leanJson = SP.evalProgramWasm(compiledJson.ir, 300000, wasm);
    assert.equal(leanJson.kind, 'done');
    assert.equal(leanJson.outcome.status, 'dyn-err');
    assert.equal(leanJson.outcome.err, 'unmodeled-host');
    const jsJsonSync = SP.evalStaticProgramSync(compiledJson.ir, undefined, compiledJson.js);
    const jsJsonP1 = await SP.evalStaticProgramAsync(compiledJson.ir, { gasPerSlice: 1 }, compiledJson.js);
    const jsJsonP5 = await SP.evalStaticProgramAsync(compiledJson.ir, { gasPerSlice: 5 }, compiledJson.js);
    assert.equal(jsJsonSync.outcome.status, 'val');
    assert.equal(SP.outcomesMatch(jsJsonSync.outcome, jsJsonP1.outcome), true);
    assert.equal(SP.outcomesMatch(jsJsonSync.outcome, jsJsonP5.outcome), true);
    assert.deepEqual(
      jsJsonSync.outcome.value.elems.map((e) => e.val),
      [true, '{"a": 1, "b": [true, "hi"]}']
    );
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

  await runHostIoTests(wasm, baseDir);

  let negCount = 0;
  for (const [name, src] of NEGATIVE_STATIC_CASES) {
    let threw = false;
    try {
      SP.compileStatic(src, { uri: `${name}.arr`, baseDir });
    } catch (_) {
      threw = true;
    }
    assert.equal(threw, true, `[negative:${name}] expected static type error, but compilation succeeded`);
    negCount++;
  }

  let tamperCount = 0;
  for (const [name, forgedIr] of buildPhase4TamperCases()) {
    const wRes = SP.checkProgramWasm(forgedIr, wasm);
    const cRes = SP.checkProgramCli(forgedIr);
    assert.equal(wRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR!`);
    tamperCount++;
  }

  console.log(`PHASE4_SUITE_OK: positive=${posCount} host_io=2 negative=${negCount} tamper=${tamperCount}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
