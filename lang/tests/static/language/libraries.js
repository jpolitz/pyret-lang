const { INLINE_COUNTRIES_CSV } = require('./fixtures');

const accepts = [
  ['list-literal-and-combinators', 'block:\n  xs = [list: 5, 1, 4, 2, 3]\n  sorted = xs.sort()\n  doubled = sorted.map(lam(n): n * 2 end)\n  evens = xs.filter(lam(n): num-modulo(n, 2) == 0 end)\n  [string: doubled.join-str(","), "|", evens.foldl(lam(el, acc): acc + el end, 0)]\nend'],
  ['for-sugar-map-fold-filter', 'block:\n  nums = range(1, 6)\n  sq = for map(x from nums): x * x end\n  total = for fold(acc from 0, x from sq): acc + x end\n  big = for filter(x from sq): x >= 9 end\n  {total; big.length()}\nend'],
  ['option-stdlib', 'block:\n  a = some(10).and-then(lam(x): x + 5 end).or-else(0)\n  n :: Option<Number> = none\n  b = n.and-then(lam(x): x + 5 end).or-else(99)\n  a + b\nend'],
  ['either-and-pick-stdlib', 'import either as E\nimport pick as P\nblock:\n  e1 :: E.Either<Number, String> = E.left(12)\n  p1 :: P.Pick<Number, String> = P.pick-some(3, "rest")\n  n1 = cases (E.Either) e1:\n    | left(v) => v\n    | right(_) => 0\n  end\n  n2 = cases (P.Pick) p1:\n    | pick-none => 0\n    | pick-some(elt, _) => elt\n  end\n  n1 + n2\nend'],
  ['constants-and-math-stdlib', 'import constants as C\nimport math as M\nblock:\n  xs = [list: 8, 3, 12, 1, 9]\n  {M.sum(xs); M.min(xs); M.max(xs); M.arg-min(xs); M.arg-max(xs); C.PI > 3}\nend'],
  ['srcloc-plus-and-methods', 'import srcloc as S\nblock:\n  l1 = S.srcloc("a.arr", 1, 0, 0, 1, 5, 5)\n  l2 = S.srcloc("a.arr", 2, 0, 6, 2, 4, 10)\n  merged = l1.plus(l2)\n  [string: merged.format(true), "|", l1.before(l2), "|", l2.after(l1)]\nend'],
  ['color-and-valueskeleton-and-equality-stdlib', 'import color as C\nimport valueskeleton as VS\nimport equality as EQ\nblock:\n  sk = VS.vs-str("ok")\n  comb = EQ.equal-and(EQ.Unknown("r", 1, 2), EQ.NotEqual("n", 3, 4))\n  {C.rebecca-purple.red; C.is-Color(C.crimson); VS.is-vs-str(sk); EQ.is-NotEqual(comb)}\nend'],
  ['format-stdlib', 'import format as F\nF.format("num=~a str=~s tilde=~~ nl=~n!", [list: 42, "hi"])'],
  ['prelude-string-list-option-fns', 'block:\n  n1 = string-to-number("3/4").or-else(0)\n  n2 = string-to-number("bad").or-else(-1)\n  chars = string-explode("xyz").join-str("-")\n  sp1 = string-split("a:b:c", ":").join-str("|")\n  sp2 = string-split-all("a:b:c", ":").join-str("|")\n  f1 = string-find-opt("bananas", "na").or-else(-1)\n  cps = string-to-code-points("AB")\n  rebuilt = string-from-code-points(cps)\n  [string: n1 + n2 + f1, "/", chars, "/", sp1, "/", sp2, "/", rebuilt]\nend'],
  [
    'data-source-sanitizers-and-load-table',
    'import data-source as DS\nblock:\n  mk-src = {\n    load: lam(titles :: List<String>, _opts :: List<DS.DataSourceLoaderOption<Any, Any>>):\n      headers = [list: {titles.get(0); DS.string-sanitizer}, {titles.get(1); DS.string-sanitizer}, {titles.get(2); DS.string-sanitizer}]\n      rows = [list:\n        [list: DS.c-str("Bob"), DS.c-str("1,200"), DS.c-str("yes")],\n        [list: DS.c-str("Alice"), DS.c-num(45), DS.c-bool(false)]\n      ]\n      {headers; rows; none}\n    end\n  }\n  loaded = load-table: name :: String, score :: Number, active :: Boolean\n    source: mk-src\n    sanitize name using DS.string-sanitizer\n    sanitize score using DS.num-sanitizer\n    sanitize active using DS.bool-sanitizer\n  end\n  {loaded; DS.option-sanitizer(DS.num-sanitizer)(DS.c-empty, "x", 0)}\nend',
  ],
  [
    'resource-csv-file-animals',
    'import statistics as S\nresource csv-file("tests/io-tests/tests", "animals-ds-2024.csv") as animals\nblock:\n  dogs = sieve animals using Species, Fixed:\n    (Species == "dog") and Fixed\n  end\n  ages = extract "Age (years)" from dogs end\n  {animals.length(); dogs.length(); S.mean(ages); animals.row(  "Pip", "cat", "male", 2, true, 4, 8, 3)["Name"]}\nend',
  ],
  [
    'resource-csv-url-inline-options',
    'resource csv-url("https://example.test/countries.csv", { emptyStringsAsNone: true }) as countries\nblock:\n  euro = sieve countries using Continent:\n    Continent == "Europe"\n  end\n  {countries.length(); euro.length(); euro.row-n(0)["Country Name"]; euro.row-n(1)["Population"]}\nend',
    { compile: { resources: { 'https://example.test/countries.csv': INLINE_COUNTRIES_CSV } } },
  ],
  [
    'statistics-stdlib-suite',
    'import statistics as S\nblock:\n  xs = [list: 2, 4, 4, 4, 5, 5, 7, 9]\n  ev = [list: 10, 2, 8, 4]\n  reg = S.linear-regression([list: 1, 2, 3, 4], [list: 3, 5, 7, 9])\n  r2 = S.r-squared([list: 1, 2, 3, 4], [list: 3, 5, 7, 9], reg)\n  {S.mean(xs); S.median(xs); S.median(ev); S.modes(xs); S.variance(xs); num-round(S.stdev(xs)); reg(10); r2}\nend',
  ],
  [
    'matrices-stdlib-suite',
    'import matrices as MTX\nblock:\n  a = MTX.lists-to-matrix([list: [list: 2, 1], [list: 5, 3]])\n  inv = MTX.mtx-inverse(a)\n  prod = MTX.mtx-mult(a, inv)\n  b = MTX.col-matrix([list: 4, 11])\n  sol = MTX.mtx-solve(a, b)\n  v1 = MTX.vector([list: 1, 0, 0])\n  v2 = MTX.vector([list: 0, 1, 0])\n  v3 = MTX.vec-cross(v1, v2)\n  tbl = table: c1, c2\n    row: 1, 2\n    row: 3, 4\n  end\n  tm = MTX.table-to-matrix(tbl)\n  {MTX.mtx-determinant(a); prod == MTX.identity-matrix(2); MTX.mtx-get(sol, 0, 0); MTX.mtx-get(sol, 1, 0); MTX.vec-get(v3, 2); MTX.mtx-trace(tm)}\nend',
  ],
  [
    'load-table-custom-sanitizers',
    [
      "use context static-pyret",
      "import data-source as DS",
      "src = {",
      "  load: lam(headers, _opts):",
      "    {",
      "      empty;",
      "      [list:",
      "        [list: DS.c-str(\"alice\"), DS.c-num(12)],",
      "        [list: DS.c-str(\"bob\"), DS.c-str(\"30\")]",
      "      ];",
      "      none",
      "    }",
      "  end",
      "}",
      "tbl = load-table: name :: String, score :: Number",
      "  source: src",
      "  sanitize name using DS.string-sanitizer",
      "  sanitize score using DS.num-sanitizer",
      "end",
      "{ tbl.length(); tbl.row-n(0)[\"name\"]; tbl.row-n(1)[\"score\"] }",
    ].join('\n'),
  ],
  [
    'arrays-sort-nums-rough-rat-and-bound',
    [
      'use context starter2024',
      'ra = [raw-array: ~3.5, 1/3, 2, ~-1.25]',
      '_ = raw-array-sort-nums(ra, true)',
      'a = [array: 9, 1/2, ~2.5, 1]',
      'sorter = a.sort-nums',
      '_ = sorter(false)',
      'fun sort-unann(x): x.sort-nums(true) end',
      'b = sort-unann([array: 4, 2, 3])',
      '{ raw-array-get(ra, 1); a.get-now(0); b.get-now(0) }',
    ].join('\n'),
  ],
  [
    'arrays-build-invalid-len-raises',
    [
      'use context starter2024',
      'raw-array-build(lam(x :: Number) -> Number: x end, 4294967296)',
    ].join('\n'),
  ],
  [
    'arrays-stdlib-suite',
    'import arrays as A\nblock:\n  arr = [A.array: 30, 10, 20]\n  _ = arr.set-now(1, 5)\n  mapped = arr.map(lam(x): x * 2 end)\n  flt = mapped.filter(lam(x): x >= 40 end)\n  folded = arr.fold(lam(acc, el, idx): acc + el + idx end, 0, 0)\n  _ = arr.sort-nums(true)\n  {A.is-array(arr); arr.length(); arr.get-now(0); arr.to-list-now(); flt.to-list-now(); folded}\nend',
  ],
  [
    'sets-stdlib-suite',
    'import sets as S\nblock:\n  s1 = [S.set: 3, 1, 2, 1]\n  s2 = [S.tree-set: 2, 3, 4]\n  u = s1.union(s2)\n  inter = s1.intersect(s2)\n  diff = s1.difference(s2)\n  sym = s1.symmetric-difference(s2)\n  sl = [S.set: [list: 1, 2], [list: 1, 2], [list: 3]]\n  st = [S.tree-set: {"b"; 2}, {"a"; 9}, {"b"; 1}]\n  {s1.size(); s1.member(2); not(s1.member(9)); u.size(); inter.size(); diff.to-list(); sym.size(); sl.size(); st.to-list()}\nend',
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
    'reactor-custom-events-and-sinks-pure-trace',
    'import reactors as R\nblock:\n  src = R.every(1/2)\n  r = reactor:\n    init: 10,\n    on(src): lam(w, n): w + n end,\n    on-to(src, R.spy-on): lam(w, n): {w * 2; [string: "doubled ", n]} end,\n    to(R.spy-on): lam(w): [string: "state ", w] end\n  end\n  t = r.start-trace().react(R.custom-event(src, 5))\n  mt = t.get-message-trace-as-table()\n  {t.get-value(); t.get-trace(); mt.get-column("tick"); mt.get-column("message"); R.event-source-name(src)}\nend',
  ],
  [
    'list-get-set-oob-and-template-dots-messages',
    [
      'use context starter2024',
      'fun todo-fn(n :: Number) -> Number:',
      '  ...',
      'end',
      'check "oob and template":',
      '  [list: "cat", "dog"].get(5) raises "get: n too large 5"',
      '  [list: "cat", "dog"].set(4, "owl") raises "set: n too large 4"',
      '  todo-fn(3) raises "Template expressions cannot be evaluated"',
      'end',
      '42',
    ].join('\n'),
    { value: true },
  ],
];

const rejects = [
  [
    'arrays-raw-sort-nums-non-num',
    'use context starter2024\nraw-array-sort-nums([raw-array: "b", "a"], true)',
  ],
  [
    'arrays-array-sort-nums-non-num',
    'use context starter2024\narray-sort-nums([array: "b", "a"], true)',
  ],
  [
    'arrays-method-sort-nums-non-num',
    'use context starter2024\n[array: "b", "a"].sort-nums(true)',
  ],
  [
    'arrays-user-shadowed-data-array-no-sort-nums',
    'use context starter2024\ndata Array<A>:\n  | my-arr(x :: A)\nend\nmy-arr(1).sort-nums(true)',
  ],
  [
    'image-color-rejects-non-color-non-string',
    'import image as I\nI.circle(10, "solid", 42)',
  ],
  [
    'starter2024-image-color-rejects-boolean',
    'use context starter2024\nrectangle(20, 30, "outline", true)',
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
];

function forged() {
  return [];
}

module.exports = { accepts, rejects, forged };
