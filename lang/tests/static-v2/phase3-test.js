const assert = require('node:assert/strict');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const B2T2_PRELUDE = [
  'import tables as TS',
  'import math as M',
  'students = table: name, age, fav-color',
  '  row: "Bob", 12, "blue"',
  '  row: "Alice", 17, "green"',
  '  row: "Eve", 13, "red"',
  'end',
  'students-missing = table: name, age, fav-color',
  '  row: "Bob", none, some("blue")',
  '  row: "Alice", some(17), some("green")',
  '  row: "Eve", some(13), none',
  'end',
  'gradebook = table: name, age, quiz1, quiz2, midterm, quiz3, quiz4, final',
  '  row: "Bob", 12, 8, 9, 77, 7, 9, 87',
  '  row: "Alice", 17, 6, 8, 88, 8, 7, 85',
  '  row: "Eve", 13, 7, 9, 84, 8, 8, 77',
  'end',
  'gradebook-missing = table: name, age, quiz1, quiz2, midterm, quiz3, quiz4, final',
  '  row: "Bob", 12, some(8), 9, 77, some(7), 9, 87',
  '  row: "Alice", 17, some(6), 8, 88, none, 7, 85',
  '  row: "Eve", 13, none, 9, 84, some(8), 8, 77',
  'end',
  'gradebook-seq = table: name, age, quizzes, midterm, final',
  '  row: "Bob", 12, [list: 8, 9, 7, 9], 77, 87',
  '  row: "Alice", 17, [list: 6, 8, 8, 7], 88, 85',
  '  row: "Eve", 13, [list: 7, 9, 8, 8], 84, 77',
  'end',
  'gradebook-table = table: name, age, quizzes, midterm, final',
  '  row: "Bob", 12, (table: quiz-no, grade row: 1, 8 row: 2, 9 end), 77, 87',
  '  row: "Alice", 17, (table: quiz-no, grade row: 1, 6 row: 2, 8 end), 88, 85',
  'end',
  'jelly-anon = table: get-acne, red, black, white, orange, brown',
  '  row: true, false, false, false, true, false',
  '  row: true, false, true, false, false, false',
  '  row: false, false, false, false, false, false',
  '  row: true, false, true, false, true, false',
  '  row: true, false, false, false, true, true',
  '  row: true, false, false, false, true, false',
  'end',
  'jelly-named = table: name, get-acne, red, black, white, orange, brown',
  '  row: "Emily", true, false, false, false, true, false',
  '  row: "Jacob", true, false, true, false, false, false',
  '  row: "Emma", false, false, false, false, false, false',
  '  row: "Ethan", true, false, true, false, true, false',
  '  row: "Matthew", true, false, false, false, true, true',
  '  row: "Hailey", true, false, false, false, true, false',
  'end',
  'employees = table: last-name, dept-id',
  '  row: "Rafferty", 31',
  '  row: "Jones", 33',
  '  row: "Heisenberg", 33',
  '  row: "Robinson", 34',
  'end',
  'departments = table: dept-id, dept-name',
  '  row: 31, "Sales"',
  '  row: 33, "Engineering"',
  '  row: 34, "Clerical"',
  '  row: 35, "Marketing"',
  'end',
].join('\n');

const INLINE_COUNTRIES_CSV = [
  'Country Name,Continent,Population,Has Coast',
  'Norway,Europe,5.5,TRUE',
  'Bolivia,South America,12.2,FALSE',
  'Japan,Asia,124.5,TRUE',
  'Switzerland,Europe,,FALSE',
].join('\n');

const POSITIVE_CASES = [
  [
    'sing-str-subtyping-and-widening',
    'block:\n  k :: "alpha" = "alpha"\n  s :: String = k\n  xs :: List<String> = [list: "alpha", "beta", "gamma"]\n  s + ":" + xs.join-str(",")\nend',
  ],
  [
    'open-rec-row-poly-move',
    'block:\n  fun move(b): b.{ x: b.x + b.vx, y: b.y + b.vy } end\n  p1 = move({ x: 1, y: 2, vx: 3, vy: 4, color: "red" })\n  p2 = move({ x: 10, y: 20, vx: -2, vy: 5, mass: 99, active: true })\n  {p1.x; p1.y; p1.color; p2.x; p2.y; p2.mass; p2.active}\nend',
  ],
  [
    'closed-rec-extend-type-change-and-identity',
    'block:\n  base = { x: 1, y: 2 }\n  upd = base.{ y: "two", z: true }\n  same = base.{ y: 3 }\n  {upd.x; upd.y; upd.z; same == { x: 1, y: 3 }; not(same <=> { x: 1, y: 3 })}\nend',
  ],
  [
    'rec-extend-with-method',
    'block:\n  o = { m: 50, x: 100 }\n  merged = o.{ method m(self): self.x + 1 end, x: 99 }\n  merged.m()\nend',
  ],
  [
    'table-lit-ordered-row-and-add-row-value',
    'block:\n  t = table: name :: String, age :: Number\n    row: "Bob", 12\n    row: "Alice", 15\n  end\n  r1 = t.row("Eve", 13)\n  r2 = [t.new-row: "Dan", 14]\n  t.add-row(r1).add-row(r2)\nend',
  ],
  [
    'raw-row-and-row-methods',
    'import tables as TS\nblock:\n  raw-row = TS.raw-row\n  r = [raw-row: {"a"; 3}, {"b"; "hi"}]\n  {r; r["a"]; r.get-value("b"); r.get("a"); r.get("missing"); r.get-column-names(); is-row(r); not(r <=> [raw-row: {"a"; 3}, {"b"; "hi"}])}\nend',
  ],
  [
    'table-unordered-coercion-and-stack-alignment',
    'block:\n  t1 :: Table<{ a :: Number, b :: String }> = table: a, b\n    row: 1, "x"\n    row: 2, "y"\n  end\n  t2 :: Table<{ a :: Number, b :: String }> = table: b, a\n    row: "z", 3\n  end\n  stacked = t1.stack(t2)\n  {stacked.length(); stacked.row-n(2)["a"]; stacked.row-n(2)["b"]; is-table(stacked)}\nend',
  ],
  [
    'table-sql-extend-sieve-order-select-extract',
    'import tables as TS\nblock:\n  sales = table: item, qty, price\n    row: "pen", 10, 2\n    row: "book", 3, 15\n    row: "bag", 2, 30\n  end\n  extended = extend sales using qty, price:\n    revenue: qty * price,\n    cum-qty: TS.running-sum of qty\n  end\n  big = sieve extended using revenue:\n    revenue >= 30\n  end\n  ordered = order big:\n    revenue descending\n  end\n  sel = select item, revenue from ordered end\n  {sel; extract revenue from ordered end; extract cum-qty from extended end}\nend',
  ],
  [
    'table-reducers-suite',
    'import tables as TS\nblock:\n  tbl = table: name, age\n    row: "Bob", 12\n    row: "Alice", 15\n    row: "Eve", 9\n  end\n  ext = extend tbl using age:\n    diff0: TS.difference of age,\n    diff10: TS.difference-from(10) of age,\n    rmean: TS.running-mean of age,\n    rmax: TS.running-max of age,\n    rmin: TS.running-min of age,\n    rsum: TS.running-sum of age\n  end\n  total = tbl.reduce("age", TS.running-sum)\n  {ext; total}\nend',
  ],
  [
    'table-transform-and-type-change',
    'block:\n  tbl = table: name, age\n    row: "Bob", 12\n    row: "Alice", 15\n  end\n  t1 = transform tbl using age:\n    age: age + 1\n  end\n  t2 = t1.transform-column("age", lam(n): num-to-string(n) + "y" end)\n  {t2; extract age from t2 end}\nend',
  ],
  [
    'table-methods-comprehensive',
    'block:\n  t = table: a, b, c\n    row: 3, "x", true\n    row: 1, "y", false\n    row: 2, "z", true\n  end\n  t-ren = t.rename-column("b", "label")\n  t-drp = t-ren.drop("c")\n  t-ord = t-drp.order-by("a", true)\n  t-sel = t.select-columns([list: "c", "a"])\n  t-flt = t.filter-by("c", lam(flag): flag end)\n  {t.empty().length(); t.column("a"); t.get-column("b"); t.column-n(0); t.column-names(); t.all-rows().length(); t.all-columns().length(); t-ord; t-sel; t-flt}\nend',
  ],
  [
    'table-order-pause-safe-custom-lessthan',
    'block:\n  fun mk-box(n :: Number):\n    fun burn(k :: Number) -> Number:\n      if k <= 0: n else: burn(k - 1) end\n    end\n    {\n      v: n,\n      method _lessthan(self, other :: { v :: Number }) -> Boolean:\n        burn(25) < other.v\n      end,\n      method _greaterthan(self, other :: { v :: Number }) -> Boolean:\n        burn(25) > other.v\n      end\n    }\n  end\n  t = table: k, box\n    row: "c", mk-box(30)\n    row: "a", mk-box(10)\n    row: "b", mk-box(20)\n  end\n  sorted = order t: box ascending end\n  extract k from sorted end\nend',
  ],
  [
    'table-from-column-columns-rows-and-empty',
    'import tables as TS\nblock:\n  t1 = TS.table-from-column("a", [list: 10, 20]).add-column("b", [list: "x", "y"])\n  t2 = [TS.table-from-columns: {"a"; [list: 10, 20]}, {"b"; [list: "x", "y"]}]\n  t-emp = [TS.table-from-columns: {"a"; empty}, {"b"; empty}]\n  t-rows = [TS.table-from-rows: [TS.raw-row: {"a"; 10}, {"b"; "x"}], [TS.raw-row: {"a"; 20}, {"b"; "y"}]]\n  {t1 == t2; t1 == t-rows; t-emp.length(); t-emp.column-names(); to-repr(t1)}\nend',
  ],
  [
    'table-dynamic-add-column-slush',
    'block:\n  sales = table: item, qty\n    row: "pen", 10\n    row: "book", 3\n  end\n  dyn = sales.add-column("dyn" + "-col", [list: 100, 200])\n  {dyn.row-n(0)["item"]; dyn.row-n(1)["dyn-col"]; dyn.column-names()}\nend',
  ],
  [
    'table-dyn-err-oob-row-n',
    'block:\n  t = table: a row: 1 end\n  t.row-n(5)\nend',
  ],
  [
    'table-dyn-err-dup-dynamic-col',
    'block:\n  t = table: item row: "pen" end\n  t.add-column("it" + "em", [list: 99])\nend',
  ],
  [
    'table-dyn-err-slush-missing-col',
    'block:\n  t :: Table = table: a row: 1 end\n  t.row-n(0)["missing"]\nend',
  ],
  [
    'table-dyn-err-add-row-permuted-order',
    'block:\n  t1 = table: a, b row: 1, 2 end\n  t2 = table: b, a row: 2, 1 end\n  u1 :: Table<{ a :: Number, b :: Number }> = t1\n  u1.add-row(t2.row(2, 1))\nend',
  ],
  [
    'b2t2-example-tables',
    `${B2T2_PRELUDE}\n{students.length(); students-missing.row-n(0)["age"]; gradebook-seq.row-n(0)["quizzes"].length(); gradebook-table.row-n(1)["quizzes"].row-n(0)["grade"]}`,
  ],
  [
    'b2t2-dot-product',
    `${B2T2_PRELUDE}\nfun dot-product<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, c1 :: C1, c2 :: C2) -> Number:\n  ns = t.column(c1)\n  ms = t.column(c2)\n  for fold2(acc from 0, x from ns, y from ms):\n    acc + (x * y)\n  end\nend\ndot-product(gradebook, "quiz1", "quiz2")`,
  ],
  [
    'b2t2-sample-rows-pure',
    `${B2T2_PRELUDE}\nfun take-rows<R>(t :: Table<{ | R }>, k :: Number) -> Table<{ | R }>:\n  n = num-min(k, t.length())\n  fun loop(i :: Number, acc :: Table<{ | R }>) -> Table<{ | R }>:\n    if i >= n: acc\n    else: loop(i + 1, acc.add-row(t.row-n(i)))\n    end\n  end\n  loop(0, t.empty())\nend\nsampled = take-rows(gradebook-missing, 2)\n{sampled.length(); sampled.row-n(0)["name"]; sampled.row-n(1)["quiz3"]}`,
  ],
  [
    'b2t2-p-hacking-homogeneous-and-heterogeneous',
    `${B2T2_PRELUDE}\nfun fake-fisher(bs1 :: List<Boolean>, bs2 :: List<Boolean>) -> Number:\n  both-true = for fold2(acc from 0, a from bs1, b from bs2):\n    if a and b: acc + 1 else: acc end\n  end\n  if both-true >= 4: 0.01 else: 0.5 end\nend\nfun p-hacking(t :: Table<{ get-acne :: Boolean | ...Boolean }>) -> List<String>:\n  col-acne = t.column("get-acne")\n  rest = t.drop("get-acne")\n  for fold(found from empty, c from rest.column-names()):\n    col-jb = rest.column(c)\n    p = fake-fisher(col-acne, col-jb)\n    if p < 0.05: link(c, found) else: found end\n  end\nend\n{p-hacking(jelly-anon); p-hacking(jelly-named.drop("name"))}`,
  ],
  [
    'b2t2-quiz-score-select',
    `${B2T2_PRELUDE}\nfun row-mean(r :: Row<{ | ...Number }>) -> Number:\n  cols = r.get-column-names()\n  vals = cols.map(lam(c :: String): r[c] end)\n  M.sum(vals) / vals.length()\nend\nquiz-only = select quiz1, quiz2, quiz3, quiz4 from gradebook end\nwith-avg = gradebook.add-column("average-quiz", quiz-only.build-column("average", row-mean).column("average"))\nwith-avg.column("average-quiz")`,
  ],
  [
    'b2t2-group-by-retentive-and-subtractive',
    `${B2T2_PRELUDE}\nfun group-by-retentive<K, V, R>(t :: Table<{ [K] :: V | R }>, c :: K) -> List<{ V; Table<{ [K] :: V | R }> }>:\n  ks = distinct(t.column(c))\n  ks.map(lam(k :: V): { k; t.filter(lam(r): r[c] == k end) } end)\nend\nfun group-by-subtractive<K, V, R>(t :: Table<{ [K] :: V | R }>, c :: K) -> List<{ V; Table<{ | R }> }>:\n  ks = distinct(t.column(c))\n  ks.map(lam(k :: V): { k; t.filter(lam(r): r[c] == k end).drop(c) } end)\nend\nret = group-by-retentive(employees, "dept-id")\nsub = group-by-subtractive(employees, "dept-id")\n{ret.length(); ret.get(1).{1}.length(); sub.get(1).{1}.column("last-name")}`,
  ],
  [
    'b2t2-count-participants-and-employee-join',
    `${B2T2_PRELUDE}\nfun count-participants<C, R>(t :: Table<{ [C] :: Boolean | R }>, col :: C) -> Number:\n  t.filter(lam(r): r[col] end).length()\nend\nfun dept-id-to-name<R>(dept-tab :: Table<{ dept-id :: Number, dept-name :: String | R }>, id :: Number) -> String:\n  dept-tab.filter(lam(r): r["dept-id"] == id end).row-n(0)["dept-name"]\nend\nfun employee-to-dept<R1, R2>(nm :: String, empl-tab :: Table<{ last-name :: String, dept-id :: Number | R1 }>, dept-tab :: Table<{ dept-id :: Number, dept-name :: String | R2 }>) -> String:\n  did = empl-tab.filter(lam(r): r["last-name"] == nm end).row-n(0)["dept-id"]\n  dept-id-to-name(dept-tab, did)\nend\n{count-participants(jelly-anon, "brown"); count-participants(jelly-anon, "orange"); employee-to-dept("Jones", employees, departments)}`,
  ],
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
    { resources: { 'https://example.test/countries.csv': INLINE_COUNTRIES_CSV } },
  ],
  [
    'statistics-stdlib-suite',
    'import statistics as S\nblock:\n  xs = [list: 2, 4, 4, 4, 5, 5, 7, 9]\n  ev = [list: 10, 2, 8, 4]\n  reg = S.linear-regression([list: 1, 2, 3, 4], [list: 3, 5, 7, 9])\n  r2 = S.r-squared([list: 1, 2, 3, 4], [list: 3, 5, 7, 9], reg)\n  {S.mean(xs); S.median(xs); S.median(ev); S.modes(xs); S.variance(xs); num-round(S.stdev(xs)); reg(10); r2}\nend',
  ],
  [
    'matrices-stdlib-suite',
    'import matrices as MTX\nblock:\n  a = MTX.lists-to-matrix([list: [list: 2, 1], [list: 5, 3]])\n  inv = MTX.mtx-inverse(a)\n  prod = MTX.mtx-mult(a, inv)\n  b = MTX.col-matrix([list: 4, 11])\n  sol = MTX.mtx-solve(a, b)\n  v1 = MTX.vector([list: 1, 0, 0])\n  v2 = MTX.vector([list: 0, 1, 0])\n  v3 = MTX.vec-cross(v1, v2)\n  tbl = table: c1, c2\n    row: 1, 2\n    row: 3, 4\n  end\n  tm = MTX.table-to-matrix(tbl)\n  {MTX.mtx-determinant(a); prod == MTX.identity-matrix(2); MTX.mtx-get(sol, 0, 0); MTX.mtx-get(sol, 1, 0); MTX.vec-get(v3, 2); MTX.mtx-trace(tm)}\nend',
  ],
];

const NEGATIVE_STATIC_CASES = [
  ['mismatched-sing-str', 'k :: "alpha" = "beta"\nk'],
  [
    'row-ctor-on-unordered-table',
    'block:\n  t :: Table<{ a :: Number, b :: String }> = table: a, b row: 1, "x" end\n  t.row(2, "y")\nend',
  ],
  [
    'row-ctor-on-slush-table',
    'block:\n  t :: Table = table: a, b row: 1, "x" end\n  t.row(2, "y")\nend',
  ],
  [
    'row-ctor-wrong-arity',
    'block:\n  t = table: a, b row: 1, "x" end\n  t.row(2)\nend',
  ],
  [
    'closed-table-width-drop-rejected',
    'block:\n  t :: Table<{ a :: Number }> = table: a, b row: 1, 2 end\n  t\nend',
  ],
  [
    'key-apartness-violation-same-col',
    `${B2T2_PRELUDE}\nfun dot-product<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, c1 :: C1, c2 :: C2) -> Number:\n  t.column(c1).length() + t.column(c2).length()\nend\ndot-product(gradebook, "quiz1", "quiz1")`,
  ],
  [
    'duplicate-static-add-column',
    'block:\n  t = table: a, b row: 1, 2 end\n  t.add-column("a", [list: 3])\nend',
  ],
  [
    'rename-column-to-existing',
    'block:\n  t = table: a, b row: 1, 2 end\n  t.rename-column("a", "b")\nend',
  ],
  [
    'rename-column-to-same',
    'block:\n  t = table: a, b row: 1, 2 end\n  t.rename-column("a", "a")\nend',
  ],
  [
    'b2t2-err-swapped-columns',
    't :: Table<{ name :: String, age :: Number }> = table: name, age row: 12, "Bob" end\nt',
  ],
  [
    'b2t2-err-schema-too-short',
    'table: name, age row: "Bob", 12, "blue" end',
  ],
  [
    'b2t2-err-schema-too-long',
    'table: name, age, num, color row: "Bob", 12, "blue" end',
  ],
  [
    'b2t2-err-mid-final-missing-col',
    `${B2T2_PRELUDE}\nfun scatter-plot<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, c1 :: C1, c2 :: C2) -> Number:\n  t.column(c1).length() + t.column(c2).length()\nend\nscatter-plot(gradebook, "mid", "final")`,
  ],
  [
    'b2t2-err-black-and-white-invalid-col',
    `${B2T2_PRELUDE}\njelly-anon.build-column("eat-bw", lam(r): r["black and white"] == true end)`,
  ],
  [
    'b2t2-err-pie-count-missing-col',
    'import tables as TS\nblock:\n  counted :: Table<{ value :: Boolean, count :: Number }> = [TS.table-from-columns: {"value"; [list: true, false]}, {"count"; [list: 5, 1]}]\n  counted.column("get-acne")\nend',
  ],
  [
    'b2t2-err-favorite-color-non-bool-filter',
    `${B2T2_PRELUDE}\nstudents.filter(lam(r): r["fav-color"] end)`,
  ],
  [
    'b2t2-err-brown-jellybeans-literal-color',
    `${B2T2_PRELUDE}\njelly-anon.filter(lam(r): r["color"] end)`,
  ],
  [
    'b2t2-err-employee-to-dept-wrong-table',
    `${B2T2_PRELUDE}\nfun last-name-to-dept-id<R>(dept-tab :: Table<{ last-name :: String, dept-id :: Number | R }>, nm :: String) -> Number:\n  dept-tab.filter(lam(r): r["last-name"] == nm end).row-n(0)["dept-id"]\nend\nlast-name-to-dept-id(departments, "Jones")`,
  ],
  [
    'methods-contested-extension-rejected',
    'block:\n  r = {\n    a: 1,\n    method b(self): self.{d: 1}.{method e(self2): self2.d + 1 end} end,\n    method c(self): self.{d: "one"} end\n  }\n  r.b().c().e()\nend',
  ],
  [
    'rec-extend-on-non-record-rejected',
    '"hello".{ x: 1 }',
  ],
];

function buildPhase3TamperCases() {
  const closedNumSchema = (cols, ordered) => ({
    entries: cols.map((c) => ({ key: SP.colKeyLit(c), ty: SP.tyNum })),
    tail: { tag: 'closed' },
    ordered,
  });
  return [
    [
      'pre-allocated-row-lit-in-input',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-lit',
          allocId: 0,
          fields: [{ name: 'a', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } }],
        },
        mainTy: SP.tyRow(closedNumSchema(['a'], false)),
      },
    ],
    [
      'pre-allocated-table-lit-in-input',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'table-lit',
          allocId: 0,
          cols: ['a'],
          colTys: [SP.tyNum],
          rows: [[{ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } }]],
        },
        mainTy: SP.tyTable(closedNumSchema(['a'], true)),
      },
    ],
    [
      'key-app-apartness-violation-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'key-app',
          expr: {
            tag: 'key-lam',
            avoid: [SP.colKeyLit('a')],
            body: { tag: 'lit', lit: { tag: 'nothing' } },
          },
          key: SP.colKeyLit('a'),
        },
        mainTy: SP.tyNothing,
      },
    ],
    [
      'row-app-apartness-violation-closed-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-app',
          expr: {
            tag: 'row-lam',
            avoid: [SP.colKeyLit('a')],
            body: { tag: 'lit', lit: { tag: 'nothing' } },
          },
          schema: closedNumSchema(['a'], false),
        },
        mainTy: SP.tyNothing,
      },
    ],
    [
      'row-app-apartness-violation-slush-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-app',
          expr: {
            tag: 'row-lam',
            avoid: [SP.colKeyLit('a')],
            body: { tag: 'lit', lit: { tag: 'nothing' } },
          },
          schema: { entries: [], tail: { tag: 'slush', ty: SP.tyTop }, ordered: false },
        },
        mainTy: SP.tyNothing,
      },
    ],
    [
      'table-row-on-unordered-schema-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'table-row',
          tbl: {
            tag: 'sub',
            expr: {
              tag: 'table-lit',
              cols: ['a'],
              colTys: [SP.tyNum],
              rows: [],
            },
            ty: SP.tyTable(closedNumSchema(['a'], false)),
          },
          args: [{ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } }],
        },
        mainTy: SP.tyRow(closedNumSchema(['a'], false)),
      },
    ],
    [
      'closed-table-width-drop-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'sub',
          expr: {
            tag: 'table-lit',
            cols: ['a', 'b'],
            colTys: [SP.tyNum, SP.tyNum],
            rows: [],
          },
          ty: SP.tyTable(closedNumSchema(['a'], false)),
        },
        mainTy: SP.tyTable(closedNumSchema(['a'], false)),
      },
    ],
    [
      'ill-formed-ordered-slush-schema-ir',
      {
        adts: [],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'nothing' } },
        mainTy: SP.tyUnion(
          SP.tyNothing,
          SP.tyTable({ entries: [], tail: { tag: 'slush', ty: SP.tyTop }, ordered: true })
        ),
      },
    ],
    [
      'duplicate-column-keys-in-schema-ir',
      {
        adts: [],
        defs: [],
        main: { tag: 'lit', lit: { tag: 'nothing' } },
        mainTy: SP.tyUnion(SP.tyNothing, SP.tyTable(closedNumSchema(['a', 'a'], false))),
      },
    ],
    [
      'row-get-missing-col-on-closed-row-ir',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'row-get',
          row: {
            tag: 'row-lit',
            fields: [{ name: 'a', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } } }],
          },
          col: { tag: 'lit', lit: { tag: 'str', val: 'b' } },
        },
        mainTy: SP.tyTop,
      },
    ],
  ];
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const baseDir = path.resolve(__dirname, '..', '..');

  let posCount = 0;
  for (const entry of POSITIVE_CASES) {
    const [name, src, extraOpts] = entry;
    const compiled = SP.compileStatic(src, {
      uri: path.join(baseDir, `${name}.arr`),
      baseDir,
      skipLeanCheck: true,
      ...(extraOpts || {}),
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
  for (const [name, forgedIr] of buildPhase3TamperCases()) {
    const wRes = SP.checkProgramWasm(forgedIr, wasm);
    const cRes = SP.checkProgramCli(forgedIr);
    assert.equal(wRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR!`);
    tamperCount++;
  }

  console.log(`PHASE3_SUITE_OK: positive=${posCount} negative=${negCount} tamper=${tamperCount}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
