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
    'table-dynamic-add-column-keeps-named-entries',
    'block:\n  sales = table: item, qty\n    row: "pen", 10\n    row: "book", 3\n  end\n  dyn = sales.add-column("dyn" + "-col", [list: 100, 200])\n  {string-length(dyn.row-n(0)["item"]); dyn.row-n(1)["qty"] + 1; dyn.column-names()}\nend',
  ],
  [
    'table-dynamic-add-column-glue-prefix-and-slush',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nfun glue(ids :: Table<{ email :: String, pid :: String | ...Number }>, nums :: Table<{ | ...Number }>) -> Table<{ email :: String, pid :: String | ...Number }>:\n  for fold(acc from ids, c from nums.column-names()):\n    acc.add-column(c, nums.column(c))\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscaled = glue(ids, scale(g.drop("email").drop("pid"), 2))\n{scaled.column("email").map(string-length); scaled.column("q2"); scaled.column-names()}',
  ],
  [
    'table-dyn-err-glue-duplicate-named-col',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nfun glue(ids :: Table<{ email :: String, pid :: String | ...Number }>, nums :: Table<{ | ...Number }>) -> Table<{ email :: String, pid :: String | ...Number }>:\n  for fold(acc from ids, c from nums.column-names()):\n    acc.add-column(c, nums.column(c))\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nglue(ids, table: email :: Number row: 1 row: 2 end)',
  ],
  [
    'table-adjoin-static-closed',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nboth = ids.adjoin(scores)\n{both.column("email").map(string-length); both.column("q2").map(lam(n): n + 1 end); both.column-names()}',
  ],
  [
    'table-adjoin-prefix-and-slush',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nscaled = ids.adjoin(scale-all(scores, 2))\n{scaled.column("email").map(string-length); scaled.column-names()}',
  ],
  [
    'table-column-literal-in-slush-tail-narrows',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nscaled = ids.adjoin(scale-all(scores, 2))\nscaled.column("q1").map(lam(n): n + 1 end)',
  ],
  [
    'table-dyn-err-column-literal-missing-from-slush-tail',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nids.adjoin(scale-all(scores, 2)).column("q9")',
  ],
  [
    'table-dyn-err-adjoin-duplicate-slush-col',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nids.adjoin(scale-all(scores, 2)).adjoin(scale-all(scores, 3))',
  ],
  [
    'table-dyn-err-adjoin-row-count-mismatch',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 1, 2\n  row: "b@x", "A2", 4, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nids = g.select-columns([list: "email", "pid"])\nscores = g.drop("email").drop("pid")\nids.adjoin(table: z row: 1 end)',
  ],
  [
    'row-get-literal-in-slush-tail-narrows',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 3, 2\n  row: "b@x", "A2", 1, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nscaled = g.select-columns([list: "email", "pid"]).adjoin(scale-all(g.drop("email").drop("pid"), 2))\nfun total(r :: Row<{ email :: String, pid :: String | ...Number }>) -> Number:\n  r["q1"] + r["q2"]\nend\n{total(scaled.row-n(1)); string-length(scaled.row-n(0)["email"])}',
  ],
  [
    'table-slush-tail-literal-filter-order-extract-reduce',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 3, 2\n  row: "b@x", "A2", 1, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nscaled = g.select-columns([list: "email", "pid"]).adjoin(scale-all(g.drop("email").drop("pid"), 2))\n{scaled.filter-by("q1", lam(n): n > 3 end).column("email"); scaled.order-by("q1", true).column("email"); (order scaled: q2 descending end).column("pid"); (extract q2 from scaled end).map(lam(n): n + 1 end); scaled.reduce("q1", running-sum)}',
  ],
  [
    'row-dyn-err-literal-missing-from-slush-tail',
    'g = table: email :: String, pid :: String, q1 :: Number, q2 :: Number\n  row: "a@x", "A1", 3, 2\n  row: "b@x", "A2", 1, 5\nend\nfun scale-all(t :: Table<{ | ...Number }>, k :: Number) -> Table<{ | ...Number }>:\n  for fold(acc from t, c from t.column-names()):\n    acc.transform-column(c, lam(x): x * k end)\n  end\nend\nscaled = g.select-columns([list: "email", "pid"]).adjoin(scale-all(g.drop("email").drop("pid"), 2))\nscaled.row-n(0)["q9"] + 1',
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
  [
    'rt-w1-rec-poly-reordered-binders',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun sum-down<R, C1>(n :: Number, t :: Table<{ [C1] :: Number | R }>, c1 :: C1) -> Number:",
      "  if n <= 0:",
      "    t.column(c1).first",
      "  else:",
      "    sum-down(n - 1, t, c1)",
      "  end",
      "end",
      "",
      "sum-down(2, table: a, b row: 10, \"x\" end, \"a\")",
    ].join('\n'),
  ],
  [
    'rt-w1-rec-poly-late-apart-valid',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun grow-once<C1, C2, R>(n :: Number, t :: Table<{ [C1] :: Number | R }>, c1 :: C1, c2 :: C2):",
      "  if n > 0:",
      "    grow-once(n - 1, t, c1, c2)",
      "  else:",
      "    t.build-column(c2, lam(r): r[c1] + 1 end)",
      "  end",
      "end",
      "",
      "t2 = grow-once(1, table: a, z row: 10, true end, \"a\", \"b\")",
      "t2.column(\"b\").first",
    ].join('\n'),
  ],
  [
    'rt-w1-open-rec-vs-table-shared-rowvar',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun pair-check<R>(obj :: { | R }, tbl :: Table<{ a :: String | R }>) -> String:",
      "  tbl.column(\"a\").first",
      "end",
      "",
      "pair-check({ a: 42, b: true }, table: a, b row: \"ok\", false end)",
    ].join('\n'),
  ],
  [
    'rt-w1-higher-order-row-poly-pipeline',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun swap-and-compute<C1, C2, C3, R>(",
      "  t :: Table<{ [C1] :: Number, [C2] :: String | R }>,",
      "  c1 :: C1,",
      "  c2 :: C2,",
      "  c3 :: C3,",
      "  mk :: (Number, String -> Number)",
      ") -> Table<{ [C1] :: Number, [C2] :: String, [C3] :: Number | R }>:",
      "  t0 = t.transform-column(c1, lam(n): n + 10 end)",
      "  t0.build-column(c3, lam(r): mk(r[c1], r[c2]) end)",
      "end",
      "",
      "base = table: msg, count, flag",
      "  row: \"hi\", 5, true",
      "  row: \"bye\", 8, false",
      "end",
      "",
      "out = swap-and-compute(base, \"count\", \"msg\", \"score\", lam(n, s): n + string-length(s) end)",
      "renamed = out.rename-column(\"score\", \"final_score\").drop(\"flag\")",
      "sel = renamed.select-columns([list: \"final_score\", \"msg\"])",
      "rextra = sel.row(99, \"extra\")",
      "sel2 = sel.add-row(rextra)",
      "{ sel2.length(); sel2.column(\"final_score\") }",
    ].join('\n'),
  ],
  [
    'rt-w1-ordered-vs-unordered-stack-subtyping',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun as-unordered(t :: Table<{ b :: String, a :: Number }>) -> Table<{ a :: Number, b :: String }>:",
      "  t",
      "end",
      "",
      "t1 = table: a, b",
      "  row: 1, \"one\"",
      "end",
      "t2 = table: b, a",
      "  row: \"two\", 2",
      "end",
      "u1 = as-unordered(t2)",
      "stacked = t1.stack(u1)",
      "stacked.column(\"a\")",
    ].join('\n'),
  ],
  [
    'rt-w2-empty-table-bot-col-subtyping-and-ops',
    [
      "use context static-pyret",
      "include tables",
      "",
      "t0 = table: a, b end",
      "t0-ord = order t0: a ascending end",
      "t0-sieve = sieve t0 using a, b: true end",
      "",
      "fun accept-typed(t :: OrderedTable<{ a :: Number, b :: String }>) -> Number:",
      "  t.length()",
      "end",
      "",
      "t-real = table: a, b",
      "  row: 1, \"one\"",
      "end",
      "",
      "stacked = t-real.stack(t0-sieve).stack(t-real.empty())",
      "{ accept-typed(t0-ord); stacked.length(); stacked.column(\"b\") }",
    ].join('\n'),
  ],
  [
    'rt-w3-slush-pipeline-dyn-select-valid',
    [
      "use context static-pyret",
      "include tables",
      "",
      "t = table: a, b",
      "  row: 10, 20",
      "  row: 5, 40",
      "end",
      "",
      "dyn-col :: String = \"c\"",
      "t-slush = t.build-column(dyn-col, lam(r): r[\"a\"] + r[\"b\"] end)",
      "t-tr = t-slush.transform-column(\"c\", lam(v): v * 2 end)",
      "t-ren = t-tr.rename-column(\"b\", \"b_new\")",
      "t-sel = t-ren.select-columns([list: dyn-col, \"a\"])",
      "t-ord = t-sel.order-by(\"c\", true)",
      "t-flt = t-ord.filter-by(\"a\", lam(v): v > 0 end)",
      "tot = t-flt.reduce(\"c\", running-sum)",
      "{ t-flt.column-names(); t-flt.column(\"c\"); tot }",
    ].join('\n'),
  ],
  [
    'rt-w3b-query-shadow-outer-bindings-clean',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun run-shadow-test() -> {Number; List<Number>; Number}:",
      "  a = 999",
      "  var b = 500",
      "  var trace = 0",
      "  fun c(x :: Number) -> Number: x * 100 end",
      "",
      "  t = table: a, b, c",
      "    row: 1, 10, 2",
      "    row: 3, 20, 4",
      "    row: 5, 30, 6",
      "  end",
      "",
      "  t-sieved = sieve t using shadow a, shadow b, shadow c:",
      "    block:",
      "      trace := trace + 1",
      "      (a + b + c) > 15",
      "    end",
      "  end",
      "",
      "  t-ext = extend t-sieved using shadow a, shadow b:",
      "    total :: Number: a + b,",
      "    run_a :: Number: running-sum of a",
      "  end",
      "",
      "  t-upd = transform t-ext using shadow a, total:",
      "    a: total + a",
      "  end",
      "",
      "  t-ord = order t-upd:",
      "    a descending,",
      "    c ascending",
      "  end",
      "",
      "  vals = extract a from t-ord end",
      "  { b + a + c(1); vals; trace }",
      "end",
      "",
      "run-shadow-test()",
    ].join('\n'),
  ],
  [
    'rt-fix-order-unann-obj-method-lessthan',
    [
      "use context static-pyret",
      "include tables",
      "fun mk-pt(n :: Number):",
      "  { x: n, method _lessthan(self, other): self.x < other.x end }",
      "end",
      "t = table: pt",
      "  row: mk-pt(3)",
      "  row: mk-pt(1)",
      "end",
      "ordered = order t: pt ascending end",
      "ordered.row-n(0)[\"pt\"].x",
    ].join('\n'),
  ],
  [
    'rt-fix-slush-table-select-and-load',
    [
      "use context static-pyret",
      "include tables",
      "k :: String = \"a\"",
      "t-slush = table-from-column(k, [list: 10, 20])",
      "t-sel1 = select a from t-slush end",
      "t-sel2 = t-slush.select-columns([list: \"a\"])",
      "t-sel3 = load-table: a",
      "  source: t-slush",
      "end",
      "t-sel1.length() + t-sel2.length() + t-sel3.length()",
    ].join('\n'),
  ],
  [
    'rt-fix-explicit-tyapp-declared-order-row-then-key',
    [
      "use context static-pyret",
      "include tables",
      "fun pick<R, C>(t :: Table<{ [C] :: Number | R }>, k :: C) -> Number:",
      "  t.row-n(0)[k]",
      "end",
      "t = table: a, b",
      "  row: 91, \"hi\"",
      "end",
      "pick<{ b :: String }, \"a\">(t, \"a\")",
    ].join('\n'),
  ],
  [
    'rt-fix-contract-row-key-reorder-no-swap',
    [
      "use context static-pyret",
      "include tables",
      "get-cell :: <R, K>(Table<{ [K] :: Number | R }>, K -> Number)",
      "fun get-cell<R, K>(t, k):",
      "  t.row-n(0)[k]",
      "end",
      "t = table: a, b",
      "  row: 55, \"x\"",
      "end",
      "get-cell<{ b :: String }, \"a\">(t, \"a\")",
    ].join('\n'),
  ],
  [
    'rt2-w1-adt-variant-with-lessthan-order',
    [
      "use context static-pyret",
      "data Item:",
      "  | item(n :: Number) with:",
      "    method _lessthan(self, other :: Item) -> Boolean:",
      "      self.n < other.n",
      "    end",
      "end",
      "t = table: x",
      "  row: item(3)",
      "  row: item(1)",
      "end",
      "s = order t:",
      "  x ascending",
      "end",
      "s.row-n(0)[\"x\"].n",
    ].join('\n'),
  ],
  [
    'rt2-w1-mixed-schema-transform-slush-collapse',
    [
      "use context static-pyret",
      "fun f(t :: Table<{ a :: Number | ...Boolean }>):",
      "  transform t using a:",
      "    unk: \"str\",",
      "    a: a + 10",
      "  end",
      "end",
      "t0 = table: a :: Number, unk :: Boolean",
      "  row: 1, false",
      "end",
      "f(t0).row-n(0)[\"a\"]",
    ].join('\n'),
  ],
  [
    'rt2-w1-mixed-slush-transform-col-type-change',
    [
      "use context static-pyret",
      "fun f(t :: Table<{ a :: Number | ...Boolean }>):",
      "  t.transform-column(\"a\", lam(x): num-to-string(x) end)",
      "end",
      "t0 = table: a :: Number, b :: Boolean",
      "  row: 7, true",
      "end",
      "u = f(t0)",
      "{ u.row-n(0)[\"a\"]; u.row-n(0)[\"b\"] }",
    ].join('\n'),
  ],
  [
    'rt2-w3-reducers-empty-1row-3row',
    [
      "use context static-pyret",
      "include tables",
      "t0 = table: n :: Number end",
      "t1 = table: n :: Number",
      "  row: 10",
      "end",
      "t3 = table: n :: Number",
      "  row: 10",
      "  row: 25",
      "  row: 20",
      "end",
      "e0 = extend t0 using n:",
      "  s: running-sum of n,",
      "  m: running-mean of n,",
      "  d: difference of n,",
      "  f: running-fold(100, lam(acc, x): acc + x end) of n,",
      "  r: running-reduce(lam(acc, x): acc + x end) of n",
      "end",
      "e1 = extend t1 using n:",
      "  s: running-sum of n,",
      "  m: running-mean of n,",
      "  d: difference of n,",
      "  f: running-fold(100, lam(acc, x): acc + x end) of n,",
      "  r: running-reduce(lam(acc, x): acc + x end) of n",
      "end",
      "e3 = extend t3 using n:",
      "  s: running-sum of n,",
      "  m: running-mean of n,",
      "  d: difference of n,",
      "  f: running-fold(100, lam(acc, x): acc + x end) of n,",
      "  r: running-reduce(lam(acc, x): acc + x end) of n",
      "end",
      "{",
      "  e0.length();",
      "  { e1.row-n(0)[\"s\"]; e1.row-n(0)[\"m\"]; e1.row-n(0)[\"d\"]; e1.row-n(0)[\"f\"]; e1.row-n(0)[\"r\"] };",
      "  extract d from e3 end;",
      "  extract f from e3 end;",
      "  extract m from e3 end",
      "}",
    ].join('\n'),
  ],
  [
    'rt2-w3-load-table-custom-sanitizers',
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
    'rt2-w3-mixed-schema-and-row-methods',
    [
      "use context static-pyret",
      "include tables",
      "fun inspect-mixed(t :: Table<{ a :: Number | ...String }>):",
      "  r0 = t.row-n(0)",
      "  {",
      "    r0[\"a\"] + 5;",
      "    r0.get-value(\"b\");",
      "    r0.get(\"a\");",
      "    r0.get(\"missing\");",
      "    r0.get-column-names();",
      "    t.column-n(0);",
      "    t.all-columns()",
      "  }",
      "end",
      "tc = [table-from-columns:",
      "  {\"a\"; [list: 10, 20]},",
      "  {\"b\"; [list: \"x\", \"y\"]}",
      "]",
      "r1 = [raw-row: {\"a\"; 10}, {\"b\"; \"x\"}]",
      "r2 = [raw-row: {\"a\"; 20}, {\"b\"; \"y\"}]",
      "tr = [table-from-rows: r1, r2]",
      "{ inspect-mixed(tc); tr.all-rows().length() }",
    ].join('\n'),
  ],
  [
    'rt2-fix-letrec-reordered-row-key-binders',
    [
      'use context static-pyret',
      'include tables',
      'letrec step = lam<R, C>(n :: Number, t :: Table<{ [C] :: Number | R }>, k :: C) -> Number:',
      '  if n <= 0: t.row-n(0)[k] else: step(n - 1, t, k) end',
      'end:',
      '  step(2, table: a, b row: 42, "ok" end, "a")',
      'end',
    ].join('\n'),
  ],
  [
    'rt2-fix-table-stack-missing-col-err-tag',
    [
      'use context static-pyret',
      'block:',
      '  t1 :: Table = table: a row: 1 end',
      '  t2 :: Table = table: b row: 2 end',
      '  prim-try-catch(',
      '    lam(): t1.stack(t2).length() end,',
      '    lam(tag :: String, _msg :: Any): if tag == "field-not-found": 1 else: 0 end end',
      '  )',
      'end',
    ].join('\n'),
  ],
  [
    'rt2-fix-adt-method-and-first-class-lam-reordered-row-key',
    [
      'use context static-pyret',
      'include tables',
      'data Picker:',
      '  | picker',
      'sharing:',
      '  method pick<R, C>(self, t :: Table<{ [C] :: Number | R }>, k :: C) -> Number:',
      '    t.row-n(0)[k]',
      '  end',
      'end',
      'f = lam<R, C>(t :: Table<{ [C] :: Number | R }>, k :: C) -> Number:',
      '  t.row-n(0)[k]',
      'end',
      't = table: a, b row: 73, "ok" end',
      'picker.pick<{ b :: String }, "a">(t, "a") + f<{ b :: String }, "a">(t, "a")',
    ].join('\n'),
  ],
  [
    'rt2-fix-adt-poly-lessthan-and-open-rec-order',
    [
      'use context static-pyret',
      'data Tag:',
      '  | tag(n :: Number)',
      'sharing:',
      '  method _lessthan<A>(self, other :: Tag) -> Boolean:',
      '    self.n < other.n',
      '  end',
      'end',
      'fun sort-open<R>(t :: Table<{ a :: { n :: Number, _lessthan :: ({ n :: Number } -> Boolean) | R } }>):',
      '  order t: a ascending end',
      'end',
      't1 = table: x row: tag(2) row: tag(1) end',
      's1 = order t1: x ascending end',
      'r1 = { n: 2, _lessthan: lam(o :: { n :: Number }): 2 < o.n end, extra: "x" }',
      'r2 = { n: 1, _lessthan: lam(o :: { n :: Number }): 1 < o.n end, extra: "y" }',
      't2 = table: a :: { n :: Number, _lessthan :: ({ n :: Number } -> Boolean), extra :: String } row: r1 row: r2 end',
      's1.row-n(0)["x"].n + sort-open(t2).row-n(0)["a"].n',
    ].join('\n'),
  ],
  [
    'rt2-fix-mutual-rec-valid-apartness-top-and-unannotated',
    [
      'use context static-pyret',
      'include tables',
      'fun g1<K, R>(n :: Number, t :: Table<{ | R }>, k :: K):',
      '  f1(n, t, k)',
      'end',
      'fun f1<K, R>(n :: Number, t :: Table<{ | R }>, k :: K):',
      '  if n <= 0: t.build-column(k, lam(_): 10 end) else: g1(n - 1, t, k) end',
      'end',
      'fun g2<K, R>(n :: Number, r0 :: Row<{ [K] :: Number }>, t :: Table<{ | R }>, k :: K) -> Number:',
      '  f2(n, r0, t, k)',
      'end',
      'fun f2<K, R>(n :: Number, r0 :: Row<{ [K] :: Number }>, t :: Table<{ | R }>, k :: K) -> Number:',
      '  if n <= 0: t.build-column(k, lam(_): r0[k] end).length() else: g2(n - 1, r0, t, k) end',
      'end',
      'g1(1, table: a row: 99 end, "b").row-n(0)["b"] + g2(1, [raw-row: {"b"; 5}], table: a row: 99 end, "b")',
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
    'adt-unann-times-method-before-fun',
    [
      'data Matrix:',
      '  | mat',
      'sharing:',
      '  method _times(self, other :: Matrix):',
      '    mat',
      '  end',
      'end',
      'fun sq(x :: Matrix): x * x end',
      'is-mat(sq(mat))',
    ].join('\n'),
  ],
  [
    'adt-two-unann-methods-forward-self-call',
    [
      'data Foo:',
      '  | foo',
      'sharing:',
      '  method m1(self):',
      '    self.m2()',
      '  end,',
      '  method m2(self):',
      '    42',
      '  end',
      'end',
      'foo.m1()',
    ].join('\n'),
  ],
  [
    'adt-group-unann-methods-cross-call',
    [
      'data D1:',
      '  | d1(x :: D2)',
      'sharing:',
      '  method get(self):',
      '    self.x.val()',
      '  end',
      'end',
      'data D2:',
      '  | d2',
      'sharing:',
      '  method val(self):',
      '    42',
      '  end',
      'end',
      'd1(d2).get()',
    ].join('\n'),
  ],
  [
    'adt-mutual-unann-method-and-fun',
    [
      'data Tree:',
      '  | leaf(n :: Number)',
      '  | node(l :: Tree, r :: Tree)',
      'sharing:',
      '  method first-leaf(self):',
      '    cases (Tree) self:',
      '      | leaf(n) => n',
      '      | node(l, _) => left-leaf(l)',
      '    end',
      '  end',
      'end',
      'fun left-leaf(t :: Tree):',
      '  t.first-leaf()',
      'end',
      'node(node(leaf(99), leaf(1)), leaf(2)).first-leaf()',
    ].join('\n'),
  ],
  [
    'adt-method-forward-call-to-poly-fun',
    [
      'data Box:',
      '  | box(n :: Number)',
      'sharing:',
      '  method demo(self):',
      '    a = pick-second(self, 41)',
      '    b = pick-second(self, "ok")',
      '    if b == "ok": a + 1 else: 0 end',
      '  end',
      'end',
      'fun pick-second(b :: Box, y):',
      '  y',
      'end',
      '{ box(0).demo(); pick-second(box(1), true) }',
    ].join('\n'),
  ],
  [
    'adt-three-node-mutual-cycle-with-poly-driver',
    [
      'data Expr:',
      '  | lit(n :: Number)',
      '  | dbl(e :: Expr)',
      'sharing:',
      '  method eval(self):',
      '    helper-after(self)',
      '  end',
      'end',
      'fun eval-expr(e :: Expr):',
      '  cases (Expr) e:',
      '    | lit(n) => n',
      '    | dbl(inner) => inner.eval() * 2',
      '  end',
      'end',
      'fun helper-after(e :: Expr):',
      '  eval-expr(e)',
      'end',
      'fun tag-eval(e :: Expr, tag):',
      '  { eval-expr(e); tag }',
      'end',
      '{ tag-eval(dbl(lit(21)), "done"); tag-eval(lit(5), true) }',
    ].join('\n'),
  ],
  [
    'adt-separated-by-type-alias-before-fun',
    [
      'data D1:',
      '  | d1',
      'sharing:',
      '  method m1(self): f(self) end',
      'end',
      'type Alias = D1',
      'data D2:',
      '  | d2(x :: Alias)',
      'sharing:',
      '  method m2(self): self.x.m1() end',
      'end',
      'fun f(x :: D1): 42 end',
      'd2(d1).m2()',
    ].join('\n'),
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
    'dynamic-add-column-slush-type-mismatch',
    'fun f(t :: Table<{ a :: String | ...Number }>, c :: String) -> Table<{ a :: String | ...Number }>:\n  t.add-column(c, [list: "x"])\nend\nf(table: a row: "p" end, "b")',
  ],
  [
    'adjoin-static-duplicate-column',
    'block:\n  t = table: a, b row: 1, 2 end\n  t.adjoin(table: a row: 3 end)\nend',
  ],
  [
    'adjoin-non-table-argument',
    'block:\n  t = table: a, b row: 1, 2 end\n  t.adjoin(5)\nend',
  ],
  [
    'column-literal-in-slush-tail-is-not-named-type',
    'fun f(t :: Table<{ a :: String | ...Number }>) -> List<String>:\n  t.column("b")\nend\nf(table: a row: "p" end)',
  ],
  [
    'row-get-literal-in-slush-tail-is-not-named-type',
    'fun f(r :: Row<{ a :: String | ...Number }>) -> String:\n  r["b"]\nend\nf([raw-row: {"a"; "x"}])',
  ],
  [
    'row-with-string-column-is-not-number-slush',
    'fun f(r :: Row<{ a :: String | ...Number }>) -> Number:\n  r["b"]\nend\nt = table: a, c row: "x", "y" end\nf(t.row-n(0))',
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
  [
    'rt-w1-rec-poly-late-apart-alias',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun bad-alias<C1, C2, R>(n :: Number, t :: Table<{ [C1] :: String | R }>, c1 :: C1, c2 :: C2):",
      "  if n > 0:",
      "    bad-alias(n - 1, t, c1, c1)",
      "  else:",
      "    t.build-column(c2, lam(r): 99 end)",
      "  end",
      "end",
      "",
      "t2 = bad-alias(1, table: k row: \"hello\" end, \"k\", \"other\")",
      "t2",
    ].join('\n'),
  ],
  [
    'rt-w1-rename-alias-on-open-row-reject',
    [
      "use context static-pyret",
      "include tables",
      "",
      "fun bad-rename<C1, C2, R>(t :: Table<{ [C1] :: String, [C2] :: Number | R }>, c1 :: C1, c2 :: C2):",
      "  t.rename-column(c1, c2)",
      "end",
      "",
      "bad-rename(table: a, b row: \"x\", 1 end, \"a\", \"b\")",
    ].join('\n'),
  ],
  [
    'rt-w2-order-record-nonfn-lessthan',
    [
      "use context static-pyret",
      "include tables",
      "",
      "t = table: bad",
      "  row: { x: 1, _lessthan: 42 }",
      "  row: { x: 2, _lessthan: 99 }",
      "end",
      "",
      "order t: bad ascending end",
    ].join('\n'),
  ],
  [
    'rt2-w1-adt-bad-lessthan-sig-order',
    [
      "use context static-pyret",
      "data BadCmp:",
      "  | bad(n :: Number)",
      "sharing:",
      "  method _lessthan(self, other :: String) -> Number:",
      "    42",
      "  end",
      "end",
      "t = table: x",
      "  row: bad(2)",
      "  row: bad(1)",
      "end",
      "order t:",
      "  x ascending",
      "end",
    ].join('\n'),
  ],
  [
    'rt2-w3-neg-table-from-columns-key-alias',
    [
      "use context static-pyret",
      "include tables",
      "fun mk-two<K1, K2>(k1 :: K1, k2 :: K2):",
      "  [table-from-columns:",
      "    {k1; [list: 1]},",
      "    {k2; [list: 2]}",
      "  ]",
      "end",
      "mk-two(\"dup\", \"dup\")",
    ].join('\n'),
  ],
  [
    'rt2-fix-neg-local-mutual-rec-apartness',
    [
      'use context static-pyret',
      'include tables',
      'block:',
      '  fun g<K, R>(n :: Number, r0 :: Row<{ [K] :: Number }>, t :: Table<{ | R }>, k :: K) -> Number:',
      '    f(n, r0, t, k)',
      '  end',
      '  fun f<K, R>(n :: Number, r0 :: Row<{ [K] :: Number }>, t :: Table<{ | R }>, k :: K) -> Number:',
      '    if n <= 0: t.build-column(k, lam(_): r0[k] end).length() else: g(n - 1, r0, t, k) end',
      '  end',
      '  g(0, [raw-row: {"a"; 1}], table: a row: 99 end, "a")',
      'end',
    ].join('\n'),
  ],
  [
    'rt2-fix-neg-adt-method-swapped-row-key-tyapp',
    [
      'use context static-pyret',
      'include tables',
      'data Picker:',
      '  | picker',
      'sharing:',
      '  method pick<R, C>(self, t :: Table<{ [C] :: Number | R }>, k :: C) -> Number:',
      '    t.row-n(0)[k]',
      '  end',
      'end',
      'picker.pick<"a", { b :: String }>(table: a, b row: 73, "ok" end, "a")',
    ].join('\n'),
  ],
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
