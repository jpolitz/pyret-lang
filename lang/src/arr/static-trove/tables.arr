use static global

provide:
  * hiding (_raw-arr-kvs-to-list, _raw-arr-rows-to-list, _raw-arr-cols-to-list, _one-col-typed),
  type *,
  data *
end

include builtin-prims
include lists

type Reducer<Acc, InVal, OutVal> = {
  one :: (InVal -> {Acc; OutVal}),
  reduce :: (Acc, InVal -> {Acc; OutVal})
}

fun difference-from(init :: Number) -> Reducer<Number, Number, Number>:
  {
    one: lam(n :: Number) -> {Number; Number}:
      { n; n - init }
    end,
    reduce: lam(last-n :: Number, n :: Number) -> {Number; Number}:
      { n; n - last-n }
    end
  }
end

difference :: Reducer<Number, Number, Number> = difference-from(0)

running-mean :: Reducer<{Number; Number}, Number, Number> = {
  one: lam(n :: Number) -> {{Number; Number}; Number}:
    { {n; 1}; n / 1 }
  end,
  reduce: lam({sum :: Number; count :: Number}, n :: Number) -> {{Number; Number}; Number}:
    next-sum = sum + n
    next-count = count + 1
    { {next-sum; next-count}; next-sum / next-count }
  end
}

fun running-fold<Result, Col>(init :: Result, op :: (Result, Col -> Result)) -> Reducer<Result, Col, Result>:
  {
    one: lam(n :: Col) -> {Result; Result}:
      first-row = op(init, n)
      { first-row; first-row }
    end,
    reduce: lam(m :: Result, n :: Col) -> {Result; Result}:
      next-val = op(m, n)
      { next-val; next-val }
    end
  }
end

fun running-reduce<Col>(op :: (Col, Col -> Col)) -> Reducer<Col, Col, Col>:
  {
    one: lam(n :: Col) -> {Col; Col}:
      { n; n }
    end,
    reduce: lam(m :: Col, n :: Col) -> {Col; Col}:
      next-val = op(m, n)
      { next-val; next-val }
    end
  }
end

running-max :: Reducer<Number, Number, Number> = running-reduce(num-max)

running-min :: Reducer<Number, Number, Number> = running-reduce(num-min)

running-sum :: Reducer<Number, Number, Number> = running-reduce(lam(a :: Number, b :: Number) -> Number: a + b end)

fun empty-table(col-names :: List<String>) -> Table:
  base :: Table = (table: __init__ :: Bot end).drop("__init__")
  empty-any :: List<Any> = empty
  for fold(acc :: Table from base, c :: String from col-names):
    acc.add-column(c, empty-any)
  end
end

fun make-single-cell-table<A>(col-name :: String, v :: A) -> Table<{ | ...A }>:
  base :: Table<{ | ...A }> = table: __tmp__ :: A row: v end
  if col-name == "__tmp__":
    base
  else:
    base.rename-column("__tmp__", col-name)
  end
end

fun table-from-column<A>(col-name :: String, values :: List<A>) -> Table<{ | ...A }>:
  empty-vals :: List<A> = empty
  init-tbl :: Table<{ | ...A }> = table: __init__ :: A end
  t0 :: Table<{ | ...A }> = init-tbl.drop("__init__").add-column(col-name, empty-vals)
  for fold(acc :: Table<{ | ...A }> from t0, v :: A from values):
    r1 :: Row<{ | ...A }> = make-single-cell-table<A>(col-name, v).row-n(0)
    acc.add-row(r1)
  end
end

fun make-empty-row() -> Row<{}>:
  (table: __init__ :: Number row: 0 end).drop("__init__").row-n(0)
end

fun build-row-from-kvs(kvs :: List<{String; Any}>) -> Row:
  cases(List<{String; Any}>) kvs:
    | empty => make-empty-row()
    | link(first, rest) =>
      t0 = table-from-column<Any>(first.{0}, [list: first.{1}])
      t-full = for fold(acc :: Table from t0, kv :: {String; Any} from rest):
        acc.add-column(kv.{0}, [list: kv.{1}])
      end
      t-full.row-n(0)
  end
end

fun _raw-arr-kvs-to-list(arr :: RawArray<{String; Any}>) -> List<{String; Any}>:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: List<{String; Any}>) -> List<{String; Any}>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(raw-array-get(arr, i), acc))
    end
  end
  loop(len - 1, empty)
end

raw-row = {
  make: lam(arr :: RawArray<{String; Any}>) -> Row: build-row-from-kvs(_raw-arr-kvs-to-list(arr)) end,
  make0: make-empty-row,
  make1: lam<K1, C1>(t1 :: {K1; C1}) -> Row<{ [K1] :: C1 }>:
    (table: __init__ :: Number row: 0 end).drop("__init__").add-column(t1.{0}, [list: t1.{1}]).row-n(0)
  end,
  make2: lam<K1, C1, K2, C2>(t1 :: {K1; C1}, t2 :: {K2; C2}) -> Row<{ [K1] :: C1, [K2] :: C2 }>:
    (table: __init__ :: Number row: 0 end).drop("__init__").add-column(t1.{0}, [list: t1.{1}]).add-column(t2.{0}, [list: t2.{1}]).row-n(0)
  end,
  make3: lam<K1, C1, K2, C2, K3, C3>(t1 :: {K1; C1}, t2 :: {K2; C2}, t3 :: {K3; C3}) -> Row<{ [K1] :: C1, [K2] :: C2, [K3] :: C3 }>:
    (table: __init__ :: Number row: 0 end).drop("__init__").add-column(t1.{0}, [list: t1.{1}]).add-column(t2.{0}, [list: t2.{1}]).add-column(t3.{0}, [list: t3.{1}]).row-n(0)
  end,
  make4: lam<K1, C1, K2, C2, K3, C3, K4, C4>(t1 :: {K1; C1}, t2 :: {K2; C2}, t3 :: {K3; C3}, t4 :: {K4; C4}) -> Row<{ [K1] :: C1, [K2] :: C2, [K3] :: C3, [K4] :: C4 }>:
    (table: __init__ :: Number row: 0 end).drop("__init__").add-column(t1.{0}, [list: t1.{1}]).add-column(t2.{0}, [list: t2.{1}]).add-column(t3.{0}, [list: t3.{1}]).add-column(t4.{0}, [list: t4.{1}]).row-n(0)
  end,
  make5: lam<K1, C1, K2, C2, K3, C3, K4, C4, K5, C5>(t1 :: {K1; C1}, t2 :: {K2; C2}, t3 :: {K3; C3}, t4 :: {K4; C4}, t5 :: {K5; C5}) -> Row<{ [K1] :: C1, [K2] :: C2, [K3] :: C3, [K4] :: C4, [K5] :: C5 }>:
    (table: __init__ :: Number row: 0 end).drop("__init__").add-column(t1.{0}, [list: t1.{1}]).add-column(t2.{0}, [list: t2.{1}]).add-column(t3.{0}, [list: t3.{1}]).add-column(t4.{0}, [list: t4.{1}]).add-column(t5.{0}, [list: t5.{1}]).row-n(0)
  end
}

fun build-table-from-row-list<R>(rs :: List<Row<{ | R }>>) -> Table<{ | R }>:
  cases(List<Row<{ | R }>>) rs:
    | empty => raise("table-from-rows requires at least one row")
    | link(r0, rest) =>
      t0 :: Table<{ | R }> = prim-table-empty-from-row(r0).add-row(r0)
      for fold(acc :: Table<{ | R }> from t0, r :: Row<{ | R }> from rest):
        acc.add-row(r)
      end
  end
end

fun _raw-arr-rows-to-list<R>(arr :: RawArray<Row<{ | R }>>) -> List<Row<{ | R }>>:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: List<Row<{ | R }>>) -> List<Row<{ | R }>>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(raw-array-get(arr, i), acc))
    end
  end
  loop(len - 1, empty)
end

table-from-rows = {
  make: lam<R>(arr :: RawArray<Row<{ | R }>>) -> Table<{ | R }>: build-table-from-row-list(_raw-arr-rows-to-list(arr)) end,
  make0: lam() -> OrderedTable<{}>: (table: __init__ :: Number end).drop("__init__") end,
  make1: lam<R>(r1 :: Row<{ | R }>) -> Table<{ | R }>: build-table-from-row-list([list: r1]) end,
  make2: lam<R>(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>) -> Table<{ | R }>: build-table-from-row-list([list: r1, r2]) end,
  make3: lam<R>(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>, r3 :: Row<{ | R }>) -> Table<{ | R }>: build-table-from-row-list([list: r1, r2, r3]) end,
  make4: lam<R>(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>, r3 :: Row<{ | R }>, r4 :: Row<{ | R }>) -> Table<{ | R }>: build-table-from-row-list([list: r1, r2, r3, r4]) end,
  make5: lam<R>(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>, r3 :: Row<{ | R }>, r4 :: Row<{ | R }>, r5 :: Row<{ | R }>) -> Table<{ | R }>: build-table-from-row-list([list: r1, r2, r3, r4, r5]) end
}

fun build-table-from-col-list(cs :: List<{String; List<Any>}>) -> Table:
  cases(List<{String; List<Any>}>) cs:
    | empty => raise("table-from-columns requires at least one column")
    | link(c0, rest) =>
      t0 :: Table = table-from-column<Any>(c0.{0}, c0.{1})
      for fold(acc :: Table from t0, c :: {String; List<Any>} from rest):
        acc.add-column(c.{0}, c.{1})
      end
  end
end

fun _raw-arr-cols-to-list(arr :: RawArray<{String; List<Any>}>) -> List<{String; List<Any>}>:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: List<{String; List<Any>}>) -> List<{String; List<Any>}>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(raw-array-get(arr, i), acc))
    end
  end
  loop(len - 1, empty)
end

fun _one-col-typed<K, A>(col-name :: K, values :: List<A>) -> OrderedTable<{ [K] :: A }>:
  empty-vals :: List<A> = empty
  t0 :: OrderedTable<{ [K] :: A }> = (table: __init__ :: A end).drop("__init__").add-column(col-name, empty-vals)
  for fold(acc :: OrderedTable<{ [K] :: A }> from t0, v :: A from values):
    r1 :: Row<{ [K] :: A }> = (table: __init__ :: A row: v end).drop("__init__").add-column(col-name, [list: v]).row-n(0)
    acc.add-row(r1)
  end
end

table-from-columns = {
  make: lam(arr :: RawArray<{String; List<Any>}>) -> Table: build-table-from-col-list(_raw-arr-cols-to-list(arr)) end,
  make0: lam() -> Table: build-table-from-col-list(empty) end,
  make1: lam<K1, C1>(c1 :: {K1; List<C1>}) -> OrderedTable<{ [K1] :: C1 }>:
    _one-col-typed(c1.{0}, c1.{1})
  end,
  make2: lam<K1, C1, K2, C2>(c1 :: {K1; List<C1>}, c2 :: {K2; List<C2>}) -> OrderedTable<{ [K1] :: C1, [K2] :: C2 }>:
    _one-col-typed(c1.{0}, c1.{1}).add-column(c2.{0}, c2.{1})
  end,
  make3: lam<K1, C1, K2, C2, K3, C3>(c1 :: {K1; List<C1>}, c2 :: {K2; List<C2>}, c3 :: {K3; List<C3>}) -> OrderedTable<{ [K1] :: C1, [K2] :: C2, [K3] :: C3 }>:
    _one-col-typed(c1.{0}, c1.{1}).add-column(c2.{0}, c2.{1}).add-column(c3.{0}, c3.{1})
  end,
  make4: lam<K1, C1, K2, C2, K3, C3, K4, C4>(c1 :: {K1; List<C1>}, c2 :: {K2; List<C2>}, c3 :: {K3; List<C3>}, c4 :: {K4; List<C4>}) -> OrderedTable<{ [K1] :: C1, [K2] :: C2, [K3] :: C3, [K4] :: C4 }>:
    _one-col-typed(c1.{0}, c1.{1}).add-column(c2.{0}, c2.{1}).add-column(c3.{0}, c3.{1}).add-column(c4.{0}, c4.{1})
  end,
  make5: lam<K1, C1, K2, C2, K3, C3, K4, C4, K5, C5>(c1 :: {K1; List<C1>}, c2 :: {K2; List<C2>}, c3 :: {K3; List<C3>}, c4 :: {K4; List<C4>}, c5 :: {K5; List<C5>}) -> OrderedTable<{ [K1] :: C1, [K2] :: C2, [K3] :: C3, [K4] :: C4, [K5] :: C5 }>:
    _one-col-typed(c1.{0}, c1.{1}).add-column(c2.{0}, c2.{1}).add-column(c3.{0}, c3.{1}).add-column(c4.{0}, c4.{1}).add-column(c5.{0}, c5.{1})
  end
}

fun sort-by-col<R>(t :: Table<{ | R }>, col :: String, asc :: Boolean) -> Table<{ | R }>:
  if t.length() <= 1:
    if not(t.column-names().member(col)):
      raise(string-append("sort-by-col: missing column ", col))
    else:
      t
    end
  else:
    fun cell-val(r :: Row<{ | R }>) -> Any:
      r-open :: Row = r
      r-open[col]
    end
    fun cmp(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>) -> Boolean:
      v1 = cell-val(r1)
      v2 = cell-val(r2)
      if asc: less(v1, v2) else: less(v2, v1) end
    end
    fun eq(r1 :: Row<{ | R }>, r2 :: Row<{ | R }>) -> Boolean:
      cell-val(r1) == cell-val(r2)
    end
    build-table-from-row-list(t.all-rows().stable-sort-by(cmp, eq))
  end
end
