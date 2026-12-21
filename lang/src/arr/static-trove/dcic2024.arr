use static empty-context

provide from _Ess: * hiding (E), type *, data *, module * end
provide from _Tbls: *, type *, data * end
provide from _Ch: *, type *, data * end
provide from _Consts: * hiding (PI, E), type *, data * end
provide:
  *,
  type *,
  data *
end

import essentials2024 as _Ess
import tables as _Tbls
import charts as _Ch
import constants as _Consts
include from _Ess: *, type *, data * end
include from _Tbls: *, type *, data * end
include from _Ch: *, type *, data * end
include from _Consts: * hiding (PI, E), type *, data * end
import statistics as S
import sets as ST

shadow E :: Number = ~2.718281828459045

fun get-row<R>(t :: Table<{ | R }>, shadow index :: Number) -> Row<{ | R }>:
  t.row-n(index)
end

fun filter-with<R>(t :: Table<{ | R }>, test :: (Row<{ | R }> -> Boolean)) -> Table<{ | R }>:
  t.filter(test)
end

fun order-by<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C, sort-up :: Boolean) -> Table<{ [C] :: V | R }>:
  sort-by-col(t, col, sort-up)
end

fun build-column<C, A, R>(t :: Table<{ | R }>, col :: C, builder :: (Row<{ | R }> -> A)) -> Table<{ [C] :: A | R }>:
  t.build-column(col, builder)
end

fun add-row<R>(t :: Table<{ | R }>, r :: Row<{ | R }>) -> Table<{ | R }>:
  t.add-row(r)
end

fun add-col<C, A, R>(t :: Table<{ | R }>, name :: C, c :: List<A>) -> Table<{ [C] :: A | R }>:
  t.add-column(name, c)
end

fun select-columns(t :: Table, names :: List<String>) -> Table:
  t.select-columns(names)
end

fun transform-column<C, A, B, R>(t :: Table<{ [C] :: A | R }>, name :: C, f :: (A -> B)) -> Table<{ [C] :: B | R }>:
  t.transform-column(name, f)
end

fun create-table-with-col<C, A>(colname :: C, colvals :: List<A>) -> Table<{ [C] :: A }>:
  empty-vals :: List<A> = empty
  t0 :: Table<{ [C] :: A }> = (table: __dcic_init__ :: A end).drop("__dcic_init__").add-column(colname, empty-vals)
  for fold(acc :: Table<{ [C] :: A }> from t0, v :: A from colvals):
    r1 :: Row<{ [C] :: A }> = (table: __dcic_tmp__ :: A row: v end).rename-column("__dcic_tmp__", colname).row-n(0)
    acc.add-row(r1)
  end
end

fun mean<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number:
  S.mean(t.column(col))
end

fun median<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number:
  S.median(t.column(col))
end

fun modes<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C) -> List<V>:
  S.modes(t.column(col))
end

fun stdev<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number:
  S.stdev(t.column(col))
end

fun sum<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number:
  fold(lam(x :: Number, y :: Number) -> Number: x + y end, 0, t.column(col))
end

fun histogram<C, R>(t :: Table<{ [C] :: Number | R }>, vals :: C, bin-width :: Number) -> Image:
  render-chart(from-list.histogram(t.column(vals)).bin-width(bin-width))
    .x-axis(vals)
    .y-axis("count")
    .display()
end

fun scatter-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY) -> Image:
  render-chart(from-list.scatter-plot(t.column(xs), t.column(ys)))
    .x-axis(xs)
    .y-axis(ys)
    .display()
end

fun labeled-scatter-plot<CL, VL, CX, CY, R>(
  t :: Table<{ [CL] :: VL, [CX] :: Number, [CY] :: Number | R }>,
  ls :: CL,
  xs :: CX,
  ys :: CY
) -> Image:
  render-chart(from-list.labeled-scatter-plot(t.column(ls).map(to-string), t.column(xs), t.column(ys)))
    .x-axis(xs)
    .y-axis(ys)
    .display()
end

fun pie-chart<CL, VL, CV, R>(t :: Table<{ [CL] :: VL, [CV] :: Number | R }>, ls :: CL, vs :: CV) -> Image:
  render-chart(from-list.pie-chart(t.column(ls).map(to-string), t.column(vs))).display()
end

fun bar-chart<CL, VL, CV, R>(t :: Table<{ [CL] :: VL, [CV] :: Number | R }>, ls :: CL, vs :: CV) -> Image:
  render-chart(from-list.bar-chart(t.column(ls).map(to-string), t.column(vs)))
    .y-axis(vs)
    .display()
end

fun dot-plot<C, R>(t :: Table<{ [C] :: Number | R }>, vs :: C) -> Image:
  xs = t.column(vs)
  ys = repeat(xs.length(), 0)
  render-chart(from-list.scatter-plot(xs, ys)).x-axis(vs).display()
end

fun labeled-dot-plot<CL, VL, CV, R>(t :: Table<{ [CL] :: VL, [CV] :: Number | R }>, ls :: CL, vs :: CV) -> Image:
  xs = t.column(vs)
  ys = repeat(xs.length(), 0)
  render-chart(from-list.labeled-scatter-plot(t.column(ls).map(to-string), xs, ys)).x-axis(vs).display()
end

fun box-plot<C, R>(t :: Table<{ [C] :: Number | R }>, vs :: C) -> Image:
  render-chart(from-list.labeled-box-plot([list: vs], [list: t.column(vs)])).display()
end

fun freq-bar-chart<C, V, R>(t :: Table<{ [C] :: V | R }>, vs :: C) -> Image:
  values = t.column(vs).map(to-string)
  render-chart(from-list.freq-bar-chart(values))
    .x-axis(vs)
    .y-axis("count")
    .display()
end

fun lr-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY) -> Image:
  x-vals = t.column(xs)
  y-vals = t.column(ys)
  scatter = from-list.scatter-plot(x-vals, y-vals)
  fn = S.linear-regression(x-vals, y-vals)
  fn-seg = from-list.function-plot(fn)
  r-sqr-str = num-to-string-digits(S.r-squared(x-vals, y-vals, fn), 3)
  alpha-str = num-to-string-digits(fn(2) - fn(1), 3)
  beta-str = num-to-string-digits(fn(0) * -1, 3)
  title-str = [string: "y=", alpha-str, "x + ", beta-str, ";     r-sq: ", r-sqr-str]
  render-charts([list: scatter, fn-seg]).title(title-str)
    .x-axis(xs)
    .y-axis(ys)
    .display()
end

fun labeled-lr-plot<CL, VL, CX, CY, R>(
  t :: Table<{ [CL] :: VL, [CX] :: Number, [CY] :: Number | R }>,
  ls :: CL,
  xs :: CX,
  ys :: CY
) -> Image:
  x-vals = t.column(xs)
  y-vals = t.column(ys)
  scatter = from-list.labeled-scatter-plot(t.column(ls).map(to-string), x-vals, y-vals)
  fn = S.linear-regression(x-vals, y-vals)
  fn-seg = from-list.function-plot(fn)
  r-sqr-str = num-to-string-digits(S.r-squared(x-vals, y-vals, fn), 3)
  alpha-str = num-to-string-digits(fn(2) - fn(1), 3)
  beta-str = num-to-string-digits(fn(0) * -1, 3)
  title-str = [string: "y=", alpha-str, "x + ", beta-str, ";     r-sq: ", r-sqr-str]
  render-charts([list: scatter, fn-seg]).title(title-str)
    .x-axis(xs)
    .y-axis(ys)
    .display()
end

fun function-plot(f :: (Number -> Number)) -> Image:
  render-chart(from-list.function-plot(f))
    .x-axis("x")
    .y-axis("y")
    .display()
end

fun group<C, V, R>(tab :: Table<{ [C] :: V | R }>, col :: C) -> Table<{ value :: V, subtable :: Table<{ [C] :: V | R }> }>:
  values = ST.list-to-list-set(tab.get-column(col)).to-list()
  init-tab :: Table<{ value :: V, subtable :: Table<{ [C] :: V | R }> }> =
    table: value :: V, subtable :: Table<{ [C] :: V | R }> end
  for fold(shadow grouped from init-tab, v from values):
    grouped.stack(table: value :: V, subtable :: Table<{ [C] :: V | R }>
      row: v, tab.filter(lam(r): r[col] == v end)
    end)
  end
end

fun count<C, V, R>(tab :: Table<{ [C] :: V | R }>, col :: C) -> Table<{ value :: V, count :: Number }>:
  group(tab, col).build-column("count", lam(r): r["subtable"].length() end).drop("subtable")
end

fun count-many(tab :: Table, cols :: List<String>) -> Table<{ col :: String, subtable :: Table<{ value :: Any, count :: Number }> }>:
  init-tab :: Table<{ col :: String, subtable :: Table<{ value :: Any, count :: Number }> }> =
    table: col :: String, subtable :: Table<{ value :: Any, count :: Number }> end
  for fold(shadow grouped from init-tab, c :: String from cols):
    vals = ST.list-to-list-set(tab.column(c)).to-list()
    init-sub :: Table<{ value :: Any, count :: Number }> =
      table: value :: Any, count :: Number end
    sub = for fold(acc from init-sub, v :: Any from vals):
      cnt = tab.column(c).filter(lam(x :: Any) -> Boolean: x == v end).length()
      acc.stack(table: value :: Any, count :: Number row: v, cnt end)
    end
    grouped.stack(table: col :: String, subtable :: Table<{ value :: Any, count :: Number }>
      row: c, sub
    end)
  end
end
