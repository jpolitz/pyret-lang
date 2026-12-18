use context starter2024

provide *

import color as C
import either as Eth
import error as Err
import lists as L
import math as Math
import statistics as Stats
import tables as T
import string-dict as SD
import sets as Sets
import gdrive-sheets as G

import url-file("https://raw.githubusercontent.com/bootstrapworld/starter-files/refs/heads/main/libraries/", "foundations.arr") as F

include charts
include option

type AnyTable = Table<{ | ...Any }>
type AnyRow = Row<{ | ...Any }>

fun is-all-numbers(l :: List<Any>) -> Boolean:
  l.all(is-number)
end
fun ensure-numbers(l :: List<Any>) -> List<Number>:
  l.map(check-num)
end

fun check-integrity(t :: AnyTable, cols :: List<String>) -> Nothing block:
  t-cols = t.column-names()
  check-col = lam(c): if t-cols.member(c): nothing
    else: raise(Err.message-exception("'" + c + "' is not a column in this table. Columns are: " + t-cols.join-str(", ")))
    end
  end
  cols.each(check-col)
  if (t.all-rows().length() == 0):
    raise(Err.message-exception("This table contains no data rows (it's empty!)"))
  else:
    L.each(lam(c):
        if is-Option(t.row-n(0)[c]):
          raise(Err.message-exception("This table contains blank cells in column " + c))
        else:
          nothing
        end
      end,
      t.column-names())
  end
end

fun load-spreadsheet(url :: String) -> G.Spreadsheet block:
  if (string-length(url) < 39):
    G.load-spreadsheet(url)
  else if (string-substring(url, 0, 39) <> "https://docs.google.com/spreadsheets/d/"):
    G.load-spreadsheet(url)
  else:
    rest = string-substring(url, 39, string-length(url))
    G.load-spreadsheet(string-split(rest,"/").get(0))
  end
end

fun get-labels(t :: AnyTable, ls :: String) -> List<String> block:
  ls-col = t.column(ls)
  if is-number(ls-col.get(0)):
    ls-col.map(lam(raw) block:
        x = check-num(raw)
        rounded = num-round(x * 100) / 100
        if num-is-integer(x): num-to-string-digits(x, 0)
        else if (x == rounded): num-to-string-digits(x, 2)
        else: "~" + num-to-string-digits(x, 2)
        end
      end)
  else:
    ls-col.map(to-string)
  end
end

COLORS = [list:
  F.make-color(51,102,204, 1),
  F.make-color(220,57,18, 1),
  F.make-color(255,153,0, 1),
  F.make-color(16,150,24, 1),
  F.make-color(153,0,153, 1),
  F.make-color(0,153,198, 1),
  F.make-color(221,68,119, 1),
  F.make-color(102,170,0, 1),
  F.make-color(184,46,46, 1),
  F.make-color(49,99,149, 1),
  F.make-color(153,68,153, 1),
  F.make-color(34,170,153, 1),
  F.make-color(170,170,17, 1),
  F.make-color(102,51,204, 1),
  F.make-color(230,115,0, 1),
  F.make-color(139,7,7, 1),
  F.make-color(101,16,103, 1),
  F.make-color(50,146,98, 1),
  F.make-color(85,116,166, 1),
  F.make-color(59,62,172, 1),
  F.make-color(183,115,34, 1),
  F.make-color(22,214,32, 1),
  F.make-color(185,19,131, 1),
  F.make-color(244,53,158, 1),
  F.make-color(156,89,53, 1),
  F.make-color(169,196,19, 1),
  F.make-color(42,119,141, 1),
  F.make-color(102,141,28, 1),
  F.make-color(190,164,19, 1),
  F.make-color(12,89,34, 1),
  F.make-color(116,52,17, 1)]

var string-colors :: SD.MutableStringDict<C.Color> = [SD.mutable-string-dict:]
var colorIdx = 0

WORD-CLOUD-WIDTH     = 800
WORD-CLOUD-HEIGHT    = 500
WORD-CLOUD-MAX-WORDS = 40
WORD-CLOUD-MIN-FONT  = 16
WORD-CLOUD-MAX-FONT  = 96
WORD-CLOUD-PADDING   = 4
WORD-CLOUD-MAX-STEPS = 4000

fun nextColor() -> C.Color block:
  if (colorIdx < (COLORS.length() - 1)):
    colorIdx := colorIdx + 1
  else: colorIdx := 0
  end
  COLORS.get(colorIdx)
end

distinct-colors :: (t :: AnyTable, col :: String) -> AnyTable
fun distinct-colors(t, col):
  t.build-column("_color", lam(r) block:
      key = to-repr(r.get-value(col))
      when not(string-colors.has-key-now(key)):
        string-colors.set-now(key, nextColor())
      end
      string-colors.get-value-now(key)
    end)
end

fun add-margin(img :: Image) -> Image block:
  margin = 75
  overlay(
    center-pinhole(img),
    rectangle(
      image-width(img) + margin,
      image-height(img) + margin,
      "outline",
      "transparent"))
end

fun make-title(str-list :: List<String>) -> Image:
  fold_n(
    lam(i, acc, str):
      beside(
        acc,
        if num-is-integer(i / 2): text(" " + str + " ", 18, "black")
        else: text-font(str, 16, "blue", "Courier",
            "swiss", "normal", "normal", false)
        end)
    end,
    0,
    text("",18,"black"),
    str-list)
end

fun minimum<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the minimum, because the '" + col + "' column does not contain quantitative data"))
  else:
    Math.min(ensure-numbers(t.column(col)))
  end
end

fun maximum<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the maximum, because the '" + col + "' column does not contain quantitative data"))
  else:
    Math.max(ensure-numbers(t.column(col)))
  end
end

fun iqr<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> String block:
  check-integrity(t, [list: col])
  l = ensure-numbers(t.column(col)).sort()
  first-half = l.split-at(num-floor(l.length() / 2)).prefix
  second-half = l.split-at(num-ceiling(l.length() / 2)).suffix
  num-to-string-digits(Stats.median(second-half) - Stats.median(first-half),2)
end
fun IQR<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> String: iqr(t, col) end

fun get-5-num-summary<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> String block:
  check-integrity(t, [list: col])
  l = ensure-numbers(t.column(col)).sort()
  first-half = l.split-at(num-floor(l.length() / 2)).prefix
  second-half = l.split-at(num-ceiling(l.length() / 2)).suffix
  shadow minimum = num-to-string-digits(Math.min(l), 2)
  Q1 = num-to-string-digits(Stats.median(first-half), 2)
  Q2 = num-to-string-digits(Stats.median(l), 1)
  Q3 = num-to-string-digits(Stats.median(second-half), 2)
  shadow maximum = num-to-string-digits(Math.max(l), 2)
  R-val = num-to-string-digits(Math.max(l) - Math.min(l), 2)
  [list: "Min:", minimum, ",  Q1:", Q1, ",  Median:", Q2, ",  Q3:", Q3, ",  Max:", maximum].join-str("")
end

fun row-n<R>(t :: Table<{ | R }>, n :: Number) -> Row<{ | R }> block:
  check-integrity(t, [list: ])
  t.row-n(n)
end

shadow sort = lam<R>(t :: Table<{ | R }>, col :: String, asc :: Boolean) -> Table<{ | R }>:
  T.sort-by-col(t, col, asc)
end

shadow filter = lam<R>(t :: Table<{ | R }>, fn :: (Row<{ | R }> -> Boolean)) -> Table<{ | R }>:
  t.filter(fn)
end

fun build-column<R, K, A>(t :: Table<{ | R }>, col :: K, fn :: (Row<{ | R }> -> A)) -> Table<{ [K] :: A | R }>:
  t.build-column(col, fn)
end

fun transform-column<R, K, A, B>(t :: Table<{ [K] :: A | R }>, col :: K, fn :: (A -> B)) -> Table<{ [K] :: B | R }>:
  t.transform-column(col, fn)
end

fun find-by-id<R>(t :: Table<{ | R }>, id :: Any) -> Row<{ | R }>:
  id-col = t.column-names().get(0)
  row-n(filter(t, lam(r): r.get(id-col) == some(id) end), 0)
end

fun stack-table<R>(t1 :: Table<{ | R }>, t2 :: Table<{ | R }>) -> Table<{ | R }>: t1.stack(t2) end

fun stack-tables<R>(ts :: List<Table<{ | R }>>) -> Table<{ | R }>:
  L.fold({(base, t): base.stack(t)}, ts.first, ts.rest)
end

var debugging = false
var display-chart :: (ChartWindow -> Image) = lam(c :: ChartWindow) -> Image block:
  when debugging: print(c.get-spec()) end
  c.display()
end

fun setDisplayChart(fn :: (ChartWindow -> Image)) -> Nothing block:
  display-chart := fn
  nothing
end

fun mean<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the mean, because the specified column does not contain numeric data"))
  else:
    Stats.mean(ensure-numbers(t.column(col)))
  end
end

fun median<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the median, because the specified column does not contain numeric data"))
  else:
    Stats.median(ensure-numbers(t.column(col)))
  end
end

fun modes<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C) -> List<V> block:
  check-integrity(t, [list: col])
  Stats.modes(t.column(col))
end

shadow sum = lam<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the sum, because the specified column does not contain numeric data"))
  else:
    Math.sum(ensure-numbers(t.column(col)))
  end
end

fun stdev<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  if not(is-number(t.column(col).get(0))):
    raise(Err.message-exception("Cannot compute the mean, because the specified column does not contain numeric data"))
  else:
    Stats.stdev-sample(ensure-numbers(t.column(col)))
  end
end

fun r-value<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY) -> Number block:
  check-integrity(t, [list: xs, ys])
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot compute the mean, because the specified columns do not contain numeric data"))
  else:
    fn = Stats.linear-regression(
      ensure-numbers(t.column(xs)),
      ensure-numbers(t.column(ys)))
    dir = if ((fn(1) - fn(0)) < 0): -1 else: 1 end
    dir * num-sqrt(Stats.r-squared(t.column(xs), t.column(ys), fn))
  end
end

fun make-images-from-grouped-rows<R, Out>(summary :: Table<{ | R }>, col :: String, f :: (Row<{ | R }> -> Out)) -> List<Out>:
  cases(Eth.Either) run-task(lam():
          summary.all-rows().map(f)
        end):
    | left(v) => v
    | right(v) => raise(Err.message-exception("Could not find an image for one of the values in the '" + col + "' column. Check to make sure that your drawing function correctly produces an image for each unique entry"))
  end
end

fun pie-chart-raw(t :: AnyTable, ls :: String, vs :: String, column-name :: String) -> Image block:
  labels = get-labels(t, ls)
  series = from-list.pie-chart(labels, ensure-numbers(t.column(vs)))
    .colors(t.column("_color").map(check-color))
  chart = render-chart(series).width(600).height(400)
  img = display-chart(chart)
  title = make-title([list:"Distribution of", column-name])
  above(title, add-margin(img))
end

fun bar-chart-raw(t :: AnyTable, ls :: String, vs :: String, column-name :: String) -> Image block:
  labels = get-labels(t, ls)
  series = from-list.bar-chart(labels, ensure-numbers(t.column(vs)))
    .colors(t.column("_color").map(check-color))
  chart = render-chart(series).width(600).height(400)
    .x-axis(column-name)
    .y-axis(vs)
    .y-min(0)
  img = display-chart(chart)
  title = make-title([list:"Distribution of", column-name])
  above(title, img)
end

fun pie-chart<C, R>(t :: Table<{ [C] :: Any | R }>, col :: C) -> Image block:
  check-integrity(t, [list: col])
  title = "Cases for column: '" + col + "'"
  summary = count-values(t, col)
  color-table = distinct-colors(summary, "value")
  pie-chart-raw(color-table, "value", "frequency", col)
end

fun color-pie-chart<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C, f :: (Row<{ [C] :: V, frequency :: Number }> -> String)) -> Image block:
  check-integrity(t, [list: col])
  summary = count(t, col)
  color-strs = make-images-from-grouped-rows(summary, col, f)
  colors = color-strs.map(color-named)
  series = from-list.pie-chart(
    get-labels(summary, col),
    ensure-numbers(summary.column("frequency")))
    .colors(colors)
  chart = render-chart(series).width(600).height(400)
  img = display-chart(chart)
  title = make-title([list:"Distribution of", col])
  above(title, add-margin(img))
end

fun bar-chart<C, R>(t :: Table<{ [C] :: Any | R }>, col :: C) -> Image block:
  check-integrity(t, [list: col])
  summary = count-values(t, col)
  color-table = distinct-colors(summary, "value")
  bar-chart-raw(color-table, "value", "frequency", col)
end

fun color-bar-chart<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C, f :: (Row<{ [C] :: V, frequency :: Number }> -> String)) -> Image block:
  fun image-from-row(r :: Row<{ [C] :: V, frequency :: Number }>) -> Image: square(10, "solid", f(r)) end
  image-bar-chart(t, col, image-from-row)
end

fun image-bar-chart<C, V, R>(t :: Table<{ [C] :: V | R }>, col :: C, f :: (Row<{ [C] :: V, frequency :: Number }> -> Image)) -> Image block:
  check-integrity(t, [list: col])
  summary = count(t, col)
  images = make-images-from-grouped-rows(summary, col, f)
  labels = get-labels(summary, col)
  series = from-list.image-bar-chart(
    images,
    labels,
    ensure-numbers(summary.column("frequency")))
  chart = render-chart(series).width(600).height(400).y-min(0)
  img = display-chart(chart)
  title = make-title([list:"Distribution of", col])
  above(title, add-margin(img))
end

fun pie-chart-summarized<CL, CV, R>(t :: Table<{ [CL] :: Any, [CV] :: Number | R }>, ls :: CL, vs :: CV) -> Image block:
  check-integrity(t, [list: ls, vs])
  if not(is-number(t.column(vs).get(0))):
    raise(Err.message-exception("Cannot make a summarized pie chart, because the 'values' column does not contain numeric data"))
  else:
    color-table = distinct-colors(t, ls)
    pie-chart-raw(color-table, ls, vs, ls)
  end
end

fun bar-chart-summarized<CL, CV, R>(t :: Table<{ [CL] :: Any, [CV] :: Number | R }>, ls :: CL, vs :: CV) -> Image block:
  check-integrity(t, [list: ls, vs])
  if not(is-number(t.column(vs).get(0))):
    raise(Err.message-exception("Cannot make a summarized bar chart, because the 'values' column does not contain numeric data"))
  else:
    color-table = distinct-colors(t, vs)
    bar-chart-raw(color-table, ls, vs, ls)
  end
end

fun stacked-bar-chart<C1, C2, R>(t :: Table<{ [C1] :: Any, [C2] :: Any | R }>, col :: C1, subcol :: C2) -> Image block:
  check-integrity(t, [list: col, subcol])
  shadow segments = Sets.list-to-set(t.get-column(subcol).map(to-repr)).to-list().sort()
  color-list = segments.map(lam(_): nextColor() end)
  tab = group-and-subgroup(t, col, subcol)
  groups = tab.get-column("group").map(to-repr)
  series = from-list.stacked-bar-chart(
    groups,
    tab.get-column("data"),
    segments)
    .stacking-type(percent)
    .colors(color-list)
  chart = render-chart(series).width(600).height(400)
    .x-axis(col)
    .y-axis(subcol)
  img = display-chart(chart)
  title = make-title([list:"Distribution of", subcol, "by", col])
  above(title, add-margin(img))
end

fun stacked-bar-chart-summarized(t :: AnyTable, categories :: String, column-list :: List<String>) -> Image block:
  check-integrity(t, [list: categories].append(column-list))
  color-list = column-list.map(lam(_): nextColor() end)
  groups = t.get-column(categories).map(to-repr)
  raw_data = map(lam(col): ensure-numbers(t.get-column(col)) end, column-list)
  zipped_data = map_n(lam(n, _):
      map_n(lam(m,_): raw_data.get(m).get(n) end, 0, raw_data)
    end, 0, raw_data.get(0))
  series = from-list.stacked-bar-chart(
    groups,
    zipped_data,
    column-list)
    .colors(color-list)
  chart = render-chart(series).width(600).height(400)
  display-chart(chart)
end

fun multi-bar-chart<C1, C2, R>(t :: Table<{ [C1] :: Any, [C2] :: Any | R }>, col :: C1, subcol :: C2) -> Image block:
  check-integrity(t, [list: col, subcol])
  shadow segments = Sets.list-to-set(t.get-column(subcol).map(to-repr))
    .to-list().sort()
  color-list = segments.map(lam(_): nextColor() end)
  tab = group-and-subgroup(t, col, subcol)
  groups = tab.get-column("group").map(to-repr)
  series = from-list.grouped-bar-chart(
    groups,
    tab.get-column("data"),
    segments)
    .colors(color-list)
  chart = render-chart(series).width(600).height(400)
    .x-axis(col + " ⋲ " + subcol)
    .y-axis("frequency")
  img = display-chart(chart)
  title = make-title([list:"Distribution of", subcol, "by", col])
  above(title, add-margin(img))
end

fun multi-bar-chart-summarized(t :: AnyTable, categories :: String, column-list :: List<String>) -> Image block:
  check-integrity(t, [list: categories].append(column-list))
  color-list = column-list.map(lam(_): nextColor() end)
  groups = t.get-column(categories).map(to-repr)
  raw_data = map(lam(col): ensure-numbers(t.get-column(col)) end, column-list)
  zipped_data = map_n(lam(n, _):
      map_n(lam(m,_): raw_data.get(m).get(n) end, 0, raw_data)
    end, 0, raw_data.get(0))
  series = from-list.grouped-bar-chart(
    groups,
    zipped_data,
    column-list)
    .colors(color-list)
  chart = render-chart(series).width(600).height(400)
  display-chart(chart)
end

fun simple-dot-plot<C, R>(t :: Table<{ [C] :: Any | R }>, vals :: C) -> Image block:
  check-integrity(t, [list: vals])
  is-quant = is-number(t.column(vals).get(0))
  series = if is-quant:
    from-list.num-dot-chart(ensure-numbers(t.column(vals)))
  else:
    from-list.dot-chart(t.column(vals).map(to-string))
  end
  chart = render-chart(series).width(600).height(400)
    .x-axis(vals)
    .y-axis("frequency")
  img = display-chart(chart)
  title = make-title([list:"Dot Plot of", vals])
  above(title, add-margin(img))
end

fun dot-plot<CL, CV, R>(t :: Table<{ [CL] :: Any, [CV] :: Any | R }>, labels :: CL, vals :: CV) -> Image block:
  check-integrity(t, [list: labels, vals])
  ls = t.column(labels).map(to-repr)
  is-quant = is-number(t.column(vals).get(0))
  series = if is-quant:
    from-list.num-dot-chart(ensure-numbers(t.column(vals))).labels(ls)
  else:
    from-list.dot-chart(t.column(vals).map(to-string)).labels(ls)
  end
  chart = render-chart(series).width(600).height(400)
    .x-axis(vals)
    .y-axis("frequency")
  img = display-chart(chart)
  title = make-title([list:"Dot Plot of", vals])
  above(title, add-margin(img))
end

fun color-dot-plot<CV, R>(t :: Table<{ [CV] :: Any | R }>, vals :: CV, f :: (Row<{ [CV] :: Any | R }> -> String)) -> Image block:
  fun image-from-row(r :: Row<{ [CV] :: Any | R }>) -> Image: square(10, "solid", f(r)) end
  image-dot-plot(t, vals, image-from-row)
end

fun image-dot-plot<CV, R>(t :: Table<{ [CV] :: Any | R }>, vals :: CV, f :: (Row<{ [CV] :: Any | R }> -> Image)) -> Image block:
  check-integrity(t, [list: vals])
  is-quant = is-number(t.column(vals).get(0))
  images = t.all-rows().map(f)
  max-height = images.map(image-height).foldl(num-max, 0)
  series = if is-quant:
    from-list.num-dot-chart(ensure-numbers(t.column(vals)))
  else:
    from-list.dot-chart(t.column(vals).map(to-string))
  end
  chart = render-chart(series.image-labels(images)).width(600).height(400)
    .x-axis(vals)
    .y-axis("frequency")
  img = display-chart(chart)
  title = make-title([list:"Dot Plot of", vals])
  above(title, add-margin(img))
end

fun simple-histogram<CV, R>(t :: Table<{ [CV] :: Number | R }>, vals :: CV, bin-width :: Number) -> Image block:

  check-integrity(t, [list: vals])
  if not(is-number(t.column(vals).get(0))):
    raise(Err.message-exception("Cannot make a histogram, because the '" + vals + "' column does not contain quantitative data"))
  else:
    series = from-list.histogram(ensure-numbers(t.column(vals))).bin-width(bin-width)
    chart = render-chart(series).width(600).height(400)
      .x-axis(vals)
      .y-axis("frequency")
    img = display-chart(chart)
    title = make-title([list:"Distribution of", vals])
    above(title, add-margin(img))
  end
end

fun histogram<CL, CV, R>(t :: Table<{ [CL] :: Any, [CV] :: Number | R }>, labels :: CL, vals :: CV, bin-width :: Number) -> Image block:

  check-integrity(t, [list: labels, vals])
  if not(is-number(t.column(vals).get(0))):
    raise(Err.message-exception("Cannot make a histogram, because the '" + vals + "' column does not contain quantitative data"))
  else:
    series = from-list.histogram(ensure-numbers(t.column(vals)))
      .labels(t.column(labels).map(to-repr))
      .bin-width(bin-width)
    chart = render-chart(series).width(600).height(400)
      .x-axis(vals)
      .y-axis("frequency")
    img = display-chart(chart)
    title = make-title([list:"Distribution of", vals])
    above(title, add-margin(img))
  end
end

fun color-histogram<CV, R>(t :: Table<{ [CV] :: Number | R }>, vals :: CV, bin-width :: Number, f :: (Row<{ [CV] :: Number | R }> -> String)) -> Image block:
  fun image-from-row(r :: Row<{ [CV] :: Number | R }>) -> Image: square(10, "solid", f(r)) end
  image-histogram(t, vals, bin-width, image-from-row)
end

fun image-histogram<CV, R>(t :: Table<{ [CV] :: Number | R }>, vals :: CV, bin-width :: Number, f :: (Row<{ [CV] :: Number | R }> -> Image)) -> Image block:
  check-integrity(t, [list: vals])
  images = t.all-rows().map(f)
  if not(is-number(t.column(vals).get(0))):
    raise(Err.message-exception("Cannot make a histogram, because the '" + vals + "' column does not contain quantitative data"))
  else:
    series = from-list.image-histogram(images, ensure-numbers(t.column(vals)))
      .bin-width(bin-width)
    chart = render-chart(series).width(600).height(400)
      .x-axis(vals)
      .y-axis("frequency")
    img = display-chart(chart)
    title = make-title([list:"Distribution of", vals])
    above(title, add-margin(img))
  end
end

fun scaled-histogram<CV, R>(t :: Table<{ [CV] :: Number | R }>, vals :: CV, bin-width :: Number, low :: Number, high :: Number) -> Image block:

  check-integrity(t, [list: vals])
  if not(is-number(t.column(vals).get(0))):
    raise(Err.message-exception("Cannot make a histogram, because the '" + vals + "' column does not contain quantitative data"))
  else:
    series = from-list.histogram(ensure-numbers(t.column(vals))).bin-width(bin-width)
    chart = render-chart(series).width(600).height(400)
      .x-axis(vals)
      .y-axis("frequency")
      .min(low).max(high)
    img = display-chart(chart)
    title = make-title([list:"Distribution of", vals])
    above(title, add-margin(img))
  end
end

fun box-plot-raw<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV, low :: Number, high :: Number, horizontal :: Boolean, showOutliers :: Boolean) -> Image block:
  l = ensure-numbers(t.column(vs))
  padding = (high - low) / 1000
  if l.length() < 2:
    raise(Err.message-exception("At least two rows are needed to make a box plot"))
  else if not(is-number(l.get(0))):
    raise(Err.message-exception("Cannot make a box plot, because the 'values' column does not contain numeric data"))
  else if (low > high):
    raise(Err.message-exception("Min value must be lower than Max value"))
  else:
    series = from-list.labeled-box-plot([list: vs], [list: l])
      .horizontal(horizontal).show-outliers(showOutliers)
      .color(F.make-color(0,0,100,1))
    chart = render-chart(series).width(600).height(200)
      .title(get-5-num-summary(t, vs))
      .min(low)
      .max(high + padding)
    img = display-chart(chart)
    title = make-title([list:"Distribution of", vs])
    above(title, add-margin(img))
  end
end

fun box-plot<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV) -> Image block:
  check-integrity(t, [list: vs])
  lo = Math.min(ensure-numbers(t.column(vs)))
  hi = Math.max(ensure-numbers(t.column(vs)))
  box-plot-raw(t, vs, lo, hi, true, false)
end

fun box-plot-scaled<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV, lo :: Number, hi :: Number) -> Image block:
  check-integrity(t, [list: vs])
  box-plot-raw(t, vs, lo, hi, true, false)
end

fun modified-box-plot<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV) -> Image block:
  check-integrity(t, [list: vs])
  lo = Math.min(ensure-numbers(t.column(vs)))
  hi = Math.max(ensure-numbers(t.column(vs)))
  box-plot-raw(t, vs, lo, hi, true, true)
end

fun modified-box-plot-scaled<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV, lo :: Number, hi :: Number) -> Image block:
  check-integrity(t, [list: vs])
  box-plot-raw(t, vs, lo, hi, true, true)
end

fun vert-box-plot<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV) -> Image block:
  check-integrity(t, [list: vs])
  lo = Math.min(ensure-numbers(t.column(vs)))
  hi = Math.max(ensure-numbers(t.column(vs)))
  box-plot-raw(t, vs, lo, hi, false, false)
end

fun modified-vert-box-plot<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV) -> Image block:
  check-integrity(t, [list: vs])
  lo = Math.min(ensure-numbers(t.column(vs)))
  hi = Math.max(ensure-numbers(t.column(vs)))
  box-plot-raw(t, vs, lo, hi, false, true)
end

fun modified-vert-box-plot-scaled<CV, R>(t :: Table<{ [CV] :: Number | R }>, vs :: CV, lo :: Number, hi :: Number) -> Image block:
  check-integrity(t, [list: vs])
  box-plot-raw(t, vs, lo, hi, false, true)
end

fun line-graph<CL, CX, CY, R>(t :: Table<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>, labels :: CL, xs :: CX, ys :: CY) -> Image block:
  check-integrity(t, [list: xs, ys])
  l = ensure-numbers(t.column(xs))
  l2 = ensure-numbers(t.column(ys))
  ls = get-labels(t, labels)
  sorted = t.order-by(xs, true)
  series = from-list.line-plot(ensure-numbers(sorted.column(xs)), ensure-numbers(sorted.column(ys)))
  scatter-series = from-list.scatter-plot(ensure-numbers(sorted.column(xs)), ensure-numbers(sorted.column(ys))).labels(ls)
  chart = render-charts([list: series, scatter-series]).width(600).height(400)
    .x-axis(xs)
    .y-axis(ys)
  img = display-chart(chart)
  title = make-title([list:"", ys, "vs.", xs])
  above(title, add-margin(img))
end

fun scatter-plot<CL, CX, CY, R>(t :: Table<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>, labels :: CL, xs :: CX, ys :: CY) -> Image block:
  check-integrity(t, [list: labels, xs, ys])
  ls = get-labels(t, labels)
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make a scatter plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    ys-nums = ensure-numbers(t.column(ys))
    series = from-list.scatter-plot(ensure-numbers(t.column(xs)), ys-nums).labels(ls)
    padding = (Math.max(ys-nums) - Math.min(ys-nums)) / 100
    chart = render-chart(series).width(600).height(400)
      .x-axis(xs)
      .y-axis(ys)
      .y-min(Math.min(ys-nums) - padding)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun simple-scatter-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY) -> Image block:
  check-integrity(t, [list: xs, ys])
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make a scatter plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    ys-nums = ensure-numbers(t.column(ys))
    series = from-list.scatter-plot(ensure-numbers(t.column(xs)), ys-nums)
    padding = (Math.max(ys-nums) - Math.min(ys-nums)) / 100
    chart = render-chart(series).width(600).height(400)
      .x-axis(xs)
      .y-axis(ys)
      .y-min(Math.min(ys-nums) - padding)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun color-scatter-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY, f :: (Row<{ [CX] :: Number, [CY] :: Number | R }> -> String)) -> Image block:
  fun image-from-row(r :: Row<{ [CX] :: Number, [CY] :: Number | R }>) -> Image: circle(5, "solid", f(r)) end
  image-scatter-plot(t, xs, ys, image-from-row)
end

fun image-scatter-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY, f :: (Row<{ [CX] :: Number, [CY] :: Number | R }> -> Image)) -> Image block:
  check-integrity(t, [list: xs, ys])
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make an image scatter plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    x-vals = ensure-numbers(t.column(xs))
    y-vals = ensure-numbers(t.column(ys))
    images = t.all-rows().map(f)
    maxImgH = Math.max(images.map(image-height))
    maxImgW = Math.max(images.map(image-width))
    minX = Math.min(x-vals)
    maxX = Math.max(x-vals)
    minY = Math.min(y-vals)
    maxY = Math.max(y-vals)
    paddingX = (maxX - minX) * (maxImgW / 800)
    paddingY = (maxY - minY) * (maxImgH / 600)
    series = from-list.scatter-plot(x-vals, y-vals).image-labels(images)
    chart = render-chart(series).width(600).height(400)
      .x-axis(xs)
      .y-axis(ys)
      .x-min(minX - paddingX)
      .x-max(maxX + paddingX)
      .y-min(minY - paddingY)
      .y-max(maxY + paddingY)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun scatter-plot-3d<CL, CX, CY, CZ, R>(t :: Table<{ [CL] :: Any, [CX] :: Number, [CY] :: Number, [CZ] :: Number | R }>, labels :: CL, xs :: CX, ys :: CY, zs :: CZ) -> Image block:
  check-integrity(t, [list: labels, xs, ys, zs])
  ls = get-labels(t, labels)
  if not(
      is-number(t.column(xs).get(0)) and
      is-number(t.column(ys).get(0)) and
      is-number(t.column(zs).get(0))):
    raise(Err.message-exception("Cannot make a scatter plot, because the 'xs', 'ys', and 'zs' columns must all contain numeric data"))
  else:
    series = from-list.labeled-scatter-plot-3d(ls, ensure-numbers(t.column(xs)), ensure-numbers(t.column(ys)), ensure-numbers(t.column(zs)))
    chart = render-chart(series).width(600).height(400)
      .x-axis(xs)
      .y-axis(ys)
      .z-axis(zs)
    img = display-chart(chart)
    title = make-title([list:"", zs, "vs.", xs, "vs.", ys])
    above(title, add-margin(img))
  end
end

fun make-lr-title(fn :: (Number -> Number), r-sqr-num :: Number, s-num :: Number) -> String:
  r-num = (if  (fn(1) - fn(0)) < 0: -1 else: 1 end) * num-sqrt(r-sqr-num)
  alpha  = fn(2) - fn(1)
  alpha-str = F.easy-num-repr(fn(2) - fn(1), 8)
  beta-str  =  F.easy-num-repr(fn(0), 8)
  r-str     = F.easy-num-repr(r-num, 6)
  r-sqr-str = F.easy-num-repr(r-sqr-num, 6)
  S-str     = F.easy-num-repr(s-num, 9)
  "y=" + alpha-str + "x + " + beta-str + "  r: " + r-str + "  R²: " + r-sqr-str + " S: " + S-str
end

fun lr-plot<CL, CX, CY, R>(t :: Table<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>, ls :: CL, xs :: CX, ys :: CY) -> Image block:
  check-integrity(t, [list: ls, xs, ys])
  labels = get-labels(t, ls)
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make an lr-plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    xs-nums = ensure-numbers(t.column(xs))
    ys-nums = ensure-numbers(t.column(ys))
    scatter = from-list.scatter-plot(xs-nums, ys-nums).labels(labels)
      .legend("Data")
    padding = (Math.max(ys-nums) - Math.min(ys-nums)) / 100
    fn = Stats.linear-regression(xs-nums, ys-nums)
    fn-plot = from-list.function-plot(fn)
      .legend("Model")
    s-num = regression-model-S(t, [list: xs], ys, {(r :: AnyRow): fn(check-num(r[xs]))})
    r-sqr-num = Stats.r-squared(xs-nums, ys-nums, fn)
    chart = render-charts([list: scatter, fn-plot]).width(600).height(400)
      .title(make-lr-title(fn, r-sqr-num, s-num))
      .x-axis(xs)
      .y-axis(ys)
      .y-min(Math.min(ys-nums) - padding)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun simple-lr-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY) -> Image block:
  check-integrity(t, [list: xs, ys])
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make an lr-plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    xs-nums = ensure-numbers(t.column(xs))
    ys-nums = ensure-numbers(t.column(ys))
    scatter = from-list.scatter-plot(xs-nums, ys-nums)
    padding = (Math.max(ys-nums) - Math.min(ys-nums)) / 100
    fn = Stats.linear-regression(xs-nums, ys-nums)
    fn-plot = from-list.function-plot(fn)
    s-num = regression-model-S(t, [list: xs], ys, {(r :: AnyRow): fn(check-num(r[xs]))})
    r-sqr-num = Stats.r-squared(xs-nums, ys-nums, fn)
    chart = render-charts([list: scatter, fn-plot]).width(600).height(400)
      .title(make-lr-title(fn, r-sqr-num, s-num))
      .x-axis(xs)
      .y-axis(ys)
      .y-min(Math.min(ys-nums) - padding)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun image-lr-plot<CX, CY, R>(t :: Table<{ [CX] :: Number, [CY] :: Number | R }>, xs :: CX, ys :: CY, f :: (Row<{ [CX] :: Number, [CY] :: Number | R }> -> Image)) -> Image block:
  check-integrity(t, [list: xs, ys])
  if not(is-number(t.column(xs).get(0)) and is-number(t.column(ys).get(0))):
    raise(Err.message-exception("Cannot make an image-lr-plot, because the 'xs' and 'ys' columns must both contain numeric data"))
  else:
    images = t.all-rows().map(f)
    xs-nums = ensure-numbers(t.column(xs))
    ys-nums = ensure-numbers(t.column(ys))
    scatter = from-list.scatter-plot(xs-nums, ys-nums)
      .image-labels(images)
      .legend("Data")
    padding = (Math.max(ys-nums) - Math.min(ys-nums)) / 100
    fn = Stats.linear-regression(xs-nums, ys-nums)
    fn-plot = from-list.function-plot(fn)
      .legend("Model")
    s-num = regression-model-S(t, [list: xs], ys, {(r :: AnyRow): fn(check-num(r[xs]))})
    r-sqr-num = Stats.r-squared(xs-nums, ys-nums, fn)
    chart = render-charts([list: scatter, fn-plot]).width(600).height(400)
      .title(make-lr-title(fn, r-sqr-num, s-num))
      .x-axis(xs)
      .y-axis(ys)
      .y-min(Math.min(ys-nums) - padding)
    img = display-chart(chart)
    title = make-title([list:"", ys, "vs.", xs])
    above(title, add-margin(img))
  end
end

fun regression-model-coeffs(t :: AnyTable, params :: List<String>, response :: String) -> Table<{ coefficient-name :: String, coefficient-value :: Number }> block:
  all-cols = link(response, params)
  check-integrity(t, all-cols)
  if all-cols.any(lam(col): not(t.column-names().member(col)) end):
    raise(Err.message-exception("One or more of the columns (" + params.join-str(", ") + " or " + response + ") was not found in the table. The valid columns are: " + t.column-names().join-str(", ")))
  else if all-cols.any(lam(col): not(is-number(t.column(col).get(0))) end):
    raise(Err.message-exception("One or more of the columns (" + params.join-str(", ") + " or " + response + ") does not contain numeric data."))
  else if params.length() > (t.length() + 1):
    raise(Err.message-exception("Cannot perform regression on these parameters on this table, because a model with " + num-to-string(params.length()) + " parameters requires a table with at least " + num-to-string(params.length() + 1) + " rows"))
  else:
    Stats.multiple-regression-table(t, params, response)
      .transform-column("coefficient-name", {(v): if v == "constant": "intercept" else: v end})
  end
end

fun lr-coeffs(t :: AnyTable, param :: String, response :: String) -> Table<{ coefficient-name :: String, coefficient-value :: Number }>:
  regression-model-coeffs(t, [list: param], response)
end

fun regression-model-fun(t :: AnyTable, params :: List<String>, response :: String) -> (AnyRow -> Number) block:
  coeffs = regression-model-coeffs(t, params, response)
  lam(r :: AnyRow) -> Number block:
    fun row-missing-col(n :: String) -> Boolean: is-none(r.get(n)) end
    when params.any(row-missing-col):
      raise(Err.message-exception("One or more of the columns needed by this model (" + params.join-str(", ") + " and " + response + ") was not found in the table. Are you sure you are fitting the right model to the right data?"))
    end

    fun fold-coeffs(acc :: Number, row :: Row<{ coefficient-name :: String, coefficient-value :: Number }>) -> Number:
      if row["coefficient-name"] == "intercept": acc + row["coefficient-value"]
      else: acc + (check-num(r[row["coefficient-name"]]) * row["coefficient-value"])
      end
    end
    L.foldr(fold-coeffs, 0, coeffs.all-rows())
  end
end

fun lr-fun(t :: AnyTable, param :: String, response :: String) -> (AnyRow -> Number):
  regression-model-fun(t, [list: param], response)
end

regression-model-code :: (t :: AnyTable, params :: List<String>, response :: String) -> Nothing
fun regression-model-code(t, params, response) block:
  coeffs = regression-model-coeffs(t, params, response)

  fn-name = params.join-str("-") + "-predictor"

  params-string = if params.length() == 1: "a value for " + params.join-str("")
  else: "values for " + params.take(params.length() - 1).join-str(", ") + " and " + params.last()
  end

  fun fold-code(acc :: String, row :: Row<{ coefficient-name :: String, coefficient-value :: Number }>) -> String:
    if row["coefficient-name"] == "intercept":
      acc + num-to-string-digits(row["coefficient-value"], 2)
    else:
      acc + "(" + num-to-string-digits(row["coefficient-value"], 2) +
      " * " + "r[\"" + row["coefficient-name"] + "\"]" +
      ") + "
    end
  end
  print(
    "# " + fn-name + " :: (r :: Row) -> Number\n" +
    "# Consumes a Row of containing " + params-string + "\n" +
    "# and produces the predicted " + response + "\n" +
    "fun " + fn-name + "(r):\n" +
    "  " + L.foldr(fold-code, "", coeffs.all-rows()) + "\n" +
    "end")
  nothing
end

fun predict-col<R>(t :: Table<{ | R }>, target-col :: String, predictor :: (Row<{ | R }> -> Number)) -> AnyTable block:
  new-col = target-col + " (predicted)"
  p-table :: AnyTable = t.build-column(new-col, predictor)
  if (t.column-names().member(target-col)):
    test-f = {(r :: AnyRow): check-num(r[new-col]) - check-num(r[target-col]) }
    new-cols = t.column-names()
      .filter({(s): s <> target-col})
      .append([list: target-col, new-col, "Error"])
    p-table.build-column("Error", test-f)
      .select-columns(new-cols)
  else:
    p-table
  end
end

fun mr-residuals<R>(t :: Table<{ | R }>, explanations :: List<String>, response :: String, model :: (Row<{ | R }> -> Number)) -> List<Number> block:
  all-cols = link(response, explanations)
  valid-columns = t.column-names()
  fun missing-column(c): not(valid-columns.member(c)) end
  when all-cols.any(missing-column):
    raise(Err.message-exception("One or more of the columns needed by this model (" + explanations.join-str(", ") + " and " + response + ") was not found in the table. Are you sure you are fitting the right model to the right data?"))
  end
  any-t :: AnyTable = t
  predictions = map(model, t.all-rows())
  ys = ensure-numbers(any-t.column(response))
  map2(lam(y, y-hat): y - y-hat end, ys, predictions)
end

fun residuals<CX, R>(t :: Table<{ [CX] :: Number | R }>, explanation :: CX, response :: String, model :: (Number -> Number)) -> List<Number>:
  fun f(r :: Row<{ [CX] :: Number | R }>) -> Number: model(r[explanation]) end
  mr-residuals(t, [list: explanation], response, f)
end

fun regression-model-S<R>(t :: Table<{ | R }>, explanations :: List<String>, response :: String, model :: (Row<{ | R }> -> Number)) -> Number block:
  all-cols = link(response, explanations)
  valid-columns = t.column-names()
  fun missing-column(c): not(valid-columns.member(c)) end
  when all-cols.any(missing-column):
    raise(Err.message-exception("One or more of the columns needed by this model (" + explanations.join-str(", ") + " and " + response + ") was not found in the table. Are you sure you are fitting the right model to the right data?"))
  end
  when t.length() < all-cols.length():
    raise(Err.message-exception("Cannot calculate S for this model and function, because a model with " + num-to-string(explanations.length()) + " parameters requires a table with at least " + num-to-string(all-cols.length()) + " rows"))
  end
  check-integrity(t, all-cols)

  params = explanations.length()
  rows = t.length()
  residuals-sqr = mr-residuals(t, explanations, response, model).map(sqr)
  degrees-of-freedom = rows - params
  num-sqrt(Math.sum(residuals-sqr) / degrees-of-freedom)
end

fun regression-model-s(a :: Any, b :: Any, c :: Any, v :: Any) -> Number:
  raise(Err.message-exception("In statistics, the S-value is always capitalized. Pyret does the same thing! Did you mean to use `regression-model-S`?"))
end

fun S<CX, R>(t :: Table<{ [CX] :: Number | R }>, explanation :: CX, response :: String, model :: (Number -> Number)) -> Number:
  regression-model-S(t, [list: explanation], response, {(r :: Row<{ [CX] :: Number | R }>): model(r[explanation])})
end

fun fit-model<CL, CX, CY, R>(t :: Table<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>, ls :: CL, xs :: CX, ys :: CY, fn :: (Number -> Number)) -> Image block:
  expand-threshold = 0.10
  check-integrity(t, [list: ls, xs, ys])
  labels = get-labels(t, ls)

  xs-nums = ensure-numbers(t.column(xs))
  ys-nums = ensure-numbers(t.column(ys))
  s-num = regression-model-S(t, [list: xs], ys, {(r :: Row<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>): fn(r[xs])})
  R-sqr-value = Stats.r-squared(xs-nums, ys-nums, fn)
  S-str       = F.easy-num-repr(s-num, 10)
  r-sqr-str   = F.easy-num-repr(R-sqr-value, 10)

  scatter = from-list.scatter-plot(xs-nums, ys-nums)
    .labels(labels)
    .legend("Data")
    .point-size(5)
  data-y-min   = Math.min(ys-nums)
  data-y-max   = Math.max(ys-nums)
  data-y-range = data-y-max - data-y-min
  padding      = data-y-range / 100
  fn-plot = from-list.function-plot(fn)
    .color(C.red)
    .legend("Model")
  x-min        = Math.min(xs-nums)
  x-max        = Math.max(xs-nums)
  x-step       = (x-max - x-min) / 100
  model-samples = L.range(0, 101).map(lam(i): fn(x-min + (i * x-step)) end)
  model-y-min  = Math.min(model-samples)
  model-y-max  = Math.max(model-samples)
  threshold    = data-y-range * expand-threshold
  chart-y-min  = if (model-y-min < data-y-min) and ((data-y-min - model-y-min) <= threshold): model-y-min else: data-y-min end
  chart-y-max  = if (model-y-max > data-y-max) and ((model-y-max - data-y-max) <= threshold): model-y-max else: data-y-max end
  intervals = from-list.interval-chart(
    xs-nums,
    ys-nums,
    mr-residuals(t, [list: xs], ys, lam(r :: Row<{ [CL] :: Any, [CX] :: Number, [CY] :: Number | R }>): fn(r[xs]) end))
    .point-size(1)
    .pointer-color(C.green)
    .lineWidth(10)
    .color(C.black)
    .style("sticks")
    .legend("Residuals")
  title-str = "S: " + S-str + "   R²: " + r-sqr-str
  chart = render-charts([list: fn-plot, scatter, intervals]).width(600).height(400)
    .title(title-str)
    .x-axis(xs)
    .y-axis(ys)
    .y-min(chart-y-min - padding)
    .y-max(chart-y-max + padding)
  img = display-chart(chart)
  title = make-title([list:"", ys, "vs.", xs])
  above(title, add-margin(img))
end

random-normal-distribution :: (size :: Number) -> List<Number>
fun random-normal-distribution(size) block:
  fun box-muller() block:
    u = (random(100) + 1) / 101
    v = (random(100) + 1) / 101
    num = num-sqrt(-2 * num-log(u)) * num-cos( 2.0 * PI * v )
    (num / 10) + 0.5
  end
  L.range(1, size).map(lam(_): box-muller() end)
end

def-to-table :: (f :: (Number -> Number)) -> AnyTable
fun def-to-table(f):
  start = num-random(20) - 10
  step = num-random(5) + 1
  xs = L.range-by(start, start + 100, step)
  ys = xs.map(f)
  [T.table-from-columns: {"x"; xs}, {"y"; ys}]
end

def-to-graph :: (f :: (Number -> Number)) -> Image
fun def-to-graph(f) block:
  render-chart(from-list.function-plot(f))
    .x-axis("x")
    .y-axis("y")
    .x-min(-10)
    .x-max(10)
    .y-min(-10)
    .y-max(10)
    .display()
end

table-to-graph :: (t :: AnyTable) -> Image
fun table-to-graph(t) block:
  cols = t.column-names()
  if (cols.length() < 2):
    raise("The table must have at least two columns")
  else: nothing
  end

  check-integrity(t, [list: cols.get(0), cols.get(1)])

  xs = ensure-numbers(t.column(cols.get(0)))
  ys = ensure-numbers(t.column(cols.get(1)))

  xMin = if (num-round(Math.min(xs)) == num-round(Math.max(xs))):
    num-round(Math.min(xs)) - 5
  else: num-round(Math.min(xs))
  end
  xMax = if (num-round(Math.min(xs)) == num-round(Math.max(xs))):
    num-round(Math.min(xs)) + 5
  else: num-round(Math.max(xs))
  end

  yMin = if (num-round(Math.min(ys)) == num-round(Math.max(ys))):
    num-round(Math.min(ys)) - 5
  else: num-round(Math.min(ys))
  end
  yMax = if (num-round(Math.min(ys)) == num-round(Math.max(ys))):
    num-round(Math.min(ys)) + 5
  else: num-round(Math.max(ys))
  end

  render-chart(from-list.line-plot(xs, ys)).width(600).height(400)
    .x-axis(cols.get(0))
    .y-axis(cols.get(1))
    .x-min(xMin)
    .x-max(xMax)
    .y-min(yMin)
    .y-max(yMax)
    .display()
end

word-frequency :: String -> Table<{ word :: String, count :: Number, characters :: Number }>
fun word-frequency(txt) block:

  fun isAsciiLetter(cp :: Number):
    ((cp > 64) and (cp < 91)) or ((cp > 96) and (cp < 123))
  end

  fun lettersOnly(word :: String):
    string-from-code-points(
      string-explode(word)
        .map(string-to-code-point)
        .filter(isAsciiLetter))
  end

  ascii-words = string-split-all(string-to-upper(txt), " ")
    .map(lettersOnly)
    .filter(lam(str): str <> "" end)
    .sort()

  unique-counts = L.foldl(
    lam(base, val) block:
      {labels; counts} = base
      if labels.member(val):
        {labels; counts.set(0, counts.get(0) + 1)}
      else:
        {link(val, labels); link(1, counts)}
      end
    end,
    {[list:]; [list:]},
    ascii-words
    )

  t = T.table-from-column("word", unique-counts.{0})
    .add-column("count", unique-counts.{1})
  t.build-column("characters", lam(r): string-length(r["word"]) end)
    .order-by("count", false)
end

word-cloud-font-size :: (times :: Number, lo :: Number, hi :: Number) -> Number
fun word-cloud-font-size(times, lo, hi):
  if hi <= lo:
    num-round((WORD-CLOUD-MIN-FONT + WORD-CLOUD-MAX-FONT) / 2)
  else:
    share = num-sqrt((times - lo) / (hi - lo))
    num-exact(num-round(WORD-CLOUD-MIN-FONT + ((WORD-CLOUD-MAX-FONT - WORD-CLOUD-MIN-FONT) * share)))
  end
end

word-cloud-layout :: List<{String; Number; Number}> -> List<{String; Number; Number; Number; Number}>
fun word-cloud-layout(items):
  cx = WORD-CLOUD-WIDTH / 2
  cy = WORD-CLOUD-HEIGHT / 2
  stretch = WORD-CLOUD-WIDTH / WORD-CLOUD-HEIGHT
  growth = 2
  arc = 8

  fun fits-on-canvas(x, y, w, h):
    ((x - (w / 2)) >= 0) and ((x + (w / 2)) <= WORD-CLOUD-WIDTH)
      and ((y - (h / 2)) >= 0) and ((y + (h / 2)) <= WORD-CLOUD-HEIGHT)
  end

  fun overlaps(placed :: List<{String; Number; Number; Number; Number}>, x :: Number, y :: Number, w :: Number, h :: Number) -> Boolean:
    placed.any(lam(p):
      ((num-abs(x - p.{1}) * 2) < (w + p.{3} + WORD-CLOUD-PADDING))
        and ((num-abs(y - p.{2}) * 2) < (h + p.{4} + WORD-CLOUD-PADDING))
    end)
  end

  fun find-spot(angle :: Number, steps-left :: Number, w :: Number, h :: Number, placed :: List<{String; Number; Number; Number; Number}>) -> Option<{Number; Number}>:
    if steps-left <= 0:
      none
    else:
      r = growth * angle
      x = num-exact(num-round(cx + (stretch * r * num-cos(angle))))
      y = num-exact(num-round(cy + (r * num-sin(angle))))
      if fits-on-canvas(x, y, w, h) and not(overlaps(placed, x, y, w, h)):
        some({x; y})
      else:
        find-spot(angle + (arc / num-max(r, arc)), steps-left - 1, w, h, placed)
      end
    end
  end

  newest-first = for fold(placed from [list:], item from items):
    cases (Option) find-spot(~0, WORD-CLOUD-MAX-STEPS, item.{1}, item.{2}, placed):
      | none => placed
      | some(spot) => link({item.{0}; spot.{0}; spot.{1}; item.{1}; item.{2}}, placed)
    end
  end
  newest-first.reverse()
end

word-cloud :: String -> Image
fun word-cloud(txt) block:
  freq = word-frequency(txt)
  when freq.length() == 0:
    raise(Err.message-exception("word-cloud needs some words to work with, but this text has no letters in it."))
  end

  by-count = freq.all-rows().sort-by(
    lam(a, b): (a["count"] > b["count"]) or ((a["count"] == b["count"]) and (a["word"] < b["word"])) end,
    lam(a, b): a["word"] == b["word"] end)
  top = by-count.take(num-min(by-count.length(), WORD-CLOUD-MAX-WORDS))
  counts = top.map(lam(r): r["count"] end)
  lo = counts.foldl(num-min, counts.first)
  hi = counts.foldl(num-max, counts.first)

  fun style-of(r, i):
    wanted = word-cloud-font-size(r["count"], lo, hi)
    width = image-width(text(r["word"], wanted, "black"))
    room = WORD-CLOUD-WIDTH * 0.9
    size = if width <= room: wanted else: num-max(1, num-exact(num-floor((wanted * room) / width))) end
    {r["word"]; size; COLORS.get(num-modulo(i, COLORS.length()))}
  end
  styles = L.map2(style-of, top, L.range(0, top.length()))

  items = styles.map(lam(st):
      img = text(st.{0}, st.{1}, st.{2})
      {st.{0}; image-width(img); image-height(img)}
    end)

  for fold(scene from rectangle(WORD-CLOUD-WIDTH, WORD-CLOUD-HEIGHT, "solid", "white"),
      spot from word-cloud-layout(items)):
    st = styles.filter(lam(s): s.{0} == spot.{0} end).first
    place-image(text(st.{0}, st.{1}, st.{2}), spot.{1}, spot.{2}, scene)
  end
end

fun draw-shape<R>(r :: Row<{ name :: String, color :: String, corners :: Number | R }>) -> Image:
  if r["name"] == "ellipse": ellipse(50, 100, "solid", r["color"])
  else if r["name"] == "circle": circle(50, "solid", r["color"])
  else: regular-polygon(30, r["corners"], "solid", r["color"])
  end
end

fun live-display<R>(tbl :: Table<{ | R }>, visualize :: (Table<{ | R }> -> Image)) -> Image block:
  r = reactor:
    init: tbl,
    to-draw: visualize
  end
  r.interact()
  visualize(tbl)
end

fun live-survey<R>(tbl :: Table<{ | R }>, visualize :: (Table<{ | R }> -> Image)) -> Image block:
  live-display(tbl, visualize)
end

fun q1<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  values = ensure-numbers(t.get-column(col)).sort()
  first-half = values.split-at(num-floor(values.length() / 2)).prefix
  Stats.median(first-half)
end

fun q3<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  values = ensure-numbers(t.get-column(col)).sort()
  second-half = values.split-at(num-ceiling(values.length() / 2)).suffix
  Stats.median(second-half)
end

fun compute-outliers<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Table<{ is-outlier :: String, [C] :: Number | R }> block:
  check-integrity(t, [list: col])
  lower-boundary = q1(t, col) - (1.5 * (q3(t, col) - q1(t, col)))
  upper-boundary = q3(t, col) + (1.5 * (q3(t, col) - q1(t, col)))
  t.build-column("is-outlier",
    (lam(r):
        ask:
          | (r[col] < lower-boundary) then: "low"
          | (r[col] > upper-boundary) then: "high"
          | otherwise: "no"
        end
      end))
end

fun outliers<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Table<{ [C] :: Number | R }> block:
  check-integrity(t, [list: col])
  lower-boundary = q1(t, col) - (1.5 * (q3(t, col) - q1(t, col)))
  upper-boundary = q3(t, col) + (1.5 * (q3(t, col) - q1(t, col)))
  t.filter(lam(r): (r[col] < lower-boundary) or (r[col] > upper-boundary) end)
end

fun remove-outliers<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Table<{ [C] :: Number | R }> block:
  check-integrity(t, [list: col])
  lower-boundary = q1(t, col) - (1.5 * (q3(t, col) - q1(t, col)))
  upper-boundary = q3(t, col) + (1.5 * (q3(t, col) - q1(t, col)))
  t.filter(lam(r): (r[col] >= lower-boundary) and (r[col] <= upper-boundary) end)
end

fun row-id<R>(t :: Table<{ | R }>, id :: Any) -> Row<{ | R }>:
  id-col = t.column-names().get(0)
  matching-rows = t.filter(lam(r): r.get(id-col) == some(id) end)
  if (matching-rows.length() > 1):
    raise(Err.message-exception("The identifier column should contain unique IDs, but this ID matched more than one row"))
  else if (matching-rows.length() == 0) :
    raise(Err.message-exception("No rows have this ID in their identifier column (did you check spelling and capitalization?"))
  else: matching-rows.row-n(0)
  end
end

fun split-and-reduce<CS, CR, V, Out, R>(
  t :: Table<{ [CS] :: Any, [CR] :: V | R }>,
  col-to-split :: CS,
  col-to-reduce :: CR,
  reducer :: (Table<{ [CS] :: Any, [CR] :: V | R }>, CR -> Out)
  ) -> AnyTable block:
  fun wrapped-reducer(r :: Row<{ value :: Any, subtable :: Table<{ [CS] :: Any, [CR] :: V | R }> }>) -> Out:
    cases(Eth.Either) run-task(lam():
            reducer(r["subtable"], col-to-reduce)
          end):
      | left(v) => v
      | right(v) =>
        base = "An error occurred when trying to use your reducer on one of your subtables: "
        if Err.is-arity-mismatch(exn-unwrap(v)):
          raise(Err.message-exception(base + "Are you sure it consumes *only* a valid Table and column name?)"))
        else:
          raise(Err.message-exception(base + to-string(exn-unwrap(v))))
        end
    end
  end
  group(t, col-to-split)
    .build-column("result", wrapped-reducer)
    .drop("subtable")
end

fun first-n-rows<R>(t :: Table<{ | R }>, n :: Number) -> Table<{ | R }>:
  var idx = 0
  t.filter(lam(_) block:
    keep = idx < n
    idx := idx + 1
    keep
  end)
end

fun last-n-rows<R>(t :: Table<{ | R }>, n :: Number) -> Table<{ | R }>:
  start-idx = t.length() - n
  var idx = 0
  t.filter(lam(_) block:
    keep = idx >= start-idx
    idx := idx + 1
    keep
  end)
end

fun group<C, V, R>(tab :: Table<{ [C] :: V | R }>, col :: C) -> Table<{ value :: V, subtable :: Table<{ [C] :: V | R }> }>:
  values = Sets.list-to-list-set(tab.get-column(col)).to-list()
  init-tab :: Table<{ value :: V, subtable :: Table<{ [C] :: V | R }> }> = table: value :: V, subtable :: Table<{ [C] :: V | R }> end
  for fold(shadow grouped from init-tab, v from values):
    grouped.stack(table: value :: V, subtable :: Table<{ [C] :: V | R }>
        row: v, tab.filter(lam(r): r[col] == v end)
      end)
  end
end

fun count-values<C, V, R>(tab :: Table<{ [C] :: V | R }>, col :: C) -> Table<{ value :: V, frequency :: Number }>:
  g = group(tab, col).build-column("frequency", {(r): r["subtable"].length()}).drop("subtable")
  if is-boolean(g.column("value").get(0)): g
  else: T.sort-by-col(g, "value", true)
  end
end

fun count<C, V, R>(tab :: Table<{ [C] :: V | R }>, col :: C) -> Table<{ [C] :: V, frequency :: Number }>:
  count-values(tab, col).rename-column("value", col)
end

fun group-and-subgroup<C1, C2, V1, V2, R>(t :: Table<{ [C1] :: V1, [C2] :: V2 | R }>, col :: C1, subcol :: C2) -> Table<{ group :: V1, subtable :: Table<{ [C1] :: V1, [C2] :: V2 | R }>, "data" :: List<Number> }> block:
  subgroups = Sets.list-to-set(t.get-column(subcol).map(lam(x) -> Any: x end))
  tab = group(t, col)
    .rename-column("value", "group")
    .build-column(
    "data",
    lam(r) -> List<Number> block:
      any-segments :: AnyTable = count-values(r["subtable"], subcol)
      missing = subgroups.difference(Sets.list-to-set(any-segments.get-column("value")))
      filled = missing.fold(
        lam(acc-tab :: AnyTable, subgroup :: Any) -> AnyTable:
          acc-tab.add-row([T.raw-row: {"value"; subgroup}, {"frequency"; 0}])
        end,
        any-segments)
      ensure-numbers(
        filled
          .build-column("sortable", lam(shadow r :: AnyRow): to-repr(r["value"]) end)
          .order-by("sortable", true)
          .get-column("frequency"))
    end)
  T.sort-by-col(tab, "group", true)
end

fun pivot-row<R>(r :: Row<{ | R }>) -> AnyTable block:
  any-r :: AnyRow = r
  fun get-val(col :: String) -> Any: any-r[col] end
  columns = r.get-column-names()
  values = columns.map(get-val)
  [T.table-from-columns:
    {"labels"; columns},
    {"values"; values}
  ]
end

fun transpose(t :: AnyTable) -> AnyTable block:
  cols = t.column-names()
  row-names = cols.drop(1)
  first-col = cols.get(0)
  var new_t :: AnyTable = T.table-from-column(first-col, row-names)

  split = split-at(1, t.all-columns())
  new-cols = split.prefix.get(0).map(to-string)
  old-rows = split.suffix

  map_n(lam(n, col) block:
      new_t := new_t.add-column(col, map_n(lam(m, v): old-rows.get(m).get(n) end, 0, row-names))
    end,
    0,
    new-cols)
  new_t
end

fun random-rows<R>(t :: Table<{ | R }>, n :: Number) -> Table<{ | R }>:
  fun filter-n(tabl :: Table<{ | R }>, pred :: (Number, Row<{ | R }> -> Boolean)) -> Table<{ | R }>:
    var i = 0
    tabl.filter(lam(x) block:
        result = pred(i, x)
        i := i + 1
        result
      end)
  end

  fun make-sample-selections(shadow n :: Number, u :: Number) -> {Boolean; SD.StringDict<Boolean>} block:
    when n > u:
      raise(Err.message-exception("make-sample-selections: num-samples too large"))
    end
    fun help(num-samples-remaining-to-get :: Number, dict-so-far :: SD.StringDict<Boolean>) -> SD.StringDict<Boolean>:
      if num-samples-remaining-to-get == 0: dict-so-far
      else:
        r = num-random(u)
        k = num-to-string(r)
        if dict-so-far.has-key(k):
          help(num-samples-remaining-to-get, dict-so-far)
        else:
          updated = dict-so-far.set(k, true)
          help(num-samples-remaining-to-get - 1, updated)
        end
      end
    end
    if n < (u / 2):
      {true; help(n, [SD.string-dict:])}
    else:
      {false; help(u - n, [SD.string-dict:])}
    end
  end

  {keep; to-change} = make-sample-selections(n, t.length())
  filter-n(t, lam(index, _):
      k = to-string(index)
      if keep: to-change.has-key(k)
      else: not(to-change.has-key(k))
      end
    end)
end

fun make-random-table(num-rows :: Number) -> Table<{ a :: Number }> block:
  var t = table: a :: Number end
  for each(i from L.range(0, num-rows)):
    t := t.add-row(t.row(num-random(num-rows)))
  end
  t
end

fun row-to-list<R>(r :: Row<{ | R }>) -> List<Any>:
  any-r :: AnyRow = r
  r.get-column-names().map(lam(c): any-r[c] end)
end

fun pop-variance<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  vals = ensure-numbers(t.column(col))
  _mean = Stats.mean(vals)
  sq-diffs = vals.map(lam(v): num-sqr(v - _mean) end)
  Math.sum(sq-diffs) / t.length()
end

fun sample-variance<C, R>(t :: Table<{ [C] :: Number | R }>, col :: C) -> Number block:
  check-integrity(t, [list: col])
  vals = ensure-numbers(t.column(col))
  _mean = Stats.mean(vals)
  sq-diffs = vals.map(lam(v): num-sqr(v - _mean) end)
  Math.sum(sq-diffs) / (t.length() - 1)
end

fun paired-t<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, col1 :: C1, col2 :: C2) -> Number block:
  check-integrity(t, [list: col1, col2])
  vals1 = ensure-numbers(t.column(col1))
  vals2 = ensure-numbers(t.column(col2))
  diffs = L.map2(lam(v1, v2): v2 - v1 end, vals1, vals2)
  mean1 = Stats.mean(vals1)
  mean2 = Stats.mean(vals2)
  sdiff = Stats.stdev-sample(diffs)
  n = t.length()
  (mean1 - mean2) / (sdiff / num-sqrt(n))
end

fun eq-variance-t<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, col1 :: C1, col2 :: C2) -> Number block:
  check-integrity(t, [list: col1, col2])
  mean1 = Stats.mean(ensure-numbers(t.column(col1)))
  mean2 = Stats.mean(ensure-numbers(t.column(col2)))
  var1 = sample-variance(t, col1)
  var2 = sample-variance(t, col2)
  n1 = t.length()
  n2 = t.length()
  (mean1 - mean2) / num-sqrt((var1 / n1) + (var2 / n2))
end

fun uneq-variance-t<C1, C2, R>(t :: Table<{ [C1] :: Number, [C2] :: Number | R }>, col1 :: C1, col2 :: C2) -> Number block:
  check-integrity(t, [list: col1, col2])
  mean1 = Stats.mean(ensure-numbers(t.column(col1)))
  mean2 = Stats.mean(ensure-numbers(t.column(col2)))
  var1 = sample-variance(t, col1)
  var2 = sample-variance(t, col2)
  n1 = t.length()
  n2 = t.length()
  df = n1 + n2 + -2
  dfs-and-sq-vars = (((n1 - 1) * num-sqr(var1)) + ((n2 - 1) * num-sqr(var2)))
  (mean1 - mean2) / ((dfs-and-sq-vars / df) * num-sqrt((1 / n1) + (1 / n2)))
end

fun make-noisy-table(fn :: (Number -> Number), min :: Number, max :: Number, noise-level :: Number) -> AnyTable block:
  samples = L.range-by(min, max, Math.max([list: (max - min) / 500]))
  defined-points = samples.foldr(lam(sample, points):
      cases (Option) F.maybe-get-value(lam(): fn(sample) end):
        | some(y) => link({sample;y}, points)
        | none => points
      end
    end, empty)
  xs = defined-points.map(lam(t): t.{0} end)
  fn_ys = defined-points.map(lam(t): t.{1} end)
  noise = random-normal-distribution(xs.length() + 1)
  ys = map2(lam(x, y): x + ((noise-level * (y - 0.5))) end, fn_ys, noise)
  [T.table-from-columns: {"x"; xs}, {"y"; ys}]
end

fun make-noisy-scatter-chart(fn :: (Number -> Number), min :: Number, max :: Number, noise-level :: Number) -> ChartWindow block:
  xs = L.range-by(min, max, Math.max([list: (max - min) / 500]))
  fn_ys = xs.map(fn)
  noise = random-normal-distribution(xs.length() + 1)
  ys = map2(lam(x, y): x + ((noise-level * (y - 0.5))) end, fn_ys, noise)
  render-chart(from-list.scatter-plot(xs, ys))
end
