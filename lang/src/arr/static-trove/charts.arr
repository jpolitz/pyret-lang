provide *
provide-types *

include prelude
import color as C
import image-structs as IS
import image as I
import valueskeleton as VS
import js-file("charts-vega") as CV

data StackType:
  | absolute
  | relative
  | percent
  | grouped
end

data TrendlineType:
  | no-trendline
  | tl-linear
  | tl-exponential
  | tl-polynomial(degree :: Number)
end

data PointShape:
  | circle-shape
  | regular-polygon-shape(sides :: Number, dent :: Number)
end

data AxisType:
  | at-linear
  | at-power(pow :: Number)
  | at-log(base :: Number)
  | at-symlog(constant :: Number)
end

type PointerTick = {
  label :: String,
  value :: Number
}

type AxisDataRec = {
  axisTop :: Number,
  axisBottom :: Number,
  ticks :: List<PointerTick>
}

type BarRow = {
  label :: String,
  value :: Number,
  image :: Option<I.Image>,
  annotation :: Any,
  intervals :: Any,
  has-error-pair :: Boolean,
  error-pair :: Any
}

type MultiBarRow = {
  label :: String,
  values :: List<Number>,
  has-annotations :: Boolean,
  annotations :: Any,
  has-intervals :: Boolean,
  intervals :: Any,
  has-error-pairs :: Boolean,
  error-pairs :: Any
}

type PieRow = {
  label :: String,
  value :: Number,
  offset :: Number,
  image :: Option<I.Image>
}

type BoxSummary = {
  label :: String,
  max-val :: Number,
  min-val :: Number,
  first-quartile :: Number,
  median :: Number,
  third-quartile :: Number,
  high-whisker :: Number,
  low-whisker :: Number,
  high-outliers :: List<Number>,
  low-outliers :: List<Number>
}

type SamplePoint = {
  x :: Number,
  y :: Number
}

type SeriesConfig = {
  color :: Option<C.Color>,
  colors :: Option<List<C.Color>>,
  pointer-color :: Option<C.Color>,
  interval-color :: Option<C.Color>,
  pointers :: Option<List<PointerTick>>,
  axisdata :: Option<AxisDataRec>,
  legend :: String,
  labels :: Option<List<String>>,
  image-labels :: Option<List<I.Image>>,
  point-size :: Number,
  has-point-size :: Boolean,
  use-image-sizes :: Boolean,
  pointshape-type :: String,
  pointshape-sides :: Number,
  pointshape-dent :: Number,
  pointshape-rotation :: Number,
  trendline-type :: Option<String>,
  trendline-color :: Option<C.Color>,
  trendline-width :: Number,
  trendline-opacity :: Number,
  trendline-degree :: Number,
  dashed-line :: Boolean,
  dashline-style :: List<Number>,
  bin-width :: Option<Number>,
  min-num-bins :: Option<Number>,
  max-num-bins :: Option<Number>,
  horizontal :: Boolean,
  curved :: Boolean,
  linewidth :: Number,
  stick-width :: Number,
  style :: String,
  piehole :: Number,
  start-angle :: Number,
  three-d :: Boolean,
  collapse-threshold :: Number,
  stacking :: StackType,
  show-outliers :: Boolean,
  bandwidth :: Number
}

default-series-cfg :: SeriesConfig = {
  color: none,
  colors: none,
  pointer-color: none,
  interval-color: none,
  pointers: none,
  axisdata: none,
  legend: "",
  labels: none,
  image-labels: none,
  point-size: 7,
  has-point-size: false,
  use-image-sizes: true,
  pointshape-type: "circle",
  pointshape-sides: 5,
  pointshape-dent: 0.5,
  pointshape-rotation: 0,
  trendline-type: none,
  trendline-color: none,
  trendline-width: 3,
  trendline-opacity: 0.3,
  trendline-degree: 3,
  dashed-line: false,
  dashline-style: [list: 2, 2],
  bin-width: none,
  min-num-bins: none,
  max-num-bins: none,
  horizontal: false,
  curved: false,
  linewidth: 2,
  stick-width: 1,
  style: "bars",
  piehole: 0,
  start-angle: 0,
  three-d: false,
  collapse-threshold: 0,
  stacking: grouped,
  show-outliers: true,
  bandwidth: 0.8
}

default-multi-bar-colors :: List<C.Color> = [list:
  C.red, C.blue, C.green, C.orange, C.purple, C.black, C.brown
]

data SeriesPayload:
  | sp-scatter(xs :: List<Number>, ys :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-line(xs :: List<Number>, ys :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-func(fn :: (Number -> Number))
  | sp-interval(xs :: List<Number>, ys :: List<Number>, deltas :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-bar(rows :: List<BarRow>)
  | sp-multi-bar(rows :: List<MultiBarRow>, legends :: List<String>)
  | sp-pie(rows :: List<PieRow>)
  | sp-hist(lbls :: List<String>, vals :: List<Number>, imgs :: Option<List<I.Image>>)
  | sp-box(cats :: List<String>, samples :: List<List<Number>>)
  | sp-cat-dot(cats :: List<String>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-num-dot(vals :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
end

fun is-single-payload(p :: SeriesPayload) -> Boolean:
  cases(SeriesPayload) p:
    | sp-scatter(_, _, _, _) => false
    | sp-line(_, _, _, _) => false
    | sp-func(_) => false
    | sp-interval(_, _, _, _, _) => false
    | else => true
  end
end

fun num-same(a :: Number, b :: Number) -> Boolean:
  not(a < b) and not(b < a)
end

fun sort-nums-asc(ns :: List<Number>) -> List<Number>:
  ns.sort-by(
    lam(a :: Number, b :: Number) -> Boolean: a < b end,
    lam(a :: Number, b :: Number) -> Boolean: num-same(a, b) end
  )
end

fun median-sorted(sorted :: List<Number>) -> Number:
  n = sorted.length()
  if n == 0:
    0
  else if num-modulo(n, 2) == 1:
    sorted.get((n - 1) / 2)
  else:
    mid = n / 2
    (sorted.get(mid - 1) + sorted.get(mid)) / 2
  end
end

fun compute-box-summary(label :: String, lst :: List<Number>) -> BoxSummary:
  sorted = sort-nums-asc(lst)
  n = sorted.length()
  med = median-sorted(sorted)
  {q1; q3} = if num-modulo(n, 2) == 0:
    sp = sorted.split-at(n / 2)
    {median-sorted(sp.prefix); median-sorted(sp.suffix)}
  else:
    sp = sorted.split-at((n - 1) / 2)
    {median-sorted(sp.prefix); median-sorted(sp.suffix.rest)}
  end
  iqr = q3 - q1
  hi-fence = q3 + (1.5 * iqr)
  lo-fence = q1 - (1.5 * iqr)
  hi-out = sorted.filter(lam(x :: Number) -> Boolean: x > hi-fence end)
  lo-out = sorted.filter(lam(x :: Number) -> Boolean: x < lo-fence end)
  min-v = sorted.get(0)
  max-v = sorted.get(n - 1)
  lo-w = sorted.get(lo-out.length())
  hi-w = sorted.get((n - hi-out.length()) - 1)
  {
    label: label,
    max-val: max-v,
    min-val: min-v,
    first-quartile: q1,
    median: med,
    third-quartile: q3,
    high-whisker: hi-w,
    low-whisker: lo-w,
    high-outliers: hi-out,
    low-outliers: lo-out
  }
end

fun sci-base10(n :: Number) -> { Number; Number }:
  if num-same(n, 0):
    {0; 0}
  else:
    pw = num-floor(num-log(num-abs(n)) / num-log(10))
    coeff = n / num-expt(10, pw)
    {coeff; pw}
  end
end

fun distinct-ticks(ts :: List<PointerTick>) -> List<PointerTick>:
  for fold(acc :: List<PointerTick> from empty, t :: PointerTick from ts):
    exists = acc.any(lam(prev :: PointerTick) -> Boolean:
      num-same(prev.value, t.value) and (prev.label == t.label)
    end)
    if exists: acc else: link(t, acc) end
  end.reverse()
end

fun range-by-num(start :: Number, stop :: Number, step :: Number) -> List<Number>:
  fun loop-pos(cur :: Number, acc :: List<Number>) -> List<Number>:
    if cur >= stop:
      acc.reverse()
    else:
      loop-pos(cur + step, link(cur, acc))
    end
  end
  fun loop-neg(cur :: Number, acc :: List<Number>) -> List<Number>:
    if cur <= stop:
      acc.reverse()
    else:
      loop-neg(cur + step, link(cur, acc))
    end
  end
  if step > 0:
    loop-pos(start, empty)
  else if step < 0:
    loop-neg(start, empty)
  else:
    empty
  end
end

fun compute-axis-data(pos-h :: Number, neg-h :: Number) -> AxisDataRec:
  step-types = [list: 0, 0.2, 0.25, 0.5, 1, 2]
  {pos-c; pos-e} = sci-base10(pos-h)
  {neg-c; neg-e} = sci-base10(neg-h)
  pos-matches = step-types.filter(lam(s :: Number) -> Boolean: s >= num-abs(pos-c / 9) end)
  neg-matches = step-types.filter(lam(s :: Number) -> Boolean: s >= num-abs(neg-c / 9) end)
  pos-s0 = cases(List<Number>) pos-matches: | empty => 2 | link(h, _) => h end
  neg-s0 = cases(List<Number>) neg-matches: | empty => 2 | link(h, _) => h end
  pos-step = pos-s0 * num-expt(10, pos-e)
  neg-step = neg-s0 * num-expt(10, neg-e)
  step = num-max(pos-step, neg-step)
  if step <= 0:
    {
      axisTop: 1,
      axisBottom: 0,
      ticks: [list: { label: "0", value: 0 }, { label: "1", value: 1 }]
    }
  else:
    {step-c; step-e} = sci-base10(step)
    name-tick = lam(n :: Number) -> PointerTick:
      lbl = if (num-abs(step-c - 2.5) < 0.000001) and (step-e <= 0):
        num-to-string-digits(n, 2 - step-e)
      else if step-e < 0:
        num-to-string-digits(n, 1 - step-e)
      else:
        num-to-string(n)
      end
      { label: lbl, value: n }
    end
    axis-top = num-max(0, step * num-ceiling(pos-h / step))
    axis-bot = num-min(0, step * num-floor(neg-h / step))
    pos-ticks = range-by-num(0, axis-top + (step / 2), step).map(name-tick)
    neg-ticks = range-by-num(0, axis-bot - (step / 2), 0 - step).map(name-tick)
    {
      axisTop: axis-top,
      axisBottom: axis-bot,
      ticks: distinct-ticks(pos-ticks.append(neg-ticks))
    }
  end
end

fun prep-single-bar-axis(vals :: List<Number>) -> AxisDataRec:
  pos-h = for fold(acc :: Number from 0, v :: Number from vals): num-max(acc, v) end
  neg-h = for fold(acc :: Number from 0, v :: Number from vals): num-min(acc, v) end
  compute-axis-data(pos-h, neg-h)
end

fun sum-nums(ns :: List<Number>) -> Number:
  for fold(acc :: Number from 0, x :: Number from ns): acc + x end
end

fun prep-multi-bar-axis(st :: StackType, groups :: List<List<Number>>) -> AxisDataRec:
  cases(StackType) st:
    | grouped =>
      pos-gs = for map(g :: List<Number> from groups):
        cases(List<Number>) g:
          | empty => 0
          | link(hd, _) => for fold(acc :: Number from hd, x :: Number from g): num-max(acc, x) end
        end
      end
      neg-gs = for map(g :: List<Number> from groups):
        cases(List<Number>) g:
          | empty => 0
          | link(hd, _) => for fold(acc :: Number from hd, x :: Number from g): num-min(acc, x) end
        end
      end
      pos-h = for fold(acc :: Number from 0, v :: Number from pos-gs): num-max(acc, v) end
      neg-h = for fold(acc :: Number from 0, v :: Number from neg-gs): num-min(acc, v) end
      compute-axis-data(pos-h, neg-h)
    | absolute =>
      pos-sums = groups.map(lam(g :: List<Number>) -> Number:
        sum-nums(g.filter(lam(e :: Number) -> Boolean: e >= 0 end))
      end)
      neg-sums = groups.map(lam(g :: List<Number>) -> Number:
        sum-nums(g.filter(lam(e :: Number) -> Boolean: e <= 0 end))
      end)
      pos-h = for fold(acc :: Number from 0, v :: Number from pos-sums): num-max(acc, v) end
      neg-h = for fold(acc :: Number from 0, v :: Number from neg-sums): num-min(acc, v) end
      compute-axis-data(pos-h, neg-h)
    | percent =>
      has-pos = groups.any(lam(g :: List<Number>) -> Boolean: g.any(lam(e :: Number) -> Boolean: e > 0 end) end)
      has-neg = groups.any(lam(g :: List<Number>) -> Boolean: g.any(lam(e :: Number) -> Boolean: e < 0 end) end)
      {ph; nh} = if has-pos and has-neg:
        {1; -1}
      else if has-pos:
        {1; 0}
      else if has-neg:
        {0; -1}
      else:
        {1; -1}
      end
      ad = compute-axis-data(ph, nh)
      ad.{
        ticks: ad.ticks.map(lam(t :: PointerTick) -> PointerTick:
          { label: num-to-string(t.value * 100) + "%", value: t.value }
        end)
      }
    | relative =>
      has-pos = groups.any(lam(g :: List<Number>) -> Boolean: g.any(lam(e :: Number) -> Boolean: e > 0 end) end)
      has-neg = groups.any(lam(g :: List<Number>) -> Boolean: g.any(lam(e :: Number) -> Boolean: e < 0 end) end)
      {ph; nh} = if has-pos and has-neg:
        {1; -1}
      else if has-pos:
        {1; 0}
      else if has-neg:
        {0; -1}
      else:
        {1; -1}
      end
      compute-axis-data(ph, nh)
  end
end

fun stack-type-wire(st :: StackType) -> String:
  cases(StackType) st:
    | grouped => "none"
    | absolute => "absolute"
    | relative => "relative"
    | percent => "percent"
  end
end

fun update-payload-labels(p :: SeriesPayload, ls :: List<String>) -> SeriesPayload:
  cases(SeriesPayload) p:
    | sp-scatter(xs, ys, _, imgs) =>
      if xs.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-scatter(xs, ys, ls, imgs)
      end
    | sp-line(xs, ys, _, imgs) =>
      if xs.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-line(xs, ys, ls, imgs)
      end
    | sp-interval(xs, ys, ds, _, imgs) =>
      if xs.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-interval(xs, ys, ds, ls, imgs)
      end
    | sp-hist(_, vals, imgs) =>
      if vals.length() <> ls.length():
        raise("histogram: xs and labels should have the same length")
      else:
        sp-hist(ls, vals, imgs)
      end
    | sp-box(_, samples) =>
      if samples.length() <> ls.length():
        raise("labeled-box-plot: labels and values should have the same length")
      else if ls.length() == 0:
        raise("labeled-box-plot: expect at least one box")
      else:
        sp-box(ls, samples)
      end
    | sp-num-dot(vals, _, imgs) =>
      if vals.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-num-dot(vals, ls, imgs)
      end
    | sp-cat-dot(cats, _, imgs) =>
      if cats.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-cat-dot(cats, ls, imgs)
      end
    | else => p
  end
end

fun update-payload-images(p :: SeriesPayload, imgs :: List<I.Image>) -> SeriesPayload:
  cases(SeriesPayload) p:
    | sp-scatter(xs, ys, ls, _) =>
      if xs.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-scatter(xs, ys, ls, some(imgs))
      end
    | sp-line(xs, ys, ls, _) =>
      if xs.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-line(xs, ys, ls, some(imgs))
      end
    | sp-interval(xs, ys, ds, ls, _) =>
      if xs.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-interval(xs, ys, ds, ls, some(imgs))
      end
    | sp-hist(ls, vals, _) =>
      if vals.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-hist(ls, vals, some(imgs))
      end
    | sp-num-dot(vals, ls, _) =>
      if vals.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-num-dot(vals, ls, some(imgs))
      end
    | sp-cat-dot(cats, ls, _) =>
      if cats.length() <> imgs.length():
        raise("plot: xs and images should have the same length")
      else:
        sp-cat-dot(cats, ls, some(imgs))
      end
    | sp-bar(rows) =>
      if rows.length() <> imgs.length():
        raise("bar-chart: labels and values should have the same length")
      else:
        sp-bar(map2(lam(r :: BarRow, im :: I.Image) -> BarRow: r.{ image: some(im) } end, rows, imgs))
      end
    | sp-pie(rows) =>
      if rows.length() <> imgs.length():
        raise("pie-chart: labels and values should have the same length")
      else:
        sp-pie(map2(lam(r :: PieRow, im :: I.Image) -> PieRow: r.{ image: some(im) } end, rows, imgs))
      end
    | else => p
  end
end

data DataSeries:
  | data-series(payload :: SeriesPayload, cfg :: SeriesConfig)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str("<DataSeries>")
  end,
  method color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ color: some(c) })
    end
  end,
  method pointer-color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ pointer-color: some(c) })
    end
  end,
  method interval-color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ interval-color: some(c) })
    end
  end,
  method colors(self, cs :: List<C.Color>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        next-cs = cases(List<C.Color>) cs:
          | empty => none
          | link(_, _) => some(cs)
        end
        data-series(p, cfg.{ colors: next-cs })
    end
  end,
  method legend(self, s :: String) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ legend: s })
    end
  end,
  method labels(self, ls :: List<String>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        next-p = update-payload-labels(p, ls)
        next-cfg = cases(SeriesPayload) p:
          | sp-line(_, _, _, _) =>
            if cfg.has-point-size:
              cfg.{ labels: some(ls) }
            else:
              cfg.{ labels: some(ls), point-size: 7, has-point-size: true }
            end
          | else => cfg.{ labels: some(ls) }
        end
        data-series(next-p, next-cfg)
    end
  end,
  method image-labels(self, imgs :: List<I.Image>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        data-series(update-payload-images(p, imgs), cfg.{ image-labels: some(imgs) })
    end
  end,
  method point-size(self, sz :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        is-scatter = cases(SeriesPayload) p:
          | sp-scatter(_, _, _, _) => true
          | else => false
        end
        if is-scatter and (sz <= 0):
          raise("point-size: Point Size must be positive")
        else if sz < 0:
          raise("point-size: Point Size must be non-negative")
        else:
          data-series(p, cfg.{ point-size: sz, has-point-size: true })
        end
    end
  end,
  method use-image-sizes(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ use-image-sizes: flag })
    end
  end,
  method point-shape(self, ps :: PointShape) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(PointShape) ps:
          | circle-shape =>
            data-series(p, cfg.{ pointshape-type: "circle" })
          | regular-polygon-shape(sides, dent) =>
            if (sides < 0) or not(num-is-integer(sides)):
              raise("regular-polygon-shape: number of sides must be non-negative")
            else if (dent < 0) or (dent > 1):
              raise("regular-polygon-shape: dent must be between 0 and 1")
            else:
              data-series(p, cfg.{ pointshape-type: "polygon", pointshape-sides: sides, pointshape-dent: dent })
            end
        end
    end
  end,
  method trendline-type(self, tt :: TrendlineType) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(TrendlineType) tt:
          | no-trendline => data-series(p, cfg.{ trendline-type: none })
          | tl-linear => data-series(p, cfg.{ trendline-type: some("poly"), trendline-degree: 1 })
          | tl-exponential => data-series(p, cfg.{ trendline-type: some("exp") })
          | tl-polynomial(deg) =>
            if (deg < 0) or not(num-is-integer(deg)):
              raise("degree: degree must be non-negative")
            else:
              data-series(p, cfg.{ trendline-type: some("poly"), trendline-degree: deg })
            end
        end
    end
  end,
  method trendline-color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ trendline-color: some(c) })
    end
  end,
  method trendline-width(self, lw :: Number) -> DataSeries:
    if lw < 0:
      raise("trendline-width: Trendline Width must be non-negative")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ trendline-width: lw })
      end
    end
  end,
  method trendline-opacity(self, op :: Number) -> DataSeries:
    if (op < 0) or (op > 1):
      raise("Trendline opacity: Value must be between 0 and 1")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ trendline-opacity: op })
      end
    end
  end,
  method dashed-line(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ dashed-line: flag })
    end
  end,
  method dashline-style(self, st :: List<Number>) -> DataSeries:
    bad = st.any(lam(n :: Number) -> Boolean: (n < 0) or not(num-is-integer(n)) end)
    if bad:
      raise("Dashed Line Style: Values must be non-negative")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ dashed-line: true, dashline-style: st })
      end
    end
  end,
  method bin-width(self, bw :: Number) -> DataSeries:
    if bw <= 0:
      raise("bin-width: must be positive")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ bin-width: some(bw) })
      end
    end
  end,
  method num-bins(self, nb :: Number) -> DataSeries:
    if (nb <= 0) or not(num-is-integer(nb)):
      raise("num-bins: must be a positive integer")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ min-num-bins: some(nb), max-num-bins: some(nb) })
      end
    end
  end,
  method min-num-bins(self, nb :: Number) -> DataSeries:
    if (nb <= 0) or not(num-is-integer(nb)):
      raise("min-num-bins: must be a positive integer")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ min-num-bins: some(nb) })
      end
    end
  end,
  method max-num-bins(self, nb :: Number) -> DataSeries:
    if (nb <= 0) or not(num-is-integer(nb)):
      raise("max-num-bins: must be a positive integer")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ max-num-bins: some(nb) })
      end
    end
  end,
  method horizontal(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ horizontal: flag })
    end
  end,
  method curved(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ curved: flag })
    end
  end,
  method linewidth(self, lw :: Number) -> DataSeries:
    if lw < 0:
      raise("line-width: Line Width must be non-negative")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ linewidth: lw })
      end
    end
  end,
  method lineWidth(self, lw :: Number) -> DataSeries:
    self.linewidth(lw)
  end,
  method style(self, s :: String) -> DataSeries:
    if not((s == "sticks") or (s == "bars") or (s == "boxes")):
      raise("style: must be either sticks, bars, or boxes")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ style: s })
      end
    end
  end,
  method explode(self, offsets :: List<Number>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-pie(rows) =>
            if rows.length() <> offsets.length():
              raise("exploding-pie-chart: labels and offsets should have the same length")
            else if offsets.any(lam(o :: Number) -> Boolean: (o < 0) or (o > 1) end):
              raise("exploding-pie-chart: offset must be between 0 and 1")
            else:
              next-rows = map2(lam(r :: PieRow, o :: Number) -> PieRow: r.{ offset: o } end, rows, offsets)
              data-series(sp-pie(next-rows), cfg)
            end
          | else => self
        end
    end
  end,
  method piehole(self, ph :: Number) -> DataSeries:
    if (ph < 0) or (ph > 1):
      raise("piehole: Value must be between 0 and 1")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ piehole: ph })
      end
    end
  end,
  method rotate(self, ang :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ start-angle: ang })
    end
  end,
  method threeD(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ three-d: flag })
    end
  end,
  method collapse-threshold(self, th :: Number) -> DataSeries:
    if (th < 0) or (th > 1):
      raise("collapse-threshold: Threshold must be between 0 and 1")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ collapse-threshold: th })
      end
    end
  end,
  method stacking-type(self, st :: StackType) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        next-ad = cases(SeriesPayload) p:
          | sp-multi-bar(rows, _) =>
            some(prep-multi-bar-axis(st, rows.map(lam(r :: MultiBarRow) -> List<Number>: r.values end)))
          | else => cfg.axisdata
        end
        data-series(p, cfg.{ stacking: st, axisdata: next-ad })
    end
  end,
  method show-outliers(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ show-outliers: flag })
    end
  end,
  method bandwidth(self, bw :: Number) -> DataSeries:
    if (bw <= 0) or (bw > 1):
      raise("bandwidth: must be greater than zero and at most 1, given " + num-to-string(bw))
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ bandwidth: bw })
      end
    end
  end,
  method sort-by(self, cmp :: (Number, Number -> Boolean), eq :: (Number, Number -> Boolean)) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            sorted = rows.sort-by(
              lam(a :: BarRow, b :: BarRow) -> Boolean: cmp(a.value, b.value) end,
              lam(a :: BarRow, b :: BarRow) -> Boolean: eq(a.value, b.value) end
            )
            data-series(sp-bar(sorted), cfg)
          | sp-multi-bar(rows, legs) =>
            sorted = rows.sort-by(
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: cmp(sum-nums(a.values), sum-nums(b.values)) end,
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: eq(sum-nums(a.values), sum-nums(b.values)) end
            )
            data-series(sp-multi-bar(sorted, legs), cfg)
          | sp-pie(rows) =>
            sorted = rows.sort-by(
              lam(a :: PieRow, b :: PieRow) -> Boolean: cmp(a.value, b.value) end,
              lam(a :: PieRow, b :: PieRow) -> Boolean: eq(a.value, b.value) end
            )
            data-series(sp-pie(sorted), cfg)
          | else => self
        end
    end
  end,
  method sort(self) -> DataSeries:
    self.sort-by(
      lam(a :: Number, b :: Number) -> Boolean: a < b end,
      lam(a :: Number, b :: Number) -> Boolean: num-same(a, b) end
    )
  end,
  method sort-by-data(
    self,
    scorer :: (List<Number> -> Number),
    cmp :: (Number, Number -> Boolean),
    eq :: (Number, Number -> Boolean)
  ) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-multi-bar(rows, legs) =>
            sorted = rows.sort-by(
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: cmp(scorer(a.values), scorer(b.values)) end,
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: eq(scorer(a.values), scorer(b.values)) end
            )
            data-series(sp-multi-bar(sorted, legs), cfg)
          | sp-bar(rows) =>
            sorted = rows.sort-by(
              lam(a :: BarRow, b :: BarRow) -> Boolean: cmp(scorer([list: a.value]), scorer([list: b.value])) end,
              lam(a :: BarRow, b :: BarRow) -> Boolean: eq(scorer([list: a.value]), scorer([list: b.value])) end
            )
            data-series(sp-bar(sorted), cfg)
          | else => self
        end
    end
  end,
  method sort-by-label(self, cmp :: (String, String -> Boolean), eq :: (String, String -> Boolean)) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            sorted = rows.sort-by(
              lam(a :: BarRow, b :: BarRow) -> Boolean: cmp(a.label, b.label) end,
              lam(a :: BarRow, b :: BarRow) -> Boolean: eq(a.label, b.label) end
            )
            data-series(sp-bar(sorted), cfg)
          | sp-multi-bar(rows, legs) =>
            sorted = rows.sort-by(
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: cmp(a.label, b.label) end,
              lam(a :: MultiBarRow, b :: MultiBarRow) -> Boolean: eq(a.label, b.label) end
            )
            data-series(sp-multi-bar(sorted, legs), cfg)
          | sp-pie(rows) =>
            sorted = rows.sort-by(
              lam(a :: PieRow, b :: PieRow) -> Boolean: cmp(a.label, b.label) end,
              lam(a :: PieRow, b :: PieRow) -> Boolean: eq(a.label, b.label) end
            )
            data-series(sp-pie(sorted), cfg)
          | else => self
        end
    end
  end,
  method add-pointers(self, tick-vals :: List<Number>, tick-lbls :: List<String>) -> DataSeries:
    tv-len = tick-vals.length()
    tl-len = tick-lbls.length()
    unique-vals = for fold(acc :: List<Number> from empty, v :: Number from tick-vals):
      if acc.any(lam(u :: Number) -> Boolean: num-same(u, v) end): acc else: link(v, acc) end
    end
    if unique-vals.length() <> tv-len:
      raise("add-pointers: pointers cannot overlap")
    else if tv-len <> tl-len:
      raise("add-pointers: pointers values and names should have the same length")
    else:
      ticks = map2(lam(l :: String, v :: Number) -> PointerTick: { label: l, value: v } end, tick-lbls, tick-vals)
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ pointers: some(distinct-ticks(ticks)) })
      end
    end
  end,
  method make-axis(self, pos-h :: Number, neg-h :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ axisdata: some(compute-axis-data(pos-h, neg-h)) })
    end
  end,
  method format-axis(self, fmt :: (Number -> String)) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(Option<AxisDataRec>) cfg.axisdata:
          | none => raise("Axis properties initialized improperly. Please report as a bug!")
          | some(ad) =>
            next-ticks = ad.ticks.map(lam(t :: PointerTick) -> PointerTick:
              { label: fmt(t.value), value: t.value }
            end)
            data-series(p, cfg.{ axisdata: some(ad.{ ticks: next-ticks }) })
        end
    end
  end,
  method scale(self, scale-fn :: (Number -> Number)) -> DataSeries:
    exact-sf = lam(n :: Number) -> Number: num-exact(scale-fn(n)) end
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            next-rows = rows.map(lam(r :: BarRow) -> BarRow:
              r.{ value: exact-sf(r.value) }
            end)
            next-vals = next-rows.map(lam(r :: BarRow) -> Number: r.value end)
            data-series(sp-bar(next-rows), cfg.{ axisdata: some(prep-single-bar-axis(next-vals)) })
          | sp-multi-bar(rows, legs) =>
            next-rows = rows.map(lam(r :: MultiBarRow) -> MultiBarRow:
              r.{ values: r.values.map(exact-sf) }
            end)
            next-groups = next-rows.map(lam(r :: MultiBarRow) -> List<Number>: r.values end)
            data-series(sp-multi-bar(next-rows, legs), cfg.{ axisdata: some(prep-multi-bar-axis(cfg.stacking, next-groups)) })
          | else => self
        end
    end
  end,
  method annotations(self, anns :: List<Any>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            if anns.length() <> rows.length():
              raise(
                "annotations: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(anns.length())
              )
            else:
              next-rows = map2(lam(r :: BarRow, a :: Any) -> BarRow: r.{ annotation: a } end, rows, anns)
              data-series(sp-bar(next-rows), cfg)
            end
          | sp-multi-bar(rows, legs) =>
            if anns.length() <> rows.length():
              raise(
                "annotations: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(anns.length())
              )
            else:
              next-rows = map2(
                lam(r :: MultiBarRow, a-row :: Any) -> MultiBarRow:
                  r.{ has-annotations: true, annotations: a-row }
                end,
                rows,
                anns
              )
              data-series(sp-multi-bar(next-rows, legs), cfg)
            end
          | else => self
        end
    end
  end,
  method intervals(self, ints :: List<Any>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            if ints.length() <> rows.length():
              raise(
                "intervals: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(ints.length())
              )
            else:
              next-rows = map2(
                lam(r :: BarRow, iv :: Any) -> BarRow:
                  r.{ intervals: iv, has-error-pair: false }
                end,
                rows,
                ints
              )
              data-series(sp-bar(next-rows), cfg.{ axisdata: none })
            end
          | sp-multi-bar(rows, legs) =>
            if ints.length() <> rows.length():
              raise(
                "intervals: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(ints.length())
              )
            else:
              next-rows = map2(
                lam(r :: MultiBarRow, iv-row :: Any) -> MultiBarRow:
                  r.{ has-intervals: true, intervals: iv-row, has-error-pairs: false }
                end,
                rows,
                ints
              )
              data-series(sp-multi-bar(next-rows, legs), cfg.{ axisdata: none })
            end
          | else => self
        end
    end
  end,
  method error-bars(self, errs :: List<Any>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-bar(rows) =>
            if errs.length() <> rows.length():
              raise(
                "error-bars: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(errs.length())
              )
            else:
              next-rows = map2(
                lam(r :: BarRow, ep :: Any) -> BarRow:
                  r.{ has-error-pair: true, error-pair: ep }
                end,
                rows,
                errs
              )
              data-series(sp-bar(next-rows), cfg.{ axisdata: none })
            end
          | sp-multi-bar(rows, legs) =>
            if errs.length() <> rows.length():
              raise(
                "error-bars: input dimensions mismatch. Expected length "
                  + num-to-string(rows.length())
                  + ", received "
                  + num-to-string(errs.length())
              )
            else:
              next-rows = map2(
                lam(r :: MultiBarRow, er-row :: Any) -> MultiBarRow:
                  r.{ has-error-pairs: true, error-pairs: er-row }
                end,
                rows,
                errs
              )
              data-series(sp-multi-bar(next-rows, legs), cfg.{ axisdata: none })
            end
          | else => self
        end
    end
  end
end

type WindowConfig = {
  title :: String,
  x-axis :: String,
  y-axis :: String,
  x-min :: Option<Number>,
  x-max :: Option<Number>,
  y-min :: Option<Number>,
  y-max :: Option<Number>,
  min :: Option<Number>,
  max :: Option<Number>,
  num-bins :: Option<Number>,
  num-samples :: Number,
  width :: Number,
  height :: Number,
  bg-color :: Option<C.Color>,
  border-size :: Number,
  border-color :: Option<C.Color>,
  show-gridlines :: Boolean,
  show-minor-gridlines :: Boolean,
  gridlines-color :: Option<C.Color>,
  gridlines-minspacing :: Option<Number>,
  minor-gridlines-color :: Option<C.Color>,
  minor-gridlines-minspacing :: Number,
  multiple :: Boolean,
  x-axis-type :: AxisType,
  y-axis-type :: AxisType
}

default-window-cfg :: WindowConfig = {
  title: "",
  x-axis: "",
  y-axis: "",
  x-min: none,
  x-max: none,
  y-min: none,
  y-max: none,
  min: none,
  max: none,
  num-bins: none,
  num-samples: 1000,
  width: 800,
  height: 600,
  bg-color: none,
  border-size: 0,
  border-color: none,
  show-gridlines: true,
  show-minor-gridlines: false,
  gridlines-color: none,
  gridlines-minspacing: none,
  minor-gridlines-color: none,
  minor-gridlines-minspacing: 10,
  multiple: false,
  x-axis-type: at-linear,
  y-axis-type: at-linear
}

fun validate-axis-type(at :: AxisType) -> AxisType:
  cases(AxisType) at:
    | at-linear => at
    | at-power(pw) =>
      if pw <= 0:
        raise("Axis scale: power must be positive")
      else:
        at
      end
    | at-log(b) =>
      if b <= 0:
        raise("Axis scale: exponential and logarithmic scales must have positive base")
      else:
        at
      end
    | at-symlog(c) =>
      if c <= 0:
        raise("Axis scale: exponential and logarithmic scales must have positive base")
      else:
        at
      end
  end
end

fun check-window-bounds(wcfg :: WindowConfig) -> Nothing:
  _ = if (wcfg.width <= 0) or (wcfg.height <= 0):
    raise("render: width and height must be positive")
  else:
    nothing
  end
  _ = cases(Option<Number>) wcfg.x-min:
    | some(xlo) =>
      cases(Option<Number>) wcfg.x-max:
        | some(xhi) =>
          if xlo >= xhi:
            raise("render: x-min must be strictly less than x-max")
          else:
            nothing
          end
        | none => nothing
      end
    | none => nothing
  end
  cases(Option<Number>) wcfg.y-min:
    | some(ylo) =>
      cases(Option<Number>) wcfg.y-max:
        | some(yhi) =>
          if ylo >= yhi:
            raise("render: y-min must be strictly less than y-max")
          else:
            nothing
          end
        | none => nothing
      end
    | none => nothing
  end
end

fun check-dot-value-range(x-min :: Option<Number>, x-max :: Option<Number>, vals :: List<Number>) -> Nothing:
  bad-lo = cases(Option<Number>) x-min:
    | none => false
    | some(lo) => vals.any(lam(v :: Number) -> Boolean: v < lo end)
  end
  bad-hi = cases(Option<Number>) x-max:
    | none => false
    | some(hi) => vals.any(lam(v :: Number) -> Boolean: v > hi end)
  end
  if bad-lo or bad-hi:
    raise("render: All values must be between specified x-min and x-max bounds")
  else:
    nothing
  end
end

fun compute-series-x-domain(
  xs :: List<Number>,
  opt-imgs :: Option<List<I.Image>>,
  pt-size :: Number,
  use-img-sz :: Boolean,
  win-w :: Number
) -> Option<{ Number; Number }>:
  cases(List<Number>) xs:
    | empty => none
    | link(first-x, rest-xs) =>
      raw-lo = for fold(acc :: Number from first-x, v :: Number from rest-xs): num-min(acc, v) end
      raw-hi = for fold(acc :: Number from first-x, v :: Number from rest-xs): num-max(acc, v) end
      overhang = cases(Option<List<I.Image>>) opt-imgs:
        | none => pt-size
        | some(ims) =>
          if use-img-sz or (ims.length() == 0):
            pt-size
          else:
            ws = ims.map(I.image-width)
            w0 = ws.get(0)
            w-lo = for fold(a :: Number from w0, x :: Number from ws): num-min(a, x) end
            w-hi = for fold(a :: Number from w0, x :: Number from ws): num-max(a, x) end
            w-hi - w-lo
          end
      end
      span = if num-same(raw-hi, raw-lo): 1 else: raw-hi - raw-lo end
      red-w = num-max(1, win-w - overhang)
      unit-px = red-w / span
      bounds = for fold(acc :: List<Number> from empty, idx :: Number from range(0, xs.length())):
        vx = xs.get(idx)
        cases(Option<List<I.Image>>) opt-imgs:
          | none =>
            hd = (pt-size / 2) / unit-px
            link(vx + hd, link(vx - hd, acc))
          | some(ims) =>
            if not(use-img-sz):
              hd = (pt-size / 2) / unit-px
              link(vx + hd, link(vx - hd, acc))
            else:
              im = ims.get(idx)
              iw = num-max(1, I.image-width(im))
              ipx = I.image-pinhole-x(im)
              left = vx - ((ipx / iw) * (iw / unit-px))
              right = left + (iw / unit-px)
              link(right, link(left, acc))
            end
        end
      end
      b0 = bounds.get(0)
      b-lo = for fold(a :: Number from b0, x :: Number from bounds): num-min(a, x) end
      b-hi = for fold(a :: Number from b0, x :: Number from bounds): num-max(a, x) end
      some({b-lo; b-hi})
  end
end

fun compute-clipped-plot-domain(series-list :: List<DataSeries>, wcfg :: WindowConfig) -> { Number; Number }:
  domains = for fold(acc :: List<{ Number; Number }> from empty, ds :: DataSeries from series-list):
    cases(DataSeries) ds:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-scatter(xs, _, _, imgs) =>
            cases(Option<{ Number; Number }>) compute-series-x-domain(xs, imgs, cfg.point-size, cfg.use-image-sizes, wcfg.width):
              | none => acc
              | some(d) => link(d, acc)
            end
          | sp-line(xs, _, _, imgs) =>
            eff-ps = if cfg.has-point-size: cfg.point-size else: 0 end
            cases(Option<{ Number; Number }>) compute-series-x-domain(xs, imgs, eff-ps, cfg.use-image-sizes, wcfg.width):
              | none => acc
              | some(d) => link(d, acc)
            end
          | sp-interval(xs, _, _, _, _) =>
            cases(List<Number>) xs:
              | empty => acc
              | link(h, tl) =>
                lo = for fold(a :: Number from h, v :: Number from tl): num-min(a, v) end
                hi = for fold(a :: Number from h, v :: Number from tl): num-max(a, v) end
                link({lo; hi}, acc)
            end
          | else => acc
        end
    end
  end
  union-opt = cases(List<{ Number; Number }>) domains:
    | empty => none
    | link(d0, rest-ds) =>
      lo = for fold(a :: Number from d0.{0}, d :: { Number; Number } from rest-ds): num-min(a, d.{0}) end
      hi = for fold(a :: Number from d0.{1}, d :: { Number; Number } from rest-ds): num-max(a, d.{1}) end
      some({lo; hi})
  end
  opt-lo = cases(Option<Number>) wcfg.x-min:
    | some(v) => some(v)
    | none =>
      cases(Option<{ Number; Number }>) union-opt:
        | some(u) => some(u.{0})
        | none => none
      end
  end
  opt-hi = cases(Option<Number>) wcfg.x-max:
    | some(v) => some(v)
    | none =>
      cases(Option<{ Number; Number }>) union-opt:
        | some(u) => some(u.{1})
        | none => none
      end
  end
  cases(Option<Number>) opt-lo:
    | none =>
      cases(Option<Number>) opt-hi:
        | none => {-10; 10}
        | some(hi) => {hi - 10; hi}
      end
    | some(lo) =>
      cases(Option<Number>) opt-hi:
        | none => {lo; lo + 10}
        | some(hi) =>
          if num-same(lo, hi):
            {lo - 1; hi + 1}
          else:
            {lo; hi}
          end
      end
  end
end

fun sample-function-safe(fn :: (Number -> Number), x-lo :: Number, x-hi :: Number, n-samples :: Number) -> List<SamplePoint>:
  steps = num-max(2, n-samples)
  frac = (x-hi - x-lo) / (steps - 1)
  for fold(acc :: List<SamplePoint> from empty, i :: Number from range(0, steps)):
    sx = num-to-roughnum(x-lo + (frac * i))
    evaled = prim-try-catch(
      lam() -> Option<Number>:
        some(fn(sx))
      end,
      lam(_tag :: String, _payload :: Any) -> Option<Number>:
        none
      end
    )
    cases(Option<Number>) evaled:
      | none => acc
      | some(vy) => link({ x: sx, y: vy }, acc)
    end
  end.reverse()
end

fun window-to-host-record(wcfg :: WindowConfig) -> Any:
  {
    title: wcfg.title,
    width: wcfg.width,
    height: wcfg.height,
    backgroundColor: wcfg.bg-color,
    borderSize: wcfg.border-size,
    borderColor: wcfg.border-color,
    x-axis: wcfg.x-axis,
    y-axis: wcfg.y-axis,
    x-axis-type: wcfg.x-axis-type,
    y-axis-type: wcfg.y-axis-type,
    x-min: wcfg.x-min,
    x-max: wcfg.x-max,
    y-min: wcfg.y-min,
    y-max: wcfg.y-max,
    min: wcfg.min,
    max: wcfg.max,
    num-bins: wcfg.num-bins,
    num-samples: wcfg.num-samples,
    show-grid-lines: wcfg.show-gridlines,
    show-minor-grid-lines: wcfg.show-minor-gridlines,
    gridlineColor: wcfg.gridlines-color,
    gridlineMinspacing: wcfg.gridlines-minspacing,
    minorGridlineColor: wcfg.minor-gridlines-color,
    minorGridlineMinspacing: wcfg.minor-gridlines-minspacing,
    multiple: wcfg.multiple
  }
end

fun build-scatter-points(
  xs :: List<Number>,
  ys :: List<Number>,
  lbls :: List<String>,
  opt-imgs :: Option<List<I.Image>>
) -> List<{ x :: Number, y :: Number, label :: String, image :: Option<I.Image> }>:
  n = xs.length()
  for map(i :: Number from range(0, n)):
    lbl = if i < lbls.length(): lbls.get(i) else: "" end
    im = cases(Option<List<I.Image>>) opt-imgs:
      | none => none
      | some(ims) => if i < ims.length(): some(ims.get(i)) else: none end
    end
    { x: xs.get(i), y: ys.get(i), label: lbl, image: im }
  end
end

fun build-chart-host-request(series-list :: List<DataSeries>, wcfg :: WindowConfig) -> Any:
  _ = check-window-bounds(wcfg)
  w-rec = window-to-host-record(wcfg)
  cases(List<DataSeries>) series-list:
    | empty => raise("render-charts: need at least one series to plot")
    | link(first-ds, rest-ds) =>
      is-only-one = cases(List<DataSeries>) rest-ds: | empty => true | link(_, _) => false end
      cases(DataSeries) first-ds:
        | data-series(first-p, first-cfg) =>
          if is-only-one and is-single-payload(first-p):
            cases(SeriesPayload) first-p:
              | sp-pie(rows) =>
                {
                  kind: "pie-chart",
                  window: w-rec,
                  payload: {
                    rows: rows,
                    colors: first-cfg.colors,
                    threeD: first-cfg.three-d,
                    piehole: first-cfg.piehole,
                    startingAngle: first-cfg.start-angle,
                    collapseThreshold: first-cfg.collapse-threshold
                  }
                }
              | sp-bar(rows) =>
                {
                  kind: "bar-chart",
                  window: w-rec,
                  payload: {
                    rows: rows,
                    axisdata: first-cfg.axisdata,
                    color: first-cfg.color,
                    colors: first-cfg.colors,
                    pointers: first-cfg.pointers,
                    pointer-color: first-cfg.pointer-color,
                    horizontal: first-cfg.horizontal,
                    bandwidth: first-cfg.bandwidth,
                    default-interval-color: first-cfg.interval-color
                  }
                }
              | sp-multi-bar(rows, legends) =>
                {
                  kind: "multi-bar-chart",
                  window: w-rec,
                  payload: {
                    rows: rows,
                    legends: legends,
                    is-stacked: stack-type-wire(first-cfg.stacking),
                    axisdata: first-cfg.axisdata,
                    colors: first-cfg.colors,
                    pointers: first-cfg.pointers,
                    pointer-color: first-cfg.pointer-color,
                    horizontal: first-cfg.horizontal,
                    bandwidth: first-cfg.bandwidth,
                    default-interval-color: first-cfg.interval-color
                  }
                }
              | sp-box(cats, samples) =>
                boxes = map2(compute-box-summary, cats, samples)
                {
                  kind: "box-plot",
                  window: w-rec,
                  payload: {
                    boxes: boxes,
                    horizontal: first-cfg.horizontal,
                    show-outliers: first-cfg.show-outliers,
                    color: first-cfg.color
                  }
                }
              | sp-hist(lbls, vals, opt-imgs) =>
                _ = check-dot-value-range(wcfg.x-min, wcfg.x-max, vals)
                n = vals.length()
                h-vals = for map(i :: Number from range(0, n)):
                  lbl = if i < lbls.length(): lbls.get(i) else: "" end
                  im = cases(Option<List<I.Image>>) opt-imgs:
                    | none => none
                    | some(ims) => if i < ims.length(): some(ims.get(i)) else: none end
                  end
                  { value: vals.get(i), label: lbl, image: im }
                end
                {
                  kind: "histogram",
                  window: w-rec,
                  payload: {
                    vals: h-vals,
                    bin-width: first-cfg.bin-width,
                    max-num-bins: first-cfg.max-num-bins,
                    min-num-bins: first-cfg.min-num-bins,
                    color: first-cfg.color
                  }
                }
              | sp-num-dot(vals, lbls, opt-imgs) =>
                _ = check-dot-value-range(wcfg.x-min, wcfg.x-max, vals)
                n = vals.length()
                pts = for map(i :: Number from range(0, n)):
                  lbl = if i < lbls.length(): lbls.get(i) else: "" end
                  im = cases(Option<List<I.Image>>) opt-imgs:
                    | none => none
                    | some(ims) => if i < ims.length(): some(ims.get(i)) else: none end
                  end
                  { value: vals.get(i), label: lbl, image: im }
                end
                {
                  kind: "dot-chart",
                  window: w-rec,
                  payload: {
                    ps: pts,
                    color: first-cfg.color,
                    colors: first-cfg.colors,
                    legend: first-cfg.legend,
                    point-size: first-cfg.point-size,
                    useImageSizes: first-cfg.use-image-sizes
                  }
                }
              | sp-cat-dot(cats, lbls, opt-imgs) =>
                n = cats.length()
                pts = for map(i :: Number from range(0, n)):
                  lbl = if i < lbls.length(): lbls.get(i) else: "" end
                  im = cases(Option<List<I.Image>>) opt-imgs:
                    | none => none
                    | some(ims) => if i < ims.length(): some(ims.get(i)) else: none end
                  end
                  { category: cats.get(i), label: lbl, image: im }
                end
                {
                  kind: "categorical-dot-chart",
                  window: w-rec,
                  payload: {
                    ps: pts,
                    color: first-cfg.color,
                    colors: first-cfg.colors,
                    legend: first-cfg.legend,
                    useImageSizes: first-cfg.use-image-sizes
                  }
                }
              | else => raise("render-chart: unexpected single-series payload")
            end
          else:
            clipped = compute-clipped-plot-domain(series-list, wcfg)
            scatters = for fold(acc :: List<Any> from empty, ds :: DataSeries from series-list):
              cases(DataSeries) ds:
                | data-series(p, cfg) =>
                  cases(SeriesPayload) p:
                    | sp-scatter(xs, ys, lbls, imgs) =>
                      entry :: Any = {
                        ps: build-scatter-points(xs, ys, lbls, imgs),
                        color: cfg.color,
                        legend: cfg.legend,
                        point-size: cfg.point-size,
                        useImageSizes: cfg.use-image-sizes,
                        pointshapeType: cfg.pointshape-type,
                        pointshapeSides: cfg.pointshape-sides,
                        pointshapeDent: cfg.pointshape-dent,
                        pointshapeRotation: cfg.pointshape-rotation,
                        trendlineType: cfg.trendline-type,
                        trendlineColor: cfg.trendline-color,
                        trendlineWidth: cfg.trendline-width,
                        trendlineOpacity: cfg.trendline-opacity,
                        trendlineDegree: cfg.trendline-degree
                      }
                      link(entry, acc)
                    | else => acc
                  end
              end
            end.reverse()
            lines = for fold(acc :: List<Any> from empty, ds :: DataSeries from series-list):
              cases(DataSeries) ds:
                | data-series(p, cfg) =>
                  cases(SeriesPayload) p:
                    | sp-line(xs, ys, lbls, imgs) =>
                      pt-opt = if cfg.has-point-size: some(cfg.point-size) else: none end
                      curved-str = if cfg.curved: "function" else: "none" end
                      entry :: Any = {
                        ps: build-scatter-points(xs, ys, lbls, imgs),
                        color: cfg.color,
                        legend: cfg.legend,
                        lineWidth: cfg.linewidth,
                        curved: curved-str,
                        dashedLine: cfg.dashed-line,
                        dashlineStyle: cfg.dashline-style,
                        point-size: pt-opt,
                        useImageSizes: cfg.use-image-sizes,
                        pointshapeType: cfg.pointshape-type,
                        pointshapeSides: cfg.pointshape-sides,
                        pointshapeDent: cfg.pointshape-dent,
                        pointshapeRotation: cfg.pointshape-rotation,
                        trendlineType: cfg.trendline-type,
                        trendlineColor: cfg.trendline-color,
                        trendlineWidth: cfg.trendline-width,
                        trendlineOpacity: cfg.trendline-opacity,
                        trendlineDegree: cfg.trendline-degree
                      }
                      link(entry, acc)
                    | else => acc
                  end
              end
            end.reverse()
            intervals = for fold(acc :: List<Any> from empty, ds :: DataSeries from series-list):
              cases(DataSeries) ds:
                | data-series(p, cfg) =>
                  cases(SeriesPayload) p:
                    | sp-interval(xs, ys, deltas, lbls, imgs) =>
                      n = xs.length()
                      pts = for map(i :: Number from range(0, n)):
                        lbl = if i < lbls.length(): lbls.get(i) else: "" end
                        im = cases(Option<List<I.Image>>) imgs:
                          | none => none
                          | some(ims) => if i < ims.length(): some(ims.get(i)) else: none end
                        end
                        {
                          x: xs.get(i),
                          y: ys.get(i),
                          delta: deltas.get(i),
                          label: lbl,
                          image: im
                        }
                      end
                      eff-color = cases(Option<C.Color>) cfg.color:
                        | some(c) => some(c)
                        | none => some(C.red)
                      end
                      eff-ptr = cases(Option<C.Color>) cfg.pointer-color:
                        | some(c) => some(c)
                        | none => some(C.color(228, 147, 7, 1))
                      end
                      eff-ps = if cfg.has-point-size: cfg.point-size else: 4 end
                      entry :: Any = {
                        ps: pts,
                        color: eff-color,
                        pointer-color: eff-ptr,
                        legend: cfg.legend,
                        point-size: eff-ps,
                        stick-width: cfg.stick-width,
                        style: cfg.style,
                        lineWidth: cfg.linewidth
                      }
                      link(entry, acc)
                    | else => acc
                  end
              end
            end.reverse()
            functions = for fold(acc :: List<Any> from empty, ds :: DataSeries from series-list):
              cases(DataSeries) ds:
                | data-series(p, cfg) =>
                  cases(SeriesPayload) p:
                    | sp-func(fn) =>
                      samples = sample-function-safe(fn, clipped.{0}, clipped.{1}, wcfg.num-samples)
                      entry :: Any = {
                        fn: fn,
                        samples: samples,
                        color: cfg.color,
                        legend: cfg.legend
                      }
                      link(entry, acc)
                    | else => acc
                  end
              end
            end.reverse()
            {
              kind: "plot",
              window: w-rec,
              payload: {
                clipped-domain: clipped,
                scatters: scatters,
                lines: lines,
                intervals: intervals,
                functions: functions
              }
            }
          end
      end
  end
end

fun bitmap-from-host-tuple(res :: { Number; Number; RawArray<Number> }) -> I.Image:
  w = res.{0}
  h = res.{1}
  I.img-bitmap(w, h, w / 2, h / 2, res.{2})
end

data ChartWindow:
  | chart-window(series :: List<DataSeries>, cfg :: WindowConfig)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str("<ChartWindow>")
  end,
  method title(self, t :: String) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ title: t })
    end
  end,
  method x-axis(self, ax :: String) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ x-axis: ax })
    end
  end,
  method y-axis(self, ax :: String) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-axis: ax })
    end
  end,
  method z-axis(self, _ax :: String) -> ChartWindow:
    self
  end,
  method x-min(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ x-min: some(v) })
    end
  end,
  method x-max(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ x-max: some(v) })
    end
  end,
  method y-min(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-min: some(v) })
    end
  end,
  method y-max(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-max: some(v) })
    end
  end,
  method min(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ min: some(v) })
    end
  end,
  method max(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ max: some(v) })
    end
  end,
  method num-bins(self, nb :: Number) -> ChartWindow:
    if (nb <= 0) or not(num-is-integer(nb)):
      raise("num-bins: must be a positive integer")
    else:
      cases(ChartWindow) self:
        | chart-window(s, cfg) => chart-window(s, cfg.{ num-bins: some(nb) })
      end
    end
  end,
  method num-samples(self, ns :: Number) -> ChartWindow:
    if (ns <= 0) or (ns > 100000) or not(num-is-integer(ns)):
      raise("num-samples: value must be an integer between 1 and 100000")
    else:
      cases(ChartWindow) self:
        | chart-window(s, cfg) => chart-window(s, cfg.{ num-samples: ns })
      end
    end
  end,
  method select-multiple(self, flag :: Boolean) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ multiple: flag })
    end
  end,
  method width(self, w :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ width: w })
    end
  end,
  method height(self, h :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ height: h })
    end
  end,
  method background-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ bg-color: some(c) })
    end
  end,
  method border-size(self, bsz :: Number) -> ChartWindow:
    if bsz < 0:
      raise("border-size: Border Size must be non-negative")
    else:
      cases(ChartWindow) self:
        | chart-window(s, cfg) => chart-window(s, cfg.{ border-size: bsz })
      end
    end
  end,
  method border-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ border-color: some(c) })
    end
  end,
  method show-gridlines(self, flag :: Boolean) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ show-gridlines: flag })
    end
  end,
  method show-minor-gridlines(self, flag :: Boolean) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ show-minor-gridlines: flag })
    end
  end,
  method gridlines-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ show-gridlines: true, gridlines-color: some(c) })
    end
  end,
  method minor-gridlines-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ show-minor-gridlines: true, minor-gridlines-color: some(c) })
    end
  end,
  method gridlines-minspacing(self, sp :: Number) -> ChartWindow:
    if sp < 0:
      raise("gridlines-minspacing: Min spacing must be non-negative")
    else:
      cases(ChartWindow) self:
        | chart-window(s, cfg) => chart-window(s, cfg.{ gridlines-minspacing: some(sp) })
      end
    end
  end,
  method minor-gridlines-minspacing(self, sp :: Number) -> ChartWindow:
    if sp < 0:
      raise("minor-gridlines-minspacing: Min spacing must be non-negative")
    else:
      cases(ChartWindow) self:
        | chart-window(s, cfg) => chart-window(s, cfg.{ show-minor-gridlines: true, minor-gridlines-minspacing: sp })
      end
    end
  end,
  method x-axis-type(self, at :: AxisType) -> ChartWindow:
    checked = validate-axis-type(at)
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ x-axis-type: checked })
    end
  end,
  method y-axis-type(self, at :: AxisType) -> ChartWindow:
    checked = validate-axis-type(at)
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-axis-type: checked })
    end
  end,
  method z-axis-type(self, _at :: AxisType) -> ChartWindow:
    self
  end,
  method z-min(self, _v :: Number) -> ChartWindow:
    self
  end,
  method z-max(self, _v :: Number) -> ChartWindow:
    self
  end,
  method get-image(self) -> I.Image:
    cases(ChartWindow) self:
      | chart-window(s, cfg) =>
        req = build-chart-host-request(s, cfg)
        bitmap-from-host-tuple(CV.chart-image(req))
    end
  end,
  method display(self) -> I.Image:
    cases(ChartWindow) self:
      | chart-window(s, cfg) =>
        req = build-chart-host-request(s, cfg)
        bitmap-from-host-tuple(CV.chart-display(req))
    end
  end,
  method get-spec(self) -> String:
    cases(ChartWindow) self:
      | chart-window(s, cfg) =>
        req = build-chart-host-request(s, cfg)
        CV.chart-spec(req)
    end
  end
end

fun render-chart(ds :: DataSeries) -> ChartWindow:
  chart-window([list: ds], default-window-cfg)
end

fun render-charts(lst :: List<DataSeries>) -> ChartWindow:
  cases(List<DataSeries>) lst:
    | empty => raise("render-charts: need at least one series to plot")
    | link(_, _) =>
      has-single = lst.any(lam(ds :: DataSeries) -> Boolean:
        cases(DataSeries) ds:
          | data-series(p, _) => is-single-payload(p)
        end
      end)
      if has-single:
        raise("render-charts: cannot combine single-series chart types; use render-chart instead")
      else:
        chart-window(lst, default-window-cfg)
      end
  end
end

fun scatter-plot-from-list(xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  if xs.length() <> ys.length():
    raise("scatter-plot: xs and ys should have the same length")
  else:
    data-series(sp-scatter(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), none), default-series-cfg)
  end
end

fun labeled-scatter-plot-from-list(lbls :: List<String>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  scatter-plot-from-list(xs, ys).labels(lbls)
end

fun scatter-plot-3d-from-list(xs :: List<Number>, ys :: List<Number>, zs :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> zs.length()):
    raise("scatter-plot-3d: xs, ys, and zs should have the same length")
  else:
    data-series(sp-scatter(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), none), default-series-cfg)
  end
end

fun labeled-scatter-plot-3d-from-list(lbls :: List<String>, xs :: List<Number>, ys :: List<Number>, zs :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> zs.length()) or (xs.length() <> lbls.length()):
    raise("labeled-scatter-plot-3d: labels, xs, ys, and zs should have the same length")
  else:
    data-series(sp-scatter(xs, ys, lbls, none), default-series-cfg)
  end
end

fun image-scatter-plot-from-list(imgs :: List<I.Image>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  scatter-plot-from-list(xs, ys).image-labels(imgs)
end

fun line-plot-from-list(xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  if xs.length() <> ys.length():
    raise("line-plot: xs and ys should have the same length")
  else:
    data-series(sp-line(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), none), default-series-cfg)
  end
end

fun labeled-line-plot-from-list(lbls :: List<String>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  line-plot-from-list(xs, ys).labels(lbls)
end

fun image-line-plot-from-list(imgs :: List<I.Image>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  line-plot-from-list(xs, ys).image-labels(imgs)
end

fun function-plot-from-list(fn :: (Number -> Number)) -> DataSeries:
  data-series(sp-func(fn), default-series-cfg)
end

fun labeled-interval-chart-from-list(
  lbls :: List<String>,
  xs :: List<Number>,
  ys :: List<Number>,
  deltas :: List<Number>
) -> DataSeries:
  if xs.length() <> ys.length():
    raise("interval-chart: xs and ys should have the same length")
  else if xs.length() <> deltas.length():
    raise("interval-chart: deltas should have the same length as xs and ys")
  else if xs.length() <> lbls.length():
    raise("interval-chart: labels should have the same length as xs and ys")
  else if xs.length() == 0:
    raise("interval-chart: need at least one datum")
  else:
    data-series(
      sp-interval(xs, ys, deltas, lbls, none),
      default-series-cfg.{
        color: some(C.red),
        pointer-color: some(C.color(228, 147, 7, 1)),
        point-size: 4,
        linewidth: 0
      }
    )
  end
end

fun interval-chart-from-list(xs :: List<Number>, ys :: List<Number>, deltas :: List<Number>) -> DataSeries:
  labeled-interval-chart-from-list(xs.map(lam(_ :: Number) -> String: "" end), xs, ys, deltas)
end

fun bar-chart-from-list(cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if vals.length() == 0:
    raise("bar-chart: can't have empty data")
  else if cats.length() <> vals.length():
    raise("bar-chart: labels and values should have the same length")
  else:
    rat-vals = vals.map(num-exact)
    rows = map2(
      lam(c :: String, v :: Number) -> BarRow:
        { label: c, value: v, image: none, annotation: none, intervals: empty, has-error-pair: false, error-pair: empty }
      end,
      cats,
      rat-vals
    )
    data-series(sp-bar(rows), default-series-cfg.{ axisdata: some(prep-single-bar-axis(rat-vals)) })
  end
end

fun image-bar-chart-from-list(imgs :: List<I.Image>, cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if vals.length() == 0:
    raise("bar-chart: can't have empty data")
  else if (cats.length() <> vals.length()) or (imgs.length() <> vals.length()):
    raise("bar-chart: labels and values should have the same length")
  else:
    rat-vals = vals.map(num-exact)
    rows = map3(
      lam(c :: String, v :: Number, im :: I.Image) -> BarRow:
        { label: c, value: v, image: some(im), annotation: none, intervals: empty, has-error-pair: false, error-pair: empty }
      end,
      cats,
      rat-vals,
      imgs
    )
    data-series(sp-bar(rows), default-series-cfg.{ axisdata: some(prep-single-bar-axis(rat-vals)) })
  end
end

fun freq-bar-chart-from-list(items :: List<String>) -> DataSeries:
  unique-items = for fold(acc :: List<String> from empty, s :: String from items):
    if acc.member(s): acc else: link(s, acc) end
  end.reverse()
  counts = for map(u :: String from unique-items):
    items.filter(lam(x :: String) -> Boolean: x == u end).length()
  end
  bar-chart-from-list(unique-items, counts)
end

fun grouped-bar-chart-from-list(cats :: List<String>, groups :: List<List<Number>>, legends :: List<String>) -> DataSeries:
  if groups.length() == 0:
    raise("grouped-bar-chart: can't have empty data")
  else if legends.length() == 0:
    raise("grouped-bar-chart: can't have empty legends")
  else if cats.length() <> groups.length():
    raise("grouped-bar-chart: labels and values should have the same length")
  else if groups.any(lam(g :: List<Number>) -> Boolean: g.length() <> legends.length() end):
    raise("grouped-bar-chart: labels and legends should have the same length")
  else:
    rat-groups = groups.map(lam(g :: List<Number>) -> List<Number>: g.map(num-exact) end)
    rows = map2(
      lam(c :: String, g :: List<Number>) -> MultiBarRow:
        {
          label: c,
          values: g,
          has-annotations: false,
          annotations: empty,
          has-intervals: false,
          intervals: empty,
          has-error-pairs: false,
          error-pairs: empty
        }
      end,
      cats,
      rat-groups
    )
    data-series(
      sp-multi-bar(rows, legends),
      default-series-cfg.{
        stacking: grouped,
        colors: some(default-multi-bar-colors),
        axisdata: some(prep-multi-bar-axis(grouped, rat-groups))
      }
    )
  end
end

fun stacked-bar-chart-from-list(cats :: List<String>, groups :: List<List<Number>>, legends :: List<String>) -> DataSeries:
  if groups.length() == 0:
    raise("stacked-bar-chart: can't have empty data")
  else if legends.length() == 0:
    raise("stacked-bar-chart: can't have empty legends")
  else if cats.length() <> groups.length():
    raise("stacked-bar-chart: labels and values should have the same length")
  else if groups.any(lam(g :: List<Number>) -> Boolean: g.length() <> legends.length() end):
    raise("stacked-bar-chart: labels and legends should have the same length")
  else:
    rat-groups = groups.map(lam(g :: List<Number>) -> List<Number>: g.map(num-exact) end)
    rows = map2(
      lam(c :: String, g :: List<Number>) -> MultiBarRow:
        {
          label: c,
          values: g,
          has-annotations: false,
          annotations: empty,
          has-intervals: false,
          intervals: empty,
          has-error-pairs: false,
          error-pairs: empty
        }
      end,
      cats,
      rat-groups
    )
    data-series(
      sp-multi-bar(rows, legends),
      default-series-cfg.{
        stacking: absolute,
        colors: some(default-multi-bar-colors),
        axisdata: some(prep-multi-bar-axis(absolute, rat-groups))
      }
    )
  end
end

fun pie-chart-from-list(cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if vals.any(lam(v :: Number) -> Boolean: v < 0 end):
    raise("pie-chart: values must be non-negative")
  else if cats.length() <> vals.length():
    raise("pie-chart: labels and values should have the same length")
  else if cats.length() == 0:
    raise("pie-chart: need at least one data")
  else:
    rows = map2(
      lam(c :: String, v :: Number) -> PieRow:
        { label: c, value: v, offset: 0, image: none }
      end,
      cats,
      vals
    )
    data-series(sp-pie(rows), default-series-cfg)
  end
end

fun exploding-pie-chart-from-list(cats :: List<String>, vals :: List<Number>, offsets :: List<Number>) -> DataSeries:
  if vals.any(lam(v :: Number) -> Boolean: v < 0 end):
    raise("exploding-pie-chart: values must be non-negative")
  else if cats.length() <> vals.length():
    raise("exploding-pie-chart: labels and values should have the same length")
  else if cats.length() <> offsets.length():
    raise("exploding-pie-chart: labels and offsets should have the same length")
  else if cats.length() == 0:
    raise("exploding-pie-chart: need at least one data")
  else if offsets.any(lam(o :: Number) -> Boolean: (o < 0) or (o > 1) end):
    raise("exploding-pie-chart: offset must be between 0 and 1")
  else:
    rows = map3(
      lam(c :: String, v :: Number, o :: Number) -> PieRow:
        { label: c, value: v, offset: o, image: none }
      end,
      cats,
      vals,
      offsets
    )
    data-series(sp-pie(rows), default-series-cfg)
  end
end

fun image-pie-chart-from-list(imgs :: List<I.Image>, cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if vals.any(lam(v :: Number) -> Boolean: v < 0 end):
    raise("pie-chart: values must be non-negative")
  else if (cats.length() <> vals.length()) or (cats.length() <> imgs.length()):
    raise("pie-chart: labels and values should have the same length")
  else if cats.length() == 0:
    raise("pie-chart: need at least one data")
  else:
    rows = map3(
      lam(c :: String, v :: Number, im :: I.Image) -> PieRow:
        { label: c, value: v, offset: 0, image: some(im) }
      end,
      cats,
      vals,
      imgs
    )
    data-series(sp-pie(rows), default-series-cfg)
  end
end

fun histogram-from-list(vals :: List<Number>) -> DataSeries:
  data-series(sp-hist(vals.map(lam(_ :: Number) -> String: "" end), vals, none), default-series-cfg)
end

fun labeled-histogram-from-list(lbls :: List<String>, vals :: List<Number>) -> DataSeries:
  if lbls.length() <> vals.length():
    raise("labeled-histogram: labels and values should have the same length")
  else:
    data-series(sp-hist(lbls, vals, none), default-series-cfg)
  end
end

fun image-histogram-from-list(imgs :: List<I.Image>, vals :: List<Number>) -> DataSeries:
  if imgs.length() <> vals.length():
    raise("image-histogram: images and values should have the same length")
  else:
    data-series(sp-hist(vals.map(lam(_ :: Number) -> String: "" end), vals, some(imgs)), default-series-cfg)
  end
end

fun labeled-box-plot-from-list(cats :: List<String>, samples :: List<List<Number>>) -> DataSeries:
  if cats.length() <> samples.length():
    raise("labeled-box-plot: labels and values should have the same length")
  else if cats.length() == 0:
    raise("labeled-box-plot: expect at least one box")
  else if samples.any(lam(s :: List<Number>) -> Boolean: s.length() <= 1 end):
    raise("labeled-box-plot: the list length should be at least 2")
  else:
    data-series(sp-box(cats, samples), default-series-cfg)
  end
end

fun box-plot-from-list(samples :: List<List<Number>>) -> DataSeries:
  cats = for map(i :: Number from range(0, samples.length())):
    "Box " + num-to-string(i + 1)
  end
  labeled-box-plot-from-list(cats, samples)
end

fun dot-chart-from-list(cats :: List<String>) -> DataSeries:
  if cats.length() == 0:
    raise("dot-chart: can't have empty data")
  else:
    data-series(sp-cat-dot(cats, cats.map(lam(_ :: String) -> String: "" end), none), default-series-cfg)
  end
end

fun image-dot-chart-from-list(imgs :: List<I.Image>, cats :: List<String>) -> DataSeries:
  dot-chart-from-list(cats).image-labels(imgs)
end

fun num-dot-chart-from-list(vals :: List<Number>) -> DataSeries:
  if vals.length() == 0:
    raise("num-dot-chart: can't have empty data")
  else:
    data-series(
      sp-num-dot(vals, vals.map(lam(_ :: Number) -> String: "" end), none),
      default-series-cfg.{ point-size: 8 }
    )
  end
end

fun labeled-num-dot-chart-from-list(lbls :: List<String>, vals :: List<Number>) -> DataSeries:
  num-dot-chart-from-list(vals).labels(lbls)
end

fun image-num-dot-chart-from-list(imgs :: List<I.Image>, vals :: List<Number>) -> DataSeries:
  num-dot-chart-from-list(vals).image-labels(imgs)
end

from-list = {
  scatter-plot: scatter-plot-from-list,
  labeled-scatter-plot: labeled-scatter-plot-from-list,
  scatter-plot-3d: scatter-plot-3d-from-list,
  labeled-scatter-plot-3d: labeled-scatter-plot-3d-from-list,
  image-scatter-plot: image-scatter-plot-from-list,
  line-plot: line-plot-from-list,
  labeled-line-plot: labeled-line-plot-from-list,
  image-line-plot: image-line-plot-from-list,
  function-plot: function-plot-from-list,
  interval-chart: interval-chart-from-list,
  labeled-interval-chart: labeled-interval-chart-from-list,
  bar-chart: bar-chart-from-list,
  image-bar-chart: image-bar-chart-from-list,
  freq-bar-chart: freq-bar-chart-from-list,
  grouped-bar-chart: grouped-bar-chart-from-list,
  stacked-bar-chart: stacked-bar-chart-from-list,
  pie-chart: pie-chart-from-list,
  exploding-pie-chart: exploding-pie-chart-from-list,
  exploded-pie-chart: exploding-pie-chart-from-list,
  image-pie-chart: image-pie-chart-from-list,
  histogram: histogram-from-list,
  labeled-histogram: labeled-histogram-from-list,
  image-histogram: image-histogram-from-list,
  box-plot: box-plot-from-list,
  labeled-box-plot: labeled-box-plot-from-list,
  dot-chart: dot-chart-from-list,
  image-dot-chart: image-dot-chart-from-list,
  num-dot-chart: num-dot-chart-from-list,
  labeled-num-dot-chart: labeled-num-dot-chart-from-list,
  image-num-dot-chart: image-num-dot-chart-from-list,
  num-image-dot-chart: image-num-dot-chart-from-list
}

fun scatter-plot-table<K1, K2, R>(
  tab :: Table<{ [K1] :: Number, [K2] :: Number | R }>,
  x-col :: K1,
  y-col :: K2
) -> I.Image:
  xs = tab.column(x-col)
  ys = tab.column(y-col)
  render-chart(scatter-plot-from-list(xs, ys)).x-axis(to-string(x-col)).y-axis(to-string(y-col)).get-image()
end

fun pie-chart-table<K1, K2, R>(
  tab :: Table<{ [K1] :: Any, [K2] :: Number | R }>,
  label-col :: K1,
  val-col :: K2
) -> I.Image:
  lbls = tab.column(label-col).map(to-string)
  vals = tab.column(val-col)
  render-chart(pie-chart-from-list(lbls, vals)).get-image()
end

fun bar-chart-table<K1, K2, R>(
  tab :: Table<{ [K1] :: Any, [K2] :: Number | R }>,
  label-col :: K1,
  val-col :: K2
) -> I.Image:
  lbls = tab.column(label-col).map(to-string)
  vals = tab.column(val-col)
  render-chart(bar-chart-from-list(lbls, vals)).x-axis(to-string(label-col)).y-axis(to-string(val-col)).get-image()
end

fun histogram-table<K, R>(
  tab :: Table<{ [K] :: Number | R }>,
  col :: K
) -> I.Image:
  vals = tab.column(col)
  render-chart(histogram-from-list(vals)).x-axis(to-string(col)).get-image()
end

_ = block:
  var cw-hk = { "__pyret_chart_preview__"; lam(w :: ChartWindow) -> I.Image: w.get-image() end }
  var ds-hk = { "__pyret_series_preview__"; lam(s :: DataSeries) -> I.Image: render-chart(s).get-image() end }
  lam() block:
    cw-hk := cw-hk
    ds-hk := ds-hk
  end
end
