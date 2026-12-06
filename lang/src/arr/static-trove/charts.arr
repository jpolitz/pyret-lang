provide *
provide-types *

include prelude
import color as C
import image-structs as IS
import image as I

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

type SeriesConfig = {
  color :: Option<C.Color>,
  colors :: Option<List<C.Color>>,
  legend :: String,
  labels :: Option<List<String>>,
  image-labels :: Option<List<I.Image>>,
  point-size :: Number,
  use-image-sizes :: Boolean,
  bin-width :: Option<Number>,
  min-num-bins :: Option<Number>,
  max-num-bins :: Option<Number>,
  horizontal :: Boolean,
  curved :: Boolean,
  linewidth :: Number,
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
  legend: "",
  labels: none,
  image-labels: none,
  point-size: 6,
  use-image-sizes: true,
  bin-width: none,
  min-num-bins: none,
  max-num-bins: none,
  horizontal: false,
  curved: false,
  linewidth: 2,
  piehole: 0,
  start-angle: 0,
  three-d: false,
  collapse-threshold: 0,
  stacking: grouped,
  show-outliers: true,
  bandwidth: 0.8
}

data SeriesPayload:
  | sp-scatter(xs :: List<Number>, ys :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-line(xs :: List<Number>, ys :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-func(fn :: (Number -> Number))
  | sp-interval(xs :: List<Number>, ys :: List<Number>, deltas :: List<Number>, lbls :: List<String>)
  | sp-bar(cats :: List<String>, vals :: List<Number>, imgs :: Option<List<I.Image>>)
  | sp-multi-bar(cats :: List<String>, groups :: List<List<Number>>, legends :: List<String>, stacked :: Boolean)
  | sp-pie(cats :: List<String>, vals :: List<Number>, offsets :: List<Number>, imgs :: Option<List<I.Image>>)
  | sp-hist(lbls :: List<String>, vals :: List<Number>, imgs :: Option<List<I.Image>>)
  | sp-box(cats :: List<String>, samples :: List<List<Number>>)
  | sp-cat-dot(cats :: List<String>, imgs :: Option<List<I.Image>>)
  | sp-num-dot(vals :: List<Number>, lbls :: List<String>, imgs :: Option<List<I.Image>>)
end

fun is-single-payload(p :: SeriesPayload) -> Boolean:
  cases(SeriesPayload) p:
    | sp-scatter(_, _, _, _) => false
    | sp-line(_, _, _, _) => false
    | sp-func(_) => false
    | sp-interval(_, _, _, _) => false
    | else => true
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
    | sp-interval(xs, ys, ds, _) =>
      if xs.length() <> ls.length():
        raise("plot: xs and labels should have the same length")
      else:
        sp-interval(xs, ys, ds, ls)
      end
    | sp-hist(_, vals, imgs) =>
      if vals.length() <> ls.length():
        raise("histogram: values and labels should have the same length")
      else:
        sp-hist(ls, vals, imgs)
      end
    | sp-box(_, samples) =>
      if samples.length() <> ls.length():
        raise("box-plot: samples and labels should have the same length")
      else:
        sp-box(ls, samples)
      end
    | sp-num-dot(vals, _, imgs) =>
      if vals.length() <> ls.length():
        raise("num-dot-chart: values and labels should have the same length")
      else:
        sp-num-dot(vals, ls, imgs)
      end
    | else => p
  end
end

data DataSeries:
  | data-series(payload :: SeriesPayload, cfg :: SeriesConfig)
sharing:
  method color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ color: some(c) })
    end
  end,
  method pointer-color(self, c :: C.Color) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ color: some(c) })
    end
  end,
  method colors(self, cs :: List<C.Color>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ colors: some(cs) })
    end
  end,
  method legend(self, s :: String) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ legend: s })
    end
  end,
  method labels(self, ls :: List<String>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(update-payload-labels(p, ls), cfg.{ labels: some(ls) })
    end
  end,
  method image-labels(self, imgs :: List<I.Image>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ image-labels: some(imgs) })
    end
  end,
  method point-size(self, sz :: Number) -> DataSeries:
    if sz < 0:
      raise("point-size: Point Size must be non-negative")
    else:
      cases(DataSeries) self:
        | data-series(p, cfg) => data-series(p, cfg.{ point-size: sz })
      end
    end
  end,
  method use-image-sizes(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ use-image-sizes: flag })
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
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ linewidth: lw })
    end
  end,
  method lineWidth(self, lw :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ linewidth: lw })
    end
  end,
  method style(self, _s :: String) -> DataSeries:
    self
  end,
  method explode(self, offsets :: List<Number>) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) =>
        cases(SeriesPayload) p:
          | sp-pie(cats, vals, _, imgs) => data-series(sp-pie(cats, vals, offsets, imgs), cfg)
          | else => self
        end
    end
  end,
  method piehole(self, ph :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ piehole: ph })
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
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ collapse-threshold: th })
    end
  end,
  method stacking-type(self, st :: StackType) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ stacking: st })
    end
  end,
  method show-outliers(self, flag :: Boolean) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ show-outliers: flag })
    end
  end,
  method bandwidth(self, bw :: Number) -> DataSeries:
    cases(DataSeries) self:
      | data-series(p, cfg) => data-series(p, cfg.{ bandwidth: bw })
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
  num-bins :: Option<Number>,
  num-samples :: Number,
  width :: Number,
  height :: Number,
  bg-color :: C.Color,
  border-size :: Number,
  border-color :: C.Color,
  show-gridlines :: Boolean,
  gridlines-color :: C.Color,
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
  num-bins: none,
  num-samples: 60,
  width: 600,
  height: 400,
  bg-color: C.white,
  border-size: 1,
  border-color: C.color(200, 200, 200, 1),
  show-gridlines: true,
  gridlines-color: C.color(235, 235, 235, 1),
  x-axis-type: at-linear,
  y-axis-type: at-linear
}

palette-colors :: List<C.Color> = [list:
  C.color(51, 102, 204, 1),
  C.color(220, 57, 18, 1),
  C.color(255, 153, 0, 1),
  C.color(16, 150, 24, 1),
  C.color(153, 0, 153, 1),
  C.color(0, 153, 198, 1),
  C.color(221, 68, 119, 1),
  C.color(102, 170, 0, 1)
]

fun palette-at(idx :: Number, custom :: Option<List<C.Color>>) -> C.Color:
  pool = cases(Option<List<C.Color>>) custom:
    | some(cs) =>
      cases(List<C.Color>) cs:
        | empty => palette-colors
        | link(_, _) => cs
      end
    | none => palette-colors
  end
  pool.get(num-modulo(idx, pool.length()))
end

fun series-color(cfg :: SeriesConfig, idx :: Number) -> C.Color:
  cases(Option<C.Color>) cfg.color:
    | some(c) => c
    | none => palette-at(idx, cfg.colors)
  end
end

fun list-min-def(ns :: List<Number>, def-v :: Number) -> Number:
  cases(List<Number>) ns:
    | empty => def-v
    | link(hd, tl) =>
      for fold(acc :: Number from hd, x :: Number from tl):
        if x < acc: x else: acc end
      end
  end
end

fun list-max-def(ns :: List<Number>, def-v :: Number) -> Number:
  cases(List<Number>) ns:
    | empty => def-v
    | link(hd, tl) =>
      for fold(acc :: Number from hd, x :: Number from tl):
        if x > acc: x else: acc end
      end
  end
end

fun sort-nums(ns :: List<Number>) -> List<Number>:
  ns.sort-by(
    lam(a :: Number, b :: Number) -> Boolean: a < b end,
    lam(a :: Number, b :: Number) -> Boolean: a == b end
  )
end

fun non-zero-span(lo :: Number, hi :: Number) -> {Number; Number}:
  if lo == hi:
    if lo == 0:
      {-1; 1}
    else:
      d = num-abs(lo) * 0.1
      {lo - d; hi + d}
    end
  else if lo > hi:
    {hi; lo}
  else:
    {lo; hi}
  end
end

fun map-to-px-x(v :: Number, x-lo :: Number, x-hi :: Number, px0 :: Number, pw :: Number) -> Number:
  span = x-hi - x-lo
  if span == 0:
    px0 + (pw / 2)
  else:
    px0 + (((v - x-lo) / span) * pw)
  end
end

fun map-to-px-y(v :: Number, y-lo :: Number, y-hi :: Number, py0 :: Number, ph :: Number) -> Number:
  span = y-hi - y-lo
  if span == 0:
    py0 + (ph / 2)
  else:
    (py0 + ph) - (((v - y-lo) / span) * ph)
  end
end

fun fmt-tick(n :: Number) -> String:
  if num-is-integer(n):
    num-to-string(num-exact(n))
  else:
    num-to-string-digits(n, 2)
  end
end

fun draw-base-canvas(wcfg :: WindowConfig) -> I.Image:
  w = wcfg.width
  h = wcfg.height
  bg = I.empty-color-scene(w, h, wcfg.bg-color)
  with-title = if wcfg.title == "":
    bg
  else:
    t-img = I.text(wcfg.title, 16, C.black)
    I.place-image(t-img, w / 2, 22, bg)
  end
  with-x = if wcfg.x-axis == "":
    with-title
  else:
    x-img = I.text(wcfg.x-axis, 12, C.color(60, 60, 60, 1))
    I.place-image(x-img, w / 2, h - 16, with-title)
  end
  if wcfg.y-axis == "":
    with-x
  else:
    y-img = I.rotate(90, I.text(wcfg.y-axis, 12, C.color(60, 60, 60, 1)))
    I.place-image(y-img, 18, h / 2, with-x)
  end
end

fun draw-xy-axes(
  scene :: I.Image,
  wcfg :: WindowConfig,
  px0 :: Number,
  py0 :: Number,
  pw :: Number,
  ph :: Number,
  x-lo :: Number,
  x-hi :: Number,
  y-lo :: Number,
  y-hi :: Number,
  draw-x-ticks :: Boolean
) -> I.Image:
  ax-col = C.color(90, 90, 90, 1)
  lbl-col = C.color(80, 80, 80, 1)
  s-grid = if wcfg.show-gridlines:
    ticks = [list: 0, 1, 2, 3, 4]
    s1 = for fold(acc :: I.Image from scene, k :: Number from ticks):
      gy = py0 + ((k / 4) * ph)
      I.scene-line(acc, px0, gy, px0 + pw, gy, wcfg.gridlines-color)
    end
    if draw-x-ticks:
      for fold(acc :: I.Image from s1, k :: Number from ticks):
        gx = px0 + ((k / 4) * pw)
        I.scene-line(acc, gx, py0, gx, py0 + ph, wcfg.gridlines-color)
      end
    else:
      s1
    end
  else:
    scene
  end
  s-axes1 = I.scene-line(s-grid, px0, py0, px0, py0 + ph, ax-col)
  s-axes2 = I.scene-line(s-axes1, px0, py0 + ph, px0 + pw, py0 + ph, ax-col)
  y-lbl-top = I.text(fmt-tick(y-hi), 10, lbl-col)
  y-lbl-bot = I.text(fmt-tick(y-lo), 10, lbl-col)
  s-yt1 = I.place-image(y-lbl-top, num-max(28, px0 - 22), py0 + 6, s-axes2)
  s-yt2 = I.place-image(y-lbl-bot, num-max(28, px0 - 22), (py0 + ph) - 6, s-yt1)
  if draw-x-ticks:
    x-lbl-lo = I.text(fmt-tick(x-lo), 10, lbl-col)
    x-lbl-hi = I.text(fmt-tick(x-hi), 10, lbl-col)
    sx1 = I.place-image(x-lbl-lo, px0 + 10, py0 + ph + 14, s-yt2)
    I.place-image(x-lbl-hi, (px0 + pw) - 10, py0 + ph + 14, sx1)
  else:
    s-yt2
  end
end

fun sample-function-pts(
  fn :: (Number -> Number),
  x-lo :: Number,
  x-hi :: Number,
  n-samples :: Number
) -> List<{Number; Number}>:
  steps = num-max(2, n-samples)
  idxs = range(0, steps)
  for fold(acc :: List<{Number; Number}> from empty, i :: Number from idxs):
    x = x-lo + ((i / (steps - 1)) * (x-hi - x-lo))
    y = fn(x)
    link({x; y}, acc)
  end.reverse()
end

fun collect-xy-bounds(
  series-list :: List<DataSeries>,
  wcfg :: WindowConfig
) -> {Number; Number; Number; Number}:
  raw-xs = for fold(acc :: List<Number> from empty, ds :: DataSeries from series-list):
    cases(DataSeries) ds:
      | data-series(p, _) =>
        cases(SeriesPayload) p:
          | sp-scatter(xs, _, _, _) => xs.append(acc)
          | sp-line(xs, _, _, _) => xs.append(acc)
          | sp-interval(xs, _, _, _) => xs.append(acc)
          | else => acc
        end
    end
  end
  def-x-lo = cases(Option<Number>) wcfg.x-min:
    | some(v) => v
    | none => list-min-def(raw-xs, -10)
  end
  def-x-hi = cases(Option<Number>) wcfg.x-max:
    | some(v) => v
    | none => list-max-def(raw-xs, 10)
  end
  {x-lo; x-hi} = non-zero-span(def-x-lo, def-x-hi)
  raw-ys = for fold(acc :: List<Number> from empty, ds :: DataSeries from series-list):
    cases(DataSeries) ds:
      | data-series(p, _) =>
        cases(SeriesPayload) p:
          | sp-scatter(_, ys, _, _) => ys.append(acc)
          | sp-line(_, ys, _, _) => ys.append(acc)
          | sp-interval(_, ys, deltas, _) =>
            lows = map2(lam(y :: Number, d :: Number) -> Number: y - num-abs(d) end, ys, deltas)
            highs = map2(lam(y :: Number, d :: Number) -> Number: y + num-abs(d) end, ys, deltas)
            lows.append(highs.append(acc))
          | sp-func(fn) =>
            pts = sample-function-pts(fn, x-lo, x-hi, wcfg.num-samples)
            pts.map(lam(pt :: {Number; Number}) -> Number: pt.{1} end).append(acc)
          | else => acc
        end
    end
  end
  def-y-lo = cases(Option<Number>) wcfg.y-min:
    | some(v) => v
    | none => list-min-def(raw-ys, -10)
  end
  def-y-hi = cases(Option<Number>) wcfg.y-max:
    | some(v) => v
    | none => list-max-def(raw-ys, 10)
  end
  {y-lo; y-hi} = non-zero-span(def-y-lo, def-y-hi)
  {x-lo; x-hi; y-lo; y-hi}
end

fun scale-marker-img(im :: I.Image, cfg :: SeriesConfig) -> I.Image:
  if cfg.use-image-sizes:
    im
  else:
    iw = num-max(1, I.image-width(im))
    target = num-max(4, cfg.point-size * 2)
    I.scale(target / iw, im)
  end
end

fun draw-connected-pts(
  scene :: I.Image,
  pts :: List<{Number; Number}>,
  col :: C.Color,
  x-lo :: Number,
  x-hi :: Number,
  y-lo :: Number,
  y-hi :: Number,
  px0 :: Number,
  py0 :: Number,
  pw :: Number,
  ph :: Number
) -> I.Image:
  cases(List<{Number; Number}>) pts:
    | empty => scene
    | link(first-pt, rest-pts) =>
      {_; out-scene} = for fold(
        st :: {{Number; Number}; I.Image} from {first-pt; scene},
        cur :: {Number; Number} from rest-pts
      ):
        prev = st.{0}
        sc = st.{1}
        x1 = map-to-px-x(prev.{0}, x-lo, x-hi, px0, pw)
        y1 = map-to-px-y(prev.{1}, y-lo, y-hi, py0, ph)
        x2 = map-to-px-x(cur.{0}, x-lo, x-hi, px0, pw)
        y2 = map-to-px-y(cur.{1}, y-lo, y-hi, py0, ph)
        {cur; I.scene-line(sc, x1, y1, x2, y2, col)}
      end
      out-scene
  end
end

fun render-xy-window(series-list :: List<DataSeries>, wcfg :: WindowConfig) -> I.Image:
  px0 = 64
  py0 = 44
  pw = num-max(40, wcfg.width - 96)
  ph = num-max(40, wcfg.height - 88)
  {x-lo; x-hi; y-lo; y-hi} = collect-xy-bounds(series-list, wcfg)
  base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, x-lo, x-hi, y-lo, y-hi, true)
  {_; drawn} = for fold(
    st :: {Number; I.Image} from {0; base},
    ds :: DataSeries from series-list
  ):
    idx = st.{0}
    sc0 = st.{1}
    cases(DataSeries) ds:
      | data-series(p, cfg) =>
        col = series-color(cfg, idx)
        r = num-max(2, cfg.point-size / 2)
        sc-next = cases(SeriesPayload) p:
          | sp-scatter(xs, ys, lbls, opt-imgs) =>
            n = xs.length()
            for fold(sc :: I.Image from sc0, i :: Number from range(0, n)):
              px = map-to-px-x(xs.get(i), x-lo, x-hi, px0, pw)
              py = map-to-px-y(ys.get(i), y-lo, y-hi, py0, ph)
              marker = cases(Option<List<I.Image>>) opt-imgs:
                | some(ims) => scale-marker-img(ims.get(i), cfg)
                | none => I.circle(r, "solid", col)
              end
              sc1 = I.place-image(marker, px, py, sc)
              lbl = if i < lbls.length(): lbls.get(i) else: "" end
              if lbl == "":
                sc1
              else:
                I.place-image(I.text(lbl, 9, C.black), px, py - (r + 7), sc1)
              end
            end
          | sp-line(xs, ys, lbls, opt-imgs) =>
            pts = map2(lam(x :: Number, y :: Number) -> {Number; Number}: {x; y} end, xs, ys)
            sc-ln = draw-connected-pts(sc0, pts, col, x-lo, x-hi, y-lo, y-hi, px0, py0, pw, ph)
            n = xs.length()
            for fold(sc :: I.Image from sc-ln, i :: Number from range(0, n)):
              px = map-to-px-x(xs.get(i), x-lo, x-hi, px0, pw)
              py = map-to-px-y(ys.get(i), y-lo, y-hi, py0, ph)
              sc1 = cases(Option<List<I.Image>>) opt-imgs:
                | some(ims) => I.place-image(scale-marker-img(ims.get(i), cfg), px, py, sc)
                | none =>
                  if cfg.point-size > 0:
                    I.place-image(I.circle(num-max(2, cfg.point-size / 3), "solid", col), px, py, sc)
                  else:
                    sc
                  end
              end
              lbl = if i < lbls.length(): lbls.get(i) else: "" end
              if lbl == "":
                sc1
              else:
                I.place-image(I.text(lbl, 9, C.black), px, py - 9, sc1)
              end
            end
          | sp-func(fn) =>
            pts = sample-function-pts(fn, x-lo, x-hi, wcfg.num-samples)
            draw-connected-pts(sc0, pts, col, x-lo, x-hi, y-lo, y-hi, px0, py0, pw, ph)
          | sp-interval(xs, ys, deltas, lbls) =>
            n = xs.length()
            for fold(sc :: I.Image from sc0, i :: Number from range(0, n)):
              x = xs.get(i)
              y = ys.get(i)
              d = num-abs(deltas.get(i))
              px = map-to-px-x(x, x-lo, x-hi, px0, pw)
              py = map-to-px-y(y, y-lo, y-hi, py0, ph)
              py-lo = map-to-px-y(y - d, y-lo, y-hi, py0, ph)
              py-hi = map-to-px-y(y + d, y-lo, y-hi, py0, ph)
              sc1 = I.scene-line(sc, px, py-lo, px, py-hi, col)
              sc2 = I.place-image(I.circle(r, "solid", col), px, py, sc1)
              lbl = if i < lbls.length(): lbls.get(i) else: "" end
              if lbl == "": sc2 else: I.place-image(I.text(lbl, 9, C.black), px, py-hi - 8, sc2) end
            end
          | else => sc0
        end
        {idx + 1; sc-next}
    end
  end
  drawn
end

fun render-bar-window(
  cats :: List<String>,
  vals :: List<Number>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  px0 = 64
  py0 = 44
  pw = num-max(40, wcfg.width - 96)
  ph = num-max(40, wcfg.height - 88)
  lo0 = num-min(0, list-min-def(vals, 0))
  hi0 = num-max(1, list-max-def(vals, 1))
  y-lo = cases(Option<Number>) wcfg.y-min: | some(v) => v | none => lo0 end
  y-hi = cases(Option<Number>) wcfg.y-max: | some(v) => v | none => hi0 end
  {ylo; yhi} = non-zero-span(y-lo, y-hi)
  base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, 0, num-max(1, cats.length()), ylo, yhi, false)
  n = cats.length()
  if n == 0:
    base
  else:
    slot-w = pw / n
    bar-w = num-max(4, slot-w * 0.7)
    y-zero = map-to-px-y(0, ylo, yhi, py0, ph)
    for fold(sc :: I.Image from base, i :: Number from range(0, n)):
      v = vals.get(i)
      yv = map-to-px-y(v, ylo, yhi, py0, ph)
      bh = num-max(1, num-abs(y-zero - yv))
      cy = (y-zero + yv) / 2
      cx = px0 + ((i + 0.5) * slot-w)
      bcol = cases(Option<C.Color>) cfg.color:
        | some(c) => c
        | none => palette-at(i, cfg.colors)
      end
      bar-img = I.rectangle(bar-w, bh, "solid", bcol)
      sc1 = I.place-image(bar-img, cx, cy, sc)
      lbl-img = I.text(cats.get(i), 9, C.color(60, 60, 60, 1))
      I.place-image(lbl-img, cx, py0 + ph + 12, sc1)
    end
  end
end

fun render-multi-bar-window(
  cats :: List<String>,
  groups :: List<List<Number>>,
  stacked :: Boolean,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  is-stk = stacked or (cfg.stacking == absolute) or (cfg.stacking == relative) or (cfg.stacking == percent)
  if is-stk:
    totals = for map(g :: List<Number> from groups):
      for fold(s :: Number from 0, x :: Number from g): s + num-max(0, x) end
    end
    px0 = 64
    py0 = 44
    pw = num-max(40, wcfg.width - 96)
    ph = num-max(40, wcfg.height - 88)
    {ylo; yhi} = non-zero-span(0, num-max(1, list-max-def(totals, 1)))
    base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, 0, num-max(1, cats.length()), ylo, yhi, false)
    n = cats.length()
    if n == 0:
      base
    else:
      slot-w = pw / n
      bar-w = num-max(4, slot-w * 0.7)
      for fold(sc :: I.Image from base, i :: Number from range(0, n)):
        g = groups.get(i)
        cx = px0 + ((i + 0.5) * slot-w)
        {_; _; sc-grp} = for fold(
          gst :: {Number; Number; I.Image} from {0; 0; sc},
          v :: Number from g
        ):
          j = gst.{0}
          cum = gst.{1}
          cur-sc = gst.{2}
          pos-v = num-max(0, v)
          y0 = map-to-px-y(cum, ylo, yhi, py0, ph)
          y1 = map-to-px-y(cum + pos-v, ylo, yhi, py0, ph)
          bh = num-max(1, num-abs(y0 - y1))
          bcol = palette-at(j, cfg.colors)
          next-sc = I.place-image(I.rectangle(bar-w, bh, "solid", bcol), cx, (y0 + y1) / 2, cur-sc)
          {j + 1; cum + pos-v; next-sc}
        end
        I.place-image(I.text(cats.get(i), 9, C.color(60, 60, 60, 1)), cx, py0 + ph + 12, sc-grp)
      end
    end
  else:
    flat = for fold(acc :: List<Number> from empty, g :: List<Number> from groups):
      g.append(acc)
    end
    px0 = 64
    py0 = 44
    pw = num-max(40, wcfg.width - 96)
    ph = num-max(40, wcfg.height - 88)
    {ylo; yhi} = non-zero-span(num-min(0, list-min-def(flat, 0)), num-max(1, list-max-def(flat, 1)))
    base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, 0, num-max(1, cats.length()), ylo, yhi, false)
    n = cats.length()
    if n == 0:
      base
    else:
      slot-w = pw / n
      y-zero = map-to-px-y(0, ylo, yhi, py0, ph)
      for fold(sc :: I.Image from base, i :: Number from range(0, n)):
        g = groups.get(i)
        m = num-max(1, g.length())
        grp-w = slot-w * 0.8
        sub-w = num-max(2, grp-w / m)
        gx0 = px0 + (i * slot-w) + (slot-w * 0.1)
        sc-grp = for fold(sc-in :: I.Image from sc, j :: Number from range(0, g.length())):
          v = g.get(j)
          yv = map-to-px-y(v, ylo, yhi, py0, ph)
          bh = num-max(1, num-abs(y-zero - yv))
          cx = gx0 + ((j + 0.5) * sub-w)
          cy = (y-zero + yv) / 2
          I.place-image(I.rectangle(sub-w, bh, "solid", palette-at(j, cfg.colors)), cx, cy, sc-in)
        end
        I.place-image(I.text(cats.get(i), 9, C.color(60, 60, 60, 1)), px0 + ((i + 0.5) * slot-w), py0 + ph + 12, sc-grp)
      end
    end
  end
end

fun render-pie-window(
  cats :: List<String>,
  vals :: List<Number>,
  offsets :: List<Number>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  base = draw-base-canvas(wcfg)
  pos-vals = vals.map(lam(v :: Number) -> Number: num-max(0, v) end)
  total = for fold(s :: Number from 0, v :: Number from pos-vals): s + v end
  if (cats.length() == 0) or (total <= 0):
    base
  else:
    cx = wcfg.width * 0.42
    cy = wcfg.height * 0.53
    rad = num-max(24, num-min(wcfg.width, wcfg.height) * 0.32)
    n = cats.length()
    {_; sc-slices} = for fold(
      st :: {Number; I.Image} from {cfg.start-angle; base},
      i :: Number from range(0, n)
    ):
      ang0 = st.{0}
      sc = st.{1}
      v = pos-vals.get(i)
      sweep = (v / total) * 360
      bcol = palette-at(i, cfg.colors)
      off = if i < offsets.length(): num-max(0, offsets.get(i)) else: 0 end
      mid-rad = ((ang0 + (sweep / 2)) * ~3.141592653589793) / 180
      dx = off * rad * 0.4 * num-cos(mid-rad)
      dy = (0 - (off * rad * 0.4)) * num-sin(mid-rad)
      w-img = if sweep <= 0.01:
        I.empty-image
      else:
        I.rotate(ang0, I.center-pinhole(I.wedge(rad, sweep, "solid", bcol)))
      end
      sc1 = I.place-image(w-img, cx + dx, cy + dy, sc)
      leg-y = 56 + (i * 18)
      sc2 = if leg-y < (wcfg.height - 24):
        sw = I.place-image(I.square(10, "solid", bcol), wcfg.width - 135, leg-y, sc1)
        I.place-image(I.text(cats.get(i), 10, C.black), wcfg.width - 80, leg-y, sw)
      else:
        sc1
      end
      {ang0 + sweep; sc2}
    end
    if cfg.piehole > 0:
      hole-r = rad * num-min(0.85, cfg.piehole)
      I.place-image(I.circle(hole-r, "solid", wcfg.bg-color), cx, cy, sc-slices)
    else:
      sc-slices
    end
  end
end

fun render-hist-window(
  vals :: List<Number>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  cases(List<Number>) vals:
    | empty => draw-base-canvas(wcfg)
    | link(_, _) =>
      lo = cases(Option<Number>) wcfg.x-min: | some(v) => v | none => list-min-def(vals, 0) end
      hi-raw = cases(Option<Number>) wcfg.x-max: | some(v) => v | none => list-max-def(vals, 1) end
      {xlo; xhi} = non-zero-span(lo, hi-raw)
      nb0 = cases(Option<Number>) wcfg.num-bins:
        | some(b) => b
        | none =>
          cases(Option<Number>) cfg.max-num-bins:
            | some(b) => b
            | none =>
              cases(Option<Number>) cfg.min-num-bins:
                | some(b) => b
                | none =>
                  cases(Option<Number>) cfg.bin-width:
                    | some(bw) => num-max(1, num-ceiling((xhi - xlo) / bw))
                    | none => 6
                  end
              end
          end
      end
      nb = num-max(1, nb0)
      bw = (xhi - xlo) / nb
      counts = for map(b :: Number from range(0, nb)):
        b-lo = xlo + (b * bw)
        b-hi = b-lo + bw
        vals.filter(lam(v :: Number) -> Boolean:
          if b == (nb - 1):
            (v >= b-lo) and (v <= b-hi)
          else:
            (v >= b-lo) and (v < b-hi)
          end
        end).length()
      end
      cats = for map(b :: Number from range(0, nb)):
        fmt-tick(xlo + (b * bw))
      end
      col = series-color(cfg, 0)
      render-bar-window(cats, counts, cfg.{ color: some(col) }, wcfg)
  end
end

fun quantile-sorted(sorted :: List<Number>, q :: Number) -> Number:
  n = sorted.length()
  if n == 0:
    0
  else if n == 1:
    sorted.get(0)
  else:
    pos = q * (n - 1)
    lo-i = num-floor(pos)
    hi-i = num-min(n - 1, lo-i + 1)
    frac = pos - lo-i
    (sorted.get(lo-i) * (1 - frac)) + (sorted.get(hi-i) * frac)
  end
end

fun render-box-window(
  cats :: List<String>,
  samples :: List<List<Number>>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  non-empty = samples.filter(lam(s :: List<Number>) -> Boolean: s.length() > 0 end)
  flat = for fold(acc :: List<Number> from empty, s :: List<Number> from non-empty):
    s.append(acc)
  end
  px0 = 64
  py0 = 44
  pw = num-max(40, wcfg.width - 96)
  ph = num-max(40, wcfg.height - 88)
  lo0 = cases(Option<Number>) wcfg.y-min: | some(v) => v | none => list-min-def(flat, 0) end
  hi0 = cases(Option<Number>) wcfg.y-max: | some(v) => v | none => list-max-def(flat, 10) end
  {ylo; yhi} = non-zero-span(lo0, hi0)
  base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, 0, num-max(1, samples.length()), ylo, yhi, false)
  n = samples.length()
  if n == 0:
    base
  else:
    slot-w = pw / n
    box-w = num-max(8, slot-w * 0.45)
    col = series-color(cfg, 0)
    for fold(sc :: I.Image from base, i :: Number from range(0, n)):
      s = sort-nums(samples.get(i))
      cx = px0 + ((i + 0.5) * slot-w)
      lbl = if i < cats.length(): cats.get(i) else: num-to-string(i + 1) end
      sc-lbl = I.place-image(I.text(lbl, 9, C.color(60, 60, 60, 1)), cx, py0 + ph + 12, sc)
      if s.length() == 0:
        sc-lbl
      else:
        v-min = s.get(0)
        v-q1 = quantile-sorted(s, 0.25)
        v-med = quantile-sorted(s, 0.5)
        v-q3 = quantile-sorted(s, 0.75)
        v-max = s.get(s.length() - 1)
        y-min = map-to-px-y(v-min, ylo, yhi, py0, ph)
        y-q1 = map-to-px-y(v-q1, ylo, yhi, py0, ph)
        y-med = map-to-px-y(v-med, ylo, yhi, py0, ph)
        y-q3 = map-to-px-y(v-q3, ylo, yhi, py0, ph)
        y-max = map-to-px-y(v-max, ylo, yhi, py0, ph)
        sc1 = I.scene-line(sc-lbl, cx, y-min, cx, y-max, C.black)
        bh = num-max(2, num-abs(y-q1 - y-q3))
        sc2 = I.place-image(I.rectangle(box-w, bh, "solid", col), cx, (y-q1 + y-q3) / 2, sc1)
        I.scene-line(sc2, cx - (box-w / 2), y-med, cx + (box-w / 2), y-med, C.black)
      end
    end
  end
end

fun render-cat-dot-window(
  cats :: List<String>,
  opt-imgs :: Option<List<I.Image>>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  px0 = 64
  py0 = 44
  pw = num-max(40, wcfg.width - 96)
  ph = num-max(40, wcfg.height - 88)
  n = cats.length()
  pairs :: List<{String; Option<I.Image>}> = for map(i :: Number from range(0, n)):
    im-opt = cases(Option<List<I.Image>>) opt-imgs:
      | some(ims) => some(ims.get(i))
      | none => none
    end
    {cats.get(i); im-opt}
  end
  sorted-pairs = pairs.sort-by(
    lam(a :: {String; Option<I.Image>}, b :: {String; Option<I.Image>}) -> Boolean:
      a.{0} < b.{0}
    end,
    lam(a :: {String; Option<I.Image>}, b :: {String; Option<I.Image>}) -> Boolean:
      a.{0} == b.{0}
    end
  )
  unique-cats = for fold(acc :: List<String> from empty, p :: {String; Option<I.Image>} from sorted-pairs):
    if acc.member(p.{0}): acc else: link(p.{0}, acc) end
  end.reverse()
  counts = for map(c :: String from unique-cats):
    sorted-pairs.filter(lam(p :: {String; Option<I.Image>}) -> Boolean: p.{0} == c end).length()
  end
  max-cnt = num-max(1, list-max-def(counts, 1))
  base = draw-xy-axes(draw-base-canvas(wcfg), wcfg, px0, py0, pw, ph, 0, num-max(1, unique-cats.length()), 0, max-cnt, false)
  uc-len = unique-cats.length()
  if uc-len == 0:
    base
  else:
    slot-w = pw / uc-len
    col = series-color(cfg, 0)
    r = num-max(3, cfg.point-size)
    for fold(sc :: I.Image from base, ci :: Number from range(0, uc-len)):
      cat = unique-cats.get(ci)
      cx = px0 + ((ci + 0.5) * slot-w)
      matching = sorted-pairs.filter(lam(p :: {String; Option<I.Image>}) -> Boolean: p.{0} == cat end)
      sc-dots = for fold(sc-in :: I.Image from sc, k :: Number from range(0, matching.length())):
        py = (py0 + ph) - (((k + 0.5) / (max-cnt + 0.5)) * ph)
        marker = cases(Option<I.Image>) matching.get(k).{1}:
          | some(im) => scale-marker-img(im, cfg)
          | none => I.circle(r, "solid", col)
        end
        I.place-image(marker, cx, py, sc-in)
      end
      I.place-image(I.text(cat, 9, C.color(60, 60, 60, 1)), cx, py0 + ph + 12, sc-dots)
    end
  end
end

fun render-num-dot-window(
  vals :: List<Number>,
  lbls :: List<String>,
  opt-imgs :: Option<List<I.Image>>,
  cfg :: SeriesConfig,
  wcfg :: WindowConfig
) -> I.Image:
  ys = vals.map(lam(_ :: Number) -> Number: 1 end)
  ds = data-series(sp-scatter(vals, ys, lbls, opt-imgs), cfg)
  render-xy-window([list: ds], wcfg.{ y-min: some(0), y-max: some(2) })
end

fun render-window-image(series-list :: List<DataSeries>, wcfg :: WindowConfig) -> I.Image:
  if (wcfg.width <= 0) or (wcfg.height <= 0):
    raise("render: width and height must be positive")
  else:
    raw-img = cases(List<DataSeries>) series-list:
      | empty => draw-base-canvas(wcfg)
      | link(first-ds, rest-ds) =>
        cases(List<DataSeries>) rest-ds:
          | link(_, _) => render-xy-window(series-list, wcfg)
          | empty =>
            cases(DataSeries) first-ds:
              | data-series(p, cfg) =>
                cases(SeriesPayload) p:
                  | sp-bar(cats, vals, _) => render-bar-window(cats, vals, cfg, wcfg)
                  | sp-multi-bar(cats, grps, _, stk) => render-multi-bar-window(cats, grps, stk, cfg, wcfg)
                  | sp-pie(cats, vals, offs, _) => render-pie-window(cats, vals, offs, cfg, wcfg)
                  | sp-hist(_, vals, _) => render-hist-window(vals, cfg, wcfg)
                  | sp-box(cats, samples) => render-box-window(cats, samples, cfg, wcfg)
                  | sp-cat-dot(cats, opt-imgs) => render-cat-dot-window(cats, opt-imgs, cfg, wcfg)
                  | sp-num-dot(vals, lbls, opt-imgs) => render-num-dot-window(vals, lbls, opt-imgs, cfg, wcfg)
                  | else => render-xy-window(series-list, wcfg)
                end
            end
        end
    end
    I.center-pinhole(raw-img)
  end
end

data ChartWindow:
  | chart-window(series :: List<DataSeries>, cfg :: WindowConfig)
sharing:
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
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-min: some(v), x-min: some(v) })
    end
  end,
  method max(self, v :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-max: some(v), x-max: some(v) })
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
      | chart-window(s, cfg) => chart-window(s, cfg.{ bg-color: c })
    end
  end,
  method border-size(self, bsz :: Number) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ border-size: bsz })
    end
  end,
  method border-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ border-color: c })
    end
  end,
  method show-gridlines(self, flag :: Boolean) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ show-gridlines: flag })
    end
  end,
  method gridlines-color(self, c :: C.Color) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ gridlines-color: c })
    end
  end,
  method x-axis-type(self, at :: AxisType) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ x-axis-type: at })
    end
  end,
  method y-axis-type(self, at :: AxisType) -> ChartWindow:
    cases(ChartWindow) self:
      | chart-window(s, cfg) => chart-window(s, cfg.{ y-axis-type: at })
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
      | chart-window(s, cfg) => render-window-image(s, cfg)
    end
  end,
  method display(self) -> I.Image:
    img = self.get-image()
    _ = prim-host-render-image(img)
    img
  end,
  method get-spec(self) -> String:
    cases(ChartWindow) self:
      | chart-window(s, cfg) =>
        _ = if (cfg.width <= 0) or (cfg.height <= 0):
          raise("render: width and height must be positive")
        else:
          nothing
        end
        "{\"title\":\"" + cfg.title + "\",\"width\":" + num-to-string(cfg.width) + ",\"height\":" + num-to-string(cfg.height) + ",\"series\":" + num-to-string(s.length()) + "}"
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
  if (xs.length() <> ys.length()) or (xs.length() <> lbls.length()):
    raise("labeled-scatter-plot: labels, xs, and ys should have the same length")
  else:
    data-series(sp-scatter(xs, ys, lbls, none), default-series-cfg)
  end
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
  if (xs.length() <> ys.length()) or (xs.length() <> imgs.length()):
    raise("image-scatter-plot: images, xs, and ys should have the same length")
  else:
    data-series(sp-scatter(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), some(imgs)), default-series-cfg)
  end
end

fun line-plot-from-list(xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  if xs.length() <> ys.length():
    raise("line-plot: xs and ys should have the same length")
  else:
    data-series(sp-line(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), none), default-series-cfg)
  end
end

fun labeled-line-plot-from-list(lbls :: List<String>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> lbls.length()):
    raise("labeled-line-plot: labels, xs, and ys should have the same length")
  else:
    data-series(sp-line(xs, ys, lbls, none), default-series-cfg)
  end
end

fun image-line-plot-from-list(imgs :: List<I.Image>, xs :: List<Number>, ys :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> imgs.length()):
    raise("image-line-plot: images, xs, and ys should have the same length")
  else:
    data-series(sp-line(xs, ys, xs.map(lam(_ :: Number) -> String: "" end), some(imgs)), default-series-cfg)
  end
end

fun function-plot-from-list(fn :: (Number -> Number)) -> DataSeries:
  data-series(sp-func(fn), default-series-cfg)
end

fun interval-chart-from-list(xs :: List<Number>, ys :: List<Number>, deltas :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> deltas.length()):
    raise("interval-chart: xs, ys, and deltas should have the same length")
  else:
    data-series(sp-interval(xs, ys, deltas, xs.map(lam(_ :: Number) -> String: "" end)), default-series-cfg)
  end
end

fun labeled-interval-chart-from-list(lbls :: List<String>, xs :: List<Number>, ys :: List<Number>, deltas :: List<Number>) -> DataSeries:
  if (xs.length() <> ys.length()) or (xs.length() <> deltas.length()) or (xs.length() <> lbls.length()):
    raise("labeled-interval-chart: labels, xs, ys, and deltas should have the same length")
  else:
    data-series(sp-interval(xs, ys, deltas, lbls), default-series-cfg)
  end
end

fun bar-chart-from-list(cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if cats.length() <> vals.length():
    raise("bar-chart: categories and values should have the same length")
  else:
    data-series(sp-bar(cats, vals, none), default-series-cfg)
  end
end

fun image-bar-chart-from-list(imgs :: List<I.Image>, cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if (cats.length() <> vals.length()) or (cats.length() <> imgs.length()):
    raise("image-bar-chart: images, categories, and values should have the same length")
  else:
    data-series(sp-bar(cats, vals, some(imgs)), default-series-cfg)
  end
end

fun freq-bar-chart-from-list(items :: List<String>) -> DataSeries:
  unique-items = for fold(acc :: List<String> from empty, s :: String from items):
    if acc.member(s): acc else: link(s, acc) end
  end.reverse()
  counts = for map(u :: String from unique-items):
    items.filter(lam(x :: String) -> Boolean: x == u end).length()
  end
  data-series(sp-bar(unique-items, counts, none), default-series-cfg)
end

fun grouped-bar-chart-from-list(cats :: List<String>, groups :: List<List<Number>>, legends :: List<String>) -> DataSeries:
  if cats.length() <> groups.length():
    raise("grouped-bar-chart: categories and groups should have the same length")
  else:
    data-series(sp-multi-bar(cats, groups, legends, false), default-series-cfg.{ stacking: grouped })
  end
end

fun stacked-bar-chart-from-list(cats :: List<String>, groups :: List<List<Number>>, legends :: List<String>) -> DataSeries:
  if cats.length() <> groups.length():
    raise("stacked-bar-chart: categories and groups should have the same length")
  else:
    data-series(sp-multi-bar(cats, groups, legends, true), default-series-cfg.{ stacking: absolute })
  end
end

fun pie-chart-from-list(cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if cats.length() <> vals.length():
    raise("pie-chart: labels and values should have the same length")
  else:
    data-series(sp-pie(cats, vals, cats.map(lam(_ :: String) -> Number: 0 end), none), default-series-cfg)
  end
end

fun exploding-pie-chart-from-list(cats :: List<String>, vals :: List<Number>, offsets :: List<Number>) -> DataSeries:
  if (cats.length() <> vals.length()) or (cats.length() <> offsets.length()):
    raise("exploding-pie-chart: labels, values, and offsets should have the same length")
  else:
    data-series(sp-pie(cats, vals, offsets, none), default-series-cfg)
  end
end

fun image-pie-chart-from-list(imgs :: List<I.Image>, cats :: List<String>, vals :: List<Number>) -> DataSeries:
  if (cats.length() <> vals.length()) or (cats.length() <> imgs.length()):
    raise("image-pie-chart: images, labels, and values should have the same length")
  else:
    data-series(sp-pie(cats, vals, cats.map(lam(_ :: String) -> Number: 0 end), some(imgs)), default-series-cfg)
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

fun box-plot-from-list(samples :: List<List<Number>>) -> DataSeries:
  cats = for map(i :: Number from range(0, samples.length())):
    "Box " + num-to-string(i + 1)
  end
  data-series(sp-box(cats, samples), default-series-cfg)
end

fun labeled-box-plot-from-list(cats :: List<String>, samples :: List<List<Number>>) -> DataSeries:
  if cats.length() <> samples.length():
    raise("labeled-box-plot: labels and samples should have the same length")
  else:
    data-series(sp-box(cats, samples), default-series-cfg)
  end
end

fun dot-chart-from-list(cats :: List<String>) -> DataSeries:
  data-series(sp-cat-dot(cats, none), default-series-cfg)
end

fun image-dot-chart-from-list(imgs :: List<I.Image>, cats :: List<String>) -> DataSeries:
  if imgs.length() <> cats.length():
    raise("image-dot-chart: images and categories should have the same length")
  else:
    data-series(sp-cat-dot(cats, some(imgs)), default-series-cfg)
  end
end

fun num-dot-chart-from-list(vals :: List<Number>) -> DataSeries:
  data-series(sp-num-dot(vals, vals.map(lam(_ :: Number) -> String: "" end), none), default-series-cfg)
end

fun labeled-num-dot-chart-from-list(lbls :: List<String>, vals :: List<Number>) -> DataSeries:
  if lbls.length() <> vals.length():
    raise("labeled-num-dot-chart: labels and values should have the same length")
  else:
    data-series(sp-num-dot(vals, lbls, none), default-series-cfg)
  end
end

fun image-num-dot-chart-from-list(imgs :: List<I.Image>, vals :: List<Number>) -> DataSeries:
  if imgs.length() <> vals.length():
    raise("image-num-dot-chart: images and values should have the same length")
  else:
    data-series(sp-num-dot(vals, vals.map(lam(_ :: Number) -> String: "" end), some(imgs)), default-series-cfg)
  end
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
