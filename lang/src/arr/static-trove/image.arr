provide *
provide-types *

include lists
include option
include image-structs
import arrays as A
import equality as EQ
import valueskeleton as VS
import js-file("image-lib") as IL

type ImageColor = Any
type ImageMode = Union<FillMode, Union<String, Number>>
type ImageXPlace = Union<XPlace, String>
type ImageYPlace = Union<YPlace, String>
type ImageFontFamily = Union<FontFamily, String>
type ImageFontStyle = Union<FontStyle, String>
type ImageFontWeight = Union<FontWeight, String>

PI-IMG = 884279719003555 / 281474976710656

fun deg-to-rad(d :: Number) -> Number:
  (d * PI-IMG) / 180
end

fun is-angle(x :: Any) -> Boolean:
  if is-number(x):
    n = str-parse-num(to-string(x))
    (n >= 0) and (n < 360)
  else:
    false
  end
end

fun is-side-count(x :: Any) -> Boolean:
  if is-number(x):
    n = str-parse-num(to-string(x))
    num-is-integer(n) and not(num-is-roughnum(n)) and (n >= 3)
  else:
    false
  end
end

fun is-step-count(x :: Any) -> Boolean:
  if is-number(x):
    n = str-parse-num(to-string(x))
    num-is-integer(n) and not(num-is-roughnum(n)) and (n >= 1)
  else:
    false
  end
end

fun is-image-color(x :: Any) -> Boolean:
  if is-Color(x):
    true
  else if is-string(x):
    is-some(name-to-color(to-string(x)))
  else:
    false
  end
end

fun is-mode(x :: Any) -> Boolean:
  if is-FillMode(x):
    true
  else if is-string(x):
    ms = string-to-lower(to-string(x))
    (ms == "solid") or (ms == "outline")
  else if is-number(x):
    v = str-parse-num(to-string(x))
    (v >= 0) and (v <= 255)
  else:
    false
  end
end

fun is-x-place(x :: Any) -> Boolean:
  if is-XPlace(x):
    true
  else if is-string(x):
    s = string-to-lower(to-string(x))
    (s == "left") or (s == "right") or (s == "middle") or (s == "center") or (s == "pinhole")
  else:
    false
  end
end

fun is-y-place(x :: Any) -> Boolean:
  if is-YPlace(x):
    true
  else if is-string(x):
    s = string-to-lower(to-string(x))
    (s == "top") or (s == "bottom") or (s == "middle") or (s == "center") or (s == "pinhole") or (s == "baseline")
  else:
    false
  end
end

fun resolve-color-str(name :: String) -> Color:
  color-named(name)
end

fun trim-ws(s :: String) -> String:
  len = string-length(s)
  fun left-idx(i :: Number) -> Number:
    if i >= len: i
    else if string-char-at(s, i) == " ": left-idx(i + 1)
    else: i
    end
  end
  fun right-idx(j :: Number, l :: Number) -> Number:
    if j <= l: l
    else if string-char-at(s, j - 1) == " ": right-idx(j - 1, l)
    else: j
    end
  end
  l = left-idx(0)
  r = right-idx(len, l)
  string-substring(s, l, r)
end

fun split-comma-trimmed(s :: String) -> List<String>:
  fun loop(rem :: String) -> List<String>:
    idx = string-index-of(rem, ",")
    if idx < 0:
      [list: trim-ws(rem)]
    else:
      link(
        trim-ws(string-substring(rem, 0, idx)),
        loop(string-substring(rem, idx + 1, string-length(rem))))
    end
  end
  loop(s)
end

fun parse-color-repr(c :: Any) -> Color:
  s = to-string(c)
  if string-starts-with(s, "color(") and string-ends-with(s, ")"):
    inner = string-substring(s, 6, string-length(s) - 1)
    parts = split-comma-trimmed(inner)
    if parts.length() == 4:
      r = str-parse-num(parts.get(0))
      g = str-parse-num(parts.get(1))
      b = str-parse-num(parts.get(2))
      a = str-parse-num(parts.get(3))
      color(r, g, b, a)
    else:
      black
    end
  else:
    black
  end
end

fun coerce-color(c :: ImageColor) -> Color:
  if is-string(c):
    resolve-color-str(to-string(c))
  else if is-Color(c):
    parse-color-repr(c)
  else:
    raise("Expected a Color or color name string, got " + to-repr(c))
  end
end

fun normalize-mode(m :: ImageMode) -> {String; Number}:
  if is-string(m):
    ms = string-to-lower(to-string(m))
    if ms == "solid": {"solid"; 1}
    else if ms == "outline": {"outline"; 1}
    else: raise("Unknown fill mode: " + to-string(m))
    end
  else if is-number(m):
    v = str-parse-num(to-string(m))
    if (v < 0) or (v > 255):
      raise("Fade number must be between 0 and 255")
    else if v <= 1:
      {"solid"; v}
    else:
      {"solid"; v / 255}
    end
  else if is-mode-solid(m):
    {"solid"; 1}
  else if is-mode-outline(m):
    {"outline"; 1}
  else:
    s = to-string(m)
    if string-starts-with(s, "mode-fade(") and string-ends-with(s, ")"):
      v = str-parse-num(trim-ws(string-substring(s, 10, string-length(s) - 1)))
      {"solid"; num-max(0, num-min(1, v))}
    else:
      {"solid"; 1}
    end
  end
end

fun normalize-xplace(xp :: ImageXPlace) -> String:
  if is-string(xp):
    s = string-to-lower(to-string(xp))
    if (s == "center") or (s == "middle"): "middle"
    else if (s == "left") or (s == "right") or (s == "pinhole"): s
    else: raise("Unknown XPlace: " + to-string(xp))
    end
  else if is-x-left(xp): "left"
  else if is-x-middle(xp): "middle"
  else if is-x-pinhole(xp): "pinhole"
  else if is-x-right(xp): "right"
  else: "middle"
  end
end

fun normalize-yplace(yp :: ImageYPlace) -> String:
  if is-string(yp):
    s = string-to-lower(to-string(yp))
    if (s == "center") or (s == "middle"): "center"
    else if (s == "top") or (s == "bottom") or (s == "pinhole") or (s == "baseline"): s
    else: raise("Unknown YPlace: " + to-string(yp))
    end
  else if is-y-top(yp): "top"
  else if is-y-center(yp): "center"
  else if is-y-pinhole(yp): "pinhole"
  else if is-y-baseline(yp): "baseline"
  else if is-y-bottom(yp): "bottom"
  else: "center"
  end
end

fun normalize-font-family(ff :: ImageFontFamily) -> String:
  if is-string(ff):
    s = string-to-lower(to-string(ff))
    if (s == "roman") or (s == "serif"): "serif"
    else if (s == "modern") or (s == "monospace"): "monospace"
    else if (s == "script") or (s == "cursive"): "cursive"
    else if (s == "decorative") or (s == "fantasy"): "fantasy"
    else if s == "optimer": "Optimer"
    else: "sans-serif"
    end
  else if is-ff-roman(ff): "serif"
  else if is-ff-modern(ff): "monospace"
  else if is-ff-script(ff): "cursive"
  else if is-ff-decorative(ff): "fantasy"
  else: "sans-serif"
  end
end

fun normalize-font-style(fs :: ImageFontStyle) -> String:
  if is-string(fs):
    s = string-to-lower(to-string(fs))
    if s == "italic": "italic"
    else if (s == "slant") or (s == "oblique"): "slant"
    else: "normal"
    end
  else if is-fs-italic(fs): "italic"
  else if is-fs-slant(fs): "slant"
  else: "normal"
  end
end

fun normalize-font-weight(fw :: ImageFontWeight) -> String:
  if is-string(fw):
    s = string-to-lower(to-string(fw))
    if s == "bold": "bold"
    else if (s == "light") or (s == "lighter"): "light"
    else: "normal"
    end
  else if is-fw-bold(fw): "bold"
  else if is-fw-light(fw): "light"
  else: "normal"
  end
end

data Image:
  | img-empty
  | img-ellipse(w :: Number, h :: Number, px :: Number, py :: Number, mode :: String, alpha :: Number, c :: Color)
  | img-wedge(w :: Number, h :: Number, px :: Number, py :: Number, rad :: Number, angle :: Number, mode :: String, alpha :: Number, c :: Color)
  | img-rect(w :: Number, h :: Number, px :: Number, py :: Number, mode :: String, alpha :: Number, c :: Color)
  | img-polygon(w :: Number, h :: Number, px :: Number, py :: Number, pts :: List<{Number; Number}>, ptsPerComp :: Number, mode :: String, alpha :: Number, c :: Color)
  | img-line(w :: Number, h :: Number, px :: Number, py :: Number, x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number, c :: Color)
  | img-text(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, txt :: String, size :: Number, c :: Color, face :: String, family :: String, style :: String, weight :: String, underline :: Boolean)
  | img-overlay(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, top :: Image, topDx :: Number, topDy :: Number, bot :: Image, botDx :: Number, botDy :: Number, clipToBot :: Boolean)
  | img-rotate(w :: Number, h :: Number, px :: Number, py :: Number, deg :: Number, tx :: Number, ty :: Number, inner :: Image)
  | img-scale(w :: Number, h :: Number, px :: Number, py :: Number, sx :: Number, sy :: Number, inner :: Image)
  | img-crop(w :: Number, h :: Number, px :: Number, py :: Number, cx :: Number, cy :: Number, cw :: Number, ch :: Number, inner :: Image)
  | img-frame(w :: Number, h :: Number, px :: Number, py :: Number, inner :: Image, isScene :: Boolean)
  | img-pinhole(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, drawMark :: Boolean, inner :: Image)
  | img-bitmap(w :: Number, h :: Number, px :: Number, py :: Number, pixels :: RawArray<Number>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str("<image>")
  end,
  method _equals(self, other :: Image, _eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    if IL.images-equal(self, other):
      EQ.Equal
    else:
      EQ.NotEqual("images differ", self, other)
    end
  end
end

is-image = is-Image
empty-image = img-empty

fun image-raw-width(img :: Image) -> Number:
  cases (Image) img:
    | img-empty => 0
    | img-ellipse(w, _, _, _, _, _, _) => w
    | img-wedge(w, _, _, _, _, _, _, _, _) => w
    | img-rect(w, _, _, _, _, _, _) => w
    | img-polygon(w, _, _, _, _, _, _, _, _) => w
    | img-line(w, _, _, _, _, _, _, _, _) => w
    | img-text(w, _, _, _, _, _, _, _, _, _, _, _, _) => w
    | img-overlay(w, _, _, _, _, _, _, _, _, _, _, _) => w
    | img-rotate(w, _, _, _, _, _, _, _) => w
    | img-scale(w, _, _, _, _, _, _) => w
    | img-crop(w, _, _, _, _, _, _, _, _) => w
    | img-frame(w, _, _, _, _, _) => w
    | img-pinhole(w, _, _, _, _, _, _) => w
    | img-bitmap(w, _, _, _, _) => w
  end
end

fun image-raw-height(img :: Image) -> Number:
  cases (Image) img:
    | img-empty => 0
    | img-ellipse(_, h, _, _, _, _, _) => h
    | img-wedge(_, h, _, _, _, _, _, _, _) => h
    | img-rect(_, h, _, _, _, _, _) => h
    | img-polygon(_, h, _, _, _, _, _, _, _) => h
    | img-line(_, h, _, _, _, _, _, _, _) => h
    | img-text(_, h, _, _, _, _, _, _, _, _, _, _, _) => h
    | img-overlay(_, h, _, _, _, _, _, _, _, _, _, _) => h
    | img-rotate(_, h, _, _, _, _, _, _) => h
    | img-scale(_, h, _, _, _, _, _) => h
    | img-crop(_, h, _, _, _, _, _, _, _) => h
    | img-frame(_, h, _, _, _, _) => h
    | img-pinhole(_, h, _, _, _, _, _) => h
    | img-bitmap(_, h, _, _, _) => h
  end
end

fun image-width(img :: Image) -> Number:
  num-round(num-exact(image-raw-width(img)))
end

fun image-height(img :: Image) -> Number:
  num-round(num-exact(image-raw-height(img)))
end

fun image-pinhole-x(img :: Image) -> Number:
  cases (Image) img:
    | img-empty => 0
    | img-ellipse(_, _, px, _, _, _, _) => px
    | img-wedge(_, _, px, _, _, _, _, _, _) => px
    | img-rect(_, _, px, _, _, _, _) => px
    | img-polygon(_, _, px, _, _, _, _, _, _) => px
    | img-line(_, _, px, _, _, _, _, _, _) => px
    | img-text(_, _, px, _, _, _, _, _, _, _, _, _, _) => px
    | img-overlay(_, _, px, _, _, _, _, _, _, _, _, _) => px
    | img-rotate(_, _, px, _, _, _, _, _) => px
    | img-scale(_, _, px, _, _, _, _) => px
    | img-crop(_, _, px, _, _, _, _, _, _) => px
    | img-frame(_, _, px, _, _, _) => px
    | img-pinhole(_, _, px, _, _, _, _) => px
    | img-bitmap(_, _, px, _, _) => px
  end
end

fun image-pinhole-y(img :: Image) -> Number:
  cases (Image) img:
    | img-empty => 0
    | img-ellipse(_, _, _, py, _, _, _) => py
    | img-wedge(_, _, _, py, _, _, _, _, _) => py
    | img-rect(_, _, _, py, _, _, _) => py
    | img-polygon(_, _, _, py, _, _, _, _, _) => py
    | img-line(_, _, _, py, _, _, _, _, _) => py
    | img-text(_, _, _, py, _, _, _, _, _, _, _, _, _) => py
    | img-overlay(_, _, _, py, _, _, _, _, _, _, _, _) => py
    | img-rotate(_, _, _, py, _, _, _, _) => py
    | img-scale(_, _, _, py, _, _, _) => py
    | img-crop(_, _, _, py, _, _, _, _, _) => py
    | img-frame(_, _, _, py, _, _) => py
    | img-pinhole(_, _, _, py, _, _, _) => py
    | img-bitmap(_, _, _, py, _) => py
  end
end

fun has-alpha-baseline(img :: Image) -> Boolean:
  cases (Image) img:
    | img-text(_, _, _, _, _, _, _, _, _, _, _, _, _) => true
    | img-frame(_, _, _, _, inner, isScene) =>
      if isScene: false else: has-alpha-baseline(inner) end
    | img-pinhole(_, _, _, _, _, drawMark, inner) =>
      if drawMark: false else: has-alpha-baseline(inner) end
    | img-overlay(_, _, _, _, _, top, _, _, bot, _, _, clipToBot) =>
      if clipToBot: false else: has-alpha-baseline(top) or has-alpha-baseline(bot) end
    | else => false
  end
end

fun image-baseline(img :: Image) -> Number:
  cases (Image) img:
    | img-text(_, _, _, _, base, _, _, _, _, _, _, _, _) => base
    | img-overlay(_, _, _, _, base, _, _, _, _, _, _, _) => base
    | img-frame(_, _, _, _, inner, isScene) =>
      if isScene: image-height(img) else: image-baseline(inner) end
    | img-pinhole(_, _, _, _, base, drawMark, _) =>
      if drawMark: image-height(img) else: base end
    | else => image-height(img)
  end
end

fun check-non-neg(n :: Number, who :: String) -> Number:
  if n < 0:
    raise(who + ": expected non-negative number")
  else:
    n
  end
end

fun bbox-of-pts(pts :: List<{Number; Number}>) -> {Number; Number; Number; Number}:
  cases (List<{Number; Number}>) pts:
    | empty => {0; 0; 0; 0}
    | link(p0, rest) =>
      minX = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-min(acc, p.{0}) end, p0.{0}, rest)
      maxX = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-max(acc, p.{0}) end, p0.{0}, rest)
      minY = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-min(acc, p.{1}) end, p0.{1}, rest)
      maxY = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-max(acc, p.{1}) end, p0.{1}, rest)
      {minX; minY; maxX; maxY}
  end
end

fun shift-pts(pts :: List<{Number; Number}>, dx :: Number, dy :: Number) -> List<{Number; Number}>:
  pts.map(lam(p :: {Number; Number}) -> {Number; Number}: {p.{0} + dx; p.{1} + dy} end)
end

fun wedge-raw-vertices(r :: Number, angle :: Number) -> List<{Number; Number}>:
  effAng = num-remainder(angle, 360)
  endRad = deg-to-rad(effAng)
  endPt = {r * num-cos(endRad); (0 - r) * num-sin(endRad)}
  fun arc-pts(deg :: Number) -> List<{Number; Number}>:
    if deg >= angle:
      [list: endPt]
    else:
      ir = deg-to-rad(deg)
      link({r * num-cos(ir); (0 - r) * num-sin(ir)}, arc-pts(deg + 5))
    end
  end
  link({0; 0}, link({r; 0}, arc-pts(5)))
end

fun num-is-zero-any(x :: Number) -> Boolean:
  (x <= 0) and (x >= 0)
end

fun is-circle-ellipse(img :: Image) -> Boolean:
  cases (Image) img:
    | img-ellipse(w, h, _, _, _, _, _) => (w <= h) and (w >= h)
    | else => false
  end
end

fun image-vertices(img :: Image) -> List<{Number; Number}>:
  cases (Image) img:
    | img-empty => [list: {0; 0}]
    | img-polygon(_, _, _, _, pts, _, _, _, _) => pts
    | img-wedge(_, _, _, _, rad, angle, _, _, _) =>
      raw = wedge-raw-vertices(rad, angle)
      bb = bbox-of-pts(raw)
      shift-pts(raw, 0 - bb.{0}, 0 - bb.{1})
    | img-line(_, _, _, _, x1, y1, x2, y2, _) =>
      [list: {x1; y1}, {x2; y2}]
    | img-overlay(w, h, _, _, _, top, topDx, topDy, bot, botDx, botDy, clipToBot) =>
      if clipToBot:
        [list: {0; 0}, {w; 0}, {0; h}, {w; h}]
      else:
        append(shift-pts(image-vertices(top), topDx, topDy), shift-pts(image-vertices(bot), botDx, botDy))
      end
    | img-rotate(_, _, _, _, deg, tx, ty, inner) =>
      if is-circle-ellipse(inner):
        image-vertices(inner)
      else:
        rad = deg-to-rad(0 - deg)
        c = num-cos(rad)
        s = num-sin(rad)
        image-vertices(inner).map(
          lam(v :: {Number; Number}) -> {Number; Number}:
            {((v.{0} * c) - (v.{1} * s)) + tx; ((v.{0} * s) + (v.{1} * c)) + ty}
          end)
      end
    | img-scale(w, h, _, _, sx, sy, inner) =>
      dx = if sx < 0: w else: 0 end
      dy = if sy < 0: h else: 0 end
      image-vertices(inner).map(
        lam(v :: {Number; Number}) -> {Number; Number}:
          {(v.{0} * sx) + dx; (v.{1} * sy) + dy}
        end)
    | img-pinhole(_, _, _, _, _, _, inner) =>
      image-vertices(inner)
    | else =>
      rw = image-raw-width(img)
      rh = image-raw-height(img)
      [list: {0; 0}, {rw; 0}, {0; rh}, {rw; rh}]
  end
end

fun circle(radius :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  r = check-non-neg(radius, "circle")
  ma = normalize-mode(mode)
  d = 2 * r
  img-ellipse(d, d, r, r, ma.{0}, ma.{1}, coerce-color(col))
end

fun ellipse(width :: Number, height :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  w = check-non-neg(width, "ellipse")
  h = check-non-neg(height, "ellipse")
  ma = normalize-mode(mode)
  img-ellipse(w, h, w / 2, h / 2, ma.{0}, ma.{1}, coerce-color(col))
end

fun wedge(radius :: Number, angle :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  r = check-non-neg(radius, "wedge")
  ma = normalize-mode(mode)
  raw = wedge-raw-vertices(r, angle)
  bb = bbox-of-pts(raw)
  w = bb.{2} - bb.{0}
  h = bb.{3} - bb.{1}
  px = 0 - bb.{0}
  py = 0 - bb.{1}
  img-wedge(w, h, px, py, r, angle, ma.{0}, ma.{1}, coerce-color(col))
end

fun rectangle(width :: Number, height :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  w = check-non-neg(width, "rectangle")
  h = check-non-neg(height, "rectangle")
  ma = normalize-mode(mode)
  img-rect(w, h, w / 2, h / 2, ma.{0}, ma.{1}, coerce-color(col))
end

fun square(side :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  rectangle(side, side, mode, col)
end

fun build-poly-with-comp(rawPts :: List<{Number; Number}>, ptsPerComp :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  ma = normalize-mode(mode)
  cc = coerce-color(col)
  cases (List<{Number; Number}>) rawPts:
    | empty => img-empty
    | link(_, _) =>
      bb = bbox-of-pts(rawPts)
      w = bb.{2} - bb.{0}
      h = bb.{3} - bb.{1}
      shifted = shift-pts(rawPts, 0 - bb.{0}, 0 - bb.{1})
      cnt = shifted.length()
      sumX = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: acc + p.{0} end, 0, shifted)
      sumY = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: acc + p.{1} end, 0, shifted)
      img-polygon(w, h, sumX / cnt, sumY / cnt, shifted, ptsPerComp, ma.{0}, ma.{1}, cc)
  end
end

fun build-poly-from-raw-pts(rawPts :: List<{Number; Number}>, mode :: ImageMode, col :: ImageColor) -> Image:
  build-poly-with-comp(rawPts, num-max(1, rawPts.length()), mode, col)
end

fun point-to-xy(pt :: Point) -> {Number; Number}:
  cases (Point) pt:
    | point-xy(x, y) => {x; 0 - y}
    | point-polar(r, theta) =>
      rad = deg-to-rad(theta)
      {r * num-cos(rad); (0 - r) * num-sin(rad)}
  end
end

fun point-polygon(pts :: List<Point>, mode :: ImageMode, col :: ImageColor) -> Image:
  if pts.length() < 3:
    raise("There must be at least three points to make a polygon.")
  else:
    build-poly-from-raw-pts(pts.map(point-to-xy), mode, col)
  end
end

fun rhombus(side :: Number, angle :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "rhombus")
  halfRad = deg-to-rad(angle / 2)
  dx = s * num-sin(halfRad)
  dy = num-abs(s * num-cos(halfRad))
  build-poly-from-raw-pts([list: {dx; 0}, {2 * dx; dy}, {dx; 2 * dy}, {0; dy}], mode, col)
end

fun make-triangle-image(sideC :: Number, angleA :: Number, sideB :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  rad = deg-to-rad(angleA)
  thirdX = sideB * num-cos(rad)
  thirdY = sideB * num-sin(rad)
  offsetX = 0 - num-min(0, thirdX)
  pts =
    if thirdY > 0:
      [list: {offsetX; 0}, {offsetX + sideC; 0}, {offsetX + thirdX; thirdY}]
    else:
      [list: {offsetX; 0 - thirdY}, {offsetX + sideC; 0 - thirdY}, {offsetX + thirdX; 0}]
    end
  build-poly-from-raw-pts(pts, mode, col)
end

fun triangle(side :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "triangle")
  make-triangle-image(s, 300, s, mode, col)
end

fun right-triangle(side1 :: Number, side2 :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  w = check-non-neg(side1, "right-triangle")
  h = check-non-neg(side2, "right-triangle")
  make-triangle-image(w, 270, h, mode, col)
end

fun isosceles-triangle(side :: Number, angle :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "isosceles-triangle")
  angleAB = (180 - angle) / 2
  base = 2 * s * num-sin(deg-to-rad(angle) / 2)
  make-triangle-image(base, 360 - angleAB, s, mode, col)
end

fun triangle-angle-from-sides(sideA :: Number, sideB :: Number, sideC :: Number) -> Number:
  denom = 2 * sideB * sideC
  if num-is-zero-any(denom):
    0
  else:
    cosA = (((sideB * sideB) + (sideC * sideC)) - (sideA * sideA)) / denom
    (num-acos(num-max(-1, num-min(1, cosA))) * 180) / PI-IMG
  end
end

fun triangle-sss(a :: Number, b :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sa = check-non-neg(a, "triangle-sss")
  sb = check-non-neg(b, "triangle-sss")
  sc = check-non-neg(c, "triangle-sss")
  if ((sa + sb) < sc) or ((sc + sb) < sa) or ((sa + sc) < sb):
    raise("The given sides will not form a triangle")
  else:
    angA = triangle-angle-from-sides(sa, sb, sc)
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun triangle-ass(angA :: Number, b :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sb = check-non-neg(b, "triangle-ass")
  sc = check-non-neg(c, "triangle-ass")
  if angA > 180:
    raise("The given angle, side and side will not form a triangle")
  else:
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun triangle-sas(a :: Number, angB :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sa = check-non-neg(a, "triangle-sas")
  sc = check-non-neg(c, "triangle-sas")
  sb2 = ((sa * sa) + (sc * sc)) - (2 * sa * sc * num-cos(deg-to-rad(angB)))
  if sb2 <= 0:
    raise("The given side, angle and side will not form a triangle")
  else:
    sb = num-sqrt(sb2)
    angA = triangle-angle-from-sides(sa, sb, sc)
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun triangle-ssa(a :: Number, b :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sa = check-non-neg(a, "triangle-ssa")
  sb = check-non-neg(b, "triangle-ssa")
  if angC > 180:
    raise("The given side, side and angle will not form a triangle")
  else:
    sc2 = ((sa * sa) + (sb * sb)) - (2 * sa * sb * num-cos(deg-to-rad(angC)))
    if sc2 <= 0:
      raise("The given side, side and angle will not form a triangle")
    else:
      sc = num-sqrt(sc2)
      angA = triangle-angle-from-sides(sa, sb, sc)
      make-triangle-image(sc, angA, sb, mode, col)
    end
  end
end

fun triangle-aas(angA :: Number, angB :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sc = check-non-neg(c, "triangle-aas")
  angC = (180 - angA) - angB
  if angC <= 0:
    raise("The given angle, angle and side will not form a triangle")
  else:
    sb = (sc * num-sin(deg-to-rad(angB))) / num-sin(deg-to-rad(angC))
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun triangle-asa(angA :: Number, b :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sb = check-non-neg(b, "triangle-asa")
  angB = (180 - angA) - angC
  if angB <= 0:
    raise("The given angle, side and angle will not form a triangle")
  else:
    sc = (sb * num-sin(deg-to-rad(angC))) / num-sin(deg-to-rad(angB))
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun triangle-saa(a :: Number, angB :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  sa = check-non-neg(a, "triangle-saa")
  angA = (180 - angC) - angB
  if angA <= 0:
    raise("The given side, angle and angle will not form a triangle")
  else:
    hyp = sa / num-sin(deg-to-rad(angA))
    sc = hyp * num-sin(deg-to-rad(angC))
    sb = hyp * num-sin(deg-to-rad(angB))
    make-triangle-image(sc, angA, sb, mode, col)
  end
end

fun int-gcd(a :: Number, b :: Number) -> Number:
  if b == 0: a else: int-gcd(b, num-modulo(a, b)) end
end

fun make-regular-polygon-image(length :: Number, count :: Number, step :: Number, mode :: ImageMode, col :: ImageColor, flatBottom :: Boolean) -> Image:
  outerRadius = num-round(length / (2 * num-sin(PI-IMG / count)))
  adjust = (PI-IMG / 2) + (if flatBottom and (num-modulo(count, 2) == 0): (PI-IMG / count) else: 0 end)
  numComps = int-gcd(count, step)
  ptsPerComp = count / numComps
  angleStep = (2 * PI-IMG) / count
  pts = build-list(
    lam(idx :: Number) -> {Number; Number}:
      curComp = num-floor(idx / ptsPerComp)
      i = num-modulo(idx, ptsPerComp)
      rads = (curComp * angleStep) + ((i + 1) * step * angleStep)
      {num-round(outerRadius * num-cos(rads - adjust)); num-round(outerRadius * num-sin(rads - adjust))}
    end,
    count)
  build-poly-with-comp(pts, ptsPerComp, mode, col)
end

fun regular-polygon(side :: Number, count :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "regular-polygon")
  if not(num-is-integer(count)) or num-is-roughnum(count) or (count < 3):
    raise("regular-polygon: side count must be an integer >= 3")
  else:
    make-regular-polygon-image(s, count, 1, mode, col, true)
  end
end

fun radial-star(pointCount :: Number, outer :: Number, inner :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  if not(num-is-integer(pointCount)) or num-is-roughnum(pointCount) or (pointCount < 2):
    raise("radial-star: point-count must be an integer >= 2")
  else:
    n = pointCount
    ro = check-non-neg(outer, "radial-star")
    ri = check-non-neg(inner, "radial-star")
    maxR = num-max(ro, ri)
    oneDeg = PI-IMG / 180
    pts = build-list(
      lam(pt :: Number) -> {Number; Number}:
        rads = (((360 / (2 * n)) * pt) * oneDeg) - 0.5
        rad = if num-modulo(pt, 2) == 1: ri else: ro end
        {maxR + (num-sin(rads) * rad); maxR + (num-cos(rads) * rad)}
      end,
      (2 * n) + 1)
    build-poly-from-raw-pts(pts, mode, col)
  end
end

fun star-sized(pointCount :: Number, outer :: Number, inner :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  radial-star(pointCount, outer, inner, mode, col)
end

fun star(side :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "star")
  make-regular-polygon-image(s, 5, 2, mode, col, false)
end

fun star-polygon(side :: Number, count :: Number, step :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "star-polygon")
  if not(num-is-integer(count)) or num-is-roughnum(count) or (count < 3):
    raise("star-polygon: side-count must be an integer >= 3")
  else if not(num-is-integer(step)) or num-is-roughnum(step) or (step < 1):
    raise("star-polygon: step-count must be an integer >= 1")
  else if num-modulo(step, count) == 0:
    raise("star-polygon: step-count cannot be a multiple of side-count")
  else:
    make-regular-polygon-image(s, count, step, mode, col, false)
  end
end

fun line(x :: Number, y :: Number, col :: ImageColor) -> Image:
  w = num-abs(x)
  h = num-abs(y)
  x1 = if x >= 0: 0 else: w end
  y1 = if y >= 0: 0 else: h end
  x2 = if x >= 0: w else: 0 end
  y2 = if y >= 0: h else: 0 end
  img-line(w, h, w / 2, h / 2, x1, y1, x2, y2, coerce-color(col))
end

fun text-font(s :: String, size :: Number, col :: ImageColor, face :: String, family :: ImageFontFamily, style :: ImageFontStyle, weight :: ImageFontWeight, underline :: Boolean) -> Image:
  sz = check-non-neg(size, "text-font")
  famStr = normalize-font-family(family)
  stStr = normalize-font-style(style)
  wtStr = normalize-font-weight(weight)
  m = IL.measure-text(s, sz, face, famStr, stStr, wtStr, underline)
  w = m.{0}
  h = m.{1}
  base = m.{2}
  img-text(w, h, w / 2, base, base, s, sz, coerce-color(col), face, famStr, stStr, wtStr, underline)
end

fun text(s :: String, size :: Number, col :: ImageColor) -> Image:
  sz = check-non-neg(size, "text")
  m = IL.measure-text(s, sz, "normal", "Optimer", "", "", false)
  w = m.{0}
  h = m.{1}
  base = m.{2}
  img-text(w, h, w / 2, base, base, s, sz, coerce-color(col), "normal", "Optimer", "", "", false)
end

fun anchor-x-raw(img :: Image, xp :: String) -> Number:
  w = image-raw-width(img)
  if xp == "left": 0
  else if xp == "right": w
  else if xp == "pinhole": image-pinhole-x(img)
  else: w / 2
  end
end

fun anchor-y-raw(img :: Image, yp :: String) -> Number:
  h = image-raw-height(img)
  if yp == "top": 0
  else if yp == "bottom": h
  else if yp == "pinhole": image-pinhole-y(img)
  else if yp == "baseline": image-baseline(img)
  else: h / 2
  end
end

fun make-overlay-image(img1 :: Image, xp1 :: String, yp1 :: String, offsetX :: Number, offsetY :: Number, img2 :: Image, xp2 :: String, yp2 :: String) -> Image:
  if is-img-empty(img1):
    img2
  else if is-img-empty(img2):
    img1
  else:
    x1Raw = 0 - anchor-x-raw(img1, xp1)
    y1Raw = 0 - anchor-y-raw(img1, yp1)
    x2Raw = (0 - anchor-x-raw(img2, xp2)) + offsetX
    y2Raw = (0 - anchor-y-raw(img2, yp2)) + offsetY
    minX = num-min(x1Raw, x2Raw)
    minY = num-min(y1Raw, y2Raw)
    x1 = x1Raw - minX
    y1 = y1Raw - minY
    x2 = x2Raw - minX
    y2 = y2Raw - minY
    w = num-max(x1 + image-raw-width(img1), x2 + image-raw-width(img2))
    h = num-max(y1 + image-raw-height(img1), y2 + image-raw-height(img2))
    px = image-pinhole-x(img1) + x1
    py = image-pinhole-y(img1) + y1
    b1 = image-baseline(img1)
    base =
      if has-alpha-baseline(img1) and not(num-is-zero-any(b1)):
        y1 + b1
      else:
        y2 + image-baseline(img2)
      end
    img-overlay(w, h, px, py, base, img1, x1, y1, img2, x2, y2, false)
  end
end

fun overlay(img1 :: Image, img2 :: Image) -> Image:
  make-overlay-image(img1, "pinhole", "pinhole", 0, 0, img2, "pinhole", "pinhole")
end

fun overlay-align(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, img2 :: Image) -> Image:
  nx = normalize-xplace(xp)
  ny = normalize-yplace(yp)
  make-overlay-image(img1, nx, ny, 0, 0, img2, nx, ny)
end

fun overlay-xy(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  make-overlay-image(img1, "left", "top", dx, dy, img2, "left", "top")
end

fun overlay-offset(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  make-overlay-image(img1, "middle", "center", dx, dy, img2, "middle", "center")
end

fun overlay-align-offset(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  nx = normalize-xplace(xp)
  ny = normalize-yplace(yp)
  make-overlay-image(img1, nx, ny, dx, dy, img2, nx, ny)
end

fun overlay-onto-offset(
  img1 :: Image,
  xp1 :: ImageXPlace,
  yp1 :: ImageYPlace,
  dx :: Number,
  dy :: Number,
  img2 :: Image,
  xp2 :: ImageXPlace,
  yp2 :: ImageYPlace) -> Image:
  make-overlay-image(
    img1,
    normalize-xplace(xp1),
    normalize-yplace(yp1),
    dx,
    dy,
    img2,
    normalize-xplace(xp2),
    normalize-yplace(yp2))
end

fun overlay-list(imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: overlay(acc, im) end, fst, rst)
  end
end

fun overlay-align-list(xp :: ImageXPlace, yp :: ImageYPlace, imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: overlay-align(xp, yp, acc, im) end, fst, rst)
  end
end

fun underlay(img1 :: Image, img2 :: Image) -> Image:
  overlay(img2, img1)
end

fun underlay-align(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, img2 :: Image) -> Image:
  overlay-align(xp, yp, img2, img1)
end

fun underlay-xy(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-xy(img2, 0 - dx, 0 - dy, img1)
end

fun underlay-offset(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-offset(img2, 0 - dx, 0 - dy, img1)
end

fun underlay-align-offset(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-align-offset(xp, yp, img2, 0 - dx, 0 - dy, img1)
end

fun underlay-list(imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: underlay(acc, im) end, fst, rst)
  end
end

fun underlay-align-list(xp :: ImageXPlace, yp :: ImageYPlace, imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: underlay-align(xp, yp, acc, im) end, fst, rst)
  end
end

fun beside-align(yp :: ImageYPlace, img1 :: Image, img2 :: Image) -> Image:
  ys = normalize-yplace(yp)
  make-overlay-image(img1, "right", ys, 0, 0, img2, "left", ys)
end

fun beside(img1 :: Image, img2 :: Image) -> Image:
  beside-align("center", img1, img2)
end

fun beside-list(imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(beside, fst, rst)
  end
end

fun beside-align-list(yp :: ImageYPlace, imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: beside-align(yp, acc, im) end, fst, rst)
  end
end

fun above-align(xp :: ImageXPlace, img1 :: Image, img2 :: Image) -> Image:
  xs = normalize-xplace(xp)
  make-overlay-image(img1, xs, "bottom", 0, 0, img2, xs, "top")
end

fun above(img1 :: Image, img2 :: Image) -> Image:
  above-align("middle", img1, img2)
end

fun above-list(imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(above, fst, rst)
  end
end

fun below(img1 :: Image, img2 :: Image) -> Image:
  above(img2, img1)
end

fun below-align(xp :: ImageXPlace, img1 :: Image, img2 :: Image) -> Image:
  above-align(xp, img2, img1)
end

fun above-align-list(xp :: ImageXPlace, imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: above-align(xp, acc, im) end, fst, rst)
  end
end

fun below-list(imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(below, fst, rst)
  end
end

fun below-align-list(xp :: ImageXPlace, imgs :: List<Image>) -> Image:
  cases (List<Image>) imgs:
    | empty => empty-image
    | link(fst, rst) => fold(lam(acc :: Image, im :: Image) -> Image: below-align(xp, acc, im) end, fst, rst)
  end
end

fun empty-color-scene(width :: Number, height :: Number, col :: ImageColor) -> Image:
  w = check-non-neg(width, "empty-color-scene")
  h = check-non-neg(height, "empty-color-scene")
  bg = rectangle(w, h, "solid", col)
  img-frame(w, h, w / 2, h / 2, bg, true)
end

fun empty-scene(width :: Number, height :: Number) -> Image:
  empty-color-scene(width, height, transparent)
end

fun place-image-align(img :: Image, x :: Number, y :: Number, xp :: ImageXPlace, yp :: ImageYPlace, bg :: Image) -> Image:
  bw = image-width(bg)
  bh = image-height(bg)
  iw = image-width(img)
  ih = image-height(img)
  nx = normalize-xplace(xp)
  ny = normalize-yplace(yp)
  adjX =
    if nx == "left": x + (iw / 2)
    else if nx == "right": x - (iw / 2)
    else if nx == "pinhole": (x + (iw / 2)) - image-pinhole-x(img)
    else: x
    end
  adjY =
    if ny == "top": y + (ih / 2)
    else if ny == "bottom": y - (ih / 2)
    else if ny == "pinhole": (y + (ih / 2)) - image-pinhole-y(img)
    else if ny == "baseline": (y + (ih / 2)) - image-baseline(img)
    else: y
    end
  dx = adjX - (iw / 2)
  dy = adjY - (ih / 2)
  cases (Image) bg:
    | img-frame(_, _, _, _, innerBg, isScene) =>
      if isScene:
        placed = img-overlay(bw, bh, bw / 2, bh / 2, bh, img, dx, dy, innerBg, 0, 0, true)
        img-frame(bw, bh, bw / 2, bh / 2, placed, true)
      else:
        img-overlay(bw, bh, bw / 2, bh / 2, bh, img, dx, dy, bg, 0, 0, true)
      end
    | else =>
      img-overlay(bw, bh, bw / 2, bh / 2, bh, img, dx, dy, bg, 0, 0, true)
  end
end

fun place-image(img :: Image, x :: Number, y :: Number, bg :: Image) -> Image:
  place-image-align(img, x, y, "middle", "center", bg)
end

fun put-image(img :: Image, x :: Number, y :: Number, bg :: Image) -> Image:
  bh = image-height(bg)
  place-image(img, x, bh - y, bg)
end

fun translate(img :: Image, dx :: Number, dy :: Number, bg :: Image) -> Image:
  place-image(img, dx, dy, bg)
end

fun scene-line(bg :: Image, x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number, col :: ImageColor) -> Image:
  bw = image-width(bg)
  bh = image-height(bg)
  ln = line(x2 - x1, y2 - y1, col)
  dx = num-min(x1, x2)
  dy = num-min(y1, y2)
  innerBg =
    cases (Image) bg:
      | img-frame(_, _, _, _, inBg, isScene) =>
        if isScene: inBg else: bg end
      | else => bg
    end
  placed = img-overlay(bw, bh, bw / 2, bh / 2, bh, ln, dx, dy, innerBg, 0, 0, true)
  img-frame(bw, bh, bw / 2, bh / 2, placed, true)
end

fun add-line(bg :: Image, x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number, col :: ImageColor) -> Image:
  ln = line(x2 - x1, y2 - y1, col)
  make-overlay-image(ln, "left", "top", 0 - num-min(x1, x2), 0 - num-min(y1, y2), bg, "left", "top")
end

fun canonicalize-angle(deg :: Number) -> Number:
  rem = num-remainder(deg, 360)
  if rem < 0: rem + 360 else: rem end
end

fun rotate(deg :: Number, img :: Image) -> Image:
  if is-img-empty(img):
    img
  else:
    effDeg = if is-circle-ellipse(img): 0 else: canonicalize-angle(deg) end
    rad = deg-to-rad(0 - effDeg)
    c = num-cos(rad)
    s = num-sin(rad)
    rotVerts = image-vertices(img).map(
      lam(v :: {Number; Number}) -> {Number; Number}:
        {(v.{0} * c) - (v.{1} * s); (v.{0} * s) + (v.{1} * c)}
      end)
    bb = bbox-of-pts(rotVerts)
    nw = bb.{2} - bb.{0}
    nh = bb.{3} - bb.{1}
    tx = 0 - bb.{0}
    ty = 0 - bb.{1}
    ipx = image-pinhole-x(img)
    ipy = image-pinhole-y(img)
    px = ((ipx * c) - (ipy * s)) + tx
    py = ((ipx * s) + (ipy * c)) + ty
    img-rotate(nw, nh, px, py, effDeg, tx, ty, img)
  end
end

fun scale-xy(sx :: Number, sy :: Number, img :: Image) -> Image:
  nw = image-raw-width(img) * num-abs(sx)
  nh = image-raw-height(img) * num-abs(sy)
  npx = if sx >= 0: image-pinhole-x(img) * sx else: nw + (image-pinhole-x(img) * sx) end
  npy = if sy >= 0: image-pinhole-y(img) * sy else: nh + (image-pinhole-y(img) * sy) end
  img-scale(nw, nh, npx, npy, sx, sy, img)
end

fun scale(factor :: Number, img :: Image) -> Image:
  scale-xy(factor, factor, img)
end

fun flip-horizontal(img :: Image) -> Image:
  scale-xy(-1, 1, img)
end

fun flip-vertical(img :: Image) -> Image:
  scale-xy(1, -1, img)
end

fun flip-diagonal(img :: Image) -> Image:
  flip-horizontal(rotate(-90, img))
end

reflect-y = flip-horizontal
reflect-x = flip-vertical

fun crop(x :: Number, y :: Number, width :: Number, height :: Number, img :: Image) -> Image:
  cw = check-non-neg(width, "crop")
  ch = check-non-neg(height, "crop")
  ipx = image-pinhole-x(img)
  ipy = image-pinhole-y(img)
  inBounds = (ipx >= x) and (ipx <= (x + cw)) and (ipy >= y) and (ipy <= (y + ch))
  px = if inBounds: ipx - x else: cw / 2 end
  py = if inBounds: ipy - y else: ch / 2 end
  img-crop(cw, ch, px, py, x, y, cw, ch, img)
end

fun frame(img :: Image) -> Image:
  w = image-raw-width(img)
  h = image-raw-height(img)
  img-frame(w, h, image-pinhole-x(img), image-pinhole-y(img), img, false)
end

fun place-pinhole(x :: Number, y :: Number, img :: Image) -> Image:
  img-pinhole(image-raw-width(img), image-raw-height(img), x, y, image-baseline(img), false, img)
end

fun move-pinhole(dx :: Number, dy :: Number, img :: Image) -> Image:
  place-pinhole(image-pinhole-x(img) + dx, image-pinhole-y(img) + dy, img)
end

fun center-pinhole(img :: Image) -> Image:
  place-pinhole(image-width(img) / 2, image-height(img) / 2, img)
end

fun draw-pinhole(img :: Image) -> Image:
  img-pinhole(image-raw-width(img), image-raw-height(img), image-pinhole-x(img), image-pinhole-y(img), image-height(img), true, img)
end

fun pack-color-int(c :: Color) -> Number:
  cases (Color) c:
    | color(r, g, b, a) =>
      ri = num-max(0, num-min(255, num-floor(r)))
      gi = num-max(0, num-min(255, num-floor(g)))
      bi = num-max(0, num-min(255, num-floor(b)))
      ai = num-max(0, num-min(255, num-round(a * 255)))
      (((ri * 16777216) + (gi * 65536)) + (bi * 256)) + ai
  end
end

fun unpack-color-int(pk :: Number) -> Color:
  r = num-floor(pk / 16777216)
  rem1 = num-modulo(pk, 16777216)
  g = num-floor(rem1 / 65536)
  rem2 = num-modulo(rem1, 65536)
  b = num-floor(rem2 / 256)
  aByte = num-modulo(rem2, 256)
  color(r, g, b, aByte / 255)
end

fun color-list-to-image(colors :: List<Color>, width :: Number, height :: Number, pinholeX :: Number, pinholeY :: Number) -> Image:
  w = check-non-neg(width, "color-list-to-image")
  h = check-non-neg(height, "color-list-to-image")
  if not(num-is-integer(w)) or num-is-roughnum(w) or not(num-is-integer(h)) or num-is-roughnum(h):
    raise("color-list-to-image: width and height must be exact integers")
  else if colors.length() <> (w * h):
    raise("color-list-to-image: color list length does not match width * height")
  else if (w == 0) or (h == 0):
    rectangle(w, h, "solid", transparent)
  else:
    packed = A.raw-array-from-list(colors.map(pack-color-int))
    img-bitmap(w, h, pinholeX, pinholeY, packed)
  end
end

fun color-list-to-bitmap(colors :: List<Color>, width :: Number, height :: Number) -> Image:
  w = check-non-neg(width, "color-list-to-bitmap")
  h = check-non-neg(height, "color-list-to-bitmap")
  color-list-to-image(colors, w, h, w / 2, h / 2)
end

fun raster-pixels-for-image(img :: Image) -> {Number; Number; RawArray<Number>}:
  cases (Image) img:
    | img-empty => {0; 0; [raw-array: ]}
    | img-bitmap(bw, bh, _, _, pixels) =>
      {num-round(num-exact(bw)); num-round(num-exact(bh)); pixels}
    | else => IL.rasterize(img)
  end
end

fun trim-image(img :: Image) -> Image:
  r = raster-pixels-for-image(img)
  w = r.{0}
  h = r.{1}
  pxArr = r.{2}
  if (w <= 0) or (h <= 0) or (raw-array-length(pxArr) == 0):
    rectangle(0, 0, "solid", transparent)
  else:
    fun row-blank(py :: Number) -> Boolean:
      rowOff = py * w
      fun scan-x(px :: Number) -> Boolean:
        if px >= w:
          true
        else if num-modulo(raw-array-get(pxArr, rowOff + px), 256) <> 0:
          false
        else:
          scan-x(px + 1)
        end
      end
      scan-x(0)
    end
    fun col-blank(px :: Number, topY :: Number, botY :: Number) -> Boolean:
      fun scan-y(py :: Number) -> Boolean:
        if py >= botY:
          true
        else if num-modulo(raw-array-get(pxArr, (py * w) + px), 256) <> 0:
          false
        else:
          scan-y(py + 1)
        end
      end
      scan-y(topY)
    end
    fun find-top(y :: Number) -> Number:
      if y >= h: h
      else if row-blank(y): find-top(y + 1)
      else: y
      end
    end
    topY = find-top(0)
    if topY >= h:
      rectangle(0, 0, "solid", transparent)
    else:
      fun find-bot(y :: Number) -> Number:
        if (y - 1) <= topY: y
        else if row-blank(y - 1): find-bot(y - 1)
        else: y
        end
      end
      botY = find-bot(h)
      fun find-left(x :: Number) -> Number:
        if x >= w: w
        else if col-blank(x, topY, botY): find-left(x + 1)
        else: x
        end
      end
      leftX = find-left(0)
      fun find-right(x :: Number) -> Number:
        if (x - 1) <= leftX: x
        else if col-blank(x - 1, topY, botY): find-right(x - 1)
        else: x
        end
      end
      rightX = find-right(w)
      tw = rightX - leftX
      th = botY - topY
      outArr = raw-array-of(0, tw * th)
      fun copy-rows(dy :: Number) -> Nothing:
        if dy >= th:
          nothing
        else:
          srcBase = ((topY + dy) * w) + leftX
          dstBase = dy * tw
          fun copy-cols(dx :: Number) -> Nothing:
            if dx >= tw:
              nothing
            else:
              block:
                raw-array-set(outArr, dstBase + dx, raw-array-get(pxArr, srcBase + dx))
                copy-cols(dx + 1)
              end
            end
          end
          block:
            copy-cols(0)
            copy-rows(dy + 1)
          end
        end
      end
      block:
        copy-rows(0)
        img-bitmap(tw, th, tw / 2, th / 2, outArr)
      end
    end
  end
end

fun color-at-position(img :: Image, x :: Number, y :: Number) -> Color:
  w = image-width(img)
  h = image-height(img)
  if (x < 0) or (y < 0) or (x >= w) or (y >= h):
    raise("color-at-position: coordinates out of image bounds")
  else:
    fx = num-floor(x)
    fy = num-floor(y)
    cases (Image) img:
      | img-bitmap(bw, _, _, _, pxArr) =>
        idx = (fy * bw) + fx
        if (idx >= 0) and (idx < raw-array-length(pxArr)):
          unpack-color-int(raw-array-get(pxArr, idx))
        else:
          transparent
        end
      | else =>
        unpack-color-int(IL.color-at(img, fx, fy))
    end
  end
end

fun image-to-color-list(img :: Image) -> List<Color>:
  r = raster-pixels-for-image(img)
  w = r.{0}
  h = r.{1}
  pxArr = r.{2}
  total = w * h
  if (total <= 0) or (raw-array-length(pxArr) < total):
    empty
  else:
    build-list(
      lam(idx :: Number) -> Color:
        unpack-color-int(raw-array-get(pxArr, idx))
      end,
      total)
  end
end

fun images-difference(img1 :: Image, img2 :: Image) -> Either<String, Number>:
  res = IL.images-difference(img1, img2)
  if res.{0}:
    right(res.{2})
  else:
    left(res.{1})
  end
end

fun images-equal(img1 :: Image, img2 :: Image) -> Boolean:
  IL.images-equal(img1, img2)
end

fun image-url(url :: String) -> Image:
  res = IL.image-url(url)
  w = res.{0}
  h = res.{1}
  img-bitmap(w, h, w / 2, h / 2, res.{2})
end

bitmap-url = image-url

fun image-file(path :: String) -> Image:
  res = IL.image-file(path)
  w = res.{0}
  h = res.{1}
  img-bitmap(w, h, w / 2, h / 2, res.{2})
end

fun save-image(img :: Image, path :: String) -> Image:
  block:
    IL.save-image(img, path)
    img
  end
end
