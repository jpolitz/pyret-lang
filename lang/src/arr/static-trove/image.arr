provide *
provide-types *

include lists
include option
include image-structs
import arrays as A
import valueskeleton as VS

type ImageColor = Any
type ImageMode = Union<FillMode, Union<String, Number>>
type ImageXPlace = Union<XPlace, String>
type ImageYPlace = Union<YPlace, String>
type ImageFontFamily = Union<FontFamily, String>
type ImageFontStyle = Union<FontStyle, String>
type ImageFontWeight = Union<FontWeight, String>

PI-IMG = 355 / 113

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
  if is-string(ff): to-string(ff)
  else if is-ff-roman(ff): "serif"
  else if is-ff-modern(ff): "monospace"
  else if is-ff-script(ff): "cursive"
  else if is-ff-decorative(ff): "fantasy"
  else: "sans-serif"
  end
end

fun normalize-font-style(fs :: ImageFontStyle) -> String:
  if is-string(fs): to-string(fs)
  else if is-fs-italic(fs): "italic"
  else if is-fs-slant(fs): "slant"
  else: "normal"
  end
end

fun normalize-font-weight(fw :: ImageFontWeight) -> String:
  if is-string(fw): to-string(fw)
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
  | img-polygon(w :: Number, h :: Number, px :: Number, py :: Number, pts :: List<{Number; Number}>, mode :: String, alpha :: Number, c :: Color)
  | img-line(w :: Number, h :: Number, px :: Number, py :: Number, x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number, c :: Color)
  | img-text(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, txt :: String, size :: Number, c :: Color, face :: String, family :: String, style :: String, weight :: String, underline :: Boolean)
  | img-overlay(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, top :: Image, topDx :: Number, topDy :: Number, bot :: Image, botDx :: Number, botDy :: Number, clipToBot :: Boolean)
  | img-rotate(w :: Number, h :: Number, px :: Number, py :: Number, deg :: Number, inner :: Image)
  | img-scale(w :: Number, h :: Number, px :: Number, py :: Number, sx :: Number, sy :: Number, inner :: Image)
  | img-crop(w :: Number, h :: Number, px :: Number, py :: Number, cx :: Number, cy :: Number, cw :: Number, ch :: Number, inner :: Image)
  | img-frame(w :: Number, h :: Number, px :: Number, py :: Number, inner :: Image)
  | img-pinhole(w :: Number, h :: Number, px :: Number, py :: Number, base :: Number, drawMark :: Boolean, inner :: Image)
  | img-bitmap(w :: Number, h :: Number, px :: Number, py :: Number, pixels :: RawArray<Number>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str("<image>")
  end
end

is-image = is-Image
empty-image = img-empty

fun image-width(img :: Image) -> Number:
  raw = cases (Image) img:
    | img-empty => 0
    | img-ellipse(w, _, _, _, _, _, _) => w
    | img-wedge(w, _, _, _, _, _, _, _, _) => w
    | img-rect(w, _, _, _, _, _, _) => w
    | img-polygon(w, _, _, _, _, _, _, _) => w
    | img-line(w, _, _, _, _, _, _, _, _) => w
    | img-text(w, _, _, _, _, _, _, _, _, _, _, _, _) => w
    | img-overlay(w, _, _, _, _, _, _, _, _, _, _, _) => w
    | img-rotate(w, _, _, _, _, _) => w
    | img-scale(w, _, _, _, _, _, _) => w
    | img-crop(w, _, _, _, _, _, _, _, _) => w
    | img-frame(w, _, _, _, _) => w
    | img-bitmap(w, _, _, _, _) => w
    | img-pinhole(w, _, _, _, _, _, _) => w
  end
  num-round(num-exact(raw))
end

fun image-height(img :: Image) -> Number:
  raw = cases (Image) img:
    | img-empty => 0
    | img-ellipse(_, h, _, _, _, _, _) => h
    | img-wedge(_, h, _, _, _, _, _, _, _) => h
    | img-rect(_, h, _, _, _, _, _) => h
    | img-polygon(_, h, _, _, _, _, _, _) => h
    | img-line(_, h, _, _, _, _, _, _, _) => h
    | img-text(_, h, _, _, _, _, _, _, _, _, _, _, _) => h
    | img-overlay(_, h, _, _, _, _, _, _, _, _, _, _) => h
    | img-rotate(_, h, _, _, _, _) => h
    | img-scale(_, h, _, _, _, _, _) => h
    | img-crop(_, h, _, _, _, _, _, _, _) => h
    | img-frame(_, h, _, _, _) => h
    | img-pinhole(_, h, _, _, _, _, _) => h
    | img-bitmap(_, h, _, _, _) => h
  end
  num-round(num-exact(raw))
end

fun image-pinhole-x(img :: Image) -> Number:
  cases (Image) img:
    | img-empty => 0
    | img-ellipse(_, _, px, _, _, _, _) => px
    | img-wedge(_, _, px, _, _, _, _, _, _) => px
    | img-rect(_, _, px, _, _, _, _) => px
    | img-polygon(_, _, px, _, _, _, _, _) => px
    | img-line(_, _, px, _, _, _, _, _, _) => px
    | img-text(_, _, px, _, _, _, _, _, _, _, _, _, _) => px
    | img-overlay(_, _, px, _, _, _, _, _, _, _, _, _) => px
    | img-rotate(_, _, px, _, _, _) => px
    | img-scale(_, _, px, _, _, _, _) => px
    | img-crop(_, _, px, _, _, _, _, _, _) => px
    | img-frame(_, _, px, _, _) => px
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
    | img-polygon(_, _, _, py, _, _, _, _) => py
    | img-line(_, _, _, py, _, _, _, _, _) => py
    | img-text(_, _, _, py, _, _, _, _, _, _, _, _, _) => py
    | img-overlay(_, _, _, py, _, _, _, _, _, _, _, _) => py
    | img-rotate(_, _, _, py, _, _) => py
    | img-scale(_, _, _, py, _, _, _) => py
    | img-crop(_, _, _, py, _, _, _, _, _) => py
    | img-frame(_, _, _, py, _) => py
    | img-pinhole(_, _, _, py, _, _, _) => py
    | img-bitmap(_, _, _, py, _) => py
  end
end

fun image-baseline(img :: Image) -> Number:
  cases (Image) img:
    | img-text(_, _, _, _, base, _, _, _, _, _, _, _, _) => base
    | img-overlay(_, _, _, _, base, _, _, _, _, _, _, _) => base
    | img-pinhole(_, _, _, _, base, _, _) => base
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
  d = 2 * r
  img-wedge(d, d, r, r, r, angle, ma.{0}, ma.{1}, coerce-color(col))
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

fun build-poly-from-raw-pts(rawPts :: List<{Number; Number}>, mode :: ImageMode, col :: ImageColor) -> Image:
  ma = normalize-mode(mode)
  cc = coerce-color(col)
  cases (List<{Number; Number}>) rawPts:
    | empty => img-empty
    | link(p0, rest) =>
      minX = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-min(acc, p.{0}) end, p0.{0}, rest)
      maxX = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-max(acc, p.{0}) end, p0.{0}, rest)
      minY = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-min(acc, p.{1}) end, p0.{1}, rest)
      maxY = fold(lam(acc :: Number, p :: {Number; Number}) -> Number: num-max(acc, p.{1}) end, p0.{1}, rest)
      w = maxX - minX
      h = maxY - minY
      shifted = rawPts.map(lam(p :: {Number; Number}) -> {Number; Number}: {p.{0} - minX; p.{1} - minY} end)
      img-polygon(w, h, w / 2, h / 2, shifted, ma.{0}, ma.{1}, cc)
  end
end

fun point-to-xy(pt :: Point) -> {Number; Number}:
  cases (Point) pt:
    | point-xy(x, y) => {x; y}
    | point-polar(r, theta) =>
      rad = deg-to-rad(theta)
      {r * num-cos(rad); (0 - r) * num-sin(rad)}
  end
end

fun point-polygon(pts :: List<Point>, mode :: ImageMode, col :: ImageColor) -> Image:
  build-poly-from-raw-pts(pts.map(point-to-xy), mode, col)
end

fun rhombus(side :: Number, angle :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "rhombus")
  halfRad = deg-to-rad(angle / 2)
  dx = s * num-sin(halfRad)
  dy = s * num-cos(halfRad)
  build-poly-from-raw-pts([list: {dx; 0}, {2 * dx; dy}, {dx; 2 * dy}, {0; dy}], mode, col)
end

fun triangle(side :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "triangle")
  h = (s * num-sqrt(3)) / 2
  build-poly-from-raw-pts([list: {s / 2; 0}, {s; h}, {0; h}], mode, col)
end

fun right-triangle(side1 :: Number, side2 :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  w = check-non-neg(side1, "right-triangle")
  h = check-non-neg(side2, "right-triangle")
  build-poly-from-raw-pts([list: {0; 0}, {0; h}, {w; h}], mode, col)
end

fun isosceles-triangle(side :: Number, angle :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "isosceles-triangle")
  halfRad = deg-to-rad(angle / 2)
  halfBase = s * num-sin(halfRad)
  h = s * num-cos(halfRad)
  build-poly-from-raw-pts([list: {halfBase; 0}, {2 * halfBase; h}, {0; h}], mode, col)
end

fun triangle-sss(a :: Number, b :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  cosC = (((a * a) + (b * b)) - (c * c)) / (2 * a * b)
  sinC = num-sqrt(num-max(0, 1 - (cosC * cosC)))
  build-poly-from-raw-pts([list: {0; 0}, {c; 0}, {b * cosC; (0 - b) * sinC}], mode, col)
end

fun triangle-ass(angA :: Number, b :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  rad = deg-to-rad(angA)
  build-poly-from-raw-pts([list: {0; 0}, {c; 0}, {b * num-cos(rad); (0 - b) * num-sin(rad)}], mode, col)
end

fun triangle-sas(a :: Number, angB :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  triangle-ass(angB, a, c, mode, col)
end

fun triangle-ssa(a :: Number, b :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  triangle-ass(angC, a, b, mode, col)
end

fun triangle-aas(angA :: Number, angB :: Number, c :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  angC = (180 - angA) - angB
  sideA = (c * num-sin(deg-to-rad(angA))) / num-sin(deg-to-rad(angC))
  triangle-ass(angB, sideA, c, mode, col)
end

fun triangle-asa(angA :: Number, b :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  angB = (180 - angA) - angC
  triangle-aas(angA, angB, b, mode, col)
end

fun triangle-saa(a :: Number, angB :: Number, angC :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  triangle-aas(angB, angC, a, mode, col)
end

fun regular-polygon(side :: Number, count :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "regular-polygon")
  if not(num-is-integer(count)) or num-is-roughnum(count) or (count < 3):
    raise("regular-polygon: side count must be an integer >= 3")
  else:
    n = count
    r = s / (2 * num-sin(PI-IMG / n))
    pts = build-list(
      lam(i :: Number) -> {Number; Number}:
        ang = ((2 * PI-IMG * i) / n) - (PI-IMG / 2)
        {r * num-cos(ang); r * num-sin(ang)}
      end,
      n)
    build-poly-from-raw-pts(pts, mode, col)
  end
end

fun radial-star(pointCount :: Number, outer :: Number, inner :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  if not(num-is-integer(pointCount)) or num-is-roughnum(pointCount) or (pointCount < 2):
    raise("radial-star: point-count must be an integer >= 2")
  else:
    n = pointCount
    ro = check-non-neg(outer, "radial-star")
    ri = check-non-neg(inner, "radial-star")
    pts = build-list(
      lam(i :: Number) -> {Number; Number}:
        rad = if num-modulo(i, 2) == 0: ro else: ri end
        ang = ((PI-IMG * i) / n) - (PI-IMG / 2)
        {rad * num-cos(ang); rad * num-sin(ang)}
      end,
      2 * n)
    build-poly-from-raw-pts(pts, mode, col)
  end
end

fun star-sized(pointCount :: Number, outer :: Number, inner :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  radial-star(pointCount, outer, inner, mode, col)
end

fun star(side :: Number, mode :: ImageMode, col :: ImageColor) -> Image:
  s = check-non-neg(side, "star")
  ro = s / (2 * num-sin(deg-to-rad(36)))
  ri = ro * (num-sin(deg-to-rad(18)) / num-sin(deg-to-rad(54)))
  radial-star(5, ro, ri, mode, col)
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
    n = count
    k = step
    r = s / (2 * num-sin((PI-IMG * k) / n))
    pts = build-list(
      lam(i :: Number) -> {Number; Number}:
        ang = ((2 * PI-IMG * i * k) / n) - (PI-IMG / 2)
        {r * num-cos(ang); r * num-sin(ang)}
      end,
      n)
    build-poly-from-raw-pts(pts, mode, col)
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

fun text-char-metrics(s :: String) -> {Boolean; Boolean; Boolean}:
  len = string-length(s)
  fun loop(i :: Number, hasCap :: Boolean, hasTall :: Boolean, hasDesc :: Boolean) -> {Boolean; Boolean; Boolean}:
    if i >= len:
      {hasCap; hasTall; hasDesc}
    else:
      ch = string-char-at(s, i)
      cp = string-to-code-point(ch)
      isCap = ((cp >= 65) and (cp <= 90)) or ((cp >= 48) and (cp <= 57))
      isTall = (ch == "b") or (ch == "d") or (ch == "f") or (ch == "h") or (ch == "k") or (ch == "l") or (ch == "t")
      isDesc = (ch == "g") or (ch == "j") or (ch == "p") or (ch == "q") or (ch == "y")
      loop(i + 1, hasCap or isCap, hasTall or isTall, hasDesc or isDesc)
    end
  end
  loop(0, false, false, false)
end

fun text-font(s :: String, size :: Number, col :: ImageColor, face :: String, family :: ImageFontFamily, style :: ImageFontStyle, weight :: ImageFontWeight, underline :: Boolean) -> Image:
  sz = check-non-neg(size, "text-font")
  m = text-char-metrics(s)
  ascent =
    if s == "":
      0
    else if m.{0}:
      sz * 0.73
    else if m.{1}:
      sz * 0.69
    else:
      sz * 0.52
    end
  descent = if m.{2}: sz * 0.17 else: 0 end
  w = if (s == "") or (sz <= 0): 0 else: num-max(1, num-round(string-length(s) * sz * 0.55)) end
  h = if (s == "") or (sz <= 0): 0 else: num-max(1, num-round(ascent + descent)) end
  base = if (s == "") or (sz <= 0): 0 else: num-round(ascent) end
  famStr = normalize-font-family(family)
  effFace = if face == "": famStr else: face end
  img-text(w, h, w / 2, h / 2, base, s, sz, coerce-color(col), effFace, famStr, normalize-font-style(style), normalize-font-weight(weight), underline)
end

fun text(s :: String, size :: Number, col :: ImageColor) -> Image:
  text-font(s, size, col, "", ff-default, fs-normal, fw-normal, false)
end

fun anchor-x(img :: Image, xp :: String) -> Number:
  w = image-width(img)
  if xp == "left": 0
  else if xp == "right": w
  else if xp == "pinhole": image-pinhole-x(img)
  else: w / 2
  end
end

fun anchor-y(img :: Image, yp :: String) -> Number:
  h = image-height(img)
  if yp == "top": 0
  else if yp == "bottom": h
  else if yp == "pinhole": image-pinhole-y(img)
  else if yp == "baseline": image-baseline(img)
  else: h / 2
  end
end

fun overlay-core(top :: Image, bot :: Image, xp :: String, yp :: String, offX :: Number, offY :: Number) -> Image:
  if is-img-empty(top):
    bot
  else if is-img-empty(bot):
    top
  else:
    tw = image-width(top)
    th = image-height(top)
    bw = image-width(bot)
    bh = image-height(bot)
    relTopX = (anchor-x(bot, xp) - anchor-x(top, xp)) - offX
    relTopY = (anchor-y(bot, yp) - anchor-y(top, yp)) - offY
    minX = num-min(0, relTopX)
    minY = num-min(0, relTopY)
    maxX = num-max(bw, relTopX + tw)
    maxY = num-max(bh, relTopY + th)
    w = maxX - minX
    h = maxY - minY
    botDx = 0 - minX
    botDy = 0 - minY
    topDx = relTopX - minX
    topDy = relTopY - minY
    base = num-max(botDy + image-baseline(bot), topDy + image-baseline(top))
    img-overlay(w, h, w / 2, h / 2, base, top, topDx, topDy, bot, botDx, botDy, false)
  end
end

fun overlay(img1 :: Image, img2 :: Image) -> Image:
  overlay-core(img1, img2, "middle", "center", 0, 0)
end

fun overlay-align(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, img2 :: Image) -> Image:
  overlay-core(img1, img2, normalize-xplace(xp), normalize-yplace(yp), 0, 0)
end

fun overlay-xy(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-core(img1, img2, "left", "top", dx, dy)
end

fun overlay-offset(img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-core(img1, img2, "middle", "center", dx, dy)
end

fun overlay-align-offset(xp :: ImageXPlace, yp :: ImageYPlace, img1 :: Image, dx :: Number, dy :: Number, img2 :: Image) -> Image:
  overlay-core(img1, img2, normalize-xplace(xp), normalize-yplace(yp), dx, dy)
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
  if is-img-empty(img1):
    img2
  else if is-img-empty(img2):
    img1
  else:
    nx1 = normalize-xplace(xp1)
    ny1 = normalize-yplace(yp1)
    nx2 = normalize-xplace(xp2)
    ny2 = normalize-yplace(yp2)
    tw = image-width(img1)
    th = image-height(img1)
    bw = image-width(img2)
    bh = image-height(img2)
    relTopX = (anchor-x(img2, nx2) - anchor-x(img1, nx1)) - dx
    relTopY = (anchor-y(img2, ny2) - anchor-y(img1, ny1)) - dy
    minX = num-min(0, relTopX)
    minY = num-min(0, relTopY)
    maxX = num-max(bw, relTopX + tw)
    maxY = num-max(bh, relTopY + th)
    w = maxX - minX
    h = maxY - minY
    botDx = 0 - minX
    botDy = 0 - minY
    topDx = relTopX - minX
    topDy = relTopY - minY
    base = num-max(botDy + image-baseline(img2), topDy + image-baseline(img1))
    img-overlay(w, h, w / 2, h / 2, base, img1, topDx, topDy, img2, botDx, botDy, false)
  end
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
  if is-img-empty(img1):
    img2
  else if is-img-empty(img2):
    img1
  else:
    ys = normalize-yplace(yp)
    w1 = image-width(img1)
    h1 = image-height(img1)
    w2 = image-width(img2)
    h2 = image-height(img2)
    ay1 = anchor-y(img1, ys)
    ay2 = anchor-y(img2, ys)
    topSpan = num-max(ay1, ay2)
    botSpan = num-max(h1 - ay1, h2 - ay2)
    w = w1 + w2
    h = topSpan + botSpan
    dy1 = topSpan - ay1
    dy2 = topSpan - ay2
    base = num-max(dy1 + image-baseline(img1), dy2 + image-baseline(img2))
    img-overlay(w, h, w / 2, h / 2, base, img2, w1, dy2, img1, 0, dy1, false)
  end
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
  if is-img-empty(img1):
    img2
  else if is-img-empty(img2):
    img1
  else:
    xs = normalize-xplace(xp)
    w1 = image-width(img1)
    h1 = image-height(img1)
    w2 = image-width(img2)
    h2 = image-height(img2)
    ax1 = anchor-x(img1, xs)
    ax2 = anchor-x(img2, xs)
    leftSpan = num-max(ax1, ax2)
    rightSpan = num-max(w1 - ax1, w2 - ax2)
    w = leftSpan + rightSpan
    h = h1 + h2
    dx1 = leftSpan - ax1
    dx2 = leftSpan - ax2
    img-overlay(w, h, w / 2, h / 2, h1 + image-baseline(img2), img2, dx2, h1, img1, dx1, 0, false)
  end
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
  border = rectangle(w, h, "outline", black)
  img-overlay(w, h, w / 2, h / 2, h, border, 0, 0, bg, 0, 0, true)
end

fun empty-scene(width :: Number, height :: Number) -> Image:
  empty-color-scene(width, height, white)
end

fun place-image-align(img :: Image, x :: Number, y :: Number, xp :: ImageXPlace, yp :: ImageYPlace, bg :: Image) -> Image:
  bw = image-width(bg)
  bh = image-height(bg)
  dx = x - anchor-x(img, normalize-xplace(xp))
  dy = y - anchor-y(img, normalize-yplace(yp))
  img-overlay(bw, bh, bw / 2, bh / 2, image-baseline(bg), img, dx, dy, bg, 0, 0, true)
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
  ln = img-line(bw, bh, bw / 2, bh / 2, x1, y1, x2, y2, coerce-color(col))
  img-overlay(bw, bh, bw / 2, bh / 2, image-baseline(bg), ln, 0, 0, bg, 0, 0, true)
end

fun add-line(bg :: Image, x1 :: Number, y1 :: Number, x2 :: Number, y2 :: Number, col :: ImageColor) -> Image:
  bw = image-width(bg)
  bh = image-height(bg)
  minX = num-min(0, num-min(x1, x2))
  minY = num-min(0, num-min(y1, y2))
  maxX = num-max(bw, num-max(x1, x2))
  maxY = num-max(bh, num-max(y1, y2))
  w = maxX - minX
  h = maxY - minY
  ln = img-line(w, h, w / 2, h / 2, x1 - minX, y1 - minY, x2 - minX, y2 - minY, coerce-color(col))
  img-overlay(w, h, w / 2, h / 2, h, ln, 0, 0, bg, 0 - minX, 0 - minY, false)
end

fun rotate(deg :: Number, img :: Image) -> Image:
  w = image-width(img)
  h = image-height(img)
  rad = deg-to-rad(deg)
  c = num-abs(num-cos(rad))
  s = num-abs(num-sin(rad))
  nw = (w * c) + (h * s)
  nh = (w * s) + (h * c)
  img-rotate(nw, nh, nw / 2, nh / 2, deg, img)
end

fun scale-xy(sx :: Number, sy :: Number, img :: Image) -> Image:
  nw = image-width(img) * num-abs(sx)
  nh = image-height(img) * num-abs(sy)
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

fun crop(x :: Number, y :: Number, width :: Number, height :: Number, img :: Image) -> Image:
  cw = check-non-neg(width, "crop")
  ch = check-non-neg(height, "crop")
  img-crop(cw, ch, cw / 2, ch / 2, x, y, cw, ch, img)
end

fun pixel-alpha(c :: Color) -> Number:
  cases (Color) c:
    | color(_, _, _, a) => a
  end
end

fun trim-image(img :: Image) -> Image:
  w = num-floor(image-width(img))
  h = num-floor(image-height(img))
  if (w <= 0) or (h <= 0):
    empty-image
  else:
    fun scan-y(py :: Number, minX :: Number, minY :: Number, maxX :: Number, maxY :: Number) -> {Number; Number; Number; Number}:
      if py >= h:
        {minX; minY; maxX; maxY}
      else:
        fun scan-x(px :: Number, mnx :: Number, mny :: Number, mxx :: Number, mxy :: Number) -> {Number; Number; Number; Number}:
          if px >= w:
            {mnx; mny; mxx; mxy}
          else:
            if pixel-alpha(sample-image-pixel(img, px, py)) > 0:
              scan-x(px + 1, num-min(mnx, px), num-min(mny, py), num-max(mxx, px), num-max(mxy, py))
            else:
              scan-x(px + 1, mnx, mny, mxx, mxy)
            end
          end
        end
        nb = scan-x(0, minX, minY, maxX, maxY)
        scan-y(py + 1, nb.{0}, nb.{1}, nb.{2}, nb.{3})
      end
    end
    b = scan-y(0, w, h, -1, -1)
    if b.{2} < 0:
      empty-image
    else if (b.{0} == 0) and (b.{1} == 0) and (b.{2} == (w - 1)) and (b.{3} == (h - 1)):
      img
    else:
      crop(b.{0}, b.{1}, (b.{2} - b.{0}) + 1, (b.{3} - b.{1}) + 1, img)
    end
  end
end

fun frame(img :: Image) -> Image:
  w = image-width(img)
  h = image-height(img)
  img-frame(w, h, image-pinhole-x(img), image-pinhole-y(img), img)
end

fun place-pinhole(x :: Number, y :: Number, img :: Image) -> Image:
  img-pinhole(image-width(img), image-height(img), x, y, image-baseline(img), false, img)
end

fun move-pinhole(dx :: Number, dy :: Number, img :: Image) -> Image:
  place-pinhole(image-pinhole-x(img) + dx, image-pinhole-y(img) + dy, img)
end

fun center-pinhole(img :: Image) -> Image:
  place-pinhole(image-width(img) / 2, image-height(img) / 2, img)
end

fun draw-pinhole(img :: Image) -> Image:
  img-pinhole(image-width(img), image-height(img), image-pinhole-x(img), image-pinhole-y(img), image-baseline(img), true, img)
end

fun pack-color-int(c :: Color) -> Number:
  cases (Color) c:
    | color(r, g, b, a) =>
      ri = num-max(0, num-min(255, num-round(r)))
      gi = num-max(0, num-min(255, num-round(g)))
      bi = num-max(0, num-min(255, num-round(b)))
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
    img-empty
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

fun blend-over(topC :: Color, botC :: Color) -> Color:
  cases (Color) topC:
    | color(tr, tg, tb, ta) =>
      if ta <= 0:
        botC
      else if ta >= 1:
        topC
      else:
        cases (Color) botC:
          | color(br, bg, bb, ba) =>
            outA = ta + (ba * (1 - ta))
            if outA <= 0:
              transparent
            else:
              color(
                ((tr * ta) + (br * ba * (1 - ta))) / outA,
                ((tg * ta) + (bg * ba * (1 - ta))) / outA,
                ((tb * ta) + (bb * ba * (1 - ta))) / outA,
                outA)
            end
        end
      end
  end
end

fun scale-color-alpha(c :: Color, mul :: Number) -> Color:
  cases (Color) c:
    | color(r, g, b, a) => color(r, g, b, num-max(0, num-min(1, a * mul)))
  end
end

fun point-in-poly(px :: Number, py :: Number, pts :: List<{Number; Number}>) -> Boolean:
  cases (List<{Number; Number}>) pts:
    | empty => false
    | link(firstPt, _) =>
      fun loop(cur :: List<{Number; Number}>, prev :: {Number; Number}, inside :: Boolean) -> Boolean:
        cases (List<{Number; Number}>) cur:
          | empty => inside
          | link(pt, rst) =>
            xi = pt.{0}
            yi = pt.{1}
            xj = prev.{0}
            yj = prev.{1}
            crosses =
              ((yi > py) <> (yj > py)) and
              (px < ((((xj - xi) * (py - yi)) / (yj - yi)) + xi))
            nextInside = if crosses: not(inside) else: inside end
            loop(rst, pt, nextInside)
        end
      end
      lastPt = pts.last()
      loop(pts, lastPt, false)
  end
end

fun sample-image-pixel(img :: Image, x :: Number, y :: Number) -> Color:
  w = image-width(img)
  h = image-height(img)
  if (x < 0) or (y < 0) or (x >= w) or (y >= h):
    transparent
  else:
    cx = x + 0.5
    cy = y + 0.5
    cases (Image) img:
      | img-empty => transparent
      | img-rect(_, _, _, _, mode, alpha, c) =>
        if mode == "outline":
          if (x < 1) or (y < 1) or (x >= (w - 1)) or (y >= (h - 1)):
            scale-color-alpha(c, alpha)
          else:
            transparent
          end
        else:
          scale-color-alpha(c, alpha)
        end
      | img-ellipse(_, _, _, _, mode, alpha, c) =>
        rx = w / 2
        ry = h / 2
        if (rx <= 0) or (ry <= 0):
          transparent
        else:
          dx = (cx - rx) / rx
          dy = (cy - ry) / ry
          d2 = (dx * dx) + (dy * dy)
          if mode == "outline":
            irx = num-max(0.5, rx - 1)
            iry = num-max(0.5, ry - 1)
            idx = (cx - rx) / irx
            idy = (cy - ry) / iry
            if (d2 <= 1) and (((idx * idx) + (idy * idy)) >= 1):
              scale-color-alpha(c, alpha)
            else:
              transparent
            end
          else if d2 <= 1:
            scale-color-alpha(c, alpha)
          else:
            transparent
          end
        end
      | img-wedge(_, _, _, _, rad, _, mode, alpha, c) =>
        dx = cx - rad
        dy = cy - rad
        if ((dx * dx) + (dy * dy)) <= (rad * rad):
          scale-color-alpha(c, alpha)
        else:
          transparent
        end
      | img-polygon(_, _, _, _, pts, mode, alpha, c) =>
        if point-in-poly(x + 0.499999, y + 0.499999, pts):
          scale-color-alpha(c, alpha)
        else:
          transparent
        end
      | img-line(_, _, _, _, x1, y1, x2, y2, c) =>
        vx = x2 - x1
        vy = y2 - y1
        len2 = (vx * vx) + (vy * vy)
        dist2 =
          if len2 == 0:
            ((cx - x1) * (cx - x1)) + ((cy - y1) * (cy - y1))
          else:
            t = num-max(0, num-min(1, (((cx - x1) * vx) + ((cy - y1) * vy)) / len2))
            projX = x1 + (t * vx)
            projY = y1 + (t * vy)
            ((cx - projX) * (cx - projX)) + ((cy - projY) * (cy - projY))
          end
        if dist2 <= 0.75: c else: transparent end
      | img-text(_, _, _, _, _, txt, _, c, _, _, _, _, _) =>
        if txt == "": transparent else: c end
      | img-overlay(_, _, _, _, _, top, topDx, topDy, bot, botDx, botDy, _) =>
        tc = sample-image-pixel(top, x - topDx, y - topDy)
        cases (Color) tc:
          | color(_, _, _, ta) =>
            if ta >= 1:
              tc
            else if ta <= 0:
              sample-image-pixel(bot, x - botDx, y - botDy)
            else:
              blend-over(tc, sample-image-pixel(bot, x - botDx, y - botDy))
            end
        end
      | img-rotate(_, _, _, _, deg, inner) =>
        iw = image-width(inner)
        ih = image-height(inner)
        rad = deg-to-rad(deg)
        rx = cx - (w / 2)
        ry = cy - (h / 2)
        ix = ((rx * num-cos(rad)) - (ry * num-sin(rad))) + (iw / 2)
        iy = ((rx * num-sin(rad)) + (ry * num-cos(rad))) + (ih / 2)
        sample-image-pixel(inner, num-floor(ix), num-floor(iy))
      | img-scale(_, _, _, _, sx, sy, inner) =>
        if (sx == 0) or (sy == 0):
          transparent
        else:
          ix = if sx > 0: x / sx else: (w - 1 - x) / num-abs(sx) end
          iy = if sy > 0: y / sy else: (h - 1 - y) / num-abs(sy) end
          sample-image-pixel(inner, num-floor(ix), num-floor(iy))
        end
      | img-crop(_, _, _, _, cropX, cropY, _, _, inner) =>
        sample-image-pixel(inner, x + cropX, y + cropY)
      | img-frame(_, _, _, _, inner) =>
        if (x < 1) or (y < 1) or (x >= (w - 1)) or (y >= (h - 1)):
          black
        else:
          sample-image-pixel(inner, x, y)
        end
      | img-pinhole(_, _, _, _, _, _, inner) =>
        sample-image-pixel(inner, x, y)
      | img-bitmap(bw, _, _, _, pixels) =>
        iw = num-max(1, num-round(bw))
        idx = (num-floor(y) * iw) + num-floor(x)
        if (idx >= 0) and (idx < raw-array-length(pixels)):
          unpack-color-int(raw-array-get(pixels, idx))
        else:
          transparent
        end
    end
  end
end

fun color-at-position(img :: Image, x :: Number, y :: Number) -> Color:
  w = num-floor(image-width(img))
  h = num-floor(image-height(img))
  if (x < 0) or (y < 0) or (x >= w) or (y >= h):
    raise("color-at-position: coordinates out of image bounds")
  else:
    sample-image-pixel(img, num-floor(x), num-floor(y))
  end
end

fun image-to-color-list(img :: Image) -> List<Color>:
  w = num-floor(image-width(img))
  h = num-floor(image-height(img))
  total = w * h
  if total <= 0:
    empty
  else:
    build-list(
      lam(idx :: Number) -> Color:
        px = num-modulo(idx, w)
        py = num-floor(idx / w)
        sample-image-pixel(img, px, py)
      end,
      total)
  end
end

fun pixel-color-diff(c1 :: Color, c2 :: Color) -> Number:
  cases (Color) c1:
    | color(rA, gA, bA, aA) =>
      cases (Color) c2:
        | color(rB, gB, bB, aB) =>
          num-abs(rA - rB) + num-abs(gA - gB) + num-abs(bA - bB) + num-abs((aA - aB) * 255)
      end
  end
end

fun images-difference(img1 :: Image, img2 :: Image) -> Either<String, Number>:
  w1 = num-round(image-width(img1))
  h1 = num-round(image-height(img1))
  w2 = num-round(image-width(img2))
  h2 = num-round(image-height(img2))
  if (w1 <> w2) or (h1 <> h2):
    left("Images have different dimensions")
  else if equal-now(img1, img2) or (w1 <= 0) or (h1 <= 0):
    right(0)
  else:
    area = w1 * h1
    stride = if area <= 256: 1 else: num-max(1, num-ceiling(num-sqrt(area / 144))) end
    fun loop-y(py :: Number, acc :: Number) -> Number:
      if py >= h1:
        acc
      else:
        fun loop-x(px :: Number, row-acc :: Number) -> Number:
          if px >= w1:
            row-acc
          else:
            d = pixel-color-diff(sample-image-pixel(img1, px, py), sample-image-pixel(img2, px, py))
            loop-x(px + stride, row-acc + d)
          end
        end
        loop-y(py + stride, loop-x(0, acc))
      end
    end
    right(loop-y(0, 0))
  end
end

fun images-equal(img1 :: Image, img2 :: Image) -> Boolean:
  w1 = num-round(image-width(img1))
  h1 = num-round(image-height(img1))
  w2 = num-round(image-width(img2))
  h2 = num-round(image-height(img2))
  if (w1 <> w2) or (h1 <> h2):
    false
  else if (w1 <= 0) or (h1 <= 0):
    true
  else:
    equal-now(img1, img2)
  end
end

fun image-url(url :: String) -> Image:
  res = prim-host-image-url(url)
  w = res.{0}
  h = res.{1}
  img-bitmap(w, h, w / 2, h / 2, res.{2})
end

fun image-file(path :: String) -> Image:
  res = prim-host-image-file(path)
  w = res.{0}
  h = res.{1}
  img-bitmap(w, h, w / 2, h / 2, res.{2})
end

fun save-image(img :: Image, path :: String) -> Image:
  block:
    prim-host-save-image(img, path)
    img
  end
end
