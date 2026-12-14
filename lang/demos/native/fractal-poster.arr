use context static-pyret
include image
include color
import system as SYS

fun clamp-byte(x :: Number) -> Number:
  num-max(0, num-min(255, num-round(x)))
end

fun lerp-color(t :: Number, r1 :: Number, g1 :: Number, b1 :: Number, r2 :: Number, g2 :: Number, b2 :: Number) -> Color:
  u = 1 - t
  color(
    clamp-byte((u * r1) + (t * r2)),
    clamp-byte((u * g1) + (t * g2)),
    clamp-byte((u * b1) + (t * b2)),
    1
  )
end

fun deg-rad(d :: Number) -> Number:
  (d * ~3.141592653589793) / ~180.0
end

fun draw-pythagoras(
  canvas :: Image,
  depth :: Number,
  max-d :: Number,
  x1 :: Number,
  y1 :: Number,
  x2 :: Number,
  y2 :: Number
) -> Image:
  dx = x2 - x1
  dy = y2 - y1
  x3 = x2 + dy
  y3 = y2 - dx
  x4 = x1 + dy
  y4 = y1 - dx
  cx = (x1 + x2 + x3 + x4) / ~4.0
  cy = (y1 + y2 + y3 + y4) / ~4.0
  sz = num-sqrt((dx * dx) + (dy * dy))
  ang = (num-atan2(0 - dy, dx) * ~180.0) / ~3.141592653589793
  t = (max-d - depth) / max-d
  box-col = lerp-color(t, 124, 74, 33, 34, 197, 94)
  tile = rotate(
    ang,
    overlay(
      square(sz, "outline", color(15, 23, 42, 0.4)),
      square(sz, "solid", box-col)
    )
  )
  next-canvas = place-image(tile, cx, cy, canvas)
  if depth <= 0:
    next-canvas
  else:
    apex-x = x4 + (~0.5 * (dx + dy))
    apex-y = y4 + (~0.5 * (dy - dx))
    c-left = draw-pythagoras(next-canvas, depth - 1, max-d, x4, y4, apex-x, apex-y)
    draw-pythagoras(c-left, depth - 1, max-d, apex-x, apex-y, x3, y3)
  end
end

fun sierpinski(depth :: Number, sz :: Number) -> Image:
  if depth <= 0:
    triangle(sz, "solid", color(241, 196, 15, 0.92))
  else:
    sub = sierpinski(depth - 1, sz / 2)
    above(sub, beside(sub, sub))
  end
end

fun mandala-ring(k :: Number, count :: Number, radius :: Number, col :: Color) -> Image:
  if k >= count:
    empty-image
  else:
    ang = (k * 360) / count
    petal = rotate(ang, ellipse(radius * 2, radius * 0.42, "outline", col))
    overlay(petal, mandala-ring(k + 1, count, radius, col))
  end
end

fun build-mandala() -> Image:
  r1 = mandala-ring(0, 18, 92, color(56, 189, 248, 0.75))
  r2 = mandala-ring(0, 12, 64, color(244, 114, 182, 0.85))
  core = overlay(
    star(28, "solid", color(250, 204, 21, 1)),
    circle(34, "solid", color(30, 41, 59, 0.95))
  )
  overlay(core, overlay(r2, r1))
end

fun build-poster() -> Image block:
  t0 = time-now()
  bg = rectangle(920, 620, "solid", color(15, 23, 42, 1))
  card-left = overlay(
    rectangle(500, 470, "outline", color(71, 85, 105, 1)),
    rectangle(500, 470, "solid", color(30, 41, 59, 1))
  )
  card-right-top = overlay(
    rectangle(350, 225, "outline", color(71, 85, 105, 1)),
    rectangle(350, 225, "solid", color(30, 41, 59, 1))
  )
  card-right-bot = overlay(
    rectangle(350, 225, "outline", color(71, 85, 105, 1)),
    rectangle(350, 225, "solid", color(30, 41, 59, 1))
  )

  left-panel-tree = draw-pythagoras(card-left, 8, 8, ~212.0, ~405.0, ~288.0, ~405.0)
  tri-img = sierpinski(5, 176)
  mandala-img = build-mandala()

  title = text-font("Static Pyret -> C11 + Clang + Cairo/PangoCairo", 24, color(248, 250, 252, 1), "Sans", "swiss", "normal", "bold", false)
  subtitle = text-font("Pure Static Pyret image scene graph compiled to standalone native ELF64", 14, color(148, 163, 184, 1), "Sans", "modern", "normal", "normal", false)
  lbl-tree = text-font("Depth-8 Pythagoras Tree (511 rotated squares)", 13, color(167, 243, 208, 1), "Sans", "modern", "normal", "bold", false)
  lbl-mandala = text-font("18-Fold Bezier Mandala", 13, color(125, 211, 252, 1), "Sans", "modern", "normal", "bold", false)
  lbl-sierp = text-font("Depth-5 Sierpinski Gasket (243 triangles)", 13, color(253, 224, 71, 1), "Sans", "modern", "normal", "bold", false)

  left-panel = place-image(lbl-tree, 250, 445, left-panel-tree)
  right-top-panel = place-image(
    lbl-mandala,
    175,
    205,
    place-image(mandala-img, 175, 102, card-right-top)
  )
  right-bot-panel = place-image(
    lbl-sierp,
    175,
    205,
    place-image(tri-img, 175, 104, card-right-bot)
  )

  s0 = place-image(title, 460, 36, bg)
  s1 = place-image(subtitle, 460, 66, s0)
  s2 = place-image(left-panel, 280, 345, s1)
  s3 = place-image(right-top-panel, 725, 222, s2)
  s4 = place-image(right-bot-panel, 725, 468, s3)
  t1 = time-now()
  print("Scene graph constructed in " + num-to-string(t1 - t0) + " ms\n")
  s4
end

cli-args = SYS.get-cli-args()
out-path = cases (List) cli-args:
  | empty => "/tmp/static-pyret-fractal-poster.png"
  | link(_, rest) =>
    cases (List) rest:
      | empty => "/tmp/static-pyret-fractal-poster.png"
      | link(first-arg, _) => first-arg
    end
end

poster = build-poster()
t-save0 = time-now()
_ = save-image(poster, out-path)
t-save1 = time-now()
reloaded = image-file(out-path)
sample-tree = color-at-position(reloaded, 280, 380)
sample-star = color-at-position(reloaded, 725, 222)
print("Rasterized & wrote PNG (" + num-to-string(image-width(reloaded)) + "x" + num-to-string(image-height(reloaded)) + ") to " + out-path + " in " + num-to-string(t-save1 - t-save0) + " ms\n")
print("Sampled pixels: tree=" + torepr(sample-tree) + " mandala-core=" + torepr(sample-star) + "\n")
