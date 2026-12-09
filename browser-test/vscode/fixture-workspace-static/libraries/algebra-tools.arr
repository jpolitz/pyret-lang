use context starter2024

provide *

import error as Err
import lists as L
import math as Math
import sets as Sets

import url-file("https://raw.githubusercontent.com/bootstrapworld/starter-files/refs/heads/main/libraries/", "foundations.arr") as F

fun draw-inequality(points :: L.List<Number>, f :: (Number -> Boolean), msg-img :: Image) -> Image block:

  STRIP-WIDTH = 400
  STRIP-HEIGHT = 30
  tri = rotate(90, triangle(10, "solid", "black"))
  num-intervals = 10
  c1 = F.make-color(100, 100, 255, 0.5)
  strip = rectangle(STRIP-WIDTH + 48, STRIP-HEIGHT, "outline", "transparent")
  inequalities-bg = overlay(rectangle(STRIP-WIDTH, 2, "solid", "black"), strip)
  axis = translate(flip-horizontal(tri),
    STRIP-WIDTH + 38, STRIP-HEIGHT / 2,
    translate(tri, 10, STRIP-HEIGHT / 2, inequalities-bg))

  fun num-to-mark(n):
    if num-is-integer(n): num-to-string(n)
    else: num-to-string-digits(n, 2) end
  end

  fun dot-builder(draw-point :: (Number -> Image), project :: (Number -> Number), shadow points :: L.List<Number>, base :: Image) -> Image:
    points.foldl(
      lam(p, img):
        translate(draw-point(p), project(p) + 24, STRIP-HEIGHT / 2, img)
      end,
      base)
  end

  fun label-builder(project :: (Number -> Number), shadow points :: L.List<Number>, alignment :: String, c :: String) -> Image:
    points.foldl(
      lam(p, img):
        translate(
          overlay-align("center", alignment,
            rotate(90, text(num-to-mark(p), 10, c)),
            square(30, "solid", "transparent")),
          project(p) + 24, STRIP-HEIGHT / 2,
          img)
      end,
      strip)
  end

  fun draw-shade(rProject :: (Number -> Number), c :: ImageColor) -> Image:
    range-by(0, STRIP-WIDTH, 2).foldl(lam(p, img):
        shadow color = if f(rProject(p)): c else: F.make-color(0, 0, 0, 0) end
        beside(img, rectangle(2, 15, "solid", color))
      end,
      rectangle(0,0,"solid","transparent"))
  end

  start = Math.min(points)
  stop = Math.max(points)

  fun project(p): (p - start) * (STRIP-WIDTH / (stop - start)) end

  fun rProject(p): (p / (STRIP-WIDTH / (stop - start))) + start end

  intervals = range-by(start, stop, (stop - start) / num-intervals)

  intervals-strip = label-builder(project, intervals, "top", "darkgray")

  points-strip = label-builder(project, points, "bottom", "black")

  axis-strip = translate(draw-shade(rProject, c1),
    (STRIP-WIDTH + 50) / 2, STRIP-HEIGHT / 2, axis)

  black-dots-strip = dot-builder(lam(p): circle(2, "solid", "black") end, project, intervals, axis-strip)

  dots-strip = dot-builder(lam(p): translate(
        text(if f(p): "T" else: "F" end, 10, "black"),
        10, 8,
      circle(10, "solid", if f(p): "green" else: "red" end)) end,
    project, points, black-dots-strip)
  when (points.length() <> 8):
    raise("the list must contain exactly 8 points")
  end
  above-list([list: strip, points-strip, dots-strip, intervals-strip, msg-img])
end

fun inequality(f :: (Number -> Boolean), points :: L.List<Number>) -> Image:
  passed = points.foldl(lam(p, shadow count): (if f(p): count + 1 else: count end) end, 0)
  msg-img = if (passed == 4):
    text(" ", 20, "green")
  else: text("Challenge yourself: Find 4 true examples and 4 false", 20, "red")
  end
  draw-inequality(points, f, msg-img)
end

fun or-union(f1 :: (Number -> Boolean), f2 :: (Number -> Boolean), points :: L.List<Number>) -> Image:
  msg-img = text("All regions shaded blue are part of the solution", 20, "blue")
  overlay-align(
    "center", "top",
    text("UNION", 20, "black"),
    draw-inequality(points, lam(x): f1(x) or f2(x) end, msg-img))
end

fun and-intersection(f1 :: (Number -> Boolean), f2 :: (Number -> Boolean), points :: L.List<Number>) -> Image:
  start = Math.min(points)
  stop = Math.max(points)
  f = lam(x): f1(x) and f2(x) end
  has-intersection = L.any(f, range-by(0, 600, 1))
  msg-img = if has-intersection:
    text("All regions shaded blue are part of the solution", 20, "blue")
  else: text("No solution exists within this range!", 20, "blue")
  end
  overlay-align(
    "center", "top",
    text("INTERSECTION", 20, "black"),
    draw-inequality(points, lam(x): f1(x) and f2(x) end, msg-img))
end

factorial :: (n :: NumNonNegative) -> Number
fun factorial(n):
  if (n <= 1): 1
  else: n * factorial(n - 1)
  end
end

permute-wo-replace :: <A>(items :: L.List<A>, choose :: Number) -> L.List<List<A>>
fun permute-wo-replace(items, choose):
  if items.length() == 0: [list:]
  else if choose == 0: [list:]
  else if choose == 1: items.map(lam(e): [list: e] end)
  else:
    items.foldl(lam(e, acc):
        rest = permute-wo-replace(items.remove(e), choose - 1).map(lam(p):
          link(e, p) end)
        acc.append(rest)
      end,
      [list:])
  end
end

permute-w-replace :: <A>(items :: L.List<A>, choose :: Number) -> L.List<List<A>>
fun permute-w-replace(items, choose):
  if items.length() == 0: [list:]
  else if choose == 0: [list:]
  else if choose == 1: items.map(lam(e): [list: e] end)
  else:
    items.foldl(lam(e, acc):
        rest = permute-w-replace(items, choose - 1).map(lam(p):
          link(e, p) end)
        acc.append(rest)
      end,
      [list:])
  end
end

combine-wo-replace :: <A>(items :: L.List<A>, choose :: Number) -> L.List<List<A>>

fun combine-wo-replace(items, choose):
  if items.length() < choose:
    raise(Err.message-exception("The list must be at least as long as the number of choices"))
  else if items.length() == choose: [list: items]
  else if choose == 1: items.map(lam(e): [list: e] end)
  else:

    cases(List) items:
      | empty => [list:]
      | link(first, rest) =>

        with-first = combine-wo-replace(rest, choose - 1).map(
          lam(c): link(first, c) end)
        without-first = combine-wo-replace(rest, choose)
        with-first.append(without-first)
    end
  end
end

render-list :: (lst :: L.List<L.List<Any>>) -> Image
fun render-list(lst):
  lst-imgs = lst.map(lam(l):
      elt-imgs = l.map(lam(e :: Any) -> Image:
          if is-image(e): check-image(e)
          else: text(to-repr(e), 12, "black")
          end
        end)
      beside-list(elt-imgs)
    end)
  unspoken-img(above-list(lst-imgs))
end

fun whats-missing<A>(answer :: L.List<A>, test :: L.List<A>) -> Any:
  answer-set = Sets.list-to-set(answer)
  test-set = Sets.list-to-set(test)
  diff = answer-set.difference(test-set)
  if diff.size() > 0: diff.to-list()
  else: "You got them all!"
  end
end

fun unspoken-img(img :: Image) -> Image: color-list-to-image(image-to-color-list(img), image-width(img), image-height(img), image-pinhole-x(img), image-pinhole-y(img)) end

fun print-imgs(img-lst :: L.List<Image>) -> Image block:

  padding = 10

  fun img-compare(img1 :: Image, img2 :: Image) -> Boolean:
    (image-height(img1) >= image-height(img2)) and
    (image-width(img1) > image-width(img2))
  end
  fun img-eq(img1 :: Image, img2 :: Image) -> Boolean:
    image-height(img1) == image-height(img2)
  end

  fun maximize-height(img :: Image) -> Image:
    if (image-height(img) > image-width(img)): img
    else: rotate(90, img)
    end
  end

  fun add-padding(img :: Image) -> Image:
    w = image-width(img) + padding
    h = image-height(img) + padding
    overlay(img, rectangle(w, h, "solid", "transparent"))
  end
  fun add-dimensions(img :: Image) -> Image:
    w = image-width(img)
    h = image-height(img)
    wS = num-to-string(w)
    hS = num-to-string(h)
    txt = text([list:wS, "x", hS].join-str(""), 100, "black")
    scaled-txt = if (image-width(img) > image-height(img)):
      scale(0.5, scale(w / image-width(txt), txt))
    else:
      rotate(90, scale(0.5, scale(w / image-height(txt), txt)))
    end
    translate(
      scaled-txt,
      (w / 2),
      (h / 2),
      img)
  end

  fun processor(img :: Image, acc :: L.List<Image>) -> L.List<Image>:
    if (acc.length() == 0): acc.push(img)
    else:
      var split = L.split-at(1,acc)
      var lastRow = split.prefix.last()
      if ((image-width(lastRow) + image-width(img)) > 500):
        acc.push(img)
      else:
        split.suffix.push(beside(lastRow,img))
      end
    end
  end

  img-lst
    .map(maximize-height)
    .sort-by(img-compare, img-eq)
    .map(add-dimensions)
    .map(add-padding)
    .foldl(processor, [list:])
    .foldl(lam(img, acc): below(img, acc) end,
    square(padding,"solid","transparent"))
end
