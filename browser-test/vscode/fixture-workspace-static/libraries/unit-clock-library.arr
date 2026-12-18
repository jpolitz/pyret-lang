use context url-file("https://raw.githubusercontent.com/bootstrapworld/starter-files/main/libraries", "core.arr")

provide *

import starter2024 as Starter
include from Starter:
    * hiding(translate, filter, range, sort, sin, cos, tan, dilate, image-url)
end

core-marker-seen = came-from-local-filesystem

fun deg-to-rad(d):
  num-exact((d / 180) * PI)
end

fun rad-to-deg(r):
  num-exact((r / PI) * 180)
end

var radius = 100
deg-incr = 5
var angle-incr = deg-to-rad(deg-incr)
var max-num-revolutions = 2
var cos-fn = lam(ang): num-cos(ang) end
var sin-fn = lam(ang): num-sin(ang) end
var user-fn= lam(ang): 0 end
var x-scaler = rad-to-deg
var notch-radius = 2
var sin-color   = 'green'
var cos-color   = 'blue'
var user-fn-color  = 'transparent'
var axis-color  = 'grey'
var x-axis-len-in-radii = 7.5
var x-axis-num-quadrants = 9
var x-axis-len = x-axis-len-in-radii * radius
var clock-color = 'black'
var _clock-circumference = 0
var _clock-wise = true
var _clock-starting-quadrant = 0
var draw-moving-line-p = true

fun make-number-sign(label):
  text(label, 12, 'black')
end

fun make-clock-number-sign(n):

  text(notch-num-to-label(n), 20, clock-color)
end

fun clock-hop(n):
  n + angle-incr
end

fun rad-to-abscissa(r):
  ((r / (PI / 2)) / x-axis-num-quadrants) * x-axis-len
end

fun notch-num-to-label(n2) block:

  n = num-modulo(n2, 4)

  num-pis-in-circ = num-exact(_clock-circumference / PI)
  if num-is-integer(num-pis-in-circ) block:
    coeff = n * (num-pis-in-circ / 4)

    if coeff == 0: "0"
    else if num-is-integer(coeff):
      if coeff == 1: "π"
      else: num-to-string(coeff) + "π"
      end
    else if num-is-integer(2 * coeff):
      coeff2 = 2 * coeff
      if coeff2 == 1: "π/2"
      else: num-to-string(coeff2) + "π/2"
      end
    else:
      coeff4 = 4 * coeff
      if coeff4 == 1: "π/4"
      else: num-to-string(coeff4) + "π/4"
      end
    end
  else if num-is-integer(_clock-circumference) and (num-modulo(_clock-circumference, 4) == 0):

    var n3 = (n / 4) * _clock-circumference
    n3 := num-modulo(n3, _clock-circumference)
    if n3 == 0:
      num-to-string(_clock-circumference)
    else:
      num-to-string(n3)
    end
  else:

    var n3 = (n / 4) * _clock-circumference
    num-to-string-digits(n3, 2)
  end
end

fun draw-coord-curve-onto(theta-range, coord-gen-fn, curve-color, img) block:

  var offset = _clock-starting-quadrant * (PI / 2)
  if not(_clock-wise) block:
    offset := 0 - offset
  else: 0
  end
  proj-range = for map(theta from theta-range):
    theta2 = if _clock-wise: theta else: 0 - theta end
    {rad-to-abscissa(theta) + notch-radius; -1 * coord-gen-fn(theta2 + offset) * radius}
  end

  cases(List) proj-range:
    | empty => raise("No points given!")
    | link(first, rest) =>
      {shadow img; _} = for fold({shadow img; {prev-x; prev-y}} from {img; first}, cur from rest):
        {poynt-x; poynt-y} = cur
        new-img = scene-line(img, prev-x, prev-y + radius, poynt-x, poynt-y + radius, curve-color)
        {new-img; cur}
      end
      if draw-moving-line-p:
        {prev-x; prev-y} = first
        scene-line(img, prev-x, radius, prev-x, prev-y + radius, curve-color)
      else: img
      end
  end
end

fun make-notched-x-axis-line() block:
  var x-axis-line = place-pinhole(0,0, line(x-axis-len, 0, axis-color))
  fuzz = 1
  notch-range = range-by(0, x-axis-num-quadrants + fuzz, 1)

  notch = circle(notch-radius, 'outline', 'black')

  for map(notch-num2 from notch-range) block:
    notch-num = num-modulo(notch-num2, 4)

    var notch-x = (notch-num2 / x-axis-num-quadrants) * x-axis-len

    x-axis-line := overlay-align(
      'pinhole', 'pinhole',

      place-pinhole((-1 * notch-x) + notch-radius, notch-radius, notch),
      x-axis-line)
    var label = make-number-sign(notch-num-to-label(notch-num))
    label := place-pinhole((-1 * notch-x) + notch-radius, notch-radius - 10, label)
    x-axis-line := overlay-align('pinhole', 'pinhole', label, x-axis-line)
  end

  x-axis-line
end

fun draw-clock-and-graph(n):

  notch = circle(notch-radius, 'solid', 'black')
  y-axis-labels = overlay-xy(
    beside-align("top",
                 overlay-xy(make-number-sign("1 "),
                 -6, -4,
                 square(20, 'solid','transparent')), notch),
    -3,
    (radius * 2) - 20,
    beside-align("bottom",
                 overlay-xy(make-number-sign("-1"),
                 4, -4,
                 square(20, 'solid','transparent')), notch))

  beside-list([list:
      draw-clock(n),
      rectangle(radius, 0, "outline", "white"),
      square(5, "solid", "transparent"),
      overlay-xy(y-axis-labels, 25, 0, draw-graph(n))
      ])
end

fun draw-clock-face() block:

  clock-points = [list: 0, 1, 2, 3]
  num-clock-points = clock-points.length()
  placed-labels = for map(clock-point from clock-points) block:
    var physical-clock-point = clock-point
    var actual-clock-point = clock-point
    actual-clock-point := num-modulo(clock-point - _clock-starting-quadrant, 4)

    label-img = make-clock-number-sign(actual-clock-point)
    half-label-width = image-width(label-img) / 2
    half-label-height = image-height(label-img) / 2

    var clock-x = 0
    var clock-y = 0
    if _clock-wise block:
      if clock-point == 0 block: clock-y := 1
      else if clock-point == 1: clock-x := -1
      else if clock-point == 2: clock-y := -1
      else if clock-point == 3: clock-x := 1
      else: 0
      end
    else:
      if clock-point == 1: physical-clock-point := 3
      else if clock-point == 3: physical-clock-point := 1
      else: 0
      end
      if clock-point == 0 block: clock-y := 1
      else if clock-point == 1: clock-x := 1
      else if clock-point == 2: clock-y := -1
      else if clock-point == 3: clock-x := -1
      else: 0
      end
    end

    padding = 5
    clock-x := clock-x * (radius - padding)
    clock-y := clock-y * (radius - padding)

    if (physical-clock-point == 0) or (physical-clock-point == 2):
      clock-x := clock-x + half-label-width
    else: 0
    end

    if (physical-clock-point == 1) or (physical-clock-point == 3) block:
      clock-y := clock-y + half-label-height
    else: 0
    end

    if (physical-clock-point == 1):
      clock-x := clock-x + (2 * half-label-width)
    else: 0
    end

    if (physical-clock-point == 2):
      clock-y := clock-y + (2 * half-label-height)
    else: 0
    end

    place-pinhole(clock-x, clock-y, label-img)
  end
  placed-labels
end

fun draw-clock(n) block:

  var adj-n = n - (PI / 2)
  adj-n := adj-n + (_clock-starting-quadrant * (PI / 2))
  var x-coord = 0
  x-coord := cos-fn(adj-n) * radius
  if not(_clock-wise): x-coord := 0 - x-coord
  else: 0
  end
  y-coord = sin-fn(adj-n) * radius
  containing-rect = square(2 * radius, "solid", "white")
  u-circle = circle(radius, 'outline', clock-color)
  placed-labels = draw-clock-face()
  vertical-axis = place-pinhole(0, radius, line(0, radius * 2, axis-color))
  horiz-axis = place-pinhole(radius, 0, line(radius * 2, 0, axis-color))
  r-line = place-pinhole(

  if x-coord > 0: 0 else: 0 - x-coord end,
    if y-coord > 0: 0 else: 0 - y-coord end,
      line(x-coord, y-coord, 'darkgreen'))
      along-x-drop = place-pinhole(if x-coord > 0: 0 else: 0 - x-coord end, 0 - y-coord, line(x-coord,0, sin-color))
      along-y-drop = place-pinhole(0 - x-coord, if y-coord > 0: 0 else: 0 - y-coord end, line(0,y-coord, cos-color))
    overlay-list([list: u-circle, vertical-axis, horiz-axis, r-line, along-x-drop, along-y-drop]
    + placed-labels + [list: containing-rect])
end

fun draw-graph(n):
  containing-rect = place-pinhole(0, radius, rectangle(x-axis-len, 2 * radius, "outline", "white"))

  y-axis-line = place-pinhole(0, radius, line(0, 2 * radius, axis-color))
  x-axis-line = make-notched-x-axis-line()
  fuzz = angle-incr
  axes-lines = overlay(x-axis-line, y-axis-line)
  theta-range = range-by(0, n + fuzz, angle-incr)

  draw-coord-curve-onto(
    theta-range, user-fn, user-fn-color,
    draw-coord-curve-onto(
      theta-range, sin-fn, sin-color,
      draw-coord-curve-onto(
        theta-range, cos-fn, cos-color,
        overlay(axes-lines, containing-rect))))
end

fun stop-clock(n):
  n >= (x-axis-num-quadrants * (PI / 2))

end

fun start-clock(
    frames-per-second :: NumPositive,
    num-slices :: NumPositive,
    is-cw :: Boolean,
    __clock-start :: NumPositive) block:
  _clock-wise := is-cw
  _clock-circumference := num-slices
  var _clock-start2 = __clock-start
  if not(_clock-wise): _clock-start2 := 0 - _clock-start2
  else: 0
  end
  _clock-starting-quadrant := num-modulo(num-round(_clock-start2 / 3), 4)

  r = reactor:
    init: 0,
    seconds-per-tick: 1 / frames-per-second,
    on-tick: clock-hop,
    to-draw: draw-clock-and-graph,
    stop-when: stop-clock
  end
  R.interact(r)
  nothing
end

fun start-clock-fn(spt, slices, f) block:
  user-fn := f
  user-fn-color := 'orange'
  start-clock(spt, slices, true, 12)
end
