use static global

provide from _Col:
  *,
  type *,
  data *
end
provide:
  *,
  type *,
  data *
end

import color as _Col
include from _Col: *, type *, data * end

is-color = is-Color

data Point:
  | point-xy(x :: Number, y :: Number)
  | point-polar(r :: Number, theta :: Number)
end

point = point-xy
type Point2D = Point

data XPlace:
  | x-left
  | x-middle
  | x-pinhole
  | x-right
end

data YPlace:
  | y-top
  | y-center
  | y-pinhole
  | y-baseline
  | y-bottom
end

x-center = x-middle
y-middle = y-center

fun is-transparency(n :: Number) -> Boolean:
  (n >= 0) and (n <= 1)
end

data FillMode:
  | mode-solid
  | mode-outline
  | mode-fade(n :: Number)
end

data FontFamily:
  | ff-default
  | ff-decorative
  | ff-roman
  | ff-script
  | ff-swiss
  | ff-modern
  | ff-symbol
  | ff-system
end

data FontStyle:
  | fs-normal
  | fs-italic
  | fs-slant
end

data FontWeight:
  | fw-normal
  | fw-bold
  | fw-light
end
