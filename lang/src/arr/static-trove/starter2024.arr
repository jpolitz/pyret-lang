provide *
provide-types *

include prelude
include image
include constants

translate = put-image
dilate = scale
reflect-x = flip-vertical
reflect-y = flip-horizontal

fun abs(n :: Number) -> Number:
  num-abs(n)
end

fun sin(n :: Number) -> Number:
  num-sin(n)
end

fun cos(n :: Number) -> Number:
  num-cos(n)
end

fun tan(n :: Number) -> Number:
  num-tan(n)
end

fun expt(base :: Number, power :: Number) -> Number:
  num-expt(base, power)
end

fun sqr(n :: Number) -> Number:
  num-sqr(n)
end

fun sqrt(n :: Number) -> Number:
  num-sqrt(n)
end

fun negate(n :: Number) -> Number:
  0 - n
end

_narrow-img-box :: _PreludeNarrowBox<Image> = _prelude-narrow-box(empty-image)
_narrow-col-box :: _PreludeNarrowBox<Color> = _prelude-narrow-box(black)

fun check-image(x :: Any) -> Image:
  if is-image(x):
    block:
      _ = to-repr({"__pyret_narrow_box__"; "adt"; _narrow-img-box; x})
      _narrow-img-box!val
    end
  else:
    raise("check-image: expected an Image, got " + to-repr(x))
  end
end

fun check-color(x :: Any) -> Color:
  if is-Color(x):
    block:
      _ = to-repr({"__pyret_narrow_box__"; "adt"; _narrow-col-box; x})
      _narrow-col-box!val
    end
  else:
    raise("check-color: expected a Color, got " + to-repr(x))
  end
end
