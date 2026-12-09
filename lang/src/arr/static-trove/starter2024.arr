provide from _Prel:
  * hiding (
    set,
    index,
    left,
    right,
    is-left,
    is-right,
    is-Either,
    _list-eq3,
    _sort-elem-lt,
    _raw-array-to-list-lit,
    _rng-seeded,
    _rng-state,
    _raw-arr-kvs-to-list,
    _raw-arr-rows-to-list,
    _raw-arr-cols-to-list,
    _prelude-narrow-box,
    is-_prelude-narrow-box,
    is-_PreludeNarrowBox,
    _global-str-find
  ),
  type * hiding (Either, _PreludeNarrowBox),
  data List,
  data Option
end
provide from _Lists:
  set
end
provide from _Img:
  above,
  above-align,
  above-align-list,
  above-list,
  add-line,
  below,
  below-align,
  below-align-list,
  below-list,
  beside,
  beside-align,
  beside-align-list,
  beside-list,
  center-pinhole,
  circle,
  color-at-position,
  color-list-to-bitmap,
  color-list-to-image,
  color-named,
  crop,
  draw-pinhole,
  ellipse,
  empty-color-scene,
  empty-image,
  empty-scene,
  ff-decorative,
  ff-default,
  ff-modern,
  ff-roman,
  ff-script,
  ff-swiss,
  ff-symbol,
  ff-system,
  flip-horizontal,
  flip-vertical,
  frame,
  fs-italic,
  fs-normal,
  fs-slant,
  fw-bold,
  fw-light,
  fw-normal,
  image-baseline,
  image-height,
  image-pinhole-x,
  image-pinhole-y,
  image-to-color-list,
  image-url,
  image-width,
  images-difference,
  images-equal,
  is-FillMode,
  is-FontFamily,
  is-FontStyle,
  is-FontWeight,
  is-Point,
  is-XPlace,
  is-YPlace,
  is-angle,
  is-ff-decorative,
  is-ff-default,
  is-ff-modern,
  is-ff-roman,
  is-ff-script,
  is-ff-swiss,
  is-ff-symbol,
  is-ff-system,
  is-fs-italic,
  is-fs-normal,
  is-fs-slant,
  is-fw-bold,
  is-fw-light,
  is-image,
  is-image-color,
  is-mode,
  is-mode-fade,
  is-mode-outline,
  is-mode-solid,
  is-point-polar,
  is-point-xy,
  is-side-count,
  is-step-count,
  is-transparency,
  is-x-left,
  is-x-middle,
  is-x-pinhole,
  is-x-place,
  is-x-right,
  is-y-baseline,
  is-y-bottom,
  is-y-center,
  is-y-pinhole,
  is-y-place,
  is-y-top,
  isosceles-triangle,
  line,
  mode-fade,
  mode-outline,
  mode-solid,
  move-pinhole,
  name-to-color,
  overlay,
  overlay-align,
  overlay-align-list,
  overlay-list,
  overlay-onto-offset,
  overlay-xy,
  place-image,
  place-image-align,
  place-pinhole,
  point,
  point-polar,
  point-polygon,
  point-xy,
  put-image,
  put-image as translate,
  radial-star,
  rectangle,
  reflect-x,
  reflect-y,
  regular-polygon,
  rhombus,
  right-triangle,
  rotate,
  scale,
  scale as dilate,
  scale-xy,
  scene-line,
  square,
  star,
  star-polygon,
  star-sized,
  text,
  text-font,
  triangle,
  triangle-aas,
  triangle-asa,
  triangle-ass,
  triangle-saa,
  triangle-sas,
  triangle-ssa,
  triangle-sss,
  underlay,
  underlay-align,
  underlay-align-list,
  underlay-list,
  underlay-xy,
  wedge,
  x-center,
  x-left,
  x-middle,
  x-pinhole,
  x-right,
  y-baseline,
  y-bottom,
  y-center,
  y-middle,
  y-pinhole,
  y-top,
  type Color,
  type FillMode,
  type FontFamily,
  type FontStyle,
  type FontWeight,
  type Image,
  type ImageColor,
  type ImageFontFamily,
  type ImageFontStyle,
  type ImageFontWeight,
  type ImageMode,
  type ImageXPlace,
  type ImageYPlace,
  type Point,
  type XPlace,
  type YPlace,
  data FillMode,
  data FontFamily,
  data FontStyle,
  data FontWeight,
  data Point,
  data XPlace,
  data YPlace
end
provide from _Consts:
  PI,
  E
end
provide:
  abs,
  sin,
  cos,
  tan,
  expt,
  sqr,
  sqrt,
  negate,
  check-image,
  check-color
end

import prelude as _Prel
import lists as _Lists
import image as _Img
import color as _Col
import constants as _Consts
include from _Prel: *, type *, data * end
include from _Img: *, type *, data * end
include from _Consts: *, type *, data * end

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
_narrow-col-box :: _PreludeNarrowBox<Color> = _prelude-narrow-box(_Col.black)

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
  if _Col.is-Color(x):
    block:
      _ = to-repr({"__pyret_narrow_box__"; "adt"; _narrow-col-box; x})
      _narrow-col-box!val
    end
  else:
    raise("check-color: expected a Color, got " + to-repr(x))
  end
end
