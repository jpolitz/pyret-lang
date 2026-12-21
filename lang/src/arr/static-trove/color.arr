use static global

provide *
provide-types *

include builtin-prims
include option

data Color:
  | color(
      red :: Number,
      green :: Number,
      blue :: Number,
      alpha :: Number)
end

orange = color(255, 165, 0, 1)
red = color(255, 0, 0, 1)
orange-red = color(255, 69, 0, 1)
tomato = color(255, 99, 71, 1)
dark-red = color(139, 0, 0, 1)
fire-brick = color(178, 34, 34, 1)
crimson = color(220, 20, 60, 1)
deep-pink = color(255, 20, 147, 1)
maroon = color(176, 48, 96, 1)
indian-red = color(205, 92, 92, 1)
medium-violet-red = color(199, 21, 133, 1)
violet-red = color(208, 32, 144, 1)
light-coral = color(240, 128, 128, 1)
hot-pink = color(255, 105, 180, 1)
pale-violet-red = color(219, 112, 147, 1)
light-pink = color(255, 182, 193, 1)
rosy-brown = color(188, 143, 143, 1)
pink = color(255, 192, 203, 1)
orchid = color(218, 112, 214, 1)
lavender-blush = color(255, 240, 245, 1)
snow = color(255, 250, 250, 1)
chocolate = color(210, 105, 30, 1)
saddle-brown = color(139, 69, 19, 1)
brown = color(132, 60, 36, 1)
dark-orange = color(255, 140, 0, 1)
coral = color(255, 127, 80, 1)
sienna = color(160, 82, 45, 1)
salmon = color(250, 128, 114, 1)
peru = color(205, 133, 63, 1)
dark-goldenrod = color(184, 134, 11, 1)
goldenrod = color(218, 165, 32, 1)
sandy-brown = color(244, 164, 96, 1)
light-salmon = color(255, 160, 122, 1)
dark-salmon = color(233, 150, 122, 1)
gold = color(255, 215, 0, 1)
yellow = color(255, 255, 0, 1)
olive = color(128, 128, 0, 1)
burlywood = color(222, 184, 135, 1)
tan = color(210, 180, 140, 1)
navajo-white = color(255, 222, 173, 1)
peach-puff = color(255, 218, 185, 1)
khaki = color(240, 230, 140, 1)
dark-khaki = color(189, 183, 107, 1)
moccasin = color(255, 228, 181, 1)
wheat = color(245, 222, 179, 1)
bisque = color(255, 228, 196, 1)
pale-goldenrod = color(238, 232, 170, 1)
blanched-almond = color(255, 235, 205, 1)
medium-goldenrod = color(234, 234, 173, 1)
papaya-whip = color(255, 239, 213, 1)
misty-rose = color(255, 228, 225, 1)
lemon-chiffon = color(255, 250, 205, 1)
antique-white = color(250, 235, 215, 1)
cornsilk = color(255, 248, 220, 1)
light-goldenrod-yellow = color(250, 250, 210, 1)
old-lace = color(253, 245, 230, 1)
linen = color(250, 240, 230, 1)
light-yellow = color(255, 255, 224, 1)
seashell = color(255, 245, 238, 1)
beige = color(245, 245, 220, 1)
floral-white = color(255, 250, 240, 1)
ivory = color(255, 255, 240, 1)
green = color(0, 255, 0, 1)
lawn-green = color(124, 252, 0, 1)
chartreuse = color(127, 255, 0, 1)
green-yellow = color(173, 255, 47, 1)
yellow-green = color(154, 205, 50, 1)
medium-forest-green = color(107, 142, 35, 1)
olive-drab = color(107, 142, 35, 1)
dark-olive-green = color(85, 107, 47, 1)
dark-sea-green = color(143, 188, 139, 1)
lime = color(0, 255, 0, 1)
dark-green = color(0, 100, 0, 1)
lime-green = color(50, 205, 50, 1)
forest-green = color(34, 139, 34, 1)
spring-green = color(0, 255, 127, 1)
medium-spring-green = color(0, 250, 154, 1)
sea-green = color(46, 139, 87, 1)
medium-sea-green = color(60, 179, 113, 1)
aquamarine = color(112, 216, 144, 1)
light-green = color(144, 238, 144, 1)
pale-green = color(152, 251, 152, 1)
medium-aquamarine = color(102, 205, 170, 1)
turquoise = color(64, 224, 208, 1)
light-sea-green = color(32, 178, 170, 1)
medium-turquoise = color(72, 209, 204, 1)
honeydew = color(240, 255, 240, 1)
mint-cream = color(245, 255, 250, 1)
royal-blue = color(65, 105, 225, 1)
dodger-blue = color(30, 144, 255, 1)
deep-sky-blue = color(0, 191, 255, 1)
cornflower-blue = color(100, 149, 237, 1)
steel-blue = color(70, 130, 180, 1)
light-sky-blue = color(135, 206, 250, 1)
dark-turquoise = color(0, 206, 209, 1)
cyan = color(0, 255, 255, 1)
aqua = color(0, 255, 255, 1)
dark-cyan = color(0, 139, 139, 1)
teal = color(0, 128, 128, 1)
sky-blue = color(135, 206, 235, 1)
cadet-blue = color(95, 158, 160, 1)
dark-slate-gray = color(47, 79, 79, 1)
dark-slate-grey = dark-slate-gray
light-slate-gray = color(119, 136, 153, 1)
light-slate-grey = light-slate-gray
slate-gray = color(112, 128, 144, 1)
slate-grey = slate-gray
light-steel-blue = color(176, 196, 222, 1)
light-blue = color(173, 216, 230, 1)
powder-blue = color(176, 224, 230, 1)
pale-turquoise = color(175, 238, 238, 1)
light-cyan = color(224, 255, 255, 1)
alice-blue = color(240, 248, 255, 1)
azure = color(240, 255, 255, 1)
medium-blue = color(0, 0, 205, 1)
dark-blue = color(0, 0, 139, 1)
midnight-blue = color(25, 25, 112, 1)
navy = color(36, 36, 140, 1)
blue = color(0, 0, 255, 1)
indigo = color(75, 0, 130, 1)
blue-violet = color(138, 43, 226, 1)
medium-slate-blue = color(123, 104, 238, 1)
slate-blue = color(106, 90, 205, 1)
purple = color(160, 32, 240, 1)
dark-slate-blue = color(72, 61, 139, 1)
dark-violet = color(148, 0, 211, 1)
dark-orchid = color(153, 50, 204, 1)
medium-purple = color(147, 112, 219, 1)
medium-orchid = color(186, 85, 211, 1)
magenta = color(255, 0, 255, 1)
fuchsia = color(255, 0, 255, 1)
dark-magenta = color(139, 0, 139, 1)
violet = color(238, 130, 238, 1)
plum = color(221, 160, 221, 1)
lavender = color(230, 230, 250, 1)
thistle = color(216, 191, 216, 1)
ghost-white = color(248, 248, 255, 1)
white = color(255, 255, 255, 1)
white-smoke = color(245, 245, 245, 1)
gainsboro = color(220, 220, 220, 1)
light-gray = color(211, 211, 211, 1)
light-grey = light-gray
silver = color(192, 192, 192, 1)
gray = color(190, 190, 190, 1)
grey = gray
dark-gray = color(169, 169, 169, 1)
dark-grey = dark-gray
dim-gray = color(105, 105, 105, 1)
dim-grey = dim-gray
black = color(0, 0, 0, 1)
transparent = color(0, 0, 0, 0)
rebecca-purple = color(102, 51, 153, 1)

fun color-named(name :: String) -> Color:
  if name == "black": black
  else if name == "white": white
  else if name == "red": red
  else if name == "blue": blue
  else if name == "green": green
  else if name == "yellow": yellow
  else if name == "transparent": transparent
  else if name == "orange": orange
  else if name == "purple": purple
  else if name == "crimson": crimson
  else if name == "midnightblue": midnight-blue
  else if name == "navy": navy
  else if name == "gray": gray
  else if name == "grey": gray
  else if name == "gold": gold
  else if name == "pink": pink
  else if name == "cyan": cyan
  else if name == "brown": brown
  else:
    k = string-replace(string-replace(string-to-lower(name), " ", ""), "-", "")
    if k == "": raise(string-append("Unknown color name: ", name))
    else if string-char-at(k, 0) == "a":
      if k == "antiquewhite": antique-white
      else if k == "aquamarine": aquamarine
      else if k == "aqua": aqua
      else if k == "aliceblue": alice-blue
      else if k == "azure": azure
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "b":
      if k == "brown": brown
      else if k == "burlywood": burlywood
      else if k == "bisque": bisque
      else if k == "blanchedalmond": blanched-almond
      else if k == "beige": beige
      else if k == "blue": blue
      else if k == "blueviolet": blue-violet
      else if k == "black": black
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "c":
      if k == "crimson": crimson
      else if k == "chocolate": chocolate
      else if k == "coral": coral
      else if k == "cornsilk": cornsilk
      else if k == "chartreuse": chartreuse
      else if k == "cornflowerblue": cornflower-blue
      else if k == "cyan": cyan
      else if k == "cadetblue": cadet-blue
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "d":
      if k == "darkred": dark-red
      else if k == "deeppink": deep-pink
      else if k == "darkorange": dark-orange
      else if k == "darkgoldenrod": dark-goldenrod
      else if k == "darksalmon": dark-salmon
      else if k == "darkkhaki": dark-khaki
      else if k == "darkolivegreen": dark-olive-green
      else if k == "darkseagreen": dark-sea-green
      else if k == "darkgreen": dark-green
      else if k == "dodgerblue": dodger-blue
      else if k == "deepskyblue": deep-sky-blue
      else if k == "darkturquoise": dark-turquoise
      else if k == "darkcyan": dark-cyan
      else if k == "darkslategray": dark-slate-gray
      else if k == "darkslategrey": dark-slate-gray
      else if k == "darkblue": dark-blue
      else if k == "darkslateblue": dark-slate-blue
      else if k == "darkviolet": dark-violet
      else if k == "darkorchid": dark-orchid
      else if k == "darkmagenta": dark-magenta
      else if k == "darkgray": dark-gray
      else if k == "darkgrey": dark-gray
      else if k == "dimgray": dim-gray
      else if k == "dimgrey": dim-gray
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "f":
      if k == "firebrick": fire-brick
      else if k == "floralwhite": floral-white
      else if k == "forestgreen": forest-green
      else if k == "fuchsia": fuchsia
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "g":
      if k == "goldenrod": goldenrod
      else if k == "gold": gold
      else if k == "green": green
      else if k == "greenyellow": green-yellow
      else if k == "ghostwhite": ghost-white
      else if k == "gainsboro": gainsboro
      else if k == "gray": gray
      else if k == "grey": gray
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "h":
      if k == "hotpink": hot-pink
      else if k == "honeydew": honeydew
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "i":
      if k == "indianred": indian-red
      else if k == "ivory": ivory
      else if k == "indigo": indigo
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "k":
      if k == "khaki": khaki
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "l":
      if k == "lightcoral": light-coral
      else if k == "lightpink": light-pink
      else if k == "lavenderblush": lavender-blush
      else if k == "lightsalmon": light-salmon
      else if k == "lemonchiffon": lemon-chiffon
      else if k == "lightgoldenrodyellow": light-goldenrod-yellow
      else if k == "linen": linen
      else if k == "lightyellow": light-yellow
      else if k == "lawngreen": lawn-green
      else if k == "lime": lime
      else if k == "limegreen": lime-green
      else if k == "lightgreen": light-green
      else if k == "lightseagreen": light-sea-green
      else if k == "lightskyblue": light-sky-blue
      else if k == "lightslategray": light-slate-gray
      else if k == "lightslategrey": light-slate-gray
      else if k == "lightsteelblue": light-steel-blue
      else if k == "lightblue": light-blue
      else if k == "lightcyan": light-cyan
      else if k == "lavender": lavender
      else if k == "lightgray": light-gray
      else if k == "lightgrey": light-gray
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "m":
      if k == "maroon": maroon
      else if k == "mediumvioletred": medium-violet-red
      else if k == "moccasin": moccasin
      else if k == "mediumgoldenrod": medium-goldenrod
      else if k == "mistyrose": misty-rose
      else if k == "mediumforestgreen": medium-forest-green
      else if k == "mediumspringgreen": medium-spring-green
      else if k == "mediumseagreen": medium-sea-green
      else if k == "mediumaquamarine": medium-aquamarine
      else if k == "mediumturquoise": medium-turquoise
      else if k == "mintcream": mint-cream
      else if k == "mediumblue": medium-blue
      else if k == "midnightblue": midnight-blue
      else if k == "mediumslateblue": medium-slate-blue
      else if k == "mediumpurple": medium-purple
      else if k == "mediumorchid": medium-orchid
      else if k == "magenta": magenta
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "n":
      if k == "navajowhite": navajo-white
      else if k == "navy": navy
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "o":
      if k == "orange": orange
      else if k == "orangered": orange-red
      else if k == "orchid": orchid
      else if k == "olive": olive
      else if k == "oldlace": old-lace
      else if k == "olivedrab": olive-drab
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "p":
      if k == "palevioletred": pale-violet-red
      else if k == "pink": pink
      else if k == "peru": peru
      else if k == "peachpuff": peach-puff
      else if k == "palegoldenrod": pale-goldenrod
      else if k == "papayawhip": papaya-whip
      else if k == "palegreen": pale-green
      else if k == "powderblue": powder-blue
      else if k == "paleturquoise": pale-turquoise
      else if k == "purple": purple
      else if k == "plum": plum
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "r":
      if k == "red": red
      else if k == "rosybrown": rosy-brown
      else if k == "royalblue": royal-blue
      else if k == "rebeccapurple": rebecca-purple
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "s":
      if k == "snow": snow
      else if k == "saddlebrown": saddle-brown
      else if k == "sienna": sienna
      else if k == "salmon": salmon
      else if k == "sandybrown": sandy-brown
      else if k == "seashell": seashell
      else if k == "springgreen": spring-green
      else if k == "seagreen": sea-green
      else if k == "steelblue": steel-blue
      else if k == "skyblue": sky-blue
      else if k == "slategray": slate-gray
      else if k == "slategrey": slate-gray
      else if k == "slateblue": slate-blue
      else if k == "silver": silver
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "t":
      if k == "tomato": tomato
      else if k == "tan": tan
      else if k == "turquoise": turquoise
      else if k == "teal": teal
      else if k == "thistle": thistle
      else if k == "transparent": transparent
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "v":
      if k == "violetred": violet-red
      else if k == "violet": violet
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "w":
      if k == "wheat": wheat
      else if k == "white": white
      else if k == "whitesmoke": white-smoke
      else: raise(string-append("Unknown color name: ", name))
      end
    else if string-char-at(k, 0) == "y":
      if k == "yellow": yellow
      else if k == "yellowgreen": yellow-green
      else: raise(string-append("Unknown color name: ", name))
      end
    else: raise(string-append("Unknown color name: ", name))
    end
  end
end
fun name-to-color(name :: String) -> Option<Color>:
  prim-try-catch(
    lam() -> Option<Color>: some(color-named(name)) end,
    lam(_tag :: String, _payload :: Any) -> Option<Color>: none end)
end
