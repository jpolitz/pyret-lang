use context static-pyret
include image
include color
import system as SYS

data Vec3:
  | vec3(x :: Number, y :: Number, z :: Number)
end

data Material:
  | mat-kind(name :: String, r :: Number, g :: Number, b :: Number, refl :: Number, spec :: Number)
end

data Sphere:
  | sphere(id :: Number, cx :: Number, cy :: Number, cz :: Number, rad :: Number, mat :: Material)
end

data Hit:
  | no-hit
  | hit(t :: Number, px :: Number, py :: Number, pz :: Number, nx :: Number, ny :: Number, nz :: Number, obj-id :: Number, mat :: Material)
end

fun v-add(a :: Vec3, b :: Vec3) -> Vec3:
  vec3(a.x + b.x, a.y + b.y, a.z + b.z)
end

fun v-sub(a :: Vec3, b :: Vec3) -> Vec3:
  vec3(a.x - b.x, a.y - b.y, a.z - b.z)
end

fun v-scale(a :: Vec3, s :: Number) -> Vec3:
  vec3(a.x * s, a.y * s, a.z * s)
end

fun v-dot(a :: Vec3, b :: Vec3) -> Number:
  (a.x * b.x) + (a.y * b.y) + (a.z * b.z)
end

fun v-norm(a :: Vec3) -> Vec3:
  len = num-sqrt(v-dot(a, a))
  vec3(a.x / len, a.y / len, a.z / len)
end

fun clamp01(x :: Number) -> Number:
  if x < ~0.0: ~0.0
  else if x > ~1.0: ~1.0
  else: x
  end
end

fun to-byte-gamma(x :: Number) -> Number:
  num-round(num-sqrt(clamp01(x)) * ~255.0)
end

scene-spheres = [list:
  sphere(0, ~0.0, ~0.15, ~-3.4, ~0.95, mat-kind("Chrome Mirror", ~0.92, ~0.95, ~0.98, ~0.72, ~64.0)),
  sphere(1, ~-1.65, ~-0.15, ~-2.9, ~0.65, mat-kind("Ruby Specular", ~0.92, ~0.20, ~0.28, ~0.28, ~32.0)),
  sphere(2, ~1.55, ~-0.20, ~-2.75, ~0.60, mat-kind("Sapphire Metal", ~0.18, ~0.52, ~0.95, ~0.35, ~40.0)),
  sphere(3, ~-0.45, ~-0.52, ~-2.05, ~0.28, mat-kind("Gold Orb", ~0.96, ~0.76, ~0.18, ~0.42, ~48.0))
]

checker-a = mat-kind("Checker Light", ~0.86, ~0.88, ~0.92, ~0.18, ~16.0)
checker-b = mat-kind("Checker Slate", ~0.16, ~0.20, ~0.28, ~0.18, ~16.0)
light-dir = v-norm(vec3(~0.58, ~0.76, ~0.32))

fun intersect-sphere(ox :: Number, oy :: Number, oz :: Number, dx :: Number, dy :: Number, dz :: Number, s :: Sphere, best :: Hit) -> Hit:
  ocx = ox - s.cx
  ocy = oy - s.cy
  ocz = oz - s.cz
  b = (ocx * dx) + (ocy * dy) + (ocz * dz)
  c = ((ocx * ocx) + (ocy * ocy) + (ocz * ocz)) - (s.rad * s.rad)
  disc = (b * b) - c
  if disc <= ~0.0:
    best
  else:
    sq = num-sqrt(disc)
    t1 = (0 - b) - sq
    t-cand = if t1 > ~0.001: t1 else: (0 - b) + sq end
    if t-cand <= ~0.001:
      best
    else:
      closer = cases (Hit) best:
        | no-hit => true
        | hit(bt, _, _, _, _, _, _, _, _) => t-cand < bt
      end
      if closer:
        px = ox + (t-cand * dx)
        py = oy + (t-cand * dy)
        pz = oz + (t-cand * dz)
        inv-r = ~1.0 / s.rad
        hit(t-cand, px, py, pz, (px - s.cx) * inv-r, (py - s.cy) * inv-r, (pz - s.cz) * inv-r, s.id, s.mat)
      else:
        best
      end
    end
  end
end

fun intersect-spheres-loop(ox :: Number, oy :: Number, oz :: Number, dx :: Number, dy :: Number, dz :: Number, lst :: List<Sphere>, acc :: Hit) -> Hit:
  cases (List) lst:
    | empty => acc
    | link(s, rest) =>
      intersect-spheres-loop(ox, oy, oz, dx, dy, dz, rest, intersect-sphere(ox, oy, oz, dx, dy, dz, s, acc))
  end
end

fun intersect-scene(ox :: Number, oy :: Number, oz :: Number, dx :: Number, dy :: Number, dz :: Number) -> Hit:
  sph-hit = intersect-spheres-loop(ox, oy, oz, dx, dy, dz, scene-spheres, no-hit)
  if dy < ~-0.0001:
    tp = (~-0.8 - oy) / dy
    if (tp > ~0.001) and (tp < ~28.0):
      closer = cases (Hit) sph-hit:
        | no-hit => true
        | hit(bt, _, _, _, _, _, _, _, _) => tp < bt
      end
      if closer:
        px = ox + (tp * dx)
        pz = oz + (tp * dz)
        cell = num-floor(px * ~1.25) + num-floor(pz * ~1.25)
        m = if num-modulo(cell, 2) == 0: checker-a else: checker-b end
        hit(tp, px, ~-0.8, pz, ~0.0, ~1.0, ~0.0, 4, m)
      else:
        sph-hit
      end
    else:
      sph-hit
    end
  else:
    sph-hit
  end
end

fun in-shadow(px :: Number, py :: Number, pz :: Number) -> Boolean:
  sh = intersect-spheres-loop(
    px + (~0.002 * light-dir.x),
    py + (~0.002 * light-dir.y),
    pz + (~0.002 * light-dir.z),
    light-dir.x,
    light-dir.y,
    light-dir.z,
    scene-spheres,
    no-hit
  )
  cases (Hit) sh:
    | no-hit => false
    | hit(_, _, _, _, _, _, _, _, _) => true
  end
end

fun sky-color(dy :: Number) -> Vec3:
  t = clamp01(~0.5 * (dy + ~1.0))
  u = ~1.0 - t
  vec3((u * ~0.88) + (t * ~0.16), (u * ~0.92) + (t * ~0.34), (u * ~0.98) + (t * ~0.72))
end

fun pow-pos(base :: Number, k :: Number) -> Number:
  if k <= 1:
    base
  else:
    half = pow-pos(base, num-floor(k / 2))
    sq = half * half
    if num-modulo(k, 2) == 0: sq else: sq * base end
  end
end

fun trace-ray(
  ox :: Number,
  oy :: Number,
  oz :: Number,
  dx :: Number,
  dy :: Number,
  dz :: Number,
  bounces :: Number,
  prim-counts :: RawArray<Number>,
  refl-counts :: RawArray<Number>,
  ray-counter :: RawArray<Number>
) -> Vec3 block:
  _ = raw-array-set(ray-counter, 0, raw-array-get(ray-counter, 0) + 1)
  h = intersect-scene(ox, oy, oz, dx, dy, dz)
  cases (Hit) h:
    | no-hit => sky-color(dy)
    | hit(_, px, py, pz, nx, ny, nz, obj-id, mat) =>
      _ = if bounces == 3:
        raw-array-set(prim-counts, obj-id, raw-array-get(prim-counts, obj-id) + 1)
      else:
        raw-array-set(refl-counts, obj-id, raw-array-get(refl-counts, obj-id) + 1)
      end
      shadowed = in-shadow(px, py, pz)
      ndotl = num-max(~0.0, (nx * light-dir.x) + (ny * light-dir.y) + (nz * light-dir.z))
      diff = if shadowed: ~0.14 else: ~0.14 + (~0.86 * ndotl) end
      ndotd = (nx * dx) + (ny * dy) + (nz * dz)
      rx = dx - (~2.0 * ndotd * nx)
      ry = dy - (~2.0 * ndotd * ny)
      rz = dz - (~2.0 * ndotd * nz)
      rdotl = num-max(~0.0, (rx * light-dir.x) + (ry * light-dir.y) + (rz * light-dir.z))
      spec = if shadowed or (rdotl <= ~0.0):
        ~0.0
      else:
        ~0.55 * pow-pos(rdotl, 24)
      end
      local-col = vec3(
        (mat.r * diff) + spec,
        (mat.g * diff) + spec,
        (mat.b * diff) + spec
      )
      if (bounces <= 0) or (mat.refl <= ~0.01):
        local-col
      else:
        bounced = trace-ray(
          px + (~0.002 * nx),
          py + (~0.002 * ny),
          pz + (~0.002 * nz),
          rx,
          ry,
          rz,
          bounces - 1,
          prim-counts,
          refl-counts,
          ray-counter
        )
        keep = ~1.0 - mat.refl
        vec3(
          (keep * local-col.x) + (mat.refl * bounced.x),
          (keep * local-col.y) + (mat.refl * bounced.y),
          (keep * local-col.z) + (mat.refl * bounced.z)
        )
      end
  end
end

fun render-scene(w :: Number, h :: Number, out-path :: String) block:
  t0 = time-now()
  prim-counts = raw-array-of(0, 5)
  refl-counts = raw-array-of(0, 5)
  ray-counter = raw-array-of(0, 1)
  aspect = num-to-roughnum(w) / num-to-roughnum(h)
  inv-w = ~1.0 / num-to-roughnum(w)
  inv-h = ~1.0 / num-to-roughnum(h)

  fun render-pixels(idx :: Number, acc :: List<Color>) -> List<Color>:
    if idx < 0:
      acc
    else:
      x = num-modulo(idx, w)
      y = num-floor(idx / w)
      u = ((((num-to-roughnum(x) + ~0.5) * inv-w) * ~2.0) - ~1.0) * aspect * ~0.72
      v = (~1.0 - (((num-to-roughnum(y) + ~0.5) * inv-h) * ~2.0)) * ~0.72
      dir = v-norm(vec3(u, v, ~-1.0))
      rgb = trace-ray(~0.0, ~0.12, ~0.6, dir.x, dir.y, dir.z, 3, prim-counts, refl-counts, ray-counter)
      px-col = color(to-byte-gamma(rgb.x), to-byte-gamma(rgb.y), to-byte-gamma(rgb.z), 1)
      render-pixels(idx - 1, link(px-col, acc))
    end
  end

  pixels = render-pixels((w * h) - 1, empty)
  t1 = time-now()
  bmp = color-list-to-bitmap(pixels, w, h)
  badge-txt = text-font(
    "Static Pyret 3D Whitted Raytracer (" + num-to-string(w) + "x" + num-to-string(h) + ", " + num-to-string(raw-array-get(ray-counter, 0)) + " rays)",
    14,
    color(248, 250, 252, 1),
    "Sans",
    "modern",
    "normal",
    "bold",
    false
  )
  badge-bg = rectangle(w, 28, "solid", color(15, 23, 42, 0.76))
  framed = place-image(overlay(badge-txt, badge-bg), w / 2, 14, bmp)
  _ = save-image(framed, out-path)
  t2 = time-now()

  stats = table: object, role, primary-hits, reflection-hits
    row: "Chrome Mirror", "Center reflective sphere", raw-array-get(prim-counts, 0), raw-array-get(refl-counts, 0)
    row: "Ruby Specular", "Left crimson sphere", raw-array-get(prim-counts, 1), raw-array-get(refl-counts, 1)
    row: "Sapphire Metal", "Right blue sphere", raw-array-get(prim-counts, 2), raw-array-get(refl-counts, 2)
    row: "Gold Orb", "Foreground gold sphere", raw-array-get(prim-counts, 3), raw-array-get(refl-counts, 3)
    row: "Checker Floor", "Infinite ground plane", raw-array-get(prim-counts, 4), raw-array-get(refl-counts, 4)
  end

  print("Raytrace compute (" + num-to-string(raw-array-get(ray-counter, 0)) + " traced rays): " + num-to-string(t1 - t0) + " ms\n")
  print("PNG encode (" + out-path + "): " + num-to-string(t2 - t1) + " ms\n")
  print(tostring(stats) + "\n")
end

fun nth-or(lst :: List<String>, idx :: Number, fallback :: String) -> String:
  cases (List) lst:
    | empty => fallback
    | link(f, r) => if idx <= 0: f else: nth-or(r, idx - 1, fallback) end
  end
end

cli-args = SYS.get-cli-args()
out-path = nth-or(cli-args, 1, "/tmp/static-pyret-raytracer.png")
w = cases (Option) string-to-number(nth-or(cli-args, 2, "640")):
  | some(n) => n
  | none => 640
end
h = cases (Option) string-to-number(nth-or(cli-args, 3, "480")):
  | some(n) => n
  | none => 480
end

render-scene(w, h, out-path)
