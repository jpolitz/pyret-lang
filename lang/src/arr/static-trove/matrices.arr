use static global

provide *
provide-types *

include builtin-prims
include prelude
import foldr, all from lists
import math as M
import valueskeleton as VS

fun check-exact-int(n :: Number, label :: String) -> Number:
  if num-is-roughnum(n) or not(num-is-integer(n)):
    raise([string: label, " must be an exact integer, got ", n])
  else:
    n
  end
end

fun check-nonneg-int(n :: Number, label :: String) -> Number:
  i = check-exact-int(n, label)
  if i < 0:
    raise([string: label, " must be non-negative, got ", i])
  else:
    i
  end
end

fun check-pos-int(n :: Number, label :: String) -> Number:
  i = check-exact-int(n, label)
  if i <= 0:
    raise([string: label, " must be positive, got ", i])
  else:
    i
  end
end

fun is-num-zero(v :: Number) -> Boolean:
  if num-is-roughnum(v):
    num-abs(v) < ~0.000000000001
  else:
    v == 0
  end
end

fun coerce-numeric-cell(v :: Any) -> Number:
  if is-number(v):
    str-parse-num(to-string(v))
  else:
    raise([string: "Invalid Matrix input: expected numeric value, got ", torepr(v)])
  end
end

fun build-num-list(n :: Number, fn :: (Number -> Number)) -> List<Number>:
  fun loop(i :: Number, acc :: List<Number>) -> List<Number>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(fn(i), acc))
    end
  end
  loop(n - 1, empty)
end

fun chunk-list(cols :: Number, flat :: List<Number>) -> List<List<Number>>:
  if is-empty(flat):
    empty
  else:
    sp = split-at(cols, flat)
    link(sp.prefix, chunk-list(cols, sp.suffix))
  end
end

fun flatten-grid(grid :: List<List<Number>>) -> List<Number>:
  for foldr(acc :: List<Number> from empty, row :: List<Number> from grid):
    row.append(acc)
  end
end

fun swap-grid-rows(grid :: List<List<Number>>, i :: Number, j :: Number) -> List<List<Number>>:
  if i == j:
    grid
  else:
    ri = grid.get(i)
    rj = grid.get(j)
    grid.set(i, rj).set(j, ri)
  end
end

fun gauss-elim-grid(
  m :: Number,
  n :: Number,
  init-grid :: List<List<Number>>,
  use-jordan :: Boolean,
  unitize-pivot :: Boolean,
  largest-pivot :: Boolean
) -> { grid :: List<List<Number>>, swaps :: Number, det-scale :: Number, rank :: Number }:
  fun find-largest(g :: List<List<Number>>, lead :: Number, cand :: Number, best-idx :: Number, best-abs :: Number) -> Number:
    if cand >= m:
      best-idx
    else:
      v = g.get(cand).get(lead)
      if is-num-zero(v):
        find-largest(g, lead, cand + 1, best-idx, best-abs)
      else:
        ca = num-abs(v)
        if (best-idx == -1) or (ca > best-abs):
          find-largest(g, lead, cand + 1, cand, ca)
        else:
          find-largest(g, lead, cand + 1, best-idx, best-abs)
        end
      end
    end
  end
  fun find-first(g :: List<List<Number>>, cand :: Number, lead :: Number) -> Number:
    if cand >= m:
      -1
    else if is-num-zero(g.get(cand).get(lead)):
      find-first(g, cand + 1, lead)
    else:
      cand
    end
  end
  fun step(
    g0 :: List<List<Number>>,
    r :: Number,
    lead :: Number,
    swaps :: Number,
    det-scale :: Number,
    rnk :: Number
  ) -> { grid :: List<List<Number>>, swaps :: Number, det-scale :: Number, rank :: Number }:
    if (r >= m) or (lead >= n):
      { grid: g0, swaps: swaps, det-scale: det-scale, rank: rnk }
    else:
      piv-row = if largest-pivot:
        find-largest(g0, lead, r, -1, 0)
      else:
        find-first(g0, r, lead)
      end
      if piv-row == -1:
        step(g0, r, lead + 1, swaps, det-scale, rnk)
      else:
        g1 = swap-grid-rows(g0, r, piv-row)
        next-swaps = if piv-row <> r: swaps + 1 else: swaps end
        piv-val = g1.get(r).get(lead)
        next-scale = if unitize-pivot: det-scale * piv-val else: det-scale end
        pivot-row-norm = if unitize-pivot:
          g1.get(r).map(lam(x :: Number) -> Number: x / piv-val end).set(lead, 1)
        else:
          g1.get(r)
        end
        g2 = g1.set(r, pivot-row-norm)
        eff-piv = if unitize-pivot: 1 else: piv-val end
        g3 = build-num-list(m, lam(idx :: Number) -> Number: idx end).map(
          lam(i2 :: Number) -> List<Number>:
            row2 = g2.get(i2)
            if (i2 == r) or (not(use-jordan) and (i2 < r)):
              row2
            else:
              v-lead = row2.get(lead)
              if is-num-zero(v-lead):
                row2
              else:
                factor = v-lead / eff-piv
                map2(
                  lam(dst-v :: Number, src-v :: Number) -> Number: dst-v - (factor * src-v) end,
                  row2,
                  pivot-row-norm
                ).set(lead, 0)
              end
            end
          end
        )
        step(g3, r + 1, lead + 1, next-swaps, next-scale, rnk + 1)
      end
    end
  end
  step(init-grid, 0, 0, 0, 1, 0)
end

data Pivoting:
  | first-nonzero-element
  | largest-element
end

data Vector:
  | vec-internal(vals :: List<Number>)
sharing:
  method length(self) -> Number:
    self.vals.length()
  end,
  method get(self, i :: Number) -> Number:
    idx = check-exact-int(i, "Vector index")
    if (idx < 0) or (idx >= self.vals.length()):
      raise([string: "Vector index ", idx, " out of bounds"])
    else:
      self.vals.get(idx)
    end
  end,
  method to-list(self) -> List<Number>:
    self.vals
  end,
  method magnitude(self) -> Number:
    sum-sq = for fold(acc :: Number from 0, x :: Number from self.vals):
      acc + (x * x)
    end
    num-sqrt(sum-sq)
  end,
  method normalize(self) -> Vector:
    mag = self.magnitude()
    if is-num-zero(mag):
      raise("Cannot normalize zero vector")
    else:
      vec-internal(self.vals.map(lam(x :: Number) -> Number: x / mag end))
    end
  end,
  method scale(self, k :: Number) -> Vector:
    vec-internal(self.vals.map(lam(x :: Number) -> Number: x * k end))
  end,
  method dot(self, other :: Vector) -> Number:
    if self.vals.length() <> other.vals.length():
      raise("Vector dot product dimension mismatch")
    else:
      for fold2(acc :: Number from 0, a :: Number from self.vals, b :: Number from other.vals):
        acc + (a * b)
      end
    end
  end,
  method cross(self, other :: Vector) -> Vector:
    if (self.vals.length() <> 3) or (other.vals.length() <> 3):
      raise("Cross product is only defined on 3D vectors")
    else:
      a1 = self.vals.get(0)
      a2 = self.vals.get(1)
      a3 = self.vals.get(2)
      b1 = other.vals.get(0)
      b2 = other.vals.get(1)
      b3 = other.vals.get(2)
      vec-internal([list:
        (a2 * b3) - (a3 * b2),
        (a3 * b1) - (a1 * b3),
        (a1 * b2) - (a2 * b1)
      ])
    end
  end,
  method add(self, other :: Vector) -> Vector:
    if self.vals.length() <> other.vals.length():
      raise("Vector addition dimension mismatch")
    else:
      vec-internal(map2(lam(a :: Number, b :: Number) -> Number: a + b end, self.vals, other.vals))
    end
  end,
  method sub(self, other :: Vector) -> Vector:
    if self.vals.length() <> other.vals.length():
      raise("Vector subtraction dimension mismatch")
    else:
      vec-internal(map2(lam(a :: Number, b :: Number) -> Number: a - b end, self.vals, other.vals))
    end
  end,
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-collection("vector", self.vals.map(VS.vs-value))
  end
end

data Matrix:
  | mtx-internal(rows :: Number, cols :: Number, grid :: List<List<Number>>)
sharing:
  method get(self, r :: Number, c :: Number) -> Number:
    ri = check-exact-int(r, "Matrix row index")
    ci = check-exact-int(c, "Matrix col index")
    if (ri < 0) or (ri >= self.rows) or (ci < 0) or (ci >= self.cols):
      raise("Matrix index out of bounds")
    else:
      self.grid.get(ri).get(ci)
    end
  end,
  method row(self, r :: Number) -> Matrix:
    ri = check-exact-int(r, "Matrix row index")
    if (ri < 0) or (ri >= self.rows):
      raise("Matrix row out of bounds")
    else:
      mtx-internal(1, self.cols, [list: self.grid.get(ri)])
    end
  end,
  method col(self, c :: Number) -> Matrix:
    ci = check-exact-int(c, "Matrix col index")
    if (ci < 0) or (ci >= self.cols):
      raise("Matrix col out of bounds")
    else:
      mtx-internal(self.rows, 1, self.grid.map(lam(rw :: List<Number>) -> List<Number>: [list: rw.get(ci)] end))
    end
  end,
  method submatrix(self, row-list :: List<Number>, col-list :: List<Number>) -> Matrix:
    nr = row-list.length()
    nc = col-list.length()
    if (nr == 0) or (nc == 0):
      raise("submatrix requires non-empty row and column lists")
    else:
      sub-grid = row-list.map(
        lam(r :: Number) -> List<Number>:
          ri = check-exact-int(r, "Submatrix row")
          if (ri < 0) or (ri >= self.rows):
            raise("Submatrix row index out of bounds")
          else:
            rw = self.grid.get(ri)
            col-list.map(
              lam(c :: Number) -> Number:
                ci = check-exact-int(c, "Submatrix col")
                if (ci < 0) or (ci >= self.cols):
                  raise("Submatrix col index out of bounds")
                else:
                  rw.get(ci)
                end
              end
            )
          end
        end
      )
      mtx-internal(nr, nc, sub-grid)
    end
  end,
  method transpose(self) -> Matrix:
    if (self.rows == 0) or (self.cols == 0):
      mtx-internal(self.cols, self.rows, empty)
    else:
      t-grid = range(0, self.cols).map(
        lam(c :: Number) -> List<Number>:
          self.grid.map(lam(rw :: List<Number>) -> Number: rw.get(c) end)
        end
      )
      mtx-internal(self.cols, self.rows, t-grid)
    end
  end,
  method hermitian(self) -> Matrix:
    self.transpose()
  end,
  method diagonal(self) -> Matrix:
    k = num-min(self.rows, self.cols)
    if k == 0:
      mtx-internal(0, 0, empty)
    else:
      mtx-internal(1, k, [list: build-num-list(k, lam(i :: Number) -> Number: self.grid.get(i).get(i) end)])
    end
  end,
  method upper-triangle(self) -> Matrix:
    if self.rows <> self.cols:
      raise("Cannot make a non-square upper-triangular matrix")
    else:
      u-grid = range(0, self.rows).map(
        lam(r :: Number) -> List<Number>:
          rw = self.grid.get(r)
          build-num-list(self.cols, lam(c :: Number) -> Number: if c >= r: rw.get(c) else: 0 end end)
        end
      )
      mtx-internal(self.rows, self.cols, u-grid)
    end
  end,
  method lower-triangle(self) -> Matrix:
    if self.rows <> self.cols:
      raise("Cannot make a non-square lower-triangular matrix")
    else:
      l-grid = range(0, self.rows).map(
        lam(r :: Number) -> List<Number>:
          rw = self.grid.get(r)
          build-num-list(self.cols, lam(c :: Number) -> Number: if c <= r: rw.get(c) else: 0 end end)
        end
      )
      mtx-internal(self.rows, self.cols, l-grid)
    end
  end,
  method row-list(self) -> List<Matrix>:
    self.grid.map(lam(rw :: List<Number>) -> Matrix: mtx-internal(1, self.cols, [list: rw]) end)
  end,
  method col-list(self) -> List<Matrix>:
    range(0, self.cols).map(lam(c :: Number) -> Matrix: self.col(c) end)
  end,
  method map(self, fn :: (Number -> Number)) -> Matrix:
    mtx-internal(
      self.rows,
      self.cols,
      self.grid.map(lam(rw :: List<Number>) -> List<Number>: rw.map(fn) end)
    )
  end,
  method map2(self, fn :: (Number, Number -> Number), other :: Matrix) -> Matrix:
    if (self.rows <> other.rows) or (self.cols <> other.cols):
      raise("Matrix dimension mismatch in map2")
    else:
      mtx-internal(
        self.rows,
        self.cols,
        map2(lam(r1 :: List<Number>, r2 :: List<Number>) -> List<Number>: map2(fn, r1, r2) end, self.grid, other.grid)
      )
    end
  end,
  method row-map(self, fn :: (Matrix -> Matrix)) -> Matrix:
    mapped = self.row-list().map(fn)
    cases(List<Matrix>) mapped:
      | empty => self
      | link(m0, rest) =>
        for fold(acc :: Matrix from m0, mr :: Matrix from rest):
          acc.stack(mr)
        end
    end
  end,
  method col-map(self, fn :: (Matrix -> Matrix)) -> Matrix:
    mapped = self.col-list().map(fn)
    cases(List<Matrix>) mapped:
      | empty => self
      | link(m0, rest) =>
        for fold(acc :: Matrix from m0, mc :: Matrix from rest):
          acc.augment(mc)
        end
    end
  end,
  method augment(self, other :: Matrix) -> Matrix:
    if self.rows <> other.rows:
      raise("Matrix augment requires equal row counts")
    else:
      mtx-internal(
        self.rows,
        self.cols + other.cols,
        map2(lam(r1 :: List<Number>, r2 :: List<Number>) -> List<Number>: r1.append(r2) end, self.grid, other.grid)
      )
    end
  end,
  method stack(self, other :: Matrix) -> Matrix:
    if self.cols <> other.cols:
      raise("Matrix stack requires equal column counts")
    else:
      mtx-internal(self.rows + other.rows, self.cols, self.grid.append(other.grid))
    end
  end,
  method scale(self, k :: Number) -> Matrix:
    self.map(lam(x :: Number) -> Number: x * k end)
  end,
  method trace(self) -> Number:
    if self.rows <> self.cols:
      raise("trace requires a square matrix")
    else:
      M.sum(self.diagonal().to-list())
    end
  end,
  method dot(self, other :: Matrix) -> Number:
    if (self.rows <> other.rows) or (self.cols <> other.cols):
      raise("Matrix dot requires equal dimensions")
    else:
      for fold2(acc :: Number from 0, a :: Number from flatten-grid(self.grid), b :: Number from flatten-grid(other.grid)):
        acc + (a * b)
      end
    end
  end,
  method add(self, other :: Matrix) -> Matrix:
    self.map2(lam(a :: Number, b :: Number) -> Number: a + b end, other)
  end,
  method sub(self, other :: Matrix) -> Matrix:
    self.map2(lam(a :: Number, b :: Number) -> Number: a - b end, other)
  end,
  method subtract(self, other :: Matrix) -> Matrix:
    self.sub(other)
  end,
  method mult(self, other :: Matrix) -> Matrix:
    if self.cols <> other.rows:
      raise("Matrix multiplication dimension mismatch")
    else:
      ot = other.transpose()
      prod-grid = self.grid.map(
        lam(r1 :: List<Number>) -> List<Number>:
          ot.grid.map(
            lam(c2 :: List<Number>) -> Number:
              for fold2(acc :: Number from 0, a :: Number from r1, b :: Number from c2):
                acc + (a * b)
              end
            end
          )
        end
      )
      mtx-internal(self.rows, other.cols, prod-grid)
    end
  end,
  method expt(self, n :: Number) -> Matrix:
    exp-int = check-nonneg-int(n, "Matrix exponent")
    if self.rows <> self.cols:
      raise("Matrix expt requires a square matrix")
    else:
      id-grid = range(0, self.rows).map(
        lam(r :: Number) -> List<Number>:
          build-num-list(self.rows, lam(c :: Number) -> Number: if r == c: 1 else: 0 end end)
        end
      )
      ident = mtx-internal(self.rows, self.rows, id-grid)
      fun pow-loop(base :: Matrix, k :: Number, acc :: Matrix) -> Matrix:
        if k == 0:
          acc
        else if num-modulo(k, 2) == 1:
          pow-loop(base.mult(base), (k - 1) / 2, acc.mult(base))
        else:
          pow-loop(base.mult(base), k / 2, acc)
        end
      end
      pow-loop(self, exp-int, ident)
    end
  end,
  method determinant(self) -> Number:
    if self.rows <> self.cols:
      raise("determinant requires a square matrix")
    else if self.rows == 0:
      1
    else:
      res = gauss-elim-grid(self.rows, self.cols, self.grid, false, false, true)
      if res.rank < self.rows:
        0
      else:
        diag-prod = for fold(acc :: Number from 1, i :: Number from range(0, self.rows)):
          acc * res.grid.get(i).get(i)
        end
        if num-modulo(res.swaps, 2) == 1: 0 - diag-prod else: diag-prod end
      end
    end
  end,
  method det(self) -> Number:
    self.determinant()
  end,
  method rref(self) -> Matrix:
    res = gauss-elim-grid(self.rows, self.cols, self.grid, true, true, false)
    mtx-internal(self.rows, self.cols, res.grid)
  end,
  method row-echelon(self, use-jordan :: Boolean, unitize-pivot :: Boolean, pivoting :: Pivoting) -> Matrix:
    largest = is-largest-element(pivoting)
    res = gauss-elim-grid(self.rows, self.cols, self.grid, use-jordan, unitize-pivot, largest)
    mtx-internal(self.rows, self.cols, res.grid)
  end,
  method rank(self) -> Number:
    gauss-elim-grid(self.rows, self.cols, self.grid, false, false, true).rank
  end,
  method nullity(self) -> Number:
    self.cols - self.rank()
  end,
  method lp-norm(self, p :: Number) -> Number:
    if p <= 0:
      raise("lp-norm requires positive p")
    else:
      total = for fold(acc :: Number from 0, x :: Number from flatten-grid(self.grid)):
        acc + num-expt(num-abs(x), p)
      end
      num-expt(total, 1 / p)
    end
  end,
  method l1-norm(self) -> Number:
    for fold(acc :: Number from 0, x :: Number from flatten-grid(self.grid)):
      acc + num-abs(x)
    end
  end,
  method l-inf-norm(self) -> Number:
    for fold(mx :: Number from 0, x :: Number from flatten-grid(self.grid)):
      num-max(mx, num-abs(x))
    end
  end,
  method linf-norm(self) -> Number:
    self.l-inf-norm()
  end,
  method frobenius-norm(self) -> Number:
    num-sqrt(self.dot(self))
  end,
  method l2-norm(self) -> Number:
    self.frobenius-norm()
  end,
  method is-invertible(self) -> Boolean:
    (self.rows == self.cols) and not(is-num-zero(self.determinant()))
  end,
  method is-roughly-zero(self) -> Boolean:
    all(is-num-zero, flatten-grid(self.grid))
  end,
  method is-orthonormal(self) -> Boolean:
    if self.rows < self.cols:
      false
    else:
      prod = self.transpose().mult(self)
      id-grid = range(0, self.cols).map(
        lam(r :: Number) -> List<Number>:
          build-num-list(self.cols, lam(c :: Number) -> Number: if r == c: 1 else: 0 end end)
        end
      )
      diff = prod.sub(mtx-internal(self.cols, self.cols, id-grid))
      all(lam(x :: Number) -> Boolean: num-abs(x) < ~0.000001 end, flatten-grid(diff.grid))
    end
  end,
  method inverse(self) -> Matrix:
    if (self.rows <> self.cols) or not(self.is-invertible()):
      raise("Matrix is singular or non-square and cannot be inverted")
    else:
      n = self.rows
      id-grid = range(0, n).map(
        lam(r :: Number) -> List<Number>:
          build-num-list(n, lam(c :: Number) -> Number: if r == c: 1 else: 0 end end)
        end
      )
      aug = self.augment(mtx-internal(n, n, id-grid))
      elim = gauss-elim-grid(n, 2 * n, aug.grid, true, true, true)
      if elim.rank < n:
        raise("Matrix is singular and cannot be inverted")
      else:
        inv-grid = elim.grid.map(lam(rw :: List<Number>) -> List<Number>: rw.drop(n) end)
        mtx-internal(n, n, inv-grid)
      end
    end
  end,
  method solve(self, b :: Matrix) -> Matrix:
    if (self.rows <> self.cols) or (self.rows <> b.rows):
      raise("solve dimension mismatch: expected square matrix matching RHS rows")
    else:
      self.inverse().mult(b)
    end
  end,
  method least-squares-solve(self, b :: Matrix) -> Matrix:
    at = self.transpose()
    ata = at.mult(self)
    atb = at.mult(b)
    ata.solve(atb)
  end,
  method gram-schmidt(self) -> Matrix:
    cols = self.col-list().map(lam(cm :: Matrix) -> Vector: vec-internal(flatten-grid(cm.grid)) end)
    orth = for fold(acc :: List<Vector> from empty, v :: Vector from cols):
      proj-sub = for fold(cur :: Vector from v, u :: Vector from acc):
        denom = u.dot(u)
        if is-num-zero(denom):
          cur
        else:
          cur.sub(u.scale(v.dot(u) / denom))
        end
      end
      if all(is-num-zero, proj-sub.vals):
        acc
      else:
        acc.append([list: proj-sub.normalize()])
      end
    end
    cases(List<Vector>) orth:
      | empty => mtx-internal(self.rows, 0, empty)
      | link(v0, rest) =>
        m0 = mtx-internal(self.rows, 1, v0.vals.map(lam(x :: Number) -> List<Number>: [list: x] end))
        for fold(acc :: Matrix from m0, vj :: Vector from rest):
          acc.augment(mtx-internal(self.rows, 1, vj.vals.map(lam(x :: Number) -> List<Number>: [list: x] end)))
        end
    end
  end,
  method reduced-qr-decomposition(self) -> { Q :: Matrix, R :: Matrix }:
    q = self.gram-schmidt()
    r = q.transpose().mult(self)
    { Q: q, R: r }
  end,
  method qr-decomposition(self) -> { Q :: Matrix, R :: Matrix }:
    self.reduced-qr-decomposition()
  end,
  method lu-decomposition(self) -> { L :: Matrix, U :: Matrix }:
    if self.rows <> self.cols:
      raise("lu-decomposition requires a square matrix")
    else:
      n = self.rows
      init-l = range(0, n).map(
        lam(r :: Number) -> List<Number>:
          build-num-list(n, lam(c :: Number) -> Number: if r == c: 1 else: 0 end end)
        end
      )
      fun lu-step(k :: Number, l-grid :: List<List<Number>>, u-grid :: List<List<Number>>) -> { L :: Matrix, U :: Matrix }:
        if k >= n:
          { L: mtx-internal(n, n, l-grid), U: mtx-internal(n, n, u-grid) }
        else:
          piv = u-grid.get(k).get(k)
          if is-num-zero(piv):
            raise("Zero pivot encountered in LU decomposition without pivoting")
          else:
            piv-row = u-grid.get(k)
            fun row-loop(i :: Number, lg :: List<List<Number>>, ug :: List<List<Number>>) -> { lg :: List<List<Number>>, ug :: List<List<Number>> }:
              if i >= n:
                { lg: lg, ug: ug }
              else:
                factor = ug.get(i).get(k) / piv
                next-lg = lg.set(i, lg.get(i).set(k, factor))
                next-u-row = map2(
                  lam(uv :: Number, pv :: Number) -> Number: uv - (factor * pv) end,
                  ug.get(i),
                  piv-row
                ).set(k, 0)
                row-loop(i + 1, next-lg, ug.set(i, next-u-row))
              end
            end
            res = row-loop(k + 1, l-grid, u-grid)
            lu-step(k + 1, res.lg, res.ug)
          end
        end
      end
      lu-step(0, init-l, self.grid)
    end
  end,
  method to-list(self) -> List<Number>:
    flatten-grid(self.grid)
  end,
  method to-lists(self) -> List<List<Number>>:
    self.grid
  end,
  method to-vector(self) -> Vector:
    if (self.rows <> 1) and (self.cols <> 1):
      raise("to-vector requires a row or column matrix")
    else:
      vec-internal(flatten-grid(self.grid))
    end
  end,
  method to-vectors(self) -> List<Vector>:
    self.col-list().map(lam(cm :: Matrix) -> Vector: vec-internal(flatten-grid(cm.grid)) end)
  end,
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-matrix(self.rows, self.cols, flatten-grid(self.grid).map(VS.vs-value))
  end
end

type SquareMatrix = Matrix
type RowMatrix = Matrix
type ColMatrix = Matrix

type Maker<Elem, Out> = {
  make :: (RawArray<Elem> -> Out),
  make0 :: ( -> Out),
  make1 :: (Elem -> Out),
  make2 :: (Elem, Elem -> Out),
  make3 :: (Elem, Elem, Elem -> Out),
  make4 :: (Elem, Elem, Elem, Elem -> Out),
  make5 :: (Elem, Elem, Elem, Elem, Elem -> Out)
}

fun _raw-num-array-to-list(arr :: RawArray<Number>) -> List<Number>:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: List<Number>) -> List<Number>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(raw-array-get(arr, i), acc))
    end
  end
  loop(len - 1, empty)
end

fun build-num-maker<Out>(fn :: (List<Number> -> Out)) -> Maker<Number, Out>:
  {
    make: lam(arr :: RawArray<Number>) -> Out: fn(_raw-num-array-to-list(arr)) end,
    make0: lam() -> Out: fn(empty) end,
    make1: lam(a :: Number) -> Out: fn([list: a]) end,
    make2: lam(a :: Number, b :: Number) -> Out: fn([list: a, b]) end,
    make3: lam(a :: Number, b :: Number, c :: Number) -> Out: fn([list: a, b, c]) end,
    make4: lam(a :: Number, b :: Number, c :: Number, d :: Number) -> Out: fn([list: a, b, c, d]) end,
    make5: lam(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number) -> Out: fn([list: a, b, c, d, e]) end
  }
end

fun list-to-matrix(r :: Number, c :: Number, lst :: List<Number>) -> Matrix:
  ri = check-nonneg-int(r, "Matrix rows")
  ci = check-nonneg-int(c, "Matrix cols")
  if (ri <= 0) or (ci <= 0):
    raise("Invalid Matrix Input: dimensions must be positive")
  else if lst.length() <> (ri * ci):
    raise([string: "Invalid ", ri, "x", ci, " Matrix Input: Expected ", ri * ci, " elements; Received ", lst.length(), " elements"])
  else:
    mtx-internal(ri, ci, chunk-list(ci, lst))
  end
end

fun matrix(r :: Number, c :: Number) -> Maker<Number, Matrix>:
  ri = check-nonneg-int(r, "Matrix rows")
  ci = check-nonneg-int(c, "Matrix cols")
  build-num-maker(lam(xs :: List<Number>) -> Matrix: list-to-matrix(ri, ci, xs) end)
end

row-matrix = build-num-maker(
  lam(xs :: List<Number>) -> Matrix:
    if is-empty(xs):
      raise("Invalid Matrix Input: Cannot construct a zero-length row matrix")
    else:
      mtx-internal(1, xs.length(), [list: xs])
    end
  end)

col-matrix = build-num-maker(
  lam(xs :: List<Number>) -> Matrix:
    if is-empty(xs):
      raise("Invalid Matrix Input: Cannot construct a zero-length column matrix")
    else:
      mtx-internal(xs.length(), 1, xs.map(lam(x :: Number) -> List<Number>: [list: x] end))
    end
  end)

vector = build-num-maker(lam(xs :: List<Number>) -> Vector: vec-internal(xs) end)

vector3d = build-num-maker(
  lam(xs :: List<Number>) -> Vector:
    if xs.length() == 3:
      vec-internal(xs)
    else:
      raise([string: "Cannot construct a 3D Vector with ", xs.length(), " element(s)"])
    end
  end)

fun is-matrix(v :: Any) -> Boolean:
  is-Matrix(v)
end

fun is-square-matrix(m :: Matrix) -> Boolean:
  m.rows == m.cols
end

fun is-row-matrix(m :: Matrix) -> Boolean:
  m.rows == 1
end

fun is-col-matrix(m :: Matrix) -> Boolean:
  m.cols == 1
end

fun is-vector(v :: Any) -> Boolean:
  is-Vector(v)
end

fun make-matrix(r :: Number, c :: Number, val :: Number) -> Matrix:
  ri = check-nonneg-int(r, "Matrix rows")
  ci = check-nonneg-int(c, "Matrix cols")
  if (ri <= 0) or (ci <= 0):
    raise("Matrix dimensions must be positive integers")
  else:
    rw = repeat(ci, val)
    mtx-internal(ri, ci, repeat(ri, rw))
  end
end

fun zero-matrix(r :: Number, c :: Number) -> Matrix:
  make-matrix(r, c, 0)
end

fun build-matrix(r :: Number, c :: Number, fn :: (Number, Number -> Number)) -> Matrix:
  ri = check-nonneg-int(r, "Matrix rows")
  ci = check-nonneg-int(c, "Matrix cols")
  if (ri <= 0) or (ci <= 0):
    raise("Matrix dimensions must be positive integers")
  else:
    g = build-num-list(ri, lam(rv :: Number) -> Number: rv end).map(
      lam(rv :: Number) -> List<Number>:
        build-num-list(ci, lam(cv :: Number) -> Number: fn(rv, cv) end)
      end
    )
    mtx-internal(ri, ci, g)
  end
end

fun identity-matrix(n :: Number) -> Matrix:
  ni = check-pos-int(n, "Identity matrix size")
  build-matrix(ni, ni, lam(r :: Number, c :: Number) -> Number: if r == c: 1 else: 0 end end)
end

fun diagonal-matrix(lst :: List<Number>) -> Matrix:
  n = lst.length()
  if n == 0:
    raise("diagonal-matrix requires non-empty list")
  else:
    build-matrix(n, n, lam(r :: Number, c :: Number) -> Number: if r == c: lst.get(r) else: 0 end end)
  end
end

fun list-to-vector(lst :: List<Number>) -> Vector:
  vec-internal(lst)
end

fun lists-to-matrix(ll :: List<List<Number>>) -> Matrix:
  cases(List<List<Number>>) ll:
    | empty => raise("Invalid Matrix input: empty outer list")
    | link(first-row, rest) =>
      nc = first-row.length()
      if nc == 0:
        raise("Invalid Matrix input: empty inner row")
      else if any(lam(rw :: List<Number>) -> Boolean: rw.length() <> nc end, rest):
        raise("Invalid Matrix input: jagged rows")
      else:
        mtx-internal(ll.length(), nc, ll)
      end
  end
end

fun list-to-row-matrix(lst :: List<Number>) -> Matrix:
  if is-empty(lst):
    raise("list-to-row-matrix requires non-empty list")
  else:
    mtx-internal(1, lst.length(), [list: lst])
  end
end

fun list-to-col-matrix(lst :: List<Number>) -> Matrix:
  if is-empty(lst):
    raise("list-to-col-matrix requires non-empty list")
  else:
    mtx-internal(lst.length(), 1, lst.map(lam(x :: Number) -> List<Number>: [list: x] end))
  end
end

fun vector-to-matrix(v :: Vector) -> Matrix:
  list-to-col-matrix(v.vals)
end

fun vec-to-row-matrix(v :: Vector) -> Matrix:
  list-to-row-matrix(v.vals)
end

fun vec-to-col-matrix(v :: Vector) -> Matrix:
  list-to-col-matrix(v.vals)
end

fun vectors-to-matrix(vs :: List<Vector>) -> Matrix:
  cases(List<Vector>) vs:
    | empty => raise("vectors-to-matrix requires non-empty list")
    | link(v0, rest) =>
      m0 = vector-to-matrix(v0)
      for fold(acc :: Matrix from m0, v :: Vector from rest):
        acc.augment(vector-to-matrix(v))
      end
  end
end

fun table-to-matrix(t :: Table) -> Matrix:
  raw-cols = t.all-columns()
  num-cols = raw-cols.map(
    lam(col :: List<Any>) -> List<Number>:
      col.map(coerce-numeric-cell)
    end
  )
  cases(List<List<Number>>) num-cols:
    | empty => mtx-internal(t.length(), 0, empty)
    | link(c0, _) =>
      if is-empty(c0):
        mtx-internal(0, num-cols.length(), empty)
      else:
        lists-to-matrix(num-cols).transpose()
      end
  end
end

fun matrix-to-lists(m :: Matrix) -> List<List<Number>>: m.to-lists() end
fun mtx-to-lists(m :: Matrix) -> List<List<Number>>: m.to-lists() end
fun mtx-to-list(m :: Matrix) -> List<Number>: m.to-list() end
fun mtx-to-vector(m :: Matrix) -> Vector: m.to-vector() end
fun mtx-to-vectors(m :: Matrix) -> List<Vector>: m.to-vectors() end
fun mtx-row-list(m :: Matrix) -> List<Matrix>: m.row-list() end
fun mtx-col-list(m :: Matrix) -> List<Matrix>: m.col-list() end
fun mtx-get(m :: Matrix, r :: Number, c :: Number) -> Number: m.get(r, c) end
fun mtx-row(m :: Matrix, r :: Number) -> Matrix: m.row(r) end
fun mtx-col(m :: Matrix, c :: Number) -> Matrix: m.col(c) end
fun mtx-submatrix(m :: Matrix, rl :: List<Number>, cl :: List<Number>) -> Matrix: m.submatrix(rl, cl) end
fun mtx-transpose(m :: Matrix) -> Matrix: m.transpose() end
fun mtx-hermitian(m :: Matrix) -> Matrix: m.hermitian() end
fun mtx-diagonal(m :: Matrix) -> Matrix: m.diagonal() end
fun mtx-upper-triangle(m :: Matrix) -> Matrix: m.upper-triangle() end
fun mtx-lower-triangle(m :: Matrix) -> Matrix: m.lower-triangle() end
fun mtx-map(fn :: (Number -> Number), m :: Matrix) -> Matrix: m.map(fn) end
fun mtx-map2(fn :: (Number, Number -> Number), a :: Matrix, b :: Matrix) -> Matrix: a.map2(fn, b) end
fun mtx-row-map(fn :: (Matrix -> Matrix), m :: Matrix) -> Matrix: m.row-map(fn) end
fun mtx-col-map(fn :: (Matrix -> Matrix), m :: Matrix) -> Matrix: m.col-map(fn) end
fun mtx-augment(a :: Matrix, b :: Matrix) -> Matrix: a.augment(b) end
fun mtx-stack(a :: Matrix, b :: Matrix) -> Matrix: a.stack(b) end
fun mtx-scale(m :: Matrix, k :: Number) -> Matrix:
  m.scale(k)
end
fun mtx-trace(m :: Matrix) -> Number: m.trace() end
fun mtx-add(a :: Matrix, b :: Matrix) -> Matrix: a.add(b) end
fun mtx-sub(a :: Matrix, b :: Matrix) -> Matrix: a.sub(b) end
fun mtx-subtract(a :: Matrix, b :: Matrix) -> Matrix: a.sub(b) end
fun mtx-mult(a :: Matrix, b :: Matrix) -> Matrix: a.mult(b) end
fun mtx-dot(a :: Matrix, b :: Matrix) -> Number: a.dot(b) end
fun mtx-expt(m :: Matrix, n :: Number) -> Matrix: m.expt(n) end
fun mtx-determinant(m :: Matrix) -> Number: m.determinant() end
fun mtx-det(m :: Matrix) -> Number: m.determinant() end
fun mtx-rref(m :: Matrix) -> Matrix: m.rref() end
fun mtx-row-echelon(m :: Matrix, uj :: Boolean, up :: Boolean, pv :: Pivoting) -> Matrix: m.row-echelon(uj, up, pv) end
fun mtx-rank(m :: Matrix) -> Number: m.rank() end
fun mtx-nullity(m :: Matrix) -> Number: m.nullity() end
fun mtx-lp-norm(m :: Matrix, p :: Number) -> Number: m.lp-norm(p) end
fun mtx-l1-norm(m :: Matrix) -> Number: m.l1-norm() end
fun mtx-taxicab-norm(m :: Matrix) -> Number: m.l1-norm() end
fun mtx-l2-norm(m :: Matrix) -> Number: m.l2-norm() end
fun mtx-euclidean-norm(m :: Matrix) -> Number: m.l2-norm() end
fun mtx-l-inf-norm(m :: Matrix) -> Number: m.l-inf-norm() end
fun mtx-linf-norm(m :: Matrix) -> Number: m.l-inf-norm() end
fun mtx-frobenius-norm(m :: Matrix) -> Number: m.frobenius-norm() end
fun mtx-is-invertible(m :: Matrix) -> Boolean: m.is-invertible() end
fun mtx-is-orthonormal(m :: Matrix) -> Boolean: m.is-orthonormal() end
fun mtx-is-roughly-zero(m :: Matrix) -> Boolean: m.is-roughly-zero() end
fun mtx-inverse(m :: Matrix) -> Matrix: m.inverse() end
fun mtx-solve(m :: Matrix, b :: Matrix) -> Matrix: m.solve(b) end
fun mtx-least-squares-solve(m :: Matrix, b :: Matrix) -> Matrix: m.least-squares-solve(b) end
fun mtx-gram-schmidt(m :: Matrix) -> Matrix: m.gram-schmidt() end
fun mtx-qr-decomposition(m :: Matrix) -> { Q :: Matrix, R :: Matrix }: m.qr-decomposition() end
fun mtx-reduced-qr-decomposition(m :: Matrix) -> { Q :: Matrix, R :: Matrix }: m.reduced-qr-decomposition() end
fun mtx-lu-decomposition(m :: Matrix) -> { L :: Matrix, U :: Matrix }: m.lu-decomposition() end

fun matrix-within(tol :: Number) -> (Matrix, Matrix -> Boolean):
  w = within(tol)
  lam(a :: Matrix, b :: Matrix) -> Boolean: w(a, b) end
end

fun matrix-within-rel(tol :: Number) -> (Matrix, Matrix -> Boolean):
  w = within-rel(tol)
  lam(a :: Matrix, b :: Matrix) -> Boolean: w(a, b) end
end

fun matrix-within-abs(tol :: Number) -> (Matrix, Matrix -> Boolean):
  w = within-abs(tol)
  lam(a :: Matrix, b :: Matrix) -> Boolean: w(a, b) end
end

fun vector-within(tol :: Number) -> (Vector, Vector -> Boolean):
  w = within(tol)
  lam(a :: Vector, b :: Vector) -> Boolean: w(a, b) end
end

fun vec-get(v :: Vector, i :: Number) -> Number: v.get(i) end
fun vec-length(v :: Vector) -> Number: v.length() end
fun vec-dot(a :: Vector, b :: Vector) -> Number: a.dot(b) end
fun vec-magnitude(v :: Vector) -> Number: v.magnitude() end
fun vec-cross(a :: Vector, b :: Vector) -> Vector: a.cross(b) end
fun vec-normalize(v :: Vector) -> Vector: v.normalize() end
fun vec-scale(v :: Vector, k :: Number) -> Vector: v.scale(k) end
fun vec-add(a :: Vector, b :: Vector) -> Vector: a.add(b) end
fun vec-sub(a :: Vector, b :: Vector) -> Vector: a.sub(b) end
