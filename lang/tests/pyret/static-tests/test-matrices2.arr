use context static-pyret
include matrices
import lists as L

fun make-random-matrix(rows :: Number, cols :: Number, low :: Number, high :: Number) -> Matrix:
  build-matrix(rows, cols, {(_, _): num-random(high - low) + low})
end

random-matrix = {
  make: lam(arr :: RawArray<Number>) -> Matrix:
    len = raw-array-length(arr)
    if len == 2: make-random-matrix(raw-array-get(arr, 0), raw-array-get(arr, 1), 0, 100)
    else if len == 3: make-random-matrix(raw-array-get(arr, 0), raw-array-get(arr, 1), 0, raw-array-get(arr, 2))
    else if len == 4: make-random-matrix(raw-array-get(arr, 0), raw-array-get(arr, 1), raw-array-get(arr, 2), raw-array-get(arr, 3))
    else: raise("Invalid matrix-config size")
    end
  end,
  make0: lam(): raise("Invalid matrix-config size") end,
  make1: lam(_): raise("Invalid matrix-config size") end,
  make2: lam(rows, cols): make-random-matrix(rows, cols, 0, 100) end,
  make3: lam(rows, cols, high): make-random-matrix(rows, cols, 0, high) end,
  make4: lam(rows, cols, low, high): make-random-matrix(rows, cols, low, high) end,
  make5: lam(_, _, _, _, _): raise("Invalid matrix-config size") end
}

fun index-matrix(rows, cols):
  build-matrix(rows, cols, {(r, c): (r * cols) + c})
end

fun matrix-q(m :: Matrix): m.qr-decomposition().Q end

check "construction of matrices":
  lists-to-matrix([list: [list: 1]]) is [matrix(1,1): 1]
  lists-to-matrix([list: [list: 1, 2, 3, 4]]) is [matrix(1, 4): 1, 2, 3, 4]
  lists-to-matrix([list: [list: 1, 2], [list: 3, 4]]) is [matrix(2, 2): 1, 2, 3, 4]
  lists-to-matrix([list: [list: 1], [list: 2], [list: 3], [list: 4]]) is [matrix(4, 1): 1, 2, 3, 4]
  [row-matrix: 1, 2, 3, 4] is [matrix(1, 4): 1, 2, 3, 4]
  [col-matrix: 1, 2, 3, 4] is [matrix(4, 1): 1, 2, 3, 4]
  lists-to-matrix(empty) raises ""
end

check "Type predicates":
  is-matrix([matrix(1,1): 1]) is true
  is-matrix([raw-array: 1]) is false
  is-matrix(1) is false
end

check "Shape predicates":
  is-square-matrix([matrix(1,1): 1]) is true
  is-square-matrix([matrix(2,2): 1, 1, 1, 1]) is true
  is-square-matrix([matrix(1,2): 1, 2]) is false
  is-square-matrix([matrix(2,1): 1, 2]) is false

  is-row-matrix([matrix(1, 4): 1, 2, 3, 4]) is true
  is-row-matrix([matrix(1, 1): 1]) is true
  is-row-matrix([matrix(4, 1): 1, 2, 3, 4]) is false

  is-col-matrix([matrix(4, 1): 1, 2, 3, 4]) is true
  is-col-matrix([matrix(1, 1): 1]) is true
  is-col-matrix([matrix(1, 4): 1, 2, 3, 4]) is false
end

check "Identity matrix":
  identity-matrix(1) is [matrix(1, 1): 1]
  identity-matrix(2) is [matrix(2, 2): 1, 0, 0, 1]
  identity-matrix(3)
    is [matrix(3, 3):
    1, 0, 0,
    0, 1, 0,
    0, 0, 1]
  identity-matrix(0) raises ""
  identity-matrix(2.5) raises ""
end

check "make-matrix":
  make-matrix(1, 1, 4) is [matrix(1, 1): 4]
  make-matrix(2, 2, 3) is [matrix(2, 2): 3, 3, 3, 3]
  make-matrix(1, 0, 4) raises ""
  make-matrix(0, 1, 4) raises ""
end

check "build-matrix":
  build-matrix(4, 4, lam(r, c): r + c end)
    is lists-to-matrix(range(0, 4).map(lam(r): range(0, 4).map(lam(c): r + c end) end))

  build-matrix(1, 0, num-expt) raises ""
  build-matrix(0, 1, num-expt) raises ""
end

check "diagonal-matrix":
  diagonal-matrix([list: 1, 2, 3, 4])
    is [matrix(4, 4):
    1, 0, 0, 0,
    0, 2, 0, 0,
    0, 0, 3, 0,
    0, 0, 0, 4]

  diagonal-matrix(empty) raises ""
end

check "Flat conversion":
  list-to-matrix(1, 3, [list: 1, 2, 3]) is [row-matrix: 1, 2, 3]
  list-to-matrix(3, 1, [list: 1, 2, 3]) is [col-matrix: 1, 2, 3]
  list-to-matrix(0, 1, empty) raises ""
  list-to-matrix(1, 0, empty) raises ""
  list-to-matrix(1, 1, [list: 1, 2]) raises ""

  mtx-to-list([matrix(2, 3): 1, 2, 3, 4, 5, 6]) is [list: 1, 2, 3, 4, 5, 6]
  mtx-to-list([row-matrix: 1, 2, 3]) is [list: 1, 2, 3]
  mtx-to-list([col-matrix: 1, 2, 3]) is [list: 1, 2, 3]
end

check "Nested conversion":
  lists-to-matrix([list: [list: 1, 2, 3], [list: 4, 5, 6]]) is [matrix(2, 3): 1, 2, 3, 4, 5, 6]
  lists-to-matrix([list: [list: 1, 2, 3], [list: 4, 5]]) raises ""
  lists-to-matrix([list: empty, empty, empty]) raises ""
  lists-to-matrix(empty) raises ""

  mtx-to-lists([matrix(2, 3): 1, 2, 3, 4, 5, 6]) is [list: [list: 1, 2, 3], [list: 4, 5, 6]]
end

check "Equality":
  matrix-eq = within(0.0001)
  [matrix(2, 3): 1, 2, 3, 4, 5, 6] == [matrix(2, 3): ~1, ~2, ~3, ~4, ~5, ~6] raises ""
  matrix-eq([matrix(2, 3): 1, 2, 3, 4, 5, 6], [matrix(2, 3): ~1, ~2, ~3, ~4, ~5, ~6]) is true
  matrix-eq([matrix(2, 3): 1, 2, 3, 4, 5, 6], [matrix(2, 3): 1, 2, 3, 4, 5, 7]) is false
  matrix-eq([matrix(2, 3): 0, 2, 3, 4, 5, 6], [matrix(2, 3): 1, 2, 3, 4, 5, 6]) is false
  matrix-eq([matrix(2, 3): 1, 2, 3, 4, 5, 6], [matrix(3, 2): 1, 2, 3, 4, 5, 6]) is false
end

check "Pointwise operations":
  fun check-fun(f-elt1, f-elt2):
    for each(rows from [list: 2, 3, 4]):
      for each(cols from [list: 2, 3, 4]) block:
        a0 = [random-matrix: rows, cols]
        a1 = [random-matrix: rows, cols]
        mtx-map(f-elt1, a0).to-list() is-roughly L.map(f-elt1, a0.to-list())
        mtx-map2(f-elt2, a0, a1).to-list() is-roughly L.map2(f-elt2, a0.to-list(), a1.to-list())
      end
    end
  end
  check-fun(num-sqr, num-expt)
  check-fun(num-sqrt, lam(a, b): a - b end)

  [matrix(2, 3): 1, 2, 3, 4, 5, 6].add([matrix(2, 3): 0, 1, 2, 3, 4, 5]) is [matrix(2, 3): 1, 3, 5, 7, 9, 11]
  mtx-add([matrix(2, 3): 1, 2, 3, 4, 5, 6], [matrix(2, 3): 0, 1, 2, 3, 4, 5]) is [matrix(2, 3): 1, 3, 5, 7, 9, 11]

  [matrix(2, 3): 1, 2, 3, 4, 5, 6].sub([matrix(2, 3): 0, 1, 2, 3, 4, 5]) is [matrix(2, 3): 1, 1, 1, 1, 1, 1]
  mtx-sub([matrix(2, 3): 1, 2, 3, 4, 5, 6], [matrix(2, 3): 0, 1, 2, 3, 4, 5]) is [matrix(2, 3): 1, 1, 1, 1, 1, 1]

  mtx-scale([matrix(2, 3): 1, 2, 3, 4, 5, 6], 10) is [matrix(2, 3): 10, 20, 30, 40, 50, 60]
end

check "Matrix multiplication":
  m19 = [matrix(3, 3): 1, 2, 3, 4, 5, 6, 7, 8, 9]
  r14 = [row-matrix: 1, 2, 3, 4]
  c14 = [col-matrix: 1, 2, 3, 4]

  m19.mult(m19) is [matrix(3, 3):
    30, 36, 42,
    66, 81, 96,
    102, 126, 150]

  r14.mult(c14) is [matrix(1,1): 30]
  c14.mult(r14) is [matrix(4, 4):
    1, 2, 3, 4,
    2, 4, 6, 8,
    3, 6, 9, 12,
    4, 8, 12, 16]

  [matrix(1,1): 3].mult([matrix(1,1): 7]) is [matrix(1,1): 21]

  m = [random-matrix: 2, 2]
  identity-matrix(2).mult(m) is m
  m.mult(identity-matrix(2)) is m

  m0 = [random-matrix: 4, 5]
  m1 = [random-matrix: 5, 2]
  m2 = [random-matrix: 2, 10]

  m0m1 = m0.mult(m1)
  m1m2 = m1.mult(m2)
  m0m1m2 = m0.mult(m1m2)

  m0m1.rows is 4
  m0m1.cols is 2
  m1m2.rows is 5
  m1m2.cols is 10
  m0m1m2.rows is 4
  m0m1m2.cols is 10

  m0.mult(m2) raises ""

  m0.mult(m1.mult(m2)) is m0.mult(m1).mult(m2)
end

check "Exponentiation":
  A = [matrix(2, 2): 1, 2, 3, 4]
  mtx-expt(A, 0) is identity-matrix(2)
  mtx-expt(A, 1) is A
  mtx-expt(A, 2) is [matrix(2, 2): 7, 10, 15, 22] because A.mult(A)
  mtx-expt(A, 3) is [matrix(2, 2): 37, 54, 81, 118] because A.mult(A).mult(A)
  mtx-expt(A, 8) is [matrix(2, 2): 165751, 241570, 362355, 528106]
    because A.mult(A).mult(A).mult(A).mult(A).mult(A).mult(A).mult(A)
  mtx-expt([row-matrix: 1, 2, 3, 4], 1) raises ""
  mtx-expt([col-matrix: 1, 2, 3, 4], 1) raises ""
  mtx-expt([row-matrix: 1, 2, 3, 4], 1.5) raises ""
  mtx-expt([row-matrix: 1, 2, 3, 4], -1) raises ""
  mtx-expt([row-matrix: 1, 2, 3, 4], ~1) raises ""

  mtx-expt([matrix(1,1): 2], 10) is [matrix(1,1): num-expt(2, 10)]
end

check "Extraction":
  A = [matrix(2, 2): 10, 11, 12, 13]
  mtx-get(A, 0, 0) is 10
  mtx-get(A, 0, 1) is 11
  mtx-get(A, 1, 0) is 12
  mtx-get(A, 1, 1) is 13
  mtx-get(A, 2, 0) raises ""
  mtx-get(A, 0, 2) raises ""
  mtx-get(A, ~1, 1) raises ""
  mtx-get(A, 0, -1) raises ""
  mtx-get(A, 0, 0.5) raises ""

  mtx-diagonal(A) is [row-matrix: 10, 13]
  mtx-diagonal(diagonal-matrix([list: 1, 2, 3, 4])) is [row-matrix: 1, 2, 3, 4]

  mtx-submatrix(identity-matrix(8), range(2, 4), range(2, 4)) is identity-matrix(2)
end

check "matrix-row":
  A = [matrix(2, 3): 1, 2, 3, 4, 5, 6]
  mtx-row(A, 0) is [row-matrix: 1, 2, 3]
  mtx-row(A, 1) is [row-matrix: 4, 5, 6]
  mtx-row(A, -1) raises ""
  mtx-row(A, 2) raises ""
  mtx-row(A, 1.5) raises ""
  mtx-row(A, ~1) raises ""
end

check "matrix-col":
  A = [matrix(2, 3): 1, 2, 3, 4, 5, 6]
  mtx-col(A, 0) is [col-matrix: 1, 4]
  mtx-col(A, 1) is [col-matrix: 2, 5]
  mtx-col(A, 2) is [col-matrix: 3, 6]
  mtx-col(A, -1) raises ""
  mtx-col(A, 3) raises ""
  mtx-col(A, 1.5) raises ""
  mtx-col(A, ~1) raises ""
end

check "matrix-row-list and matrix-col-list":
  mtx-row-list([matrix(2, 3): 1, 2, 3, 4, 5, 6])
    is [list: [row-matrix: 1, 2, 3], [row-matrix: 4, 5, 6]]
  mtx-col-list([matrix(2, 3): 1, 2, 3, 4, 5, 6])
    is [list: [col-matrix: 1, 4], [col-matrix: 2, 5], [col-matrix: 3, 6]]
end

check "matrix-norm":
  mtx-l2-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6])
    is-roughly num-sqrt((1 * 1) + (2 * 2) + (3 * 3) + (4 * 4) + (5 * 5) + (6 * 6))

  mtx-euclidean-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6])
    is-roughly mtx-l2-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6])

  mtx-l1-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6]) is 1 + 2 + 3 + 4 + 5 + 6
  mtx-taxicab-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6])
    is mtx-l1-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6])

  mtx-l-inf-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6]) is 6
  mtx-lp-norm([matrix(2, 3): 1, 2, 3, 4, 5, 6], 100) is-roughly 6.0

  mtx-dot([matrix(2, 3): 1, -2, 3, -4, 5, -6], [matrix(2, 3): -1, 2, -3, 4, -5, 6])
    is (1 * -1) + (-2 * 2) + (3 * -3) + (-4 * 4) + (5 * -5) + (-6 * 6)

  mtx-dot([random-matrix: 1, 3], [random-matrix: 3, 1]) raises ""
end

check "matrix-transpose":
  mtx-transpose([matrix(2, 3): 1, 2, 3, 4, 5, 6]) is [matrix(3, 2): 1, 4, 2, 5, 3, 6]
end

check "matrix-trace":
  mtx-trace([matrix(3, 3): 1, 2, 3, 4, 5, 6, 7, 8, 9]) is 1 + 5 + 9
  mtx-trace([row-matrix: 1, 2, 3]) raises ""
  mtx-trace([col-matrix: 1, 2, 3]) raises ""
end

check "matrix-zero?":
  mtx-is-roughly-zero(make-matrix(4, 3, 0)) is true
  mtx-is-roughly-zero(make-matrix(4, 3, ~0)) is true
  mtx-is-roughly-zero([row-matrix: 0, 0, 0, 0, 0, 1]) is false
end

check "Gaussian elimination":
  mtx-row-echelon([matrix(2,2): 2, 4, 3, 4], false, false, first-nonzero-element)
    is [matrix(2,2): 2, 4, 0, -2]
  mtx-row-echelon([matrix(2,2): 2, 4, 3, 4], false, false, largest-element)
    is [matrix(2,2): 3, 4, 0, 4/3]
  mtx-row-echelon([matrix(2,2): 2, 4, 3, 4], false, true, largest-element)
    is [matrix(2,2): 1, 4/3, 0, 1]

  mtx-row-echelon([matrix(2,2): 1, 2, 2, 4], false, false, largest-element)
    is [matrix(2,2): 2, 4, 0, 0]
  mtx-row-echelon([matrix(2,2): 1, 4, 2, 4], false, true, largest-element)
    is [matrix(2,2): 1, 2, 0, 1]

  mtx-row-echelon([matrix(3,4):
      2, 1, -1, 8,
      -3, -1, 2, -11,
      -2, 1, 2, -3], false, true, largest-element)
    is [matrix(3,4):
    1, 1/3, -2/3, 11/3,
    0, 1, 2/5, 13/5,
    0, 0, 1, -1]

  mtx-row-echelon([matrix(3,4):
      2, 1, -1, 8,
      -3, -1, 2, -11,
      -2, 1, 2, -3], true, true, largest-element)
    is [matrix(3,4):
    1, 0, 0, 2,
    0, 1, 0, 3,
    0, 0, 1, -1]

  mtx-row-echelon([matrix(3,4):
      2, 1, -1, 8,
      -3, -1, 2, -11,
      -2, 1, 2, -3], true, true, first-nonzero-element)
    is [matrix(3,4):
    1, 0, 0, 2,
    0, 1, 0, 3,
    0, 0, 1, -1]

end

check "matrix-rank":
  mtx-rank([matrix(2,2): 0, 0, 0, 0]) is 0
  mtx-rank([matrix(2,2): 1, 0, 0, 0]) is 1
  mtx-rank([matrix(2,2): 1, 0, 0, 3]) is 2
  mtx-rank([matrix(2,2): 1, 2, 2, 4]) is 1
  mtx-rank([matrix(2,2): 1, 2, 3, 4]) is 2
  mtx-rank([matrix(1, 3): 1, 2, 3]) is 1
  mtx-rank([matrix(2, 3): 1, 2, 3, 2, 3, 5]) is 2
  mtx-rank([matrix(3, 3): 1, 2, 3, 2, 3, 5, 3, 4, 7]) is 2
  mtx-rank([matrix(4, 3): 1, 2, 3, 2, 3, 5, 3, 4, 7, 4, 5, 9]) is 2
  mtx-rank([matrix(2, 4): 1, 2, 3, 4, 2, 3, 5, 8]) is 2
  mtx-rank([matrix(2, 4): 1, 5, 2, 3, 2, 8, 3, 5]) is 2
end

check "matrix-nullity":
  mtx-nullity([matrix(2,2): 0, 0, 0, 0]) is 2
  mtx-nullity([matrix(2,2): 1, 0, 0, 0]) is 1
  mtx-nullity([matrix(2,2): 1, 0, 0, 3]) is 0
  mtx-nullity([matrix(2,2): 1, 2, 2, 4]) is 1
  mtx-nullity([matrix(2,2): 1, 2, 3, 4]) is 0
  mtx-nullity([matrix(1, 3): 1, 2, 3]) is 2
  mtx-nullity([matrix(2, 3): 1, 2, 3, 2, 3, 5]) is 1
  mtx-nullity([matrix(3, 3): 1, 2, 3, 2, 3, 5, 3, 4, 7]) is 1
  mtx-nullity([matrix(4, 3): 1, 2, 3, 2, 3, 5, 3, 4, 7, 4, 5, 9]) is 1
  mtx-nullity([matrix(2, 4): 1, 2, 3, 4, 2, 3, 5, 8]) is 2
  mtx-nullity([matrix(2, 4): 1, 5, 2, 3, 2, 8, 3, 5]) is 2
end

check "Determinant":
  mtx-determinant([matrix(1,1): 3]) is 3
  mtx-determinant([matrix(2,2): 1, 2, 3, 4]) is (1 * 4) - (2 * 3)
  mtx-determinant([matrix(3,3): 1, 2, 3, 4, 5, 6, 7, 8, 9]) is 0
  mtx-determinant([matrix(3,3): 1, 2, 3, 4, -5, 6, 7, 8, 9]) is 120
  mtx-determinant([matrix(4,4): 1, 2, 3, 4, -5, 6, 7, 8, 9, 10, -11, 12, 13, 14, 15, 16]) is 5280

  mtx-determinant([matrix(2,3): 1, 2, 3, 4, 5, 6]) raises ""
  mtx-determinant([matrix(3,2): 1, 2, 3, 4, 5, 6]) raises ""
end

check "Solving linear systems":
  for each(_ from range(0, 100)):
    M = [random-matrix: 3, 3, -3, 4]
    B = [random-matrix: 3, 1 + num-random(10), -3, 4]
    if mtx-is-invertible(M):
      X = mtx-solve(M, B)
      M.mult(X) is-roughly B
    else:
      mtx-solve(M, B) raises ""
    end
  end

  mtx-solve([random-matrix: 3, 4], [random-matrix: 3, 1]) raises ""
  mtx-solve([random-matrix: 4, 3], [random-matrix: 4, 1]) raises ""
end

check "Inversion":
  ident = identity-matrix(3)
  for each(_ from range(0, 100)):
    A = [random-matrix: 3, 3, -3, 4]
    if mtx-is-invertible(A) block:
      A-inv = mtx-inverse(A)
      A.mult(A-inv) is-roughly ident
      A-inv.mult(A) is-roughly ident
    else:
      mtx-inverse(A) raises ""
    end
  end

  mtx-inverse([random-matrix: 3, 4]) raises ""
  mtx-inverse([random-matrix: 4, 3]) raises ""
end

check "LU decomposition":
  M = [matrix(4,4):
    1, 1, 0, 3,
    2, 1, -1, 1,
    3, -1, -1, 2,
    -1, 2, 3, -1]
  LU = mtx-lu-decomposition(M)
  LU.L is [matrix(4,4):
    1, 0, 0, 0,
    2, 1, 0, 0,
    3, 4, 1, 0,
    -1, -3, 0, 1]
  LU.U is [matrix(4,4):
    1, 1, 0, 3,
    0, -1, -1, -5,
    0, 0, 3, 13,
    0, 0, 0, -13]

  mtx-lu-decomposition([matrix(4,4):
      1, 1, 0, 2,
      0, 2, 0, 1,
      1, 0, 0, 0,
      1, 1, 2, 1]) raises ""

  mtx-lu-decomposition([random-matrix: 3, 4]) raises ""
  mtx-lu-decomposition([random-matrix: 4, 3]) raises ""
end

check "Gram-Schmidt":
  m1 = [matrix(2,2): 3, 2, 1, 2]
  mtx-gram-schmidt(m1) is-roughly [matrix(2,2): 3, -1, 1, 3].scale(num-sqrt(1/10))

  m2 = [matrix(3,3): 12, -51, 4, 6, 167, -68, -4, 24, -41]
  mtx-gram-schmidt(m2)
    is [matrix(3,3):
    6/7, -69/175, -58/175,
    3/7, 158/175, 6/175,
    -2/7, 6/35, -33/35]

  mtx-gram-schmidt([matrix(3,2): 12, -51, 6, 167, -4, 24])
    is [matrix(3,2): 6/7, -69/175, 3/7, 158/175, -2/7, 6/35]

  mtx-gram-schmidt([col-matrix: 12, 6, -4]) is [col-matrix: 6/7, 3/7, -2/7]
end

check "QR decomposition":
  mtx-is-orthonormal(matrix-q(index-matrix(50, 1))) is true

end
