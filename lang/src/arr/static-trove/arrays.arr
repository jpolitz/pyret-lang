use static global

provide *
provide-types *

include option
include lists
import valueskeleton as VS

fun raw-array-to-list<A>(arr :: RawArray<A>) -> List<A>:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: List<A>) -> List<A>:
    if i < 0:
      acc
    else:
      loop(i - 1, link(raw-array-get(arr, i), acc))
    end
  end
  loop(len - 1, empty)
end

fun raw-array-from-list<A>(l :: List<A>) -> RawArray<A>:
  cases (List<A>) l:
    | empty => [raw-array: ]
    | link(fst, rst) =>
      block:
        len = l.length()
        arr = raw-array-of(fst, len)
        fun fill(idx :: Number, cur :: List<A>) -> RawArray<A>:
          cases (List<A>) cur:
            | empty => arr
            | link(h, t) =>
              block:
                raw-array-set(arr, idx, h)
                fill(idx + 1, t)
              end
          end
        end
        fill(1, rst)
      end
  end
end

fun raise-invalid-array-len<A>(fn-name :: String, len :: Number) -> RawArray<A>:
  if not(num-is-integer(len)) or num-is-roughnum(len):
    raise(string-append(fn-name, ": expected an exact integer length (NumInteger)"))
  else if len < 0:
    raise(string-append(fn-name, ": length cannot be negative (NumNonNegative)"))
  else:
    raise(string-append(fn-name, ": length is larger than maximum array length"))
  end
end

fun raw-array-build<A>(f :: (Number -> A), len :: Number) -> RawArray<A>:
  if (not(num-is-integer(len)) or num-is-roughnum(len)) or (len < 0) or (len >= 50000000):
    raise-invalid-array-len("raw-array-build", len)
  else if len == 0:
    [raw-array: ]
  else:
    block:
      v0 = f(0)
      arr = raw-array-of(v0, len)
      fun loop(i :: Number) -> RawArray<A>:
        if i >= len:
          arr
        else:
          block:
            raw-array-set(arr, i, f(i))
            loop(i + 1)
          end
        end
      end
      loop(1)
    end
  end
end

fun raw-array-build-opt<A>(f :: (Number -> Option<A>), len :: Number) -> RawArray<A>:
  if (not(num-is-integer(len)) or num-is-roughnum(len)) or (len < 0) or (len >= 50000000):
    raise-invalid-array-len("raw-array-build-opt", len)
  else:
    block:
      fun loop(i :: Number, revAcc :: List<A>) -> List<A>:
        if i >= len:
          revAcc.reverse()
        else:
          cases (Option<A>) f(i):
            | none => loop(i + 1, revAcc)
            | some(v) => loop(i + 1, link(v, revAcc))
          end
        end
      end
      raw-array-from-list(loop(0, empty))
    end
  end
end

fun raw-array-map<A, B>(f :: (A -> B), arr :: RawArray<A>) -> RawArray<B>:
  raw-array-build(lam(i :: Number) -> B: f(raw-array-get(arr, i)) end, raw-array-length(arr))
end

fun raw-array-filter<A>(f :: (A -> Boolean), arr :: RawArray<A>) -> RawArray<A>:
  raw-array-build-opt(
    lam(i :: Number) -> Option<A>:
      el = raw-array-get(arr, i)
      if f(el): some(el) else: none end
    end,
    raw-array-length(arr))
end

fun raw-array-fold<A, B>(f :: (B, A, Number -> B), init :: B, arr :: RawArray<A>, start-index :: Number) -> B:
  len = raw-array-length(arr)
  fun loop(i :: Number, acc :: B) -> B:
    if i >= len:
      acc
    else:
      loop(i + 1, f(acc, raw-array-get(arr, i), start-index + i))
    end
  end
  loop(0, init)
end

fun raw-array-concat<A>(a1 :: RawArray<A>, a2 :: RawArray<A>) -> RawArray<A>:
  n1 = raw-array-length(a1)
  n2 = raw-array-length(a2)
  raw-array-build(
    lam(i :: Number) -> A:
      if i < n1: raw-array-get(a1, i) else: raw-array-get(a2, i - n1) end
    end,
    n1 + n2)
end

fun raw-array-duplicate<A>(arr :: RawArray<A>) -> RawArray<A>:
  raw-array-build(lam(i :: Number) -> A: raw-array-get(arr, i) end, raw-array-length(arr))
end

fun merge-keyed-pairs<A>(l1 :: List<{Number; Number; A}>, l2 :: List<{Number; Number; A}>, asc :: Boolean) -> List<{Number; Number; A}>:
  cases (List<{Number; Number; A}>) l1:
    | empty => l2
    | link(h1, t1) =>
      cases (List<{Number; Number; A}>) l2:
        | empty => l1
        | link(h2, t2) =>
          take1 =
            if h1.{0} < h2.{0}:
              asc
            else if h1.{0} > h2.{0}:
              not(asc)
            else:
              h1.{1} <= h2.{1}
            end
          if take1:
            link(h1, merge-keyed-pairs(t1, l2, asc))
          else:
            link(h2, merge-keyed-pairs(l1, t2, asc))
          end
      end
  end
end

fun split-keyed-pairs<A>(xs :: List<{Number; Number; A}>) -> {List<{Number; Number; A}>; List<{Number; Number; A}>}:
  fun loop(rem :: List<{Number; Number; A}>, left :: List<{Number; Number; A}>, right :: List<{Number; Number; A}>, toggle :: Boolean) -> {List<{Number; Number; A}>; List<{Number; Number; A}>}:
    cases (List<{Number; Number; A}>) rem:
      | empty => {left.reverse(); right.reverse()}
      | link(h, t) =>
        if toggle:
          loop(t, link(h, left), right, false)
        else:
          loop(t, left, link(h, right), true)
        end
    end
  end
  loop(xs, empty, empty, true)
end

fun msort-keyed-pairs<A>(xs :: List<{Number; Number; A}>, asc :: Boolean) -> List<{Number; Number; A}>:
  cases (List<{Number; Number; A}>) xs:
    | empty => empty
    | link(_, rst) =>
      cases (List<{Number; Number; A}>) rst:
        | empty => xs
        | link(_, _) =>
          halves = split-keyed-pairs(xs)
          merge-keyed-pairs(msort-keyed-pairs(halves.{0}, asc), msort-keyed-pairs(halves.{1}, asc), asc)
      end
  end
end

fun raw-array-sort-by<A>(arr :: RawArray<A>, key :: (A -> Number), asc :: Boolean) -> RawArray<A>:
  len = raw-array-length(arr)
  fun collect(i :: Number, revAcc :: List<{Number; Number; A}>) -> List<{Number; Number; A}>:
    if i >= len:
      revAcc.reverse()
    else:
      el = raw-array-get(arr, i)
      collect(i + 1, link({key(el); i; el}, revAcc))
    end
  end
  sorted = msort-keyed-pairs(collect(0, empty), asc)
  raw-array-from-list(sorted.map(lam(p :: {Number; Number; A}) -> A: p.{2} end))
end

fun raw-array-sort-nums(arr :: RawArray<Number>, asc :: Boolean) -> RawArray<Number>:
  sorted = raw-array-sort-by(arr, lam(x :: Number) -> Number: x end, asc)
  len = raw-array-length(sorted)
  fun write-back(i :: Number) -> RawArray<Number>:
    if i >= len:
      arr
    else:
      block:
        raw-array-set(arr, i, raw-array-get(sorted, i))
        write-back(i + 1)
      end
    end
  end
  write-back(0)
end

data Array<A>:
  | array-arr(arr :: RawArray<A>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-collection("array", self.to-list-now().map(VS.vs-value))
  end,
  method get-now(self, ix :: Number) -> A:
    raw-array-get(self.arr, ix)
  end,
  method set-now(self, ix :: Number, val :: A) -> Nothing:
    block:
      raw-array-set(self.arr, ix, val)
      nothing
    end
  end,
  method length(self) -> Number:
    raw-array-length(self.arr)
  end,
  method to-list-now(self) -> List<A>:
    raw-array-to-list(self.arr)
  end,
  method filter(self, f :: (A -> Boolean)) -> Array<A>:
    array-arr(raw-array-filter(f, self.arr))
  end,
  method map<B>(self, f :: (A -> B)) -> Array<B>:
    array-arr(raw-array-map(f, self.arr))
  end,
  method fold<B>(self, f :: (B, A, Number -> B), init :: B, start-index :: Number) -> B:
    raw-array-fold(f, init, self.arr, start-index)
  end,
  method concat(self, other :: Array<A>) -> Array<A>:
    array-arr(raw-array-concat(self.arr, other.arr))
  end,
  method duplicate(self) -> Array<A>:
    array-arr(raw-array-duplicate(self.arr))
  end,
  method sort-by(self, key :: (A -> Number), asc :: Boolean) -> Array<A>:
    array-arr(raw-array-sort-by(self.arr, key, asc))
  end
end

is-array = is-Array

fun raw-array-to-array<A>(arr :: RawArray<A>) -> Array<A>:
  array-arr(arr)
end

fun build-array<A>(f :: (Number -> A), len :: Number) -> Array<A>:
  array-arr(raw-array-build(f, len))
end

fun array-from-list<A>(l :: List<A>) -> Array<A>:
  array-arr(raw-array-from-list(l))
end

fun array-of<A>(elt :: A, count :: Number) -> Array<A>:
  array-arr(raw-array-of(elt, count))
end

fun array-get-now<A>(arr :: Array<A>, index :: Number) -> A:
  arr.get-now(index)
end

fun array-set-now<A>(arr :: Array<A>, index :: Number, val :: A) -> Nothing:
  arr.set-now(index, val)
end

fun array-length<A>(arr :: Array<A>) -> Number:
  arr.length()
end

fun array-to-list-now<A>(arr :: Array<A>) -> List<A>:
  arr.to-list-now()
end

fun array-filter<A>(f :: (A -> Boolean), arr :: Array<A>) -> Array<A>:
  arr.filter(f)
end

fun array-map<A, B>(f :: (A -> B), arr :: Array<A>) -> Array<B>:
  arr.map(f)
end

fun array-fold<A, B>(f :: (B, A, Number -> B), init :: B, arr :: Array<A>, start-index :: Number) -> B:
  arr.fold(f, init, start-index)
end

fun array-concat<A>(a1 :: Array<A>, a2 :: Array<A>) -> Array<A>:
  a1.concat(a2)
end

fun array-duplicate<A>(arr :: Array<A>) -> Array<A>:
  arr.duplicate()
end

fun array-sort-nums(arr :: Array<Number>, asc :: Boolean) -> Array<Number>:
  block:
    raw-array-sort-nums(arr.arr, asc)
    arr
  end
end

fun array-sort-by<A>(arr :: Array<A>, key :: (A -> Number), asc :: Boolean) -> Array<A>:
  arr.sort-by(key, asc)
end

fun make-array0<A>() -> Array<A>:
  array-arr([raw-array: ])
end

fun make-array1<A>(a :: A) -> Array<A>:
  array-arr([raw-array: a])
end

fun make-array2<A>(a :: A, b :: A) -> Array<A>:
  array-arr([raw-array: a, b])
end

fun make-array3<A>(a :: A, b :: A, c :: A) -> Array<A>:
  array-arr([raw-array: a, b, c])
end

fun make-array4<A>(a :: A, b :: A, c :: A, d :: A) -> Array<A>:
  array-arr([raw-array: a, b, c, d])
end

fun make-array5<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> Array<A>:
  array-arr([raw-array: a, b, c, d, e])
end

array = {
  make: lam<A>(arr :: RawArray<A>) -> Array<A>: raw-array-to-array(arr) end,
  make0: lam<A>() -> Array<A>: make-array0() end,
  make1: lam<A>(a :: A) -> Array<A>: make-array1(a) end,
  make2: lam<A>(a :: A, b :: A) -> Array<A>: make-array2(a, b) end,
  make3: lam<A>(a :: A, b :: A, c :: A) -> Array<A>: make-array3(a, b, c) end,
  make4: lam<A>(a :: A, b :: A, c :: A, d :: A) -> Array<A>: make-array4(a, b, c, d) end,
  make5: lam<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> Array<A>: make-array5(a, b, c, d, e) end
}
