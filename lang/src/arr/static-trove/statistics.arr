use static global

provide *
provide-types *

include builtin-prims
include prelude
import foldr from lists
import math as M
import matrices as MTX

fun mean(lst :: List<Number>) -> Number:
  n = lst.length()
  if n == 0:
    raise("empty-list: The input list is empty")
  else:
    M.sum(lst) / n
  end
end

fun sort-nums-stable(lst :: List<Number>) -> List<Number>:
  lst.sort-by(
    lam(a :: Number, b :: Number) -> Boolean: a < b end,
    lam(a :: Number, b :: Number) -> Boolean: not(b < a) end
  )
end

fun median(lst :: List<Number>) -> Number:
  if is-empty(lst):
    raise("empty-list: Expected Non-Empty list in median")
  else:
    sorted = sort-nums-stable(lst)
    sz = sorted.length()
    mid = num-floor(sz / 2)
    if num-modulo(sz, 2) == 1:
      sorted.get(mid)
    else:
      (sorted.get(mid) + sorted.get(mid - 1)) / 2
    end
  end
end

fun same-group-item<A>(a :: A, b :: A) -> Boolean:
  if is-number(a) and is-number(b):
    na = str-parse-num(to-string(a))
    nb = str-parse-num(to-string(b))
    num-within(~0.0)(na, nb)
  else:
    equal-always(a, b)
  end
end

fun group-and-count<A>(lst :: List<A>) -> List<{A; Number}>:
  cases(List<A>) lst:
    | empty => empty
    | link(hd, _) =>
      split = lst.partition(lam(x :: A) -> Boolean: same-group-item(hd, x) end)
      link({hd; split.is-true.length()}, group-and-count(split.is-false))
  end
end

fun modes-helper<A>(lst :: List<A>) -> {Number; List<A>}:
  counts = group-and-count(lst)
  max-repeat = for fold(mx :: Number from 0, p :: {A; Number} from counts):
    num-max(mx, p.{1})
  end
  ms = for foldr(acc :: List<A> from empty, p :: {A; Number} from counts):
    if p.{1} == max-repeat:
      link(p.{0}, acc)
    else:
      acc
    end
  end
  {max-repeat; ms}
end

fun modes<A>(lst :: List<A>) -> List<A>:
  res = modes-helper(lst)
  if res.{0} < 2:
    empty
  else:
    res.{1}
  end
end

fun has-mode<A>(lst :: List<A>) -> Boolean:
  any(lam(p :: {A; Number}) -> Boolean: p.{1} > 1 end, group-and-count(lst))
end

fun mode-smallest(lst :: List<Number>) -> Number:
  res = modes-helper(lst)
  max-repeat = res.{0}
  ms = sort-nums-stable(res.{1})
  if max-repeat == 0:
    raise("empty-list: The input list is empty")
  else if max-repeat == 1:
    raise("There are no duplicate values in this list")
  else:
    ms.get(0)
  end
end

fun mode-largest(lst :: List<Number>) -> Number:
  res = modes-helper(lst)
  max-repeat = res.{0}
  ms = sort-nums-stable(res.{1})
  if max-repeat == 0:
    raise("empty-list: The input list is empty")
  else if max-repeat == 1:
    raise("There are no duplicate values in this list")
  else:
    ms.last()
  end
end

fun mode-any<A>(lst :: List<A>) -> A:
  res = modes-helper(lst)
  max-repeat = res.{0}
  ms = res.{1}
  if max-repeat == 0:
    raise("empty-list: The input list is empty")
  else if max-repeat == 1:
    raise("There are no duplicate values in this list")
  else:
    ms.get(0)
  end
end

fun variance-impl(lst :: List<Number>, is-sample :: Boolean) -> Number:
  n = lst.length()
  if n == 0:
    raise("empty-list: The input list is empty")
  else if is-sample and (n < 2):
    raise("variance-sample: division by zero")
  else:
    mu = mean(lst)
    ss = for fold(acc :: Number from 0, x :: Number from lst):
      d = x - mu
      acc + (d * d)
    end
    ss / (if is-sample: n - 1 else: n end)
  end
end

fun variance(lst :: List<Number>) -> Number:
  variance-impl(lst, false)
end

fun variance-sample(lst :: List<Number>) -> Number:
  variance-impl(lst, true)
end

fun stdev(lst :: List<Number>) -> Number:
  num-sqrt(variance-impl(lst, false))
end

fun stdev-sample(lst :: List<Number>) -> Number:
  num-sqrt(variance-impl(lst, true))
end

fun linear-regression(xs :: List<Number>, ys :: List<Number>) -> (Number -> Number):
  nx = xs.length()
  ny = ys.length()
  if nx <> ny:
    raise("linear-regression: input lists must have equal lengths")
  else if nx < 2:
    raise("linear-regression: input lists must have at least 2 elements each")
  else:
    mx = mean(xs)
    my = mean(ys)
    sums = for fold2(
      st :: {Number; Number} from {0; 0},
      x :: Number from xs,
      y :: Number from ys
    ):
      dx = x - mx
      {st.{0} + (dx * (y - my)); st.{1} + (dx * dx)}
    end
    slope = sums.{0} / sums.{1}
    intercept = my - (slope * mx)
    lam(x :: Number) -> Number: (slope * x) + intercept end
  end
end

fun r-squared(xs :: List<Number>, ys :: List<Number>, fn :: (Number -> Number)) -> Number:
  my = mean(ys)
  preds = xs.map(fn)
  sums = for fold2(
    st :: {Number; Number} from {0; 0},
    y :: Number from ys,
    pred :: Number from preds
  ):
    er = y - pred
    et = y - my
    {st.{0} + (er * er); st.{1} + (et * et)}
  end
  ss-res = sums.{0}
  ss-tot = sums.{1}
  if within-abs(0.0000001)(~0, ss-res):
    1
  else:
    1 - (ss-res / ss-tot)
  end
end

fun make-predictor-from-coeffs(coeffs :: List<Number>) -> (List<Number> -> Number):
  cases(List<Number>) coeffs:
    | empty => raise("empty-list: multiple-regression requires at least one observation")
    | link(c0, rest-coeffs) =>
      expected = rest-coeffs.length()
      lam(in-list :: List<Number>) -> Number:
        got = in-list.length()
        if got <> expected:
          raise([string: "multiple-regression: the regression expected ", expected, " inputs, but received ", got, " instead"])
        else:
          for fold2(acc :: Number from c0, c :: Number from rest-coeffs, v :: Number from in-list):
            acc + (c * v)
          end
        end
      end
  end
end

fun multiple-regression(xs-ll :: List<List<Number>>, ys :: List<Number>) -> (List<Number> -> Number):
  n = ys.length()
  cases(List<List<Number>>) xs-ll:
    | empty => raise("empty-list: multiple-regression requires at least one observation")
    | link(_, _) =>
      if n == 0:
        raise("empty-list: multiple-regression requires at least one observation")
      else if xs-ll.length() <> n:
        raise("multiple-regression: input lists must have equal lengths")
      else:
        ones = MTX.make-matrix(n, 1, 1)
        mx-x = ones.augment(MTX.lists-to-matrix(xs-ll))
        mx-y = MTX.list-to-col-matrix(ys)
        coeffs = MTX.mtx-to-list(MTX.mtx-least-squares-solve(mx-x, mx-y))
        make-predictor-from-coeffs(coeffs)
      end
  end
end

fun multiple-regression-coeffs(
  tab :: Table,
  pred-cols :: List<String>,
  dep-col :: String
) -> List<Number>:
  n = tab.length()
  if n == 0:
    raise("empty-list: multiple-regression-coeffs requires a non-empty table")
  else:
    ones = MTX.make-matrix(n, 1, 1)
    mx-x = if is-empty(pred-cols):
      ones
    else:
      ones.augment(MTX.table-to-matrix(tab.select-columns(pred-cols)))
    end
    mx-y = MTX.table-to-matrix(tab.select-columns([list: dep-col]))
    MTX.mtx-to-list(MTX.mtx-least-squares-solve(mx-x, mx-y))
  end
end

fun multiple-regression-table(
  tab :: Table,
  pred-cols :: List<String>,
  dep-col :: String
) -> OrderedTable<{ "coefficient-name" :: String, "coefficient-value" :: Number }>:
  coeffs = multiple-regression-coeffs(tab, pred-cols, dep-col)
  names = link("constant", pred-cols)
  base = table: coefficient-name :: String, coefficient-value :: Number end
  for fold2(
    acc :: OrderedTable<{ "coefficient-name" :: String, "coefficient-value" :: Number }> from base,
    nm :: String from names,
    cv :: Number from coeffs
  ):
    acc.add-row(base.row(nm, cv))
  end
end

fun multiple-regression-fun(
  tab :: Table,
  pred-cols :: List<String>,
  dep-col :: String
) -> (List<Number> -> Number):
  coeffs = multiple-regression-coeffs(tab, pred-cols, dep-col)
  make-predictor-from-coeffs(coeffs)
end

fun z-test(lst :: List<Number>, sigma :: Number, mu0 :: Number) -> Number:
  n = lst.length()
  (mean(lst) - mu0) / (sigma / num-sqrt(n))
end

fun t-test(lst :: List<Number>, mu0 :: Number) -> Number:
  n = lst.length()
  s = stdev-sample(lst)
  (mean(lst) - mu0) / (s / num-sqrt(n))
end

fun t-test-paired(l1 :: List<Number>, l2 :: List<Number>) -> Number:
  n1 = l1.length()
  n2 = l2.length()
  if n1 <> n2:
    raise("t-test-paired: input lists must have equal lengths")
  else if n1 == 0:
    raise("empty-list: t-test-paired: input lists must have at least one element")
  else:
    diffs = map2(lam(a :: Number, b :: Number) -> Number: a - b end, l1, l2)
    t-test(diffs, 0)
  end
end

fun t-test-pooled(l1 :: List<Number>, l2 :: List<Number>) -> Number:
  n1 = l1.length()
  n2 = l2.length()
  if (n1 == 0) or (n2 == 0):
    raise("empty-list: t-test-pooled: input lists must have at least one element")
  else:
    v1 = variance-sample(l1)
    v2 = variance-sample(l2)
    sp2 = (((n1 - 1) * v1) + ((n2 - 1) * v2)) / ((n1 + n2) - 2)
    denom = num-sqrt(sp2 * ((1 / n1) + (1 / n2)))
    (mean(l1) - mean(l2)) / denom
  end
end

fun t-test-independent(l1 :: List<Number>, l2 :: List<Number>) -> Number:
  n1 = l1.length()
  n2 = l2.length()
  if (n1 == 0) or (n2 == 0):
    raise("empty-list: t-test-independent: input lists must have at least one element")
  else:
    v1 = variance-sample(l1)
    v2 = variance-sample(l2)
    denom = num-sqrt((v1 / n1) + (v2 / n2))
    (mean(l1) - mean(l2)) / denom
  end
end

fun chi-square(obs :: List<Number>, exp :: List<Number>) -> Number:
  for fold2(acc :: Number from 0, o :: Number from obs, e :: Number from exp):
    d = o - e
    acc + ((d * d) / e)
  end
end
