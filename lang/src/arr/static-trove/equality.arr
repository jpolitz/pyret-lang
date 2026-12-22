use static global

provide:
  * hiding (
    is-_SeenChain,
    _seen-empty,
    is-_seen-empty,
    _seen-link,
    is-_seen-link,
    _seen-has,
    _eq-run3
  ),
  type * hiding (_SeenChain),
  data EqualityResult,
  data EqualityMode,
  data _EqStep
end

include builtin-prims

data EqualityResult:
  | Equal
  | NotEqual(reason :: String, value1 :: Any, value2 :: Any)
  | Unknown(reason :: String, value1 :: Any, value2 :: Any)
end

data EqualityMode:
  | EqualAlways
  | EqualNow
end

data _EqStep:
  | _eq-step-done(result :: EqualityResult)
  | _eq-step-children(
      cycle-kind :: Number,
      id1 :: Number,
      id2 :: Number,
      post-unk :: String,
      lefts :: RawArray<Any>,
      rights :: RawArray<Any>)
  | _eq-step-hook(
      id1 :: Number,
      id2 :: Number,
      invoke :: ((Any, Any -> EqualityResult), EqualityMode -> EqualityResult))
end

data _SeenChain:
  | _seen-empty
  | _seen-link(ck :: Number, id1 :: Number, id2 :: Number, next :: _SeenChain)
end

fun equal-and(er1 :: EqualityResult, er2 :: EqualityResult) -> EqualityResult:
  ask:
    | is-NotEqual(er1) then: er1
    | is-NotEqual(er2) then: er2
    | is-Unknown(er1) then: er1
    | otherwise: er2
  end
end

fun equal-or(er1 :: EqualityResult, er2 :: EqualityResult) -> EqualityResult:
  ask:
    | is-Equal(er1) then: er1
    | is-Equal(er2) then: er2
    | is-Unknown(er1) then: er1
    | otherwise: er2
  end
end

fun to-boolean(er :: EqualityResult) -> Boolean:
  cases(EqualityResult) er:
    | Unknown(reason, _, _) =>
      raise-equality-failure(
        if reason == "": "Values cannot be compared for equality" else: reason end)
    | Equal => true
    | NotEqual(_, _, _) => false
  end
end

fun _seen-has(s :: _SeenChain, ck :: Number, x :: Number, y :: Number) -> Boolean:
  cases(_SeenChain) s:
    | _seen-empty => false
    | _seen-link(sck, sx, sy, rest) =>
      if (sck == ck) and (sx == x) and (sy == y):
        true
      else:
        _seen-has(rest, ck, x, y)
      end
  end
end

fun _eq-run3(
  a :: Any,
  b :: Any,
  mode :: EqualityMode,
  is-now :: Boolean,
  num-kind :: Number,
  tol :: Number,
  seen :: _SeenChain
) -> EqualityResult:
  cases(_EqStep) prim-eq-step(a, b, is-now, num-kind, tol):
    | _eq-step-done(res) => res
    | _eq-step-children(ck, id1, id2, post-unk, lefts, rights) =>
      if (ck <> 0) and _seen-has(seen, ck, id1, id2):
        Equal
      else:
        len = raw-array-length(lefts)
        next-seen = if ck == 0: seen else: _seen-link(ck, id1, id2, seen) end
        if len == 0:
          if post-unk == "": Equal else: Unknown(post-unk, a, b) end
        else if (len == 1) and (post-unk == ""):
          _eq-run3(raw-array-get(lefts, 0), raw-array-get(rights, 0), mode, is-now, num-kind, tol, next-seen)
        else if (len == 2) and (post-unk == ""):
          r0 = _eq-run3(raw-array-get(lefts, 0), raw-array-get(rights, 0), mode, is-now, num-kind, tol, next-seen)
          cases(EqualityResult) r0:
            | NotEqual(_, _, _) => r0
            | Equal =>
              _eq-run3(raw-array-get(lefts, 1), raw-array-get(rights, 1), mode, is-now, num-kind, tol, next-seen)
            | Unknown(_, _, _) =>
              equal-and(r0, _eq-run3(raw-array-get(lefts, 1), raw-array-get(rights, 1), mode, is-now, num-kind, tol, next-seen))
          end
        else:
          fun loop(i :: Number, has-unk :: Boolean, first-unk :: EqualityResult) -> EqualityResult:
            if i >= len:
              if has-unk:
                first-unk
              else if post-unk == "":
                Equal
              else:
                Unknown(post-unk, a, b)
              end
            else:
              ri = _eq-run3(raw-array-get(lefts, i), raw-array-get(rights, i), mode, is-now, num-kind, tol, next-seen)
              cases(EqualityResult) ri:
                | NotEqual(_, _, _) => ri
                | Equal => loop(i + 1, has-unk, first-unk)
                | Unknown(_, _, _) =>
                  if has-unk:
                    loop(i + 1, true, first-unk)
                  else:
                    loop(i + 1, true, ri)
                  end
              end
            end
          end
          loop(0, false, Equal)
        end
      end
    | _eq-step-hook(id1, id2, invoke) =>
      if _seen-has(seen, 3, id1, id2):
        Equal
      else:
        next-seen = _seen-link(3, id1, id2, seen)
        cb = lam(x :: Any, y :: Any) -> EqualityResult:
          _eq-run3(x, y, mode, is-now, num-kind, tol, next-seen)
        end
        invoke(cb, mode)
      end
  end
end

fun _sp-eq-always3(a :: Any, b :: Any) -> EqualityResult:
  _eq-run3(a, b, EqualAlways, false, 0, 0, _seen-empty)
end

fun _sp-eq-now3(a :: Any, b :: Any) -> EqualityResult:
  _eq-run3(a, b, EqualNow, true, 0, 0, _seen-empty)
end

fun _sp-roughly-eq3(a :: Any, b :: Any) -> EqualityResult:
  _eq-run3(a, b, EqualAlways, false, 1, 0.000001, _seen-empty)
end

fun _sp-roughly-eq-now3(a :: Any, b :: Any) -> EqualityResult:
  _eq-run3(a, b, EqualNow, true, 1, 0.000001, _seen-empty)
end

fun _sp-eq-always(a :: Any, b :: Any) -> Boolean:
  to-boolean(_sp-eq-always3(a, b))
end

fun _sp-not-eq-always(a :: Any, b :: Any) -> Boolean:
  not(to-boolean(_sp-eq-always3(a, b)))
end

fun _sp-eq-now(a :: Any, b :: Any) -> Boolean:
  to-boolean(_sp-eq-now3(a, b))
end

fun _sp-roughly-eq(a :: Any, b :: Any) -> Boolean:
  to-boolean(_sp-roughly-eq3(a, b))
end

fun _sp-roughly-eq-now(a :: Any, b :: Any) -> Boolean:
  to-boolean(_sp-roughly-eq-now3(a, b))
end

fun _sp-within3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualAlways, false, 1, t, _seen-empty))
end

fun _sp-within-abs3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualAlways, false, 2, t, _seen-empty))
end

fun _sp-within-rel3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualAlways, false, 3, t, _seen-empty))
end

fun _sp-within-now3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualNow, true, 1, t, _seen-empty))
end

fun _sp-within-abs-now3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualNow, true, 2, t, _seen-empty))
end

fun _sp-within-rel-now3(tol :: Number, a :: Any, b :: Any) -> Boolean:
  t = check-non-neg-tol(tol)
  to-boolean(_eq-run3(a, b, EqualNow, true, 3, t, _seen-empty))
end

fun _sp-within(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualAlways, false, 1, t, _seen-empty))
  end
end

fun _sp-within-abs(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualAlways, false, 2, t, _seen-empty))
  end
end

fun _sp-within-rel(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualAlways, false, 3, t, _seen-empty))
  end
end

fun _sp-within-now(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualNow, true, 1, t, _seen-empty))
  end
end

fun _sp-within-abs-now(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualNow, true, 2, t, _seen-empty))
  end
end

fun _sp-within-rel-now(tol :: Number) -> (Any, Any -> Boolean):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> Boolean:
    to-boolean(_eq-run3(a, b, EqualNow, true, 3, t, _seen-empty))
  end
end

fun _sp-within3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualAlways, false, 1, t, _seen-empty)
  end
end

fun _sp-within-abs3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualAlways, false, 2, t, _seen-empty)
  end
end

fun _sp-within-rel3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualAlways, false, 3, t, _seen-empty)
  end
end

fun _sp-within-now3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualNow, true, 1, t, _seen-empty)
  end
end

fun _sp-within-abs-now3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualNow, true, 2, t, _seen-empty)
  end
end

fun _sp-within-rel-now3-curried(tol :: Number) -> (Any, Any -> EqualityResult):
  t = check-non-neg-tol(tol)
  lam(a :: Any, b :: Any) -> EqualityResult:
    _eq-run3(a, b, EqualNow, true, 3, t, _seen-empty)
  end
end
