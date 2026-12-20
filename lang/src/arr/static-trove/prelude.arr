provide from _Opt: *, type *, data * end
provide from _Eith: *, type *, data * end
provide from _Lists: *, type *, data * end
provide from _Tbls: *, type *, data * end
provide from _Arrs: *, type *, data * end
provide:
  *,
  type *,
  data *,
  nothing,
  raise,
  print,
  display,
  print-error,
  display-error,
  not,
  tostring,
  to-string,
  torepr,
  to-repr,
  equal-always,
  equal-now,
  identical,
  roughly-equal,
  roughly-equal-always,
  roughly-equal-now,
  less,
  greater,
  string,
  is-boolean,
  is-number,
  is-string,
  is-nothing,
  is-function,
  is-tuple,
  is-object,
  is-table,
  is-row,
  is-raw-array,
  is-ref,
  ref-get,
  ref-set,
  raw-array-of,
  raw-array-get,
  raw-array-set,
  raw-array-length,
  within-abs,
  within-abs-now,
  num-within-abs,
  num-equal,
  num-max,
  num-min,
  num-abs,
  num-sqr,
  num-sqrt,
  num-sin,
  num-cos,
  num-tan,
  num-asin,
  num-acos,
  num-atan,
  num-atan2,
  num-exp,
  num-log,
  num-expt,
  num-modulo,
  num-remainder,
  num-floor,
  num-ceiling,
  num-truncate,
  num-round,
  num-round-even,
  num-floor-digits,
  num-ceiling-digits,
  num-truncate-digits,
  num-round-digits,
  num-round-even-digits,
  num-floor-place,
  num-ceiling-place,
  num-truncate-place,
  num-round-place,
  num-round-even-place,
  num-exact,
  num-to-rational,
  num-to-roughnum,
  num-to-fixnum,
  num-is-integer,
  num-is-rational,
  num-is-roughnum,
  num-is-fixnum,
  num-is-positive,
  num-is-negative,
  num-is-non-positive,
  num-is-non-negative,
  num-to-string,
  num-tostring,
  num-to-string-digits,
  string-append,
  string-equal,
  string-length,
  string-repeat,
  string-substring,
  string-char-at,
  string-replace,
  string-contains,
  string-starts-with,
  string-ends-with,
  string-index-of,
  string-to-upper,
  string-toupper,
  string-to-lower,
  string-tolower,
  string-is-number,
  string-isnumber,
  string-to-code-point,
  string-from-code-point
end

import option as _Opt
import either as _Eith
import lists as _Lists
import tables as _Tbls
import arrays as _Arrs
include from _Opt: *, type *, data * end
include from _Eith: *, type *, data * end
include from _Lists: *, type *, data * end
include from _Tbls: *, type *, data * end
include from _Arrs: *, type *, data * end
import sets as _Sets
import error as _Err
import constants as _Consts
import equality as _EQ
import js-file("prelude-lib") as _PL

PI = _Consts.PI

type Exactnum = Number
type Roughnum = Number
type NumInteger = Number
type NumRational = Number
type NumPositive = Number
type NumNegative = Number
type NumNonPositive = Number
type NumNonNegative = Number
type NumNatural = Number

type Set<A> = _Sets.Set<A>
set = _Sets.set
list-set = _Sets.list-set
tree-set = _Sets.tree-set
empty-set = _Sets.empty-set
empty-list-set = _Sets.empty-list-set
empty-tree-set = _Sets.empty-tree-set
list-to-set = _Sets.list-to-set
list-to-list-set = _Sets.list-to-list-set
list-to-tree-set = _Sets.list-to-tree-set
is-set = _Sets.is-set

fun string-to-number(s :: String) -> Option<Number>:
  if string-is-number(s):
    some(str-parse-num(s))
  else:
    none
  end
end

fun string-tonumber(s :: String) -> Union<Number, Nothing>:
  if string-is-number(s):
    str-parse-num(s)
  else:
    nothing
  end
end

fun string-find-opt(s :: String, needle :: String) -> Option<Number>:
  idx = string-index-of(s, needle)
  if idx < 0:
    none
  else:
    some(idx)
  end
end

fun string-find-index(s :: String, needle :: String) -> Option<Number>:
  string-find-opt(s, needle)
end

fun _global-str-find(s :: String, needle :: String) -> Number:
  string-find(s, needle)
end

shadow string-find = _global-str-find
shadow string-get-index = _global-str-find

fun _global-time-now() -> Number:
  prim-time-now()
end

shadow time-now = _global-time-now

fun string-explode(s :: String) -> List<String>:
  build-list(lam(i :: Number) -> String: string-char-at(s, i) end, string-length(s))
end

fun string-split(s :: String, splitstr :: String) -> List<String>:
  idx = string-index-of(s, splitstr)
  if idx < 0:
    link(s, empty)
  else:
    link(
      string-substring(s, 0, idx),
      link(string-substring(s, idx + string-length(splitstr), string-length(s)), empty))
  end
end

fun string-split-all(s :: String, splitstr :: String) -> List<String>:
  if splitstr == "":
    string-explode(s)
  else:
    step = string-length(splitstr)
    fun loop(rem :: String) -> List<String>:
      idx = string-index-of(rem, splitstr)
      if idx < 0:
        link(rem, empty)
      else:
        link(
          string-substring(rem, 0, idx),
          loop(string-substring(rem, idx + step, string-length(rem))))
      end
    end
    loop(s)
  end
end

fun string-to-code-points(s :: String) -> List<Number>:
  build-list(lam(i :: Number) -> Number: string-to-code-point(string-char-at(s, i)) end, string-length(s))
end

fun string-from-code-points(cps :: List<Number>) -> String:
  fold(lam(acc :: String, cp :: Number) -> String: string-append(acc, string-from-code-point(cp)) end, "", cps)
end

string = block:
  fun join-list(lst :: List<Any>, acc :: String) -> String:
    cases(List<Any>) lst:
      | empty => acc
      | link(hd, tl) => join-list(tl, string-append(acc, to-string(hd)))
    end
  end
  {
    make0: lam() -> String: "" end,
    make1: lam(a :: Any) -> String: to-string(a) end,
    make2: lam(a :: Any, b :: Any) -> String:
      string-append(to-string(a), to-string(b))
    end,
    make3: lam(a :: Any, b :: Any, c :: Any) -> String:
      string-append(string-append(to-string(a), to-string(b)), to-string(c))
    end,
    make4: lam(a :: Any, b :: Any, c :: Any, d :: Any) -> String:
      string-append(string-append(string-append(to-string(a), to-string(b)), to-string(c)), to-string(d))
    end,
    make5: lam(a :: Any, b :: Any, c :: Any, d :: Any, e :: Any) -> String:
      string-append(
        string-append(string-append(string-append(to-string(a), to-string(b)), to-string(c)), to-string(d)),
        to-string(e))
    end,
    make: lam(lst :: List<Any>) -> String:
      join-list(lst, "")
    end
  }
end

fun trace-value<A>(lbl :: Any, v :: A) -> A:
  block:
    print(lbl)
    print(v)
    v
  end
end

var _gensym-cnt :: Number = 0

fun gensym(base :: String) -> String:
  block:
    id = _gensym-cnt
    _gensym-cnt := id + 1
    string-append(base, to-string(id))
  end
end

fun exn-unwrap(v :: _Err.ExnBox) -> _Err.RuntimeError:
  v.err
end

fun run-task<A>(thunk :: (-> A)) -> Either<A, _Err.ExnBox>:
  prim-try-catch(
    lam() -> Either<A, _Err.ExnBox>:
      left(thunk())
    end,
    lam(tag :: String, payload :: Any) -> Either<A, _Err.ExnBox>:
      right(_Err.exn-box(_Err.runtime-error-from-catch(tag, payload)))
    end)
end

fun fun-arity(f :: Any) -> Number:
  _PL.fun-arity(f)
end

fun check-num(x :: Any) -> Number:
  if is-number(x):
    str-parse-num(to-string(x))
  else:
    raise(string-append("check-num: expected a Number, got ", to-repr(x)))
  end
end

fun check-str(x :: Any) -> String:
  if is-string(x):
    to-string(x)
  else:
    raise(string-append("check-str: expected a String, got ", to-repr(x)))
  end
end

fun check-bool(x :: Any) -> Boolean:
  if is-boolean(x):
    x == true
  else:
    raise(string-append("check-bool: expected a Boolean, got ", to-repr(x)))
  end
end

fun check-table(x :: Any) -> Table:
  _PL.check-table(x)
end

fun check-row(x :: Any) -> Row:
  _PL.check-row(x)
end

fun _check-rel-tol(tol :: Number) -> Number:
  if tol < 0:
    raise(string-append("negative relative tolerance ", to-string(tol)))
  else:
    tol
  end
end

_orig-within = within
_orig-within-rel = within-rel
_orig-within-now = within-now
_orig-within-rel-now = within-rel-now
_orig-num-within = num-within
_orig-num-within-rel = num-within-rel

shadow within = lam(tol :: Number) -> (Any, Any -> Boolean):
  _orig-within(_check-rel-tol(tol))
end

shadow within-rel = lam(tol :: Number) -> (Any, Any -> Boolean):
  _orig-within-rel(_check-rel-tol(tol))
end

shadow within-now = lam(tol :: Number) -> (Any, Any -> Boolean):
  _orig-within-now(_check-rel-tol(tol))
end

shadow within-rel-now = lam(tol :: Number) -> (Any, Any -> Boolean):
  _orig-within-rel-now(_check-rel-tol(tol))
end

shadow num-within = lam(tol :: Number) -> (Number, Number -> Boolean):
  _orig-num-within(_check-rel-tol(tol))
end

shadow num-within-rel = lam(tol :: Number) -> (Number, Number -> Boolean):
  _orig-num-within-rel(_check-rel-tol(tol))
end

fun _wrap-eq3(cmp :: (Any, Any -> Boolean), a :: Any, b :: Any) -> _EQ.EqualityResult:
  prim-try-catch(
    lam() -> _EQ.EqualityResult:
      if cmp(a, b): _EQ.Equal else: _EQ.NotEqual("", a, b) end
    end,
    lam(tag :: String, payload :: Any) -> _EQ.EqualityResult:
      if tag == "equality-failure":
        _EQ.Unknown(to-string(payload), a, b)
      else:
        raise(payload)
      end
    end)
end

fun equal-always3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(equal-always, a, b)
end

fun equal-now3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(equal-now, a, b)
end

fun identical3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(identical, a, b)
end

fun roughly-equal3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(roughly-equal, a, b)
end

fun roughly-equal-always3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(roughly-equal-always, a, b)
end

fun roughly-equal-now3(a :: Any, b :: Any) -> _EQ.EqualityResult:
  _wrap-eq3(roughly-equal-now, a, b)
end

fun within3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

fun within-abs3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within-abs(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

fun within-rel3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within-rel(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

fun within-now3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within-now(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

fun within-abs-now3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within-abs-now(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

fun within-rel-now3(tol :: Number) -> (Any, Any -> _EQ.EqualityResult):
  w = within-rel-now(tol)
  lam(a :: Any, b :: Any) -> _EQ.EqualityResult: _wrap-eq3(w, a, b) end
end

builtins = {
  has-field: lam(o :: {}, f :: String) -> Boolean: has-field(o, f) end,
  trace-value: lam<A>(lbl :: Any, v :: A) -> A: trace-value(lbl, v) end
}
