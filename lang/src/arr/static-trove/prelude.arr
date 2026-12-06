provide *
provide-types *

include option
include either
include lists
include tables
include arrays
import sets as _Sets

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
  fold(lam(acc :: String, cp :: Number) -> String: acc + string-from-code-point(cp) end, "", cps)
end

fun trace-value<A>(lbl :: Any, v :: A) -> A:
  block:
    print(lbl)
    print(v)
    v
  end
end

builtins = {
  has-field: has-field,
  trace-value: trace-value
}
