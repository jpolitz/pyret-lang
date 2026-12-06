provide *
provide-types *

import lists as L
import string-dict as _SD
include from _SD:
  is-string-dict,
  is-mutable-string-dict,
  dict-each,
  dict-each-loop,
  map-keys,
  map-keys-now,
  fold-keys,
  fold-keys-now,
  each-key,
  each-key-now
end

type AnyStringDict<V> = _SD.AnyStringDict<V>
type StringDict<V> = _SD.AnyStringDict<V>
type MutableStringDict<V> = _SD.AnyStringDict<V>

fun make-string-dict<V>() -> StringDict<V>:
  _SD.string-dict-impl(L.empty, true)
end

fun make-mutable-string-dict<V>() -> MutableStringDict<V>:
  _SD.mutable-string-dict-impl(_SD.mut-cell(L.empty), false, true)
end

fun string-dict-of<V>(keys :: L.List<String>, val :: V) -> StringDict<V>:
  _SD._string-dict-of-fmt(keys, val, true)
end

string-dict = {
  make: lam<V>(pairs :: L.List<{String; V}>) -> StringDict<V>: _SD._make-sd-from-pairs-fmt(pairs, true) end,
  make0: lam<V>() -> StringDict<V>: make-string-dict() end
}

mutable-string-dict = {
  make: lam<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>: _SD._make-msd-from-pairs-fmt(pairs, true) end,
  make0: lam<V>() -> MutableStringDict<V>: make-mutable-string-dict() end
}
