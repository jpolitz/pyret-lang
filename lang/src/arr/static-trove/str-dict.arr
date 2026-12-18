provide *
provide-types *
provide from _SD:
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
  _SD._make-empty-sd-fmt(true)
end

fun make-mutable-string-dict<V>() -> MutableStringDict<V>:
  _SD._make-empty-msd-fmt(true)
end

fun string-dict-of<V>(keys :: L.List<String>, val :: V) -> StringDict<V>:
  _SD._string-dict-of-fmt(keys, val, true)
end

string-dict = {
  make: lam<V>(pairs :: L.List<{String; V}>) -> StringDict<V>: _SD._make-sd-from-pairs-fmt(pairs, true) end,
  make-raw: lam<V>(pairs :: RawArray<{String; V}>) -> StringDict<V>: _SD._make-sd-from-raw-fmt(pairs, true) end,
  make0: lam<V>() -> StringDict<V>: make-string-dict() end
}

mutable-string-dict = {
  make: lam<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>: _SD._make-msd-from-pairs-fmt(pairs, true) end,
  make-raw: lam<V>(pairs :: RawArray<{String; V}>) -> MutableStringDict<V>: _SD._make-msd-from-raw-fmt(pairs, true) end,
  make0: lam<V>() -> MutableStringDict<V>: make-mutable-string-dict() end
}
