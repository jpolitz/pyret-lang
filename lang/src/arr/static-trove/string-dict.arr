provide *
provide-types *

include option
import lists as L
import sets as S

fun sd-insert-sorted<V>(k :: String, v :: V, xs :: L.List<{String; V}>) -> L.List<{String; V}>:
  cases (L.List<{String; V}>) xs:
    | empty => L.link({k; v}, L.empty)
    | link(h, t) =>
      if h.{0} == k:
        L.link({k; v}, t)
      else if k < h.{0}:
        L.link({k; v}, xs)
      else:
        L.link(h, sd-insert-sorted(k, v, t))
      end
  end
end

fun sd-remove-sorted<V>(k :: String, xs :: L.List<{String; V}>) -> L.List<{String; V}>:
  cases (L.List<{String; V}>) xs:
    | empty => L.empty
    | link(h, t) =>
      if h.{0} == k:
        t
      else if k < h.{0}:
        xs
      else:
        L.link(h, sd-remove-sorted(k, t))
      end
  end
end

fun sd-lookup-sorted<V>(k :: String, xs :: L.List<{String; V}>) -> Option<V>:
  cases (L.List<{String; V}>) xs:
    | empty => none
    | link(h, t) =>
      if h.{0} == k:
        some(h.{1})
      else if k < h.{0}:
        none
      else:
        sd-lookup-sorted(k, t)
      end
  end
end

data StringDict<V>:
  | string-dict-impl(entries :: L.List<{String; V}>)
sharing:
  method get(self, key :: String) -> Option<V>:
    sd-lookup-sorted(key, self.entries)
  end,
  method get-value(self, key :: String) -> V:
    cases (Option<V>) sd-lookup-sorted(key, self.entries):
      | none => raise("Key " + key + " not found in dictionary")
      | some(v) => v
    end
  end,
  method set(self, key :: String, val :: V) -> StringDict<V>:
    string-dict-impl(sd-insert-sorted(key, val, self.entries))
  end,
  method remove(self, key :: String) -> StringDict<V>:
    string-dict-impl(sd-remove-sorted(key, self.entries))
  end,
  method has-key(self, key :: String) -> Boolean:
    is-some(sd-lookup-sorted(key, self.entries))
  end,
  method keys-list(self) -> L.List<String>:
    self.entries.map(lam(p :: {String; V}) -> String: p.{0} end)
  end,
  method keys(self) -> S.Set<String>:
    S.list-to-list-set(self.keys-list())
  end,
  method items(self) -> L.List<{String; V}>:
    self.entries
  end,
  method count(self) -> Number:
    self.entries.length()
  end,
  method merge(self, other :: StringDict<V>) -> StringDict<V>:
    L.fold(
      lam(acc :: StringDict<V>, p :: {String; V}) -> StringDict<V>: acc.set(p.{0}, p.{1}) end,
      self,
      other.entries)
  end,
  method map-keys<B>(self, f :: (String -> B)) -> L.List<B>:
    self.keys-list().map(f)
  end,
  method fold-keys<B>(self, f :: (String, B -> B), init :: B) -> B:
    L.fold(lam(acc :: B, k :: String) -> B: f(k, acc) end, init, self.keys-list())
  end,
  method each-key(self, f :: (String -> Nothing)) -> Nothing:
    L.each(f, self.keys-list())
  end,
  method unfreeze(self) -> MutableStringDict<V>:
    mutable-string-dict-impl(mut-cell(self), false)
  end
end

data MutCell<V>:
  | mut-cell(ref map :: StringDict<V>)
end

data MutableStringDict<V>:
  | mutable-string-dict-impl(cell :: MutCell<V>, sealed :: Boolean)
sharing:
  method get-now(self, key :: String) -> Option<V>:
    (self.cell!map).get(key)
  end,
  method get-value-now(self, key :: String) -> V:
    (self.cell!map).get-value(key)
  end,
  method set-now(self, key :: String, val :: V) -> Nothing:
    if self.sealed:
      raise("Cannot modify sealed mutable-string-dict")
    else:
      block:
        self.cell!{ map: (self.cell!map).set(key, val) }
        nothing
      end
    end
  end,
  method remove-now(self, key :: String) -> Nothing:
    if self.sealed:
      raise("Cannot modify sealed mutable-string-dict")
    else:
      block:
        self.cell!{ map: (self.cell!map).remove(key) }
        nothing
      end
    end
  end,
  method has-key-now(self, key :: String) -> Boolean:
    (self.cell!map).has-key(key)
  end,
  method keys-list-now(self) -> L.List<String>:
    (self.cell!map).keys-list()
  end,
  method keys-now(self) -> S.Set<String>:
    (self.cell!map).keys()
  end,
  method count-now(self) -> Number:
    (self.cell!map).count()
  end,
  method merge-now(self, other :: MutableStringDict<V>) -> Nothing:
    if self.sealed:
      raise("Cannot modify sealed mutable-string-dict")
    else:
      block:
        self.cell!{ map: (self.cell!map).merge(other.cell!map) }
        nothing
      end
    end
  end,
  method seal(self) -> MutableStringDict<V>:
    mutable-string-dict-impl(self.cell, true)
  end,
  method freeze(self) -> StringDict<V>:
    self.cell!map
  end,
  method duplicate(self) -> MutableStringDict<V>:
    mutable-string-dict-impl(mut-cell(self.cell!map), false)
  end,
  method map-keys-now<B>(self, f :: (String -> B)) -> L.List<B>:
    (self.cell!map).map-keys(f)
  end,
  method fold-keys-now<B>(self, f :: (String, B -> B), init :: B) -> B:
    (self.cell!map).fold-keys(f, init)
  end,
  method each-key-now(self, f :: (String -> Nothing)) -> Nothing:
    (self.cell!map).each-key(f)
  end
end

is-string-dict = is-StringDict
is-mutable-string-dict = is-MutableStringDict

fun make-string-dict<V>() -> StringDict<V>:
  string-dict-impl(L.empty)
end

fun make-mutable-string-dict<V>() -> MutableStringDict<V>:
  mutable-string-dict-impl(mut-cell(string-dict-impl(L.empty)), false)
end

fun make-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> StringDict<V>:
  L.fold(
    lam(acc :: StringDict<V>, p :: {String; V}) -> StringDict<V>: acc.set(p.{0}, p.{1}) end,
    string-dict-impl(L.empty),
    pairs)
end

fun make-mutable-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>:
  mutable-string-dict-impl(mut-cell(make-string-dict-from-pairs(pairs)), false)
end

fun string-dict-of<V>(keys :: L.List<String>, val :: V) -> StringDict<V>:
  L.fold(
    lam(acc :: StringDict<V>, k :: String) -> StringDict<V>: acc.set(k, val) end,
    string-dict-impl(L.empty),
    keys)
end

fun map-keys<V, B>(f :: (String -> B), d :: StringDict<V>) -> L.List<B>:
  d.map-keys(f)
end

fun map-keys-now<V, B>(f :: (String -> B), d :: MutableStringDict<V>) -> L.List<B>:
  d.map-keys-now(f)
end

fun fold-keys<V, B>(f :: (B, String -> B), init :: B, d :: StringDict<V>) -> B:
  L.fold(f, init, d.keys-list())
end

fun fold-keys-now<V, B>(f :: (B, String -> B), init :: B, d :: MutableStringDict<V>) -> B:
  L.fold(f, init, d.keys-list-now())
end

fun each-key<V>(f :: (String -> Nothing), d :: StringDict<V>) -> Nothing:
  d.each-key(f)
end

fun each-key-now<V>(f :: (String -> Nothing), d :: MutableStringDict<V>) -> Nothing:
  d.each-key-now(f)
end

string-dict = {
  make: make-string-dict-from-pairs,
  make0: make-string-dict
}

mutable-string-dict = {
  make: make-mutable-string-dict-from-pairs,
  make0: make-mutable-string-dict
}
