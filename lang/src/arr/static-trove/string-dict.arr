provide *
provide-types *

include option
import lists as L
import sets as S
import equality as EQ
import valueskeleton as VS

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

data MutCell<V>:
  | mut-cell(ref entries :: L.List<{String; V}>)
end

fun _sd-vs-items<V>(es :: L.List<{String; V}>, tuple-fmt :: Boolean) -> L.List<VS.ValueSkeleton>:
  if tuple-fmt:
    es.map(lam(p :: {String; V}) -> VS.ValueSkeleton: VS.vs-value(p) end)
  else:
    L.fold(
      lam(acc :: L.List<VS.ValueSkeleton>, p :: {String; V}) -> L.List<VS.ValueSkeleton>:
        L.link(VS.vs-value(p.{0}), L.link(VS.vs-value(p.{1}), acc))
      end,
      L.empty,
      es.reverse())
  end
end

data AnyStringDict<V>:
  | string-dict-impl(entries :: L.List<{String; V}>, tuple-fmt :: Boolean)
  | mutable-string-dict-impl(cell :: MutCell<V>, sealed :: Boolean, tuple-fmt :: Boolean)
sharing:
  method _entries(self) -> L.List<{String; V}>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(es, _) => es
      | mutable-string-dict-impl(c, _, _) => c!entries
    end
  end,
  method _tuple-fmt(self) -> Boolean:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, tf) => tf
      | mutable-string-dict-impl(_, _, tf) => tf
    end
  end,
  method _output(self) -> VS.ValueSkeleton:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(es, tf) =>
        VS.vs-collection("string-dict", _sd-vs-items(es, tf))
      | mutable-string-dict-impl(c, _, tf) =>
        VS.vs-collection("mutable-string-dict", _sd-vs-items(c!entries, tf))
    end
  end,
  method _equals(self, other :: AnyStringDict<V>, eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    if is-string-dict-impl(self) <> is-string-dict-impl(other):
      EQ.NotEqual("dict-mutability", self, other)
    else:
      es1 = self._entries()
      es2 = other._entries()
      if es1.length() <> es2.length():
        EQ.NotEqual("dict-length", self, other)
      else:
        fun loop(l1 :: L.List<{String; V}>, l2 :: L.List<{String; V}>, acc :: EQ.EqualityResult) -> EQ.EqualityResult:
          cases (L.List<{String; V}>) l1:
            | empty => acc
            | link(p1, r1) =>
              cases (L.List<{String; V}>) l2:
                | empty => EQ.NotEqual("dict-length", self, other)
                | link(p2, r2) =>
                  if p1.{0} <> p2.{0}:
                    EQ.NotEqual("dict-key", self, other)
                  else:
                    vr = eq(p1.{1}, p2.{1})
                    cases (EQ.EqualityResult) vr:
                      | NotEqual(_, _, _) => vr
                      | else => loop(r1, r2, EQ.equal-and(acc, vr))
                    end
                  end
              end
          end
        end
        loop(es1, es2, EQ.Equal)
      end
    end
  end,
  method get(self, key :: String) -> Option<V>:
    sd-lookup-sorted(key, self._entries())
  end,
  method get-value(self, key :: String) -> V:
    cases (Option<V>) sd-lookup-sorted(key, self._entries()):
      | none => raise("Key " + key + " not found in dictionary")
      | some(v) => v
    end
  end,
  method set(self, key :: String, val :: V) -> AnyStringDict<V>:
    string-dict-impl(sd-insert-sorted(key, val, self._entries()), self._tuple-fmt())
  end,
  method remove(self, key :: String) -> AnyStringDict<V>:
    string-dict-impl(sd-remove-sorted(key, self._entries()), self._tuple-fmt())
  end,
  method has-key(self, key :: String) -> Boolean:
    is-some(sd-lookup-sorted(key, self._entries()))
  end,
  method keys-list(self) -> L.List<String>:
    self._entries().map(lam(p :: {String; V}) -> String: p.{0} end)
  end,
  method keys(self) -> S.Set<String>:
    S.list-to-list-set(self.keys-list())
  end,
  method items(self) -> L.List<{String; V}>:
    self._entries()
  end,
  method each(self, f :: ({String; V} -> Any)) -> Nothing:
    L.each(lam(p :: {String; V}) -> Nothing:
      block:
        _ = f(p)
        nothing
      end
    end, self._entries())
  end,
  method count(self) -> Number:
    self._entries().length()
  end,
  method merge(self, other :: AnyStringDict<V>) -> AnyStringDict<V>:
    L.fold(
      lam(acc :: AnyStringDict<V>, p :: {String; V}) -> AnyStringDict<V>: acc.set(p.{0}, p.{1}) end,
      string-dict-impl(self._entries(), self._tuple-fmt()),
      other._entries())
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
  method unfreeze(self) -> AnyStringDict<V>:
    mutable-string-dict-impl(mut-cell(self._entries()), false, self._tuple-fmt())
  end,
  method get-now(self, key :: String) -> Option<V>:
    sd-lookup-sorted(key, self._entries())
  end,
  method get-value-now(self, key :: String) -> V:
    self.get-value(key)
  end,
  method set-now(self, key :: String, val :: V) -> Nothing:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, _) => raise("Cannot set-now on immutable string dict")
      | mutable-string-dict-impl(c, isSealed, _) =>
        if isSealed:
          raise("Cannot modify sealed string dict")
        else:
          block:
            c!{ entries: sd-insert-sorted(key, val, c!entries) }
            nothing
          end
        end
    end
  end,
  method remove-now(self, key :: String) -> Nothing:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, _) => raise("Cannot remove-now on immutable string dict")
      | mutable-string-dict-impl(c, isSealed, _) =>
        if isSealed:
          raise("Cannot modify sealed string dict")
        else:
          block:
            c!{ entries: sd-remove-sorted(key, c!entries) }
            nothing
          end
        end
    end
  end,
  method has-key-now(self, key :: String) -> Boolean:
    self.has-key(key)
  end,
  method keys-list-now(self) -> L.List<String>:
    self.keys-list()
  end,
  method keys-now(self) -> S.Set<String>:
    self.keys()
  end,
  method count-now(self) -> Number:
    self.count()
  end,
  method merge-now(self, other :: AnyStringDict<V>) -> Nothing:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, _) => raise("Cannot merge-now on immutable string dict")
      | mutable-string-dict-impl(c, isSealed, _) =>
        if isSealed:
          raise("Cannot modify sealed string dict")
        else:
          block:
            merged = L.fold(
              lam(acc :: L.List<{String; V}>, p :: {String; V}) -> L.List<{String; V}>:
                sd-insert-sorted(p.{0}, p.{1}, acc)
              end,
              c!entries,
              other._entries())
            c!{ entries: merged }
            nothing
          end
        end
    end
  end,
  method seal(self) -> AnyStringDict<V>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(es, tf) => mutable-string-dict-impl(mut-cell(es), true, tf)
      | mutable-string-dict-impl(c, _, tf) => mutable-string-dict-impl(c, true, tf)
    end
  end,
  method freeze(self) -> AnyStringDict<V>:
    string-dict-impl(self._entries(), self._tuple-fmt())
  end,
  method duplicate(self) -> AnyStringDict<V>:
    mutable-string-dict-impl(mut-cell(self._entries()), false, self._tuple-fmt())
  end,
  method map-keys-now<B>(self, f :: (String -> B)) -> L.List<B>:
    self.map-keys(f)
  end,
  method fold-keys-now<B>(self, f :: (String, B -> B), init :: B) -> B:
    self.fold-keys(f, init)
  end,
  method each-key-now(self, f :: (String -> Nothing)) -> Nothing:
    self.each-key(f)
  end
end

type StringDict<V> = AnyStringDict<V>
type MutableStringDict<V> = AnyStringDict<V>

is-string-dict = is-string-dict-impl
is-mutable-string-dict = is-mutable-string-dict-impl

fun make-string-dict<V>() -> StringDict<V>:
  string-dict-impl(L.empty, false)
end

fun make-mutable-string-dict<V>() -> MutableStringDict<V>:
  mutable-string-dict-impl(mut-cell(L.empty), false, false)
end

fun _make-sd-from-pairs-fmt<V>(pairs :: L.List<{String; V}>, tf :: Boolean) -> StringDict<V>:
  L.fold(
    lam(acc :: StringDict<V>, p :: {String; V}) -> StringDict<V>:
      if acc.has-key(p.{0}):
        raise("Creating immutable string dict with duplicate key " + p.{0})
      else:
        acc.set(p.{0}, p.{1})
      end
    end,
    string-dict-impl(L.empty, tf),
    pairs)
end

fun _make-msd-from-pairs-fmt<V>(pairs :: L.List<{String; V}>, tf :: Boolean) -> MutableStringDict<V>:
  checked = _make-sd-from-pairs-fmt(pairs, tf)
  mutable-string-dict-impl(mut-cell(checked._entries()), false, tf)
end

fun make-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> StringDict<V>:
  _make-sd-from-pairs-fmt(pairs, false)
end

fun make-mutable-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>:
  _make-msd-from-pairs-fmt(pairs, false)
end

fun _string-dict-of-fmt<V>(keys :: L.List<String>, val :: V, tf :: Boolean) -> StringDict<V>:
  L.fold(
    lam(acc :: StringDict<V>, k :: String) -> StringDict<V>: acc.set(k, val) end,
    string-dict-impl(L.empty, tf),
    keys)
end

fun string-dict-of<V>(keys :: L.List<String>, val :: V) -> StringDict<V>:
  _string-dict-of-fmt(keys, val, false)
end

fun dict-each<V>(f :: ({String; V} -> Any), d :: AnyStringDict<V>) -> Nothing:
  d.each(f)
end

fun dict-each-loop<V>(f :: ({String; V} -> Any), d :: AnyStringDict<V>) -> Nothing:
  d.each(f)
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
  make: lam<V>(pairs :: L.List<{String; V}>) -> StringDict<V>: _make-sd-from-pairs-fmt(pairs, false) end,
  make0: lam<V>() -> StringDict<V>: string-dict-impl(L.empty, false) end
}

mutable-string-dict = {
  make: lam<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>: _make-msd-from-pairs-fmt(pairs, false) end,
  make0: lam<V>() -> MutableStringDict<V>: mutable-string-dict-impl(mut-cell(L.empty), false, false) end
}
