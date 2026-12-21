use static global

provide *
provide-types *

include option
import lists as L
import sets as S
import equality as EQ
import valueskeleton as VS
import js-file("string-dict-lib") as SDL

data MutCell<V>:
  | mut-cell(raw :: SDL.MutDict, ref _inv :: Option<V>)
end

fun _mk-mut-cell<V>(raw :: SDL.MutDict) -> MutCell<V>:
  mut-cell(raw, none)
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
  | string-dict-impl(box :: SDL.ImmDict, tuple-fmt :: Boolean)
  | mutable-string-dict-impl(cell :: MutCell<V>, sealed :: Boolean, tuple-fmt :: Boolean)
sharing:
  method _tuple-fmt(self) -> Boolean:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, tf) => tf
      | mutable-string-dict-impl(_, _, tf) => tf
    end
  end,
  method _to-imm-box(self) -> SDL.ImmDict:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => b
      | mutable-string-dict-impl(c, _, _) => SDL.mut-to-imm(c.raw)
    end
  end,
  method _output(self) -> VS.ValueSkeleton:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, tf) =>
        VS.vs-collection("string-dict", _sd-vs-items(SDL.imm-items(b), tf))
      | mutable-string-dict-impl(c, _, tf) =>
        VS.vs-collection("mutable-string-dict", _sd-vs-items(SDL.mut-items(c.raw), tf))
    end
  end,
  method _equals<W>(self, other :: AnyStringDict<W>, eq :: (Any, Any -> EQ.EqualityResult), mode :: EQ.EqualityMode) -> EQ.EqualityResult:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b1, _) =>
        cases (AnyStringDict<W>) other:
          | mutable-string-dict-impl(_, _, _) =>
            EQ.NotEqual("dict-mutability", self, other)
          | string-dict-impl(b2, _) =>
            if not(SDL.imm-same-keys(b1, b2)):
              EQ.NotEqual("dict-key", self, other)
            else:
              ks = SDL.imm-keys-raw(b1)
              len = raw-array-length(ks)
              fun loop-imm(i :: Number, acc :: EQ.EqualityResult) -> EQ.EqualityResult:
                if i >= len:
                  acc
                else:
                  k = raw-array-get(ks, i)
                  vr = eq(SDL.imm-get-value(b1, k), SDL.imm-get-value(b2, k))
                  cases (EQ.EqualityResult) vr:
                    | NotEqual(_, _, _) => vr
                    | else => loop-imm(i + 1, EQ.equal-and(acc, vr))
                  end
                end
              end
              loop-imm(0, EQ.Equal)
            end
        end
      | mutable-string-dict-impl(c1, s1, _) =>
        cases (AnyStringDict<W>) other:
          | string-dict-impl(_, _) =>
            EQ.NotEqual("dict-mutability", self, other)
          | mutable-string-dict-impl(c2, s2, _) =>
            cases (EQ.EqualityMode) mode:
              | EqualAlways =>
                if identical(c1, c2) and (s1 == s2):
                  EQ.Equal
                else:
                  EQ.NotEqual("mutable-string-dict", self, other)
                end
              | EqualNow =>
                b1 = c1.raw
                b2 = c2.raw
                if not(SDL.mut-same-keys(b1, b2)):
                  EQ.NotEqual("dict-key", self, other)
                else:
                  ks = SDL.mut-keys-raw(b1)
                  len = raw-array-length(ks)
                  fun loop-mut(i :: Number, acc :: EQ.EqualityResult) -> EQ.EqualityResult:
                    if i >= len:
                      acc
                    else:
                      k = raw-array-get(ks, i)
                      vr = eq(SDL.mut-get-value(b1, k), SDL.mut-get-value(b2, k))
                      cases (EQ.EqualityResult) vr:
                        | NotEqual(_, _, _) => vr
                        | else => loop-mut(i + 1, EQ.equal-and(acc, vr))
                      end
                    end
                  end
                  loop-mut(0, EQ.Equal)
                end
            end
        end
    end
  end,
  method get(self, key :: String) -> Option<V>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-get(b, key)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-get(c.raw, key)
    end
  end,
  method get-value(self, key :: String) -> V:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-get-value(b, key)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-get-value(c.raw, key)
    end
  end,
  method set(self, key :: String, val :: V) -> AnyStringDict<V>:
    string-dict-impl(SDL.imm-set(self._to-imm-box(), key, val), self._tuple-fmt())
  end,
  method remove(self, key :: String) -> AnyStringDict<V>:
    string-dict-impl(SDL.imm-remove(self._to-imm-box(), key), self._tuple-fmt())
  end,
  method has-key(self, key :: String) -> Boolean:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-has-key(b, key)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-has-key(c.raw, key)
    end
  end,
  method keys-list(self) -> L.List<String>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-keys-list(b)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-keys-list(c.raw)
    end
  end,
  method keys(self) -> S.Set<String>:
    S.list-to-tree-set(self.keys-list())
  end,
  method items(self) -> L.List<{String; V}>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-items(b)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-items(c.raw)
    end
  end,
  method items-now(self) -> L.List<{String; V}>:
    self.items()
  end,
  method each(self, f :: ({String; V} -> Any)) -> Nothing:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-each(b, f)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-each(c.raw, f)
    end
  end,
  method each-loop(self, f :: ({String; V} -> Any)) -> Nothing:
    self.each(f)
  end,
  method count(self) -> Number:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-count(b)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-count(c.raw)
    end
  end,
  method merge(self, other :: AnyStringDict<V>) -> AnyStringDict<V>:
    base = self._to-imm-box()
    merged = cases (AnyStringDict<V>) other:
      | string-dict-impl(b2, _) => SDL.imm-merge-imm(base, b2)
      | mutable-string-dict-impl(c2, _, _) => SDL.imm-merge-mut(base, c2.raw)
    end
    string-dict-impl(merged, self._tuple-fmt())
  end,
  method map-keys<B>(self, f :: (String -> B)) -> L.List<B>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-map-keys(b, f)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-map-keys(c.raw, f)
    end
  end,
  method fold-keys<B>(self, f :: (String, B -> B), init :: B) -> B:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-fold-keys-method(b, f, init)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-fold-keys-method(c.raw, f, init)
    end
  end,
  method each-key(self, f :: (String -> Nothing)) -> Nothing:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, _) => SDL.imm-each-key(b, f)
      | mutable-string-dict-impl(c, _, _) => SDL.mut-each-key(c.raw, f)
    end
  end,
  method unfreeze(self) -> AnyStringDict<V>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, tf) => mutable-string-dict-impl(_mk-mut-cell(SDL.imm-to-mut(b)), false, tf)
      | mutable-string-dict-impl(c, _, tf) => mutable-string-dict-impl(_mk-mut-cell(SDL.mut-clone(c.raw)), false, tf)
    end
  end,
  method get-now(self, key :: String) -> Option<V>:
    self.get(key)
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
          SDL.mut-set(c.raw, key, val)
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
          SDL.mut-remove(c.raw, key)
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
          cases (AnyStringDict<V>) other:
            | string-dict-impl(b2, _) => SDL.mut-merge-imm(c.raw, b2)
            | mutable-string-dict-impl(c2, _, _) => SDL.mut-merge-mut(c.raw, c2.raw)
          end
        end
    end
  end,
  method seal(self) -> AnyStringDict<V>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(b, tf) => mutable-string-dict-impl(_mk-mut-cell(SDL.imm-to-mut(b)), true, tf)
      | mutable-string-dict-impl(c, _, tf) => mutable-string-dict-impl(c, true, tf)
    end
  end,
  method freeze(self) -> AnyStringDict<V>:
    cases (AnyStringDict<V>) self:
      | string-dict-impl(_, _) => self
      | mutable-string-dict-impl(c, _, tf) => string-dict-impl(SDL.mut-to-imm(c.raw), tf)
    end
  end,
  method duplicate(self) -> AnyStringDict<V>:
    self.unfreeze()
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

fun _make-empty-sd-fmt<V>(tf :: Boolean) -> StringDict<V>:
  string-dict-impl(SDL.imm-empty(), tf)
end

fun _make-empty-msd-fmt<V>(tf :: Boolean) -> MutableStringDict<V>:
  mutable-string-dict-impl(_mk-mut-cell(SDL.mut-empty()), false, tf)
end

fun make-string-dict<V>() -> StringDict<V>:
  _make-empty-sd-fmt(false)
end

fun make-mutable-string-dict<V>() -> MutableStringDict<V>:
  _make-empty-msd-fmt(false)
end

fun _make-sd-from-pairs-fmt<V>(pairs :: L.List<{String; V}>, tf :: Boolean) -> StringDict<V>:
  string-dict-impl(SDL.imm-from-list-pairs(pairs), tf)
end

fun _make-sd-from-raw-fmt<V>(pairs :: RawArray<{String; V}>, tf :: Boolean) -> StringDict<V>:
  string-dict-impl(SDL.imm-from-raw-pairs(pairs), tf)
end

fun _make-msd-from-pairs-fmt<V>(pairs :: L.List<{String; V}>, tf :: Boolean) -> MutableStringDict<V>:
  mutable-string-dict-impl(_mk-mut-cell(SDL.mut-from-list-pairs(pairs)), false, tf)
end

fun _make-msd-from-raw-fmt<V>(pairs :: RawArray<{String; V}>, tf :: Boolean) -> MutableStringDict<V>:
  mutable-string-dict-impl(_mk-mut-cell(SDL.mut-from-raw-pairs(pairs)), false, tf)
end

fun make-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> StringDict<V>:
  _make-sd-from-pairs-fmt(pairs, false)
end

fun make-mutable-string-dict-from-pairs<V>(pairs :: L.List<{String; V}>) -> MutableStringDict<V>:
  _make-msd-from-pairs-fmt(pairs, false)
end

fun _string-dict-of-fmt<V>(keys :: L.List<String>, val :: V, tf :: Boolean) -> StringDict<V>:
  string-dict-impl(SDL.imm-from-keys-val(keys, val), tf)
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
  d.fold-keys(lam(k :: String, acc :: B) -> B: f(acc, k) end, init)
end

fun fold-keys-now<V, B>(f :: (B, String -> B), init :: B, d :: MutableStringDict<V>) -> B:
  d.fold-keys-now(lam(k :: String, acc :: B) -> B: f(acc, k) end, init)
end

fun each-key<V>(f :: (String -> Nothing), d :: StringDict<V>) -> Nothing:
  d.each-key(f)
end

fun each-key-now<V>(f :: (String -> Nothing), d :: MutableStringDict<V>) -> Nothing:
  d.each-key-now(f)
end

fun _raw-alt-to-pairs(arr :: RawArray<Any>) -> L.List<{String; Any}> block:
  len = raw-array-length(arr)
  when num-modulo(len, 2) <> 0:
    raise(string-append("Expected an even number of arguments to constructor for dictionaries, got ", num-to-string(len)))
  end
  fun loop(i :: Number, acc :: L.List<{String; Any}>) -> L.List<{String; Any}>:
    if i < 0:
      acc
    else:
      k-raw = raw-array-get(arr, i)
      if is-string(k-raw):
        loop(i - 2, L.link({to-string(k-raw); raw-array-get(arr, i + 1)}, acc))
      else:
        raise(string-append("Dictionary key must be a String, got ", to-repr(k-raw)))
      end
    end
  end
  loop(len - 2, L.empty)
end

string-dict = {
  make: lam(arr :: RawArray<Any>) -> StringDict<Any>: _make-sd-from-pairs-fmt(_raw-alt-to-pairs(arr), false) end,
  make-raw: lam<V>(pairs :: RawArray<{String; V}>) -> StringDict<V>: _make-sd-from-raw-fmt(pairs, false) end,
  make0: lam<V>() -> StringDict<V>: _make-empty-sd-fmt(false) end,
  make1: lam(_a :: Any) -> Bot: raise("Expected an even number of arguments to constructor for immutable dictionaries, got 1") end,
  make2: lam<V>(k1 :: String, v1 :: V) -> StringDict<V>: _make-sd-from-raw-fmt([raw-array: {k1; v1}], false) end,
  make3: lam(_a :: Any, _b :: Any, _c :: Any) -> Bot: raise("Expected an even number of arguments to constructor for immutable dictionaries, got 3") end,
  make4: lam<V>(k1 :: String, v1 :: V, k2 :: String, v2 :: V) -> StringDict<V>: _make-sd-from-raw-fmt([raw-array: {k1; v1}, {k2; v2}], false) end,
  make5: lam(_a :: Any, _b :: Any, _c :: Any, _d :: Any, _e :: Any) -> Bot: raise("Expected an even number of arguments to constructor for immutable dictionaries, got 5") end
}

mutable-string-dict = {
  make: lam(arr :: RawArray<Any>) -> MutableStringDict<Any>: _make-msd-from-pairs-fmt(_raw-alt-to-pairs(arr), false) end,
  make-raw: lam<V>(pairs :: RawArray<{String; V}>) -> MutableStringDict<V>: _make-msd-from-raw-fmt(pairs, false) end,
  make0: lam<V>() -> MutableStringDict<V>: _make-empty-msd-fmt(false) end,
  make1: lam(_a :: Any) -> Bot: raise("Expected an even number of arguments to constructor for mutable dictionaries, got 1") end,
  make2: lam<V>(k1 :: String, v1 :: V) -> MutableStringDict<V>: _make-msd-from-raw-fmt([raw-array: {k1; v1}], false) end,
  make3: lam(_a :: Any, _b :: Any, _c :: Any) -> Bot: raise("Expected an even number of arguments to constructor for mutable dictionaries, got 3") end,
  make4: lam<V>(k1 :: String, v1 :: V, k2 :: String, v2 :: V) -> MutableStringDict<V>: _make-msd-from-raw-fmt([raw-array: {k1; v1}, {k2; v2}], false) end,
  make5: lam(_a :: Any, _b :: Any, _c :: Any, _d :: Any, _e :: Any) -> Bot: raise("Expected an even number of arguments to constructor for mutable dictionaries, got 5") end
}
