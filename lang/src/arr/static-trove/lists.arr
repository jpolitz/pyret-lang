use static global

provide:
  * hiding (_list-eq3, _rng-seeded, _rng-state),
  type *,
  data *
end

include builtin-prims
include option
include either
import equality as equality
import valueskeleton as VS

fun _list-eq3(cmp :: (Any, Any -> Boolean), a :: Any, b :: Any) -> equality.EqualityResult:
  prim-try-catch(
    lam() -> equality.EqualityResult:
      if cmp(a, b): equality.Equal else: equality.NotEqual("", a, b) end
    end,
    lam(tag :: String, payload :: Any) -> equality.EqualityResult:
      if tag == "equality-failure":
        equality.Unknown(to-string(payload), a, b)
      else:
        raise(payload)
      end
    end)
end

data List<A>:
  | empty with:
    method length(self :: List<A>) -> Number:
      0
    end,
    method find(self :: List<A>, f :: (A -> Boolean)) -> Option<A>:
      none
    end,
    method partition(self :: List<A>, f :: (A -> Boolean)) -> { is-true :: List<A>, is-false :: List<A> }:
      { is-true: empty, is-false: empty }
    end,
    method foldr<B>(self :: List<A>, f :: (A, B -> B), base :: B) -> B:
      base
    end,
    method foldl<B>(self :: List<A>, f :: (A, B -> B), base :: B) -> B:
      base
    end,
    method all(self :: List<A>, f :: (A -> Boolean)) -> Boolean:
      true
    end,
    method any(self :: List<A>, f :: (A -> Boolean)) -> Boolean:
      false
    end,
    method member(self :: List<A>, elt :: A) -> Boolean:
      false
    end,
    method append(self :: List<A>, other :: List<A>) -> List<A>:
      other
    end,
    method last(self :: List<A>) -> A:
      raise("last: took last of empty list")
    end,
    method stable-sort-by(self :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
      self
    end,
    method sort-by(self :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
      self
    end
  | link(first :: A, rest :: List<A>) with:
    method length(self :: List<A>) -> Number:
      1 + self.rest.length()
    end,
    method find(self :: List<A>, f :: (A -> Boolean)) -> Option<A>:
      if f(self.first):
        some(self.first)
      else:
        self.rest.find(f)
      end
    end,
    method partition(self :: List<A>, f :: (A -> Boolean)) -> { is-true :: List<A>, is-false :: List<A> }:
      p = self.rest.partition(f)
      if f(self.first):
        { is-true: link(self.first, p.is-true), is-false: p.is-false }
      else:
        { is-true: p.is-true, is-false: link(self.first, p.is-false) }
      end
    end,
    method foldr<B>(self :: List<A>, f :: (A, B -> B), base :: B) -> B:
      f(self.first, self.rest.foldr(f, base))
    end,
    method foldl<B>(self :: List<A>, f :: (A, B -> B), base :: B) -> B:
      self.rest.foldl(f, f(self.first, base))
    end,
    method all(self :: List<A>, f :: (A -> Boolean)) -> Boolean:
      f(self.first) and self.rest.all(f)
    end,
    method any(self :: List<A>, f :: (A -> Boolean)) -> Boolean:
      f(self.first) or self.rest.any(f)
    end,
    method member(self :: List<A>, elt :: A) -> Boolean:
      fun loop(cur :: List<A>, acc :: equality.EqualityResult) -> equality.EqualityResult:
        cases(List<A>) cur:
          | empty => acc
          | link(h, t) =>
            r = _list-eq3(equal-always, h, elt)
            cases(equality.EqualityResult) r:
              | Equal => equality.Equal
              | else => loop(t, equality.equal-or(acc, r))
            end
        end
      end
      equality.to-boolean(loop(self, equality.NotEqual("list", elt, self)))
    end,
    method append(self :: List<A>, other :: List<A>) -> List<A>:
      link(self.first, self.rest.append(other))
    end,
    method last(self :: List<A>) -> A:
      if is-empty(self.rest):
        self.first
      else:
        self.rest.last()
      end
    end,
    method stable-sort-by(self :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
      fun merge-sorted(l1 :: List<A>, l2 :: List<A>) -> List<A>:
        cases(List<A>) l1:
          | empty => l2
          | link(h1, t1) =>
            cases(List<A>) l2:
              | empty => l1
              | link(h2, t2) =>
                if cmp(h1, h2) or eq(h1, h2):
                  link(h1, merge-sorted(t1, l2))
                else:
                  link(h2, merge-sorted(l1, t2))
                end
            end
        end
      end
      if is-empty(self.rest):
        self
      else:
        sp = self.split-at(num-floor(self.length() / 2))
        merge-sorted(sp.prefix.stable-sort-by(cmp, eq), sp.suffix.stable-sort-by(cmp, eq))
      end
    end,
    method sort-by(self :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
      self.stable-sort-by(cmp, eq)
    end
sharing:
  method _output(self :: List<A>) -> VS.ValueSkeleton:
    VS.vs-collection("list", self.map(VS.vs-value))
  end,
  method map<B>(self :: List<A>, f :: (A -> B)) -> List<B>:
    fun loop(cur :: List<A>, revAcc :: List<B>) -> List<B>:
      cases(List<A>) cur:
        | empty => revAcc.reverse()
        | link(hd, tl) => loop(tl, link(f(hd), revAcc))
      end
    end
    loop(self, empty)
  end,
  method filter(self :: List<A>, f :: (A -> Boolean)) -> List<A>:
    cases(List<A>) self:
      | empty => empty
      | link(hd, tl) =>
        if f(hd):
          link(hd, tl.filter(f))
        else:
          tl.filter(f)
        end
    end
  end,
  method each(self :: List<A>, f :: (A -> Any)) -> Nothing:
    cases(List<A>) self block:
      | empty => nothing
      | link(hd, tl) =>
        _ = f(hd)
        tl.each(f)
    end
  end,
  method reverse(self :: List<A>) -> List<A>:
    fun rev-acc(cur :: List<A>, acc :: List<A>) -> List<A>:
      cases(List<A>) cur:
        | empty => acc
        | link(hd, tl) => rev-acc(tl, link(hd, acc))
      end
    end
    rev-acc(self, empty)
  end,
  method push(self :: List<A>, elt :: A) -> List<A>:
    link(elt, self)
  end,
  method split-at(self :: List<A>, n :: Number) -> { prefix :: List<A>, suffix :: List<A> }:
    if (n < 0) or not(num-is-integer(n)):
      raise("Invalid index")
    else if n == 0:
      { prefix: empty, suffix: self }
    else:
      cases(List<A>) self:
        | empty => raise("Index too large")
        | link(hd, tl) =>
          sp = tl.split-at(n - 1)
          { prefix: link(hd, sp.prefix), suffix: sp.suffix }
      end
    end
  end,
  method take(self :: List<A>, n :: Number) -> List<A>:
    self.split-at(n).prefix
  end,
  method drop(self :: List<A>, n :: Number) -> List<A>:
    self.split-at(n).suffix
  end,
  method get(self :: List<A>, n :: Number) -> A:
    if (n < 0) or not(num-is-integer(n)) or num-is-roughnum(n):
      raise(string-append("get: invalid argument: ", tostring(n)))
    else:
      fun loop(cur :: List<A>, rem :: Number) -> A:
        cases(List<A>) cur:
          | empty => raise(string-append("get: n too large ", tostring(n)))
          | link(hd, tl) =>
            if rem == 0:
              hd
            else:
              loop(tl, rem - 1)
            end
        end
      end
      loop(self, n)
    end
  end,
  method set(self :: List<A>, n :: Number, e :: A) -> List<A>:
    if (n < 0) or not(num-is-integer(n)) or num-is-roughnum(n):
      raise(string-append("set: invalid argument: ", tostring(n)))
    else:
      fun loop(cur :: List<A>, rem :: Number) -> List<A>:
        cases(List<A>) cur:
          | empty => raise(string-append("set: n too large ", tostring(n)))
          | link(hd, tl) =>
            if rem == 0:
              link(e, tl)
            else:
              link(hd, loop(tl, rem - 1))
            end
        end
      end
      loop(self, n)
    end
  end,
  method remove(self :: List<A>, e :: A) -> List<A>:
    cases(List<A>) self:
      | empty => empty
      | link(hd, tl) =>
        if e == hd:
          tl.remove(e)
        else:
          link(hd, tl.remove(e))
        end
    end
  end,
  method join-str-last(self :: List<A>, sep :: String, last-sep :: String) -> String:
    cases(List<A>) self:
      | empty => ""
      | link(a, r1) =>
        cases(List<A>) r1:
          | empty => to-string(a)
          | link(b, r2) =>
            if is-empty(r2):
              string-append(string-append(to-string(a), last-sep), to-string(b))
            else:
              string-append(string-append(to-string(a), sep), r1.join-str-last(sep, last-sep))
            end
        end
    end
  end,
  method join-str(self :: List<A>, sep :: String) -> String:
    self.join-str-last(sep, sep)
  end,
  method sort(self :: List<A>) -> List<A>:
    self.stable-sort-by(lam(a :: A, b :: A) -> Boolean: less(a, b) end, lam(a :: A, b :: A) -> Boolean: a == b end)
  end,
  method stable-sort(self :: List<A>) -> List<A>:
    self.sort()
  end
end

fun length<A>(lst :: List<A>) -> Number:
  fun help(l :: List<A>, cur :: Number) -> Number:
    cases(List<A>) l:
      | empty => cur
      | link(_, r) => help(r, cur + 1)
    end
  end
  help(lst, 0)
end

fun same-length<A, B>(lst1 :: List<A>, lst2 :: List<B>) -> Boolean:
  cases(List<A>) lst1:
    | empty => is-empty(lst2)
    | link(_, rest1) =>
      cases(List<B>) lst2:
        | empty => false
        | link(_, rest2) => same-length(rest1, rest2)
      end
  end
end

fun longer-than<A>(lst :: List<A>, len :: Number) -> Boolean:
  cases(List<A>) lst:
    | empty => len < 0
    | link(_, rest) => (len < 1) or longer-than(rest, len - 1)
  end
end

fun shorter-than<A>(lst :: List<A>, len :: Number) -> Boolean:
  cases(List<A>) lst:
    | empty => len > 0
    | link(_, rest) => (len > 1) and shorter-than(rest, len - 1)
  end
end

fun get<A>(lst :: List<A>, n :: Number) -> A:
  lst.get(n)
end

fun index<A>(lst :: List<A>, n :: Number) -> A:
  lst.get(n)
end

fun set<A>(lst :: List<A>, n :: Number, v :: A) -> List<A>:
  lst.set(n, v)
end

fun reverse<A>(lst :: List<A>) -> List<A>:
  lst.reverse()
end

fun push<A>(l :: List<A>, elt :: A) -> List<A>:
  link(elt, l)
end

fun last<A>(lst :: List<A>) -> A:
  lst.last()
end

fun append<A>(front :: List<A>, back :: List<A>) -> List<A>:
  front.append(back)
end

fun filter<A>(f :: (A -> Boolean), lst :: List<A>) -> List<A>:
  lst.filter(f)
end

fun partition<A>(f :: (A -> Boolean), lst :: List<A>) -> { is-true :: List<A>, is-false :: List<A> }:
  lst.partition(f)
end

fun remove<A>(lst :: List<A>, elt :: A) -> List<A>:
  lst.remove(elt)
end

fun find<A>(f :: (A -> Boolean), lst :: List<A>) -> Option<A>:
  lst.find(f)
end

fun split-at<A>(n :: Number, lst :: List<A>) -> { prefix :: List<A>, suffix :: List<A> }:
  lst.split-at(n)
end

fun take<A>(n :: Number, lst :: List<A>) -> List<A>:
  lst.take(n)
end

fun drop<A>(n :: Number, lst :: List<A>) -> List<A>:
  lst.drop(n)
end

fun take-while<A>(pred :: (A -> Boolean), lst :: List<A>) -> { List<A>; List<A> }:
  cases(List<A>) lst:
    | empty => { empty; empty }
    | link(first, rest) =>
      if pred(first):
        sub-res = take-while(pred, rest)
        { link(first, sub-res.{0}); sub-res.{1} }
      else:
        { empty; lst }
      end
  end
end

fun any<A>(f :: (A -> Boolean), lst :: List<A>) -> Boolean:
  lst.any(f)
end

fun all<A>(f :: (A -> Boolean), lst :: List<A>) -> Boolean:
  lst.all(f)
end

fun all2<A, B>(f :: (A, B -> Boolean), lst1 :: List<A>, lst2 :: List<B>) -> Boolean:
  cases(List<A>) lst1:
    | empty => true
    | link(h1, t1) =>
      cases(List<B>) lst2:
        | empty => true
        | link(h2, t2) => f(h1, h2) and all2(f, t1, t2)
      end
  end
end

fun map<A, B>(f :: (A -> B), lst :: List<A>) -> List<B>:
  lst.map(f)
end

fun map2<A, B, C>(f :: (A, B -> C), l1 :: List<A>, l2 :: List<B>) -> List<C>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) => link(f(h1, h2), map2(f, t1, t2))
      end
  end
end

fun map3<A, B, C, D>(f :: (A, B, C -> D), l1 :: List<A>, l2 :: List<B>, l3 :: List<C>) -> List<D>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) =>
          cases(List<C>) l3:
            | empty => empty
            | link(h3, t3) => link(f(h1, h2, h3), map3(f, t1, t2, t3))
          end
      end
  end
end

fun map4<A, B, C, D, E>(f :: (A, B, C, D -> E), l1 :: List<A>, l2 :: List<B>, l3 :: List<C>, l4 :: List<D>) -> List<E>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) =>
          cases(List<C>) l3:
            | empty => empty
            | link(h3, t3) =>
              cases(List<D>) l4:
                | empty => empty
                | link(h4, t4) => link(f(h1, h2, h3, h4), map4(f, t1, t2, t3, t4))
              end
          end
      end
  end
end

fun map_n<A, B>(f :: (Number, A -> B), n :: Number, lst :: List<A>) -> List<B>:
  cases(List<A>) lst:
    | empty => empty
    | link(hd, tl) => link(f(n, hd), map_n(f, n + 1, tl))
  end
end

fun map2_n<A, B, C>(f :: (Number, A, B -> C), n :: Number, l1 :: List<A>, l2 :: List<B>) -> List<C>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) => link(f(n, h1, h2), map2_n(f, n + 1, t1, t2))
      end
  end
end

fun map3_n<A, B, C, D>(f :: (Number, A, B, C -> D), n :: Number, l1 :: List<A>, l2 :: List<B>, l3 :: List<C>) -> List<D>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) =>
          cases(List<C>) l3:
            | empty => empty
            | link(h3, t3) => link(f(n, h1, h2, h3), map3_n(f, n + 1, t1, t2, t3))
          end
      end
  end
end

fun map4_n<A, B, C, D, E>(f :: (Number, A, B, C, D -> E), n :: Number, l1 :: List<A>, l2 :: List<B>, l3 :: List<C>, l4 :: List<D>) -> List<E>:
  cases(List<A>) l1:
    | empty => empty
    | link(h1, t1) =>
      cases(List<B>) l2:
        | empty => empty
        | link(h2, t2) =>
          cases(List<C>) l3:
            | empty => empty
            | link(h3, t3) =>
              cases(List<D>) l4:
                | empty => empty
                | link(h4, t4) => link(f(n, h1, h2, h3, h4), map4_n(f, n + 1, t1, t2, t3, t4))
              end
          end
      end
  end
end

fun each<A>(f :: (A -> Any), lst :: List<A>) -> Nothing:
  lst.each(f)
end

fun each2<A, B>(f :: (A, B -> Any), lst1 :: List<A>, lst2 :: List<B>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          _ = f(h1, h2)
          each2(f, t1, t2)
      end
  end
end

fun each3<A, B, C>(f :: (A, B, C -> Any), lst1 :: List<A>, lst2 :: List<B>, lst3 :: List<C>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          cases(List<C>) lst3 block:
            | empty => nothing
            | link(h3, t3) =>
              _ = f(h1, h2, h3)
              each3(f, t1, t2, t3)
          end
      end
  end
end

fun each4<A, B, C, D>(f :: (A, B, C, D -> Any), lst1 :: List<A>, lst2 :: List<B>, lst3 :: List<C>, lst4 :: List<D>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          cases(List<C>) lst3 block:
            | empty => nothing
            | link(h3, t3) =>
              cases(List<D>) lst4 block:
                | empty => nothing
                | link(h4, t4) =>
                  _ = f(h1, h2, h3, h4)
                  each4(f, t1, t2, t3, t4)
              end
          end
      end
  end
end

fun each_n<A>(f :: (Number, A -> Any), num :: Number, lst :: List<A>) -> Nothing:
  cases(List<A>) lst block:
    | empty => nothing
    | link(hd, tl) =>
      _ = f(num, hd)
      each_n(f, num + 1, tl)
  end
end

fun each2_n<A, B>(f :: (Number, A, B -> Any), num :: Number, lst1 :: List<A>, lst2 :: List<B>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          _ = f(num, h1, h2)
          each2_n(f, num + 1, t1, t2)
      end
  end
end

fun each3_n<A, B, C>(f :: (Number, A, B, C -> Any), num :: Number, lst1 :: List<A>, lst2 :: List<B>, lst3 :: List<C>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          cases(List<C>) lst3 block:
            | empty => nothing
            | link(h3, t3) =>
              _ = f(num, h1, h2, h3)
              each3_n(f, num + 1, t1, t2, t3)
          end
      end
  end
end

fun each4_n<A, B, C, D>(f :: (Number, A, B, C, D -> Any), num :: Number, lst1 :: List<A>, lst2 :: List<B>, lst3 :: List<C>, lst4 :: List<D>) -> Nothing:
  cases(List<A>) lst1 block:
    | empty => nothing
    | link(h1, t1) =>
      cases(List<B>) lst2 block:
        | empty => nothing
        | link(h2, t2) =>
          cases(List<C>) lst3 block:
            | empty => nothing
            | link(h3, t3) =>
              cases(List<D>) lst4 block:
                | empty => nothing
                | link(h4, t4) =>
                  _ = f(num, h1, h2, h3, h4)
                  each4_n(f, num + 1, t1, t2, t3, t4)
              end
          end
      end
  end
end

fun fold<A, B>(f :: (A, B -> A), base :: A, lst :: List<B>) -> A:
  cases(List<B>) lst:
    | empty => base
    | link(hd, tl) => fold(f, f(base, hd), tl)
  end
end

fun foldl<A, B>(f :: (A, B -> A), base :: A, lst :: List<B>) -> A:
  fold(f, base, lst)
end

fun foldr<A, B>(f :: (A, B -> A), base :: A, lst :: List<B>) -> A:
  cases(List<B>) lst:
    | empty => base
    | link(hd, tl) => f(foldr(f, base, tl), hd)
  end
end

fun fold2<A, B, C>(f :: (A, B, C -> A), base :: A, l1 :: List<B>, l2 :: List<C>) -> A:
  cases(List<B>) l1:
    | empty => base
    | link(h1, t1) =>
      cases(List<C>) l2:
        | empty => base
        | link(h2, t2) => fold2(f, f(base, h1, h2), t1, t2)
      end
  end
end

fun fold3<A, B, C, D>(f :: (A, B, C, D -> A), base :: A, l1 :: List<B>, l2 :: List<C>, l3 :: List<D>) -> A:
  cases(List<B>) l1:
    | empty => base
    | link(h1, t1) =>
      cases(List<C>) l2:
        | empty => base
        | link(h2, t2) =>
          cases(List<D>) l3:
            | empty => base
            | link(h3, t3) => fold3(f, f(base, h1, h2, h3), t1, t2, t3)
          end
      end
  end
end

fun fold4<A, B, C, D, E>(f :: (A, B, C, D, E -> A), base :: A, l1 :: List<B>, l2 :: List<C>, l3 :: List<D>, l4 :: List<E>) -> A:
  cases(List<B>) l1:
    | empty => base
    | link(h1, t1) =>
      cases(List<C>) l2:
        | empty => base
        | link(h2, t2) =>
          cases(List<D>) l3:
            | empty => base
            | link(h3, t3) =>
              cases(List<E>) l4:
                | empty => base
                | link(h4, t4) => fold4(f, f(base, h1, h2, h3, h4), t1, t2, t3, t4)
              end
          end
      end
  end
end

fun fold_n<A, B>(f :: (Number, A, B -> A), num :: Number, base :: A, lst :: List<B>) -> A:
  cases(List<B>) lst:
    | empty => base
    | link(hd, tl) => fold_n(f, num + 1, f(num, base, hd), tl)
  end
end

fun fold-while<A, B>(f :: (A, B -> Either<A, A>), base :: A, lst :: List<B>) -> A:
  cases(List<B>) lst:
    | empty => base
    | link(elt, r) =>
      cases(Either<A, A>) f(base, elt):
        | left(v) => fold-while(f, v, r)
        | right(v) => v
      end
  end
end

fun fold_while<A, B>(f :: (A, B -> Either<A, A>), base :: A, lst :: List<B>) -> A:
  fold-while(f, base, lst)
end

fun build-list<A>(f :: (Number -> A), size :: Number) -> List<A>:
  if (size < 0) or not(num-is-integer(size)) or num-is-roughnum(size):
    raise("build-list: expected non-negative integer size (NumNonNegative, NumInteger)")
  else:
    fun loop(i :: Number, acc :: List<A>) -> List<A>:
      if i < 0:
        acc
      else:
        loop(i - 1, link(f(i), acc))
      end
    end
    loop(size - 1, empty)
  end
end

fun range(start :: Number, stop :: Number) -> List<Number>:
  if not(num-is-integer(start)) or num-is-roughnum(start) or not(num-is-integer(stop)) or num-is-roughnum(stop):
    raise("range: expected Integer arguments (NumInteger)")
  else if start > stop:
    empty
  else:
    fun loop(cur :: Number, acc :: List<Number>) -> List<Number>:
      if cur < start:
        acc
      else:
        loop(cur - 1, link(cur, acc))
      end
    end
    loop(stop - 1, empty)
  end
end

fun range-by(start :: Number, stop :: Number, delta :: Number) -> List<Number>:
  if not((delta < 0) or (delta > 0)):
    if not((start < stop) or (start > stop)):
      empty
    else:
      raise("range-by: an interval of 0 would produce an infinite list")
    end
  else:
    len = num-max(num-ceiling((stop - start) / delta), 0)
    build-list(lam(i :: Number) -> Number: start + (i * delta) end, len)
  end
end

fun repeat<A>(n :: Number, e :: A) -> List<A>:
  if (n < 0) or not(num-is-integer(n)):
    raise("repeat: can't have a negative or non-integer argument")
  else:
    fun loop(rem :: Number, acc :: List<A>) -> List<A>:
      if rem <= 0:
        acc
      else:
        loop(rem - 1, link(e, acc))
      end
    end
    loop(n, empty)
  end
end

fun sort-by<A>(lst :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
  lst.sort-by(cmp, eq)
end

fun stable-sort-by<A>(lst :: List<A>, cmp :: (A, A -> Boolean), eq :: (A, A -> Boolean)) -> List<A>:
  lst.stable-sort-by(cmp, eq)
end

fun sort-nums(lst :: List<Number>) -> List<Number>:
  lst.stable-sort-by(lam(a :: Number, b :: Number) -> Boolean: a < b end, within(~0))
end

fun sort-strs(lst :: List<String>) -> List<String>:
  lst.stable-sort-by(lam(a :: String, b :: String) -> Boolean: less(a, b) end, lam(a :: String, b :: String) -> Boolean: a == b end)
end

fun sort<A>(lst :: List<A>) -> List<A>:
  lst.sort()
end

fun stable-sort<A>(lst :: List<A>) -> List<A>:
  sort(lst)
end

fun member-with<A>(lst :: List<A>, elt :: A, eq :: (A, A -> equality.EqualityResult)) -> equality.EqualityResult:
  cases(List<A>) lst:
    | empty => equality.NotEqual("list", elt, lst)
    | link(f, r) =>
      first-elt-equal = eq(f, elt)
      cases(equality.EqualityResult) first-elt-equal:
        | Equal => equality.Equal
        | else => equality.equal-or(first-elt-equal, member-with(r, elt, eq))
      end
  end
end

fun member<A>(lst :: List<A>, elt :: A) -> Boolean:
  equality.to-boolean(member3(lst, elt))
end

fun member3<A>(lst :: List<A>, elt :: A) -> equality.EqualityResult:
  member-with(lst, elt, lam(a :: A, b :: A) -> equality.EqualityResult: _list-eq3(equal-always, a, b) end)
end

fun member-always3<A>(lst :: List<A>, elt :: A) -> equality.EqualityResult:
  member3(lst, elt)
end

fun member-now3<A>(lst :: List<A>, elt :: A) -> equality.EqualityResult:
  member-with(lst, elt, lam(a :: A, b :: A) -> equality.EqualityResult: _list-eq3(equal-now, a, b) end)
end

fun member-identical3<A>(lst :: List<A>, elt :: A) -> equality.EqualityResult:
  member-with(lst, elt, lam(a :: A, b :: A) -> equality.EqualityResult: _list-eq3(identical, a, b) end)
end

fun member-always<A>(lst :: List<A>, elt :: A) -> Boolean:
  equality.to-boolean(member-always3(lst, elt))
end

fun member-now<A>(lst :: List<A>, elt :: A) -> Boolean:
  equality.to-boolean(member-now3(lst, elt))
end

fun member-identical<A>(lst :: List<A>, elt :: A) -> Boolean:
  equality.to-boolean(member-identical3(lst, elt))
end

fun _raw-array-to-list-lit<A>(arr :: RawArray<A>) -> List<A>:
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

fun filter-map<A, B>(f :: (A -> Option<B>), lst :: List<A>) -> List<B>:
  cases(List<A>) lst:
    | empty => empty
    | link(first, rest) =>
      cases(Option<B>) f(first):
        | none => filter-map(f, rest)
        | some(v) => link(v, filter-map(f, rest))
      end
  end
end

fun filter-values<A>(lst :: List<Option<A>>) -> List<A>:
  cases(List<Option<A>>) lst:
    | empty => empty
    | link(first, rest) =>
      cases(Option<A>) first:
        | none => filter-values(rest)
        | some(v) => link(v, filter-values(rest))
      end
  end
end

fun distinct<A>(l :: List<A>) -> List<A>:
  fun loop(rem :: List<A>, seen :: List<A>) -> List<A>:
    cases(List<A>) rem:
      | empty => seen.reverse()
      | link(first, rest) =>
        if equality.is-Equal(member3(seen, first)):
          loop(rest, seen)
        else:
          loop(rest, link(first, seen))
        end
    end
  end
  loop(l, empty)
end

fun join-str(l :: List<Any>, sep :: String) -> String:
  l.join-str(sep)
end

fun join-str-last(l :: List<Any>, sep :: String, last-sep :: String) -> String:
  l.join-str-last(sep, last-sep)
end

var _rng-seeded :: Boolean = false
var _rng-state :: Number = 123456789

fun num-random-seed(seed :: Number) -> Nothing:
  block:
    _rng-seeded := true
    _rng-state := num-modulo(num-abs(num-truncate(seed)) + 1, 2147483647)
    nothing
  end
end

fun num-random(max :: Number) -> Number:
  if max <= 0:
    raise(string-append("num-random: expected positive number, got ", to-string(max)))
  else:
    block:
      when not(_rng-seeded) block:
        _rng-seeded := true
        _rng-state := num-modulo(num-abs(time-now()) + 1, 2147483647)
      end
      next-st = num-modulo((_rng-state * 48271) + 12345, 2147483647)
      _rng-state := next-st
      if num-is-integer(max) and not(num-is-roughnum(max)):
        num-modulo(next-st, max)
      else:
        num-floor(num-exact(max) * (next-st / 2147483647))
      end
    end
  end
end

fun random(max :: Number) -> Number:
  num-random(max)
end

fun shuffle<A>(lst :: List<A>) -> List<A>:
  fun remove-at(xs :: List<A>, idx :: Number) -> {A; List<A>}:
    cases(List<A>) xs:
      | empty => raise("shuffle: empty")
      | link(h, t) =>
        if idx <= 0:
          {h; t}
        else:
          sub = remove-at(t, idx - 1)
          {sub.{0}; link(h, sub.{1})}
        end
    end
  end
  fun loop(rem :: List<A>, remLen :: Number, acc :: List<A>) -> List<A>:
    if remLen <= 0:
      acc
    else:
      picked = remove-at(rem, num-random(remLen))
      loop(picked.{1}, remLen - 1, link(picked.{0}, acc))
    end
  end
  loop(lst, lst.length(), empty)
end

list = {
  make: lam<A>(arr :: RawArray<A>) -> List<A>: _raw-array-to-list-lit(arr) end,
  make0: lam<A>() -> List<A>: empty end,
  make1: lam<A>(a :: A) -> List<A>: link(a, empty) end,
  make2: lam<A>(a :: A, b :: A) -> List<A>: link(a, link(b, empty)) end,
  make3: lam<A>(a :: A, b :: A, c :: A) -> List<A>: link(a, link(b, link(c, empty))) end,
  make4: lam<A>(a :: A, b :: A, c :: A, d :: A) -> List<A>: link(a, link(b, link(c, link(d, empty)))) end,
  make5: lam<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> List<A>: link(a, link(b, link(c, link(d, link(e, empty))))) end
}
