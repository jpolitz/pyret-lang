provide:
  set,
  list-set,
  tree-set,
  empty-set,
  empty-list-set,
  empty-tree-set,
  list-to-set,
  list-to-list-set,
  list-to-tree-set,
  is-set,
  fold,
  all,
  any,
  data Set,
  data AVLTree
end

include option
include pick
import lists as L
import valueskeleton as VS
import equality as EQ

fun set-elem-lt<A>(a :: A, b :: A) -> Boolean:
  if is-number(a) and is-number(b):
    str-parse-num(to-string(a)) < str-parse-num(to-string(b))
  else if is-string(a) and is-string(b):
    to-string(a) < to-string(b)
  else:
    to-repr(a) < to-repr(b)
  end
end

fun insert-sorted-unique<A>(elt :: A, xs :: L.List<A>) -> L.List<A>:
  cases (L.List<A>) xs:
    | empty => L.link(elt, L.empty)
    | link(h, t) =>
      if h == elt:
        xs
      else if set-elem-lt(elt, h):
        L.link(elt, xs)
      else:
        L.link(h, insert-sorted-unique(elt, t))
      end
  end
end

fun remove-sorted<A>(elt :: A, xs :: L.List<A>) -> L.List<A>:
  cases (L.List<A>) xs:
    | empty => L.empty
    | link(h, t) =>
      if h == elt:
        t
      else:
        L.link(h, remove-sorted(elt, t))
      end
  end
end

fun member-sorted<A>(elt :: A, xs :: L.List<A>) -> Boolean:
  cases (L.List<A>) xs:
    | empty => false
    | link(h, t) =>
      if h == elt:
        true
      else:
        member-sorted(elt, t)
      end
  end
end

data AVLTree<A>:
  | leaf
  | branch(value :: A, h :: Number, left :: AVLTree<A>, right :: AVLTree<A>)
sharing:
  method height(self) -> Number:
    cases (AVLTree<A>) self:
      | leaf => 0
      | branch(_, h, _, _) => h
    end
  end,
  method contains(self, val :: A) -> Boolean:
    fun loop(t :: AVLTree<A>) -> Boolean:
      cases (AVLTree<A>) t:
        | leaf => false
        | branch(v, _, l, r) =>
          if val == v:
            true
          else if set-elem-lt(val, v):
            loop(l)
          else:
            loop(r)
          end
      end
    end
    loop(self)
  end,
  method insert(self, val :: A) -> AVLTree<A>:
    fun ht(t :: AVLTree<A>) -> Number:
      cases (AVLTree<A>) t:
        | leaf => 0
        | branch(_, h, _, _) => h
      end
    end
    fun mk(v :: A, l :: AVLTree<A>, r :: AVLTree<A>) -> AVLTree<A>:
      branch(v, num-max(ht(l), ht(r)) + 1, l, r)
    end
    fun rot-l(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          cases (AVLTree<A>) r:
            | leaf => t
            | branch(rv, _, rl, rr) => mk(rv, mk(v, l, rl), rr)
          end
      end
    end
    fun rot-r(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          cases (AVLTree<A>) l:
            | leaf => t
            | branch(lv, _, ll, lr) => mk(lv, ll, mk(v, lr, r))
          end
      end
    end
    fun rebal(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          diff = ht(l) - ht(r)
          if diff > 1:
            cases (AVLTree<A>) l:
              | leaf => t
              | branch(_, _, ll, lr) =>
                if ht(ll) >= ht(lr): rot-r(t) else: rot-r(mk(v, rot-l(l), r)) end
            end
          else if diff < -1:
            cases (AVLTree<A>) r:
              | leaf => t
              | branch(_, _, rl, rr) =>
                if ht(rr) >= ht(rl): rot-l(t) else: rot-l(mk(v, l, rot-r(r))) end
            end
          else:
            t
          end
      end
    end
    fun ins(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => mk(val, leaf, leaf)
        | branch(v, _, l, r) =>
          if val == v:
            mk(val, l, r)
          else if set-elem-lt(val, v):
            rebal(mk(v, ins(l), r))
          else:
            rebal(mk(v, l, ins(r)))
          end
      end
    end
    ins(self)
  end,
  method remove(self, val :: A) -> AVLTree<A>:
    fun ht(t :: AVLTree<A>) -> Number:
      cases (AVLTree<A>) t:
        | leaf => 0
        | branch(_, h, _, _) => h
      end
    end
    fun mk(v :: A, l :: AVLTree<A>, r :: AVLTree<A>) -> AVLTree<A>:
      branch(v, num-max(ht(l), ht(r)) + 1, l, r)
    end
    fun rot-l(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          cases (AVLTree<A>) r:
            | leaf => t
            | branch(rv, _, rl, rr) => mk(rv, mk(v, l, rl), rr)
          end
      end
    end
    fun rot-r(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          cases (AVLTree<A>) l:
            | leaf => t
            | branch(lv, _, ll, lr) => mk(lv, ll, mk(v, lr, r))
          end
      end
    end
    fun rebal(t :: AVLTree<A>) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          diff = ht(l) - ht(r)
          if diff > 1:
            cases (AVLTree<A>) l:
              | leaf => t
              | branch(_, _, ll, lr) =>
                if ht(ll) >= ht(lr): rot-r(t) else: rot-r(mk(v, rot-l(l), r)) end
            end
          else if diff < -1:
            cases (AVLTree<A>) r:
              | leaf => t
              | branch(_, _, rl, rr) =>
                if ht(rr) >= ht(rl): rot-l(t) else: rot-l(mk(v, l, rot-r(r))) end
            end
          else:
            t
          end
      end
    end
    fun min-v(v :: A, l :: AVLTree<A>) -> A:
      cases (AVLTree<A>) l:
        | leaf => v
        | branch(lv, _, ll, _) => min-v(lv, ll)
      end
    end
    fun rem(t :: AVLTree<A>, target :: A) -> AVLTree<A>:
      cases (AVLTree<A>) t:
        | leaf => leaf
        | branch(v, _, l, r) =>
          if target == v:
            cases (AVLTree<A>) r:
              | leaf => l
              | branch(rv, _, rl, _) =>
                succ = min-v(rv, rl)
                rebal(mk(succ, l, rem(r, succ)))
            end
          else if set-elem-lt(target, v):
            rebal(mk(v, rem(l, target), r))
          else:
            rebal(mk(v, l, rem(r, target)))
          end
      end
    end
    rem(self, val)
  end,
  method inorder(self) -> L.List<A>:
    fun go(t :: AVLTree<A>, acc :: L.List<A>) -> L.List<A>:
      cases (AVLTree<A>) t:
        | leaf => acc
        | branch(v, _, l, r) => go(l, L.link(v, go(r, acc)))
      end
    end
    go(self, L.empty)
  end,
  method preorder(self) -> L.List<A>:
    fun go(t :: AVLTree<A>, acc :: L.List<A>) -> L.List<A>:
      cases (AVLTree<A>) t:
        | leaf => acc
        | branch(v, _, l, r) => L.link(v, go(l, go(r, acc)))
      end
    end
    go(self, L.empty)
  end,
  method postorder(self) -> L.List<A>:
    fun go(t :: AVLTree<A>, acc :: L.List<A>) -> L.List<A>:
      cases (AVLTree<A>) t:
        | leaf => acc
        | branch(v, _, l, r) => go(l, go(r, L.link(v, acc)))
      end
    end
    go(self, L.empty)
  end,
  method count(self) -> Number:
    self.inorder().length()
  end,
  method all(self, f :: (A -> Boolean)) -> Boolean:
    L.all(f, self.inorder())
  end,
  method any(self, f :: (A -> Boolean)) -> Boolean:
    L.any(f, self.inorder())
  end
end

data Set<A>:
  | set-impl(elems :: L.List<A>, ref alt :: Boolean)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-collection("list-set", self.elems.map(VS.vs-value))
  end,
  method _equals(self, other :: Set<A>, eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    fun eq-lists(l1 :: L.List<A>, l2 :: L.List<A>) -> EQ.EqualityResult:
      cases (L.List<A>) l1:
        | empty =>
          cases (L.List<A>) l2:
            | empty => EQ.Equal
            | link(_, _) => EQ.NotEqual("set length", self, other)
          end
        | link(h1, t1) =>
          cases (L.List<A>) l2:
            | empty => EQ.NotEqual("set length", self, other)
            | link(h2, t2) =>
              r = eq(h1, h2)
              if EQ.is-NotEqual(r): r else: EQ.equal-and(r, eq-lists(t1, t2)) end
          end
      end
    end
    eq-lists(self.elems, other.elems)
  end,
  method member(self, elt :: A) -> Boolean:
    member-sorted(elt, self.elems)
  end,
  method add(self, elt :: A) -> Set<A>:
    set-impl(insert-sorted-unique(elt, self.elems), false)
  end,
  method remove(self, elt :: A) -> Set<A>:
    set-impl(remove-sorted(elt, self.elems), false)
  end,
  method to-list(self) -> L.List<A>:
    self.elems
  end,
  method size(self) -> Number:
    self.elems.length()
  end,
  method count(self) -> Number:
    self.elems.length()
  end,
  method is-empty(self) -> Boolean:
    L.is-empty(self.elems)
  end,
  method fold<B>(self, f :: (B, A -> B), base :: B) -> B:
    L.fold(f, base, self.elems)
  end,
  method union(self, other :: Set<A>) -> Set<A>:
    L.fold(lam(acc :: Set<A>, x :: A) -> Set<A>: acc.add(x) end, self, other.elems)
  end,
  method intersect(self, other :: Set<A>) -> Set<A>:
    set-impl(L.filter(lam(x :: A) -> Boolean: other.member(x) end, self.elems), false)
  end,
  method difference(self, other :: Set<A>) -> Set<A>:
    set-impl(L.filter(lam(x :: A) -> Boolean: not(other.member(x)) end, self.elems), false)
  end,
  method symmetric-difference(self, other :: Set<A>) -> Set<A>:
    self.difference(other).union(other.difference(self))
  end,
  method subset(self, other :: Set<A>) -> Boolean:
    L.all(lam(x :: A) -> Boolean: other.member(x) end, self.elems)
  end,
  method overlaps(self, other :: Set<A>) -> Boolean:
    L.any(lam(x :: A) -> Boolean: other.member(x) end, self.elems)
  end,
  method pick(self) -> Pick<A, Set<A>>:
    cases (L.List<A>) self.elems:
      | empty => pick-none
      | link(fst, rst) =>
        cases (L.List<A>) rst:
          | empty => pick-some(fst, set-impl(L.empty, false))
          | link(snd, tail) =>
            block:
              take-snd = self!alt
              self!{ alt: not(take-snd) }
              if take-snd:
                pick-some(snd, set-impl(L.link(fst, tail), false))
              else:
                pick-some(fst, set-impl(rst, false))
              end
            end
        end
    end
  end
end

is-set = is-Set

fun list-to-list-set<A>(lst :: L.List<A>) -> Set<A>:
  L.fold(lam(acc :: Set<A>, x :: A) -> Set<A>: acc.add(x) end, set-impl(L.empty, false), lst)
end

fun list-to-tree-set<A>(lst :: L.List<A>) -> Set<A>:
  t = L.fold(lam(acc :: AVLTree<A>, x :: A) -> AVLTree<A>: acc.insert(x) end, leaf, lst)
  set-impl(t.inorder(), false)
end

list-to-set = list-to-list-set

empty-bot-elems :: L.List<Bot> = L.empty
empty-list-set :: Set<Bot> = set-impl(empty-bot-elems, false)
empty-tree-set :: Set<Bot> = set-impl(empty-bot-elems, false)
empty-set :: Set<Bot> = set-impl(empty-bot-elems, false)

fun fold<A, B>(f :: (B, A -> B), base :: B, s :: Set<A>) -> B:
  s.fold(f, base)
end

fun all<A>(f :: (A -> Boolean), s :: Set<A>) -> Boolean:
  L.all(f, s.to-list())
end

fun any<A>(f :: (A -> Boolean), s :: Set<A>) -> Boolean:
  L.any(f, s.to-list())
end

fun make-set0<A>() -> Set<A>:
  set-impl(L.empty, false)
end

fun make-set1<A>(a :: A) -> Set<A>:
  list-to-list-set([L.list: a])
end

fun make-set2<A>(a :: A, b :: A) -> Set<A>:
  list-to-list-set([L.list: a, b])
end

fun make-set3<A>(a :: A, b :: A, c :: A) -> Set<A>:
  list-to-list-set([L.list: a, b, c])
end

fun make-set4<A>(a :: A, b :: A, c :: A, d :: A) -> Set<A>:
  list-to-list-set([L.list: a, b, c, d])
end

fun make-set5<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> Set<A>:
  list-to-list-set([L.list: a, b, c, d, e])
end

list-set = {
  make: lam<A>(arr :: L.List<A>) -> Set<A>: list-to-list-set(arr) end,
  make0: lam<A>() -> Set<A>: make-set0() end,
  make1: lam<A>(a :: A) -> Set<A>: make-set1(a) end,
  make2: lam<A>(a :: A, b :: A) -> Set<A>: make-set2(a, b) end,
  make3: lam<A>(a :: A, b :: A, c :: A) -> Set<A>: make-set3(a, b, c) end,
  make4: lam<A>(a :: A, b :: A, c :: A, d :: A) -> Set<A>: make-set4(a, b, c, d) end,
  make5: lam<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> Set<A>: make-set5(a, b, c, d, e) end
}

tree-set = {
  make: lam<A>(arr :: L.List<A>) -> Set<A>: list-to-tree-set(arr) end,
  make0: lam<A>() -> Set<A>: make-set0() end,
  make1: lam<A>(a :: A) -> Set<A>: make-set1(a) end,
  make2: lam<A>(a :: A, b :: A) -> Set<A>: make-set2(a, b) end,
  make3: lam<A>(a :: A, b :: A, c :: A) -> Set<A>: make-set3(a, b, c) end,
  make4: lam<A>(a :: A, b :: A, c :: A, d :: A) -> Set<A>: make-set4(a, b, c, d) end,
  make5: lam<A>(a :: A, b :: A, c :: A, d :: A, e :: A) -> Set<A>: make-set5(a, b, c, d, e) end
}

set = list-set
