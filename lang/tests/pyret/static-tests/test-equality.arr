use static prelude

import equality as E

check "numbers":
  TOL = 1e-6

  identical(4/5, ~0.8) is false
  identical3(4/5, ~0.8) satisfies E.is-NotEqual
  identical(4/5, 4/5) is true
  identical(4/5, 8/10) is true
  identical(4/5, 4/10 + 4/10) is true
  identical(4/5, 3/5) is false
  identical(1, 1) is true
  identical(1, 2) is false
  equal-always(1, 1) is true
  equal-always(1, 2) is false
  equal-always3(4/5, ~0.8) satisfies E.is-Unknown
  equal-now(1, 1) is true
  equal-now(1, 2) is false
  equal-always3(~3, ~3) satisfies E.is-Unknown
  roughly-equal(~3, ~3) is true
  roughly-equal(~3, ~3.000003) is true
  roughly-equal(~3, ~4) is false
  roughly-equal(~3, ~3.00004) is false
  roughly-equal(3, 3) is true
  roughly-equal(3, 3.000003) is true
  roughly-equal-now(3, 3.000003) is true
  roughly-equal-now(3, 3.000004) is true
  roughly-equal-now(3, 3.000005) is false
  within-rel-now(TOL)(3, 3.000003) is true
  within-rel-now(TOL)(3, 3.000004) is false
  within-rel-now(TOL)(3, 3.000005) is false
  roughly-equal-now3(3, 3.000003) satisfies E.is-Equal
  roughly-equal-now3(3, 3.000004) satisfies E.is-Equal
  roughly-equal-now3(3, 3.000005) satisfies E.is-NotEqual
  within-rel-now3(TOL)(3, 3.000003) satisfies E.is-Equal
  within-rel-now3(TOL)(3, 3.000004) satisfies E.is-NotEqual
  within-rel-now3(TOL)(3, 3.000005) satisfies E.is-NotEqual
  roughly-equal-always(3, 3.000003) is true
  roughly-equal-always(3, 3.000004) is true
  roughly-equal-always(3, 3.000005) is false
  roughly-equal-always3(3, 3.000003) satisfies E.is-Equal
  roughly-equal-always3(3, 3.000004) satisfies E.is-Equal
  roughly-equal-always3(3, 3.000005) satisfies E.is-NotEqual
  within-rel(TOL)(3, 3.000003) is within(TOL)(3, 3.000003) because true
  within-rel(TOL)(3, 3.000004) is-not within(TOL)(3, 3.000004) because false
  within-rel(TOL)(3, 3.000005) is within(TOL)(3, 3.000005) because false
end

check "is-roughly semantics":
  BIG = 1e6
  TOL = ~1 / BIG

  3 is%(within-rel(TOL)) 3.000003
  3 is-roughly 3.000003
  3 is-not%(within-rel(TOL)) 3.000004
  3 is%(within(TOL)) 3.000004
  3 is-roughly 3.000004
  3 is-not%(within-rel(TOL)) 3.000005
  3 is-not%(within(TOL)) 3.000005
  3 is-not-roughly 3.000005

  1 is%(within-rel(TOL)) (1 + TOL)
  1 is-not%(within-rel(TOL)) 1.01
  BIG is%(within-rel(TOL)) BIG * (1 + TOL)
  BIG is-not%(within-rel(TOL)) 1.01 * BIG

  1 is%(within-abs(TOL)) (1 + TOL)
  1 is-not%(within-abs(TOL)) 1.01
  BIG is-not%(within-abs(TOL)) BIG * (1 + TOL)
  BIG is-not%(within-abs(TOL)) 1.01 * BIG

  1 is%(within(TOL)) (1 + TOL)
  1 is-not%(within(TOL)) 1.01
  BIG is%(within(TOL)) BIG * (1 + TOL)
  BIG is-not%(within(TOL)) 1.01 * BIG

  0 is-not%(within-rel(TOL)) TOL
  0 is-not%(within-rel(TOL)) TOL
  0 is%(within-abs(TOL)) TOL
  0 is%(within(TOL)) TOL
  0 is-roughly TOL
  0 is-not%(within(TOL)) 2 * TOL
  0 is-not-roughly 2 * TOL
  0 is%(within(TOL)) TOL / 2
  0 is-roughly TOL / 2

  for each(n from range(1, 1000)) block:
    n is%(within(1 / n)) n + 1
    (n / BIG) is%(within(1 / n)) (n + 1) / BIG
    (n * BIG) is%(within(1 / n)) (n + 1) * BIG
    (n / BIG) is%(within(n / BIG)) (n + 1) / BIG
    (n * BIG) is-not%(within(n / BIG)) (n + 1) * BIG
  end
  for each(n from range(1, 1000)):
    n is%(within(2 / n)) n + 2
  end
end

data Nat:
  | Z
  | S(n :: Nat)
end

check "datatypes (no ref)":
  identical(Z, Z) is true
  identical(Z, S(Z)) is false
  identical(S(Z), S(Z)) is false
  equal-always(Z, Z) is true
  equal-always(Z, S(Z)) is false
  equal-always(S(Z), S(Z)) is true
  equal-now(Z, Z) is true
  equal-now(Z, S(Z)) is false
  equal-now(S(Z), S(Z)) is true
end

check "functional extension":
  identical({x:1, y:2}.{y:3}, {x:1, y:3}) is false
  equal-always({x:1, y:2}.{y:3}, {x:1, y:3}) is true
  equal-now({x:1, y:2}.{y:3}, {x:1, y:3}) is true
  {x:1, y:2}.{y:3} is {x:1, y:3}
  {x:1, y:2}.{y:3} is-not<=> {x:1, y:3}
  {x:1, y:2}.{y:3} is== {x:1, y:3}
  {x:1, y:2}.{y:3} is=~ {x:1, y:3}
end

data Box<A>:
  | box(ref v :: A)
end

check "datatypes (with ref)":
  x = box(5)
  y = box(5)
  identical(x, x) is true
  identical(x, y) is false
  equal-always(x, x) is true
  equal-always(x, y) is false
  equal-now(x, x) is true
  equal-now(x, y) is true
end

data MLink<A>:
  | mlink(ref n :: A, ref l :: MLink<A>)
  | mempty
end

check "sets":
  s1 = [tree-set: 1, 2, 3]
  s2 = [tree-set: 2, 1, 3]
  s3 = [tree-set: 1, 2, 5]

  identical(s1, s2) is false
  identical(s1, s3) is false
  equal-always(s1, s2) is true
  equal-always(s1, s3) is false
  equal-now(s1, s2) is true
  equal-now(s1, s3) is false
end

check "lists":
  l1 = [list: 1, 2, 3]
  l2 = [list: 1, 2, 3]
  l3 = [list: 3, 1, 2]

  identical(l1, l2) is false
  identical(l1, l3) is false
  equal-always(l1, l2) is true
  equal-always(l1, l3) is false
  equal-now(l1, l2) is true
  equal-now(l1, l3) is false
end

data CustomEq:
  | custom-eq(fn :: (Any, (Any, Any -> E.EqualityResult), E.EqualityMode -> E.EqualityResult))
sharing:
  method _equals(self, other :: CustomEq, eq :: (Any, Any -> E.EqualityResult), mode :: E.EqualityMode) -> E.EqualityResult:
    self.fn(other, eq, mode)
  end
end

eq-all = custom-eq(lam(_, _, _): E.Equal end)
eq-none = custom-eq(lam(_, _, _): E.NotEqual("just because", 0, 1) end)

check "identical pre-check overrides method in true case, but not in false case":
  identical(eq-none, eq-none) is true
  equal-always(eq-none, eq-none) is true
  equal-now(eq-none, eq-none) is true

  identical(eq-all, eq-none) is false
  eq-all is-not<=> eq-none
  identical(eq-none, eq-all) is false
  eq-all is-not<=> eq-none

  equal-always(eq-all, eq-none) is true
  eq-all is== eq-none
  equal-always(eq-none, eq-all) is false
  eq-none is-not== eq-all
  equal-now(eq-all, eq-none) is true
  eq-all is=~ eq-none
  equal-now(eq-none, eq-all) is false
  eq-none is-not=~ eq-all
end

f-func-err = "equality-failure"
f-meth-err = "equality-failure"
f = lam(): "no-op" end

check "eq-all is not equal to values with different tags":
  eq-all is-not== f
  eq-all is-not== 0
  eq-all is-not== "a"
  eq-all is-not== nothing
  eq-all is-not== true
  eq-all is-not== [list: 1, 2, 3]
  eq-all is== eq-none
end

check "eq-none is equal nothing never always":
  eq-none is-not== f
  eq-none is-not== 0
  eq-none is-not== "a"
  eq-none is-not== nothing
  eq-none is-not== true
  eq-none is-not== [list: 1, 2, 3]
  eq-none is-not== eq-all
end

check "error on bare fun and meth and roughnum":
  identical(f, f) raises f-func-err
  equal-always(f, f) raises f-func-err
  equal-now(f, f) raises f-func-err

  identical(1, ~1) is false
  equal-always(1, ~1) raises "equality-failure"
  equal-now(1, ~1) raises "equality-failure"

  identical(~1, 1) is false
  equal-always(~1, 1) raises "equality-failure"
  equal-now(~1, 1) raises "equality-failure"
end

check "error (and non-error) on nested fun and meth":
  o1 = {f: f, x: 5}
  o2 = {f: f, x: 5}
  o3 = {f: f, x: 6}

  equal-always(o1, o2) raises f-func-err
  equal-always(o2, o1) raises f-func-err

  equal-now(o1, o2) raises f-func-err
  equal-now(o2, o1) raises f-func-err

  equal-always(o1, o3) is false
  o1 is-not== o3
  equal-always(o3, o1) is false
  o3 is-not== o1

  equal-now(o1, o3) is false
  o1 is-not=~ o3
  equal-now(o3, o1) is false
  o3 is-not=~ o1

  o4 = { subobj: eq-none, f: f }
  o5 = { subobj: eq-all, f: f }

  equal-always(o4, o5) is false
  o4 is-not== o5
  equal-always(o5, o4) raises f-func-err

  equal-now(o4, o5) is false
  o4 is-not=~ o5
  equal-now(o5, o4) raises f-func-err
end

check "https://github.com/brownplt/pyret-lang/issues/896":
  var firsteq :: E.EqualityResult = E.Equal
  var secondeq :: E.EqualityResult = E.Equal

  o = custom-eq(
    lam(other, eq :: (Any, Any -> E.EqualityResult), _mode :: E.EqualityMode) block:
      v1 = {x:"b"}
      v2 = {x:"a"}
      firsteq := eq([list: v1], [list: v2])
      secondeq := eq(v1, v2)
      eq(1, 1)
    end)
  o == eq-all is true
  firsteq satisfies E.is-NotEqual
  secondeq satisfies E.is-NotEqual
end

check "https://github.com/brownplt/pyret-lang/issues/896":
  var firsteq :: E.EqualityResult = E.Equal
  var secondeq :: E.EqualityResult = E.Equal

  o = custom-eq(
    lam(other, eq :: (Any, Any -> E.EqualityResult), _mode :: E.EqualityMode) block:
      v1 = {x:"b"}
      v2 = {x:"a"}
      firsteq := eq(v1, v2)
      secondeq := eq(v1, v2)
      eq(1, 1)
    end)
  o == eq-all is true
  firsteq satisfies E.is-NotEqual
  secondeq satisfies E.is-NotEqual
end

data MutBox<A>:
  | mut-box(ref val :: A)
sharing:
  method _equals<B>(self, other :: MutBox<B>, eq :: (Any, Any -> E.EqualityResult), mode :: E.EqualityMode) -> E.EqualityResult:
    cases (E.EqualityMode) mode:
      | EqualAlways => E.NotEqual("mutable-box", self, other)
      | EqualNow => eq(self!val, other!val)
    end
  end
end

check "custom _equals receives EqualityMode and supports polymorphic cross-type comparison":
  mb1 = mut-box(10)
  mb2 = mut-box(10)
  mb3 = mut-box(lam(x :: Number) -> Number: x + 1 end)
  mb4 = mut-box("not-a-fn")
  mb1 is== mb1
  mb1 is-not== mb2
  mb1 is=~ mb2
  _ = mb2!{ val: 99 }
  mb1 is-not=~ mb2
  mb3 is-not== mb4
  mb3 is-not=~ mb4
  within-abs(0.5)(mut-box(~1.0), mut-box(~1.2)) is false
  within-abs-now(0.5)(mut-box(~1.0), mut-box(~1.2)) is true
end

check "https://github.com/brownplt/pyret-lang/issues/895":
  list-to-set([list:
    [list: "top","mid-a"],
    [list: "top","mid-b","low-b-a"],
    [list: "top","mid-b"]]) is-not
  list-to-set<Any>([list:
    [list: [list: "top","mid-a"]],
    [list: "top","mid-b"],
    [list: "top","mid-b","low-b-a"]])
end
