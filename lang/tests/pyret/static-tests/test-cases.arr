use context static-pyret
data MutCar:
  | mpair(ref car :: String, cdr :: String)
end

fun slow(n :: Number) -> Number:
  if n <= 0: 0 else: slow(n - 1) end
end

fun big-branch-ref(m :: MutCar) -> String:
  cases(MutCar) m:
    | mpair(ref car, cdr) =>
      a = slow(1)
      b = slow(a)
      c = slow(b)
      d = slow(c)
      e = slow(d)
      f = slow(e)
      string-append(car, cdr)
  end
end

check:
  m1 = mpair("a", "b")

  cases(MutCar) m1:
    | mpair(ref car, cdr) => string-append(car, cdr)
  end is "ab"

  big-branch-ref(m1) is "ab"
end
