use context static-pyret
import string-dict as SD

check:
  every-other = {
    make: lam(lst :: List<Number>) -> List<Number> block:
      var l :: List<Number> = empty
      len = lst.length()
      for each(i from range(0, len)):
        when num-modulo(i, 2) == 0:
          l := link(lst.get(i), l)
        end
      end
      l.reverse()
    end,
    make0: lam(): empty end,
    make1: lam(a): [list: a] end,
    make2: lam(a, b): [list: a] end,
    make3: lam(a, b, c): [list: a, c] end,
    make4: lam(a, b, c, d): [list: a, c] end,
    make5: lam(a, b, c, d, e): [list: a, c, e] end
  }

  [every-other: 1, 2, 3, 4, 5, 6, 7] is link(1, link(3, link(5, link(7, empty))))
  [every-other: 1, 2, 3, 4] is link(1, link(3, empty))
  [every-other: ] is [list: ]

  fun make-dictkv<V>():
    fun from-lst(lst :: List<{ k :: String, v :: V }>) -> SD.MutableStringDict<V> block:
      ret :: SD.MutableStringDict<V> = SD.make-mutable-string-dict()
      for each(elt from lst):
        ret.set-now(elt.k, elt.v)
      end
      ret
    end
    {
      make: from-lst,
      make0: lam(): from-lst([list:]) end,
      make1: lam(a): from-lst([list: a]) end,
      make2: lam(a, b): from-lst([list: a, b]) end,
      make3: lam(a, b, c): from-lst([list: a, b, c]) end,
      make4: lam(a, b, c, d): from-lst([list: a, b, c, d]) end,
      make5: lam(a, b, c, d, e): from-lst([list: a, b, c, d, e]) end
    }
  end

  dictkv-num = make-dictkv<Number>()
  dictkv-nested = make-dictkv<SD.MutableStringDict<Number>>()

  d1 = [dictkv-num:
    { k: "a", v: 10 },
    { k: "b", v: 42 }
  ]
  d1-sub = [dictkv-nested:
    { k: "c", v: [dictkv-num: { k: "d", v: 6 }] }
  ]

  d1.get-value-now("a") is 10
  d1.get-value-now("b") is 42
  d1-sub.get-value-now("c").get-value-now("d") is 6
end
