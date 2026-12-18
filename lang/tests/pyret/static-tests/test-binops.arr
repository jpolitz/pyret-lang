use context static-pyret
provide *

import error as E
import either as Eth

check:
  [string: "a", "b"] is "ab"
  [string: "n=", 4 + 5, " ok=", true] is "n=9 ok=true"
  4 + 5 is 9
  less("a", "b") is true
  greater("b", "a") is true
  less(false, true) is true
  less({1; "a"}, {1; "b"}) is true
  less([list: 1], [list: 2]) raises ""

  o = {
      arr: [list: 1,2,3],
      method add(self, other :: { arr :: List<Number> }): for map2(a1 from self.arr, a2 from other.arr): a1 + a2 end end
    }
  o2 = { arr: [list: 3,4,5] }
  o.add(o2) is [list: 4,6,8]

end
