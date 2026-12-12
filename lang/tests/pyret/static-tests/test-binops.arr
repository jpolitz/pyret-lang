use context static-pyret
provide *

import error as E
import either as Eth

check:
  "a" + "b" is "ab"
  4 + 5 is 9

  o = {
      arr: [list: 1,2,3],
      method _plus(self, other :: { arr :: List<Number> }): for map2(a1 from self.arr, a2 from other.arr): a1 + a2 end end
    }
  o2 = { arr: [list: 3,4,5] }
  o + o2 is [list: 4,6,8]

end
