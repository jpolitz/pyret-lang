use context static-pyret
provide *

import error as E
import either as Eth
import srcloc as S
import format as F
import string-dict as D
import filelib as FL
import system as SYS

data FreshData:
  | fresh-constr()
end

data Data:
  | var1
  | var2(x :: Number)
end

check:
  fun get-err(thunk):
    cases(Eth.Either) run-task(thunk):
      | left(v) => raise("The given test produced no error")
      | right(v) => exn-unwrap(v)
    end
  end

  template-err = get-err(lam(): (lam(): ... end)() end)
  template-err satisfies E.is-template-not-finished
  when E.is-template-not-finished(template-err) block:
    template-err.loc satisfies S.is-srcloc
  end

  exit-err-zero = get-err(lam(): SYS.exit(0) end)
  exit-err-zero satisfies E.is-exit

  exit-err-one = get-err(lam(): SYS.exit(1) end)
  exit-err-one satisfies E.is-exit

  exit-quiet-err-zero = get-err(lam(): SYS.exit-quiet(0) end)
  exit-quiet-err-zero satisfies E.is-exit-quiet

  exit-quiet-err-one = get-err(lam(): SYS.exit-quiet(1) end)
  exit-quiet-err-one satisfies E.is-exit-quiet

end
