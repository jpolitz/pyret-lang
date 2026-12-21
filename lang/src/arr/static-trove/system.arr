use static global

provide *
provide-types *

include lists
include arrays
import error as _Err
import js-file("system-lib") as _SYS

fun exit(code :: Number) -> Bot:
  block:
    _SYS.mark-next-exit(code, false)
    _Err.raise-runtime-error(_Err.exit(code))
  end
end

fun exit-quiet(code :: Number) -> Bot:
  block:
    _SYS.mark-next-exit(code, true)
    _Err.raise-runtime-error(_Err.exit-quiet(code))
  end
end

fun get-cli-args() -> List<String>:
  raw-array-to-list(_SYS.get-cli-args())
end
