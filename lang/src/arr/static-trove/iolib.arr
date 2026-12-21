use static global

provide *
provide-types *

import js-file("system-lib") as _SYS

fun input() -> String:
  _SYS.io-input()
end

fun prompt(msg :: String) -> String:
  _SYS.io-prompt(msg)
end
