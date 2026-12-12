provide *
provide-types *

fun input() -> String:
  prim-io-input()
end

fun prompt(msg :: String) -> String:
  prim-io-prompt(msg)
end
