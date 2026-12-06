provide *
provide-types *

include lists
include arrays

fun exit(code :: Number) -> Bot:
  prim-sys-exit(code, false)
end

fun exit-quiet(code :: Number) -> Bot:
  prim-sys-exit(code, true)
end

fun get-cli-args() -> List<String>:
  raw-array-to-list(prim-sys-get-cli-args())
end
