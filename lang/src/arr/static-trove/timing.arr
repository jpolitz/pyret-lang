provide *
provide-types *

fun _timing-now() -> Number:
  prim-time-now()
end

shadow time-now = _timing-now

fun time-only<T>(f :: ( -> T)) -> Number:
  start = prim-time-now()
  _ = f()
  stop = prim-time-now()
  stop - start
end

fun time-value<T>(f :: ( -> T)) -> {Number; T}:
  start = prim-time-now()
  ans = f()
  stop = prim-time-now()
  {stop - start; ans}
end
