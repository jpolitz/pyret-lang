provide:
  time-only,
  time-value
end
provide from _Prel:
  time-now
end

import prelude as _Prel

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
