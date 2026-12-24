use static global

provide:
  time-only,
  time-value
end
provide from _Glob:
  time-now
end

import global as _Glob

fun time-only<T>(f :: ( -> T)) -> Number:
  start = time-now()
  _ = f()
  stop = time-now()
  stop - start
end

fun time-value<T>(f :: ( -> T)) -> {Number; T}:
  start = time-now()
  ans = f()
  stop = time-now()
  {stop - start; ans}
end
