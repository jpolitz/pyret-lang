provide *
provide-types *

fun normalize(p :: String) -> String:
  prim-path-normalize(p)
end

fun join(p1 :: String, p2 :: String) -> String:
  prim-path-join(p1, p2)
end

fun resolve(p :: String) -> String:
  prim-path-resolve(p)
end

fun relative(from-p :: String, to-p :: String) -> String:
  prim-path-relative(from-p, to-p)
end

fun dirname(p :: String) -> String:
  prim-path-dirname(p)
end

fun extname(p :: String) -> String:
  prim-path-extname(p)
end

fun basename(p :: String, ext :: String) -> String:
  prim-path-basename(p, ext)
end

fun is-absolute(p :: String) -> Boolean:
  prim-path-is-absolute(p)
end

path-sep :: String = prim-path-sep()
