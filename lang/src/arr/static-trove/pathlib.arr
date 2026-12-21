use static global

provide *
provide-types *

import js-file("filesystem-lib") as _FS

fun normalize(p :: String) -> String:
  _FS.path-normalize(p)
end

fun join(p1 :: String, p2 :: String) -> String:
  _FS.path-join(p1, p2)
end

fun resolve(p :: String) -> String:
  _FS.path-resolve(p)
end

fun relative(from-p :: String, to-p :: String) -> String:
  _FS.path-relative(from-p, to-p)
end

fun dirname(p :: String) -> String:
  _FS.path-dirname(p)
end

fun extname(p :: String) -> String:
  _FS.path-extname(p)
end

fun basename(p :: String, ext :: String) -> String:
  _FS.path-basename(p, ext)
end

fun is-absolute(p :: String) -> Boolean:
  _FS.path-is-absolute(p)
end

path-sep :: String = _FS.path-sep()
