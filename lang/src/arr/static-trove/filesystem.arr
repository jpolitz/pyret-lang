provide *
provide-types *

include lists
include arrays

type FileStat = {
  ctime :: Number,
  mtime :: Number,
  atime :: Number,
  size :: Number
}

fun read-file-string(path :: String) -> String:
  prim-fs-read-file(path)
end

fun write-file-string(path :: String, content :: String) -> Nothing:
  prim-fs-write-file(path, content)
end

fun append-file-string(path :: String, content :: String) -> Nothing:
  prim-fs-append-file(path, content)
end

fun stat(path :: String) -> FileStat:
  {ct; mt; at; sz} = prim-fs-stat-times(path)
  { ctime: ct, mtime: mt, atime: at, size: sz }
end

fun resolve(path :: String) -> String:
  prim-path-resolve(path)
end

fun exists(path :: String) -> Boolean:
  prim-fs-exists(path)
end

fun is-file(path :: String) -> Boolean:
  prim-fs-is-file(path)
end

fun is-dir(path :: String) -> Boolean:
  prim-fs-is-dir(path)
end

fun list-files(path :: String) -> List<String>:
  raw-array-to-list(prim-fs-list-files(path))
end

fun join(path1 :: String, path2 :: String) -> String:
  prim-path-join(path1, path2)
end

fun create-dir(path :: String) -> Nothing:
  prim-fs-create-dir(path)
end

fun basename(path :: String) -> String:
  prim-path-basename(path, "")
end

fun dirname(path :: String) -> String:
  prim-path-dirname(path)
end

fun extname(path :: String) -> String:
  prim-path-extname(path)
end

fun relative(from-p :: String, to-p :: String) -> String:
  prim-path-relative(from-p, to-p)
end

fun is-absolute(path :: String) -> Boolean:
  prim-path-is-absolute(path)
end
