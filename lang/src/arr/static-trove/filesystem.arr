use static global

provide *
provide-types *

include lists
include arrays
import js-file("filesystem-lib") as _FS

type FileStat = {
  ctime :: Number,
  mtime :: Number,
  atime :: Number,
  size :: Number
}

fun read-file-string(path :: String) -> String:
  _FS.read-file(path)
end

fun write-file-string(path :: String, content :: String) -> Nothing:
  _FS.write-file(path, content)
end

fun append-file-string(path :: String, content :: String) -> Nothing:
  _FS.append-file(path, content)
end

fun stat(path :: String) -> FileStat:
  {ct; mt; at; sz} = _FS.stat-times(path)
  { ctime: ct, mtime: mt, atime: at, size: sz }
end

fun resolve(path :: String) -> String:
  _FS.path-resolve(path)
end

fun exists(path :: String) -> Boolean:
  _FS.exists(path)
end

fun is-file(path :: String) -> Boolean:
  _FS.is-file(path)
end

fun is-dir(path :: String) -> Boolean:
  _FS.is-dir(path)
end

fun list-files(path :: String) -> List<String>:
  raw-array-to-list(_FS.list-files(path))
end

fun join(path1 :: String, path2 :: String) -> String:
  _FS.path-join(path1, path2)
end

fun create-dir(path :: String) -> Nothing:
  _FS.create-dir(path)
end

fun basename(path :: String) -> String:
  _FS.path-basename(path, "")
end

fun dirname(path :: String) -> String:
  _FS.path-dirname(path)
end

fun extname(path :: String) -> String:
  _FS.path-extname(path)
end

fun relative(from-p :: String, to-p :: String) -> String:
  _FS.path-relative(from-p, to-p)
end

fun is-absolute(path :: String) -> Boolean:
  _FS.path-is-absolute(path)
end
