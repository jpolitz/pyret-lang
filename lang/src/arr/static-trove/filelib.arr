use static global

provide *
provide-types *

include lists
include arrays
import js-file("filesystem-lib") as _FS

data FileHandle:
  | fd-in(path :: String, ref closed :: Boolean)
  | fd-out(path :: String, ref closed :: Boolean)
end

fun open-input-file(filename :: String) -> FileHandle:
  if not(_FS.exists(filename)):
    raise(string-append(string-append("ENOENT: no such file or directory, open '", filename), "'"))
  else:
    fd-in(filename, false)
  end
end

fun open-output-file(filename :: String, append :: Boolean) -> FileHandle:
  _ = if not(append):
    _FS.write-file(filename, "")
  else if not(_FS.exists(filename)):
    _FS.write-file(filename, "")
  else:
    nothing
  end
  fd-out(filename, false)
end

fun read-file(f :: FileHandle) -> String:
  cases(FileHandle) f:
    | fd-in(p, ref is-closed) =>
      if is-closed:
        raise("Attempting to read an already-closed file")
      else:
        _FS.read-file(p)
      end
    | fd-out(_, ref _) =>
      raise("Expected input file in read-file, but got output file")
  end
end

fun file-to-string(path :: String) -> String:
  _FS.read-file(path)
end

fun display(f :: FileHandle, val :: Any) -> Nothing:
  cases(FileHandle) f:
    | fd-out(p, ref is-closed) =>
      if is-closed:
        raise("Attempting to write to an already-closed file")
      else:
        _FS.append-file(p, to-string(val))
      end
    | fd-in(_, ref _) =>
      raise("Expected output file in display, but got input file")
  end
end

fun flush-output-file(f :: FileHandle) -> Nothing:
  cases(FileHandle) f:
    | fd-out(_, ref is-closed) =>
      if is-closed:
        raise("Attempting to flush an already-closed file")
      else:
        nothing
      end
    | fd-in(_, ref _) =>
      raise("Expected output file in flush-output-file, but got input file")
  end
end

fun close-input-file(f :: FileHandle) -> Nothing:
  cases(FileHandle) f:
    | fd-in(_, ref is-closed) =>
      if is-closed:
        raise("Attempting to close an already-closed file")
      else:
        _ = f!{ closed: true }
        nothing
      end
    | fd-out(_, ref _) =>
      raise("Expected input file in close-input-file")
  end
end

fun close-output-file(f :: FileHandle) -> Nothing:
  cases(FileHandle) f:
    | fd-out(_, ref is-closed) =>
      if is-closed:
        raise("Attempting to close an already-closed file")
      else:
        _ = f!{ closed: true }
        nothing
      end
    | fd-in(_, ref _) =>
      raise("Expected output file in close-output-file")
  end
end

fun file-handle-path(f :: FileHandle) -> String:
  cases(FileHandle) f:
    | fd-in(p, ref _) => p
    | fd-out(p, ref _) => p
  end
end

fun file-times(f :: FileHandle) -> { mtime :: Number, atime :: Number, ctime :: Number }:
  p = file-handle-path(f)
  {ct; mt; at; _} = _FS.stat-times(p)
  { mtime: mt, atime: at, ctime: ct }
end

fun real-path(path :: String) -> String:
  _FS.real-path(path)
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

fun create-dir(directory :: String) -> Boolean:
  _ = _FS.create-dir(directory)
  true
end

fun list-files(directory :: String) -> List<String>:
  raw-array-to-list(_FS.list-files(directory))
end
