use static global

provide *
provide-types *

include lists
import filelib as F

data File:
  | in-fd(inner-file :: F.FileHandle) with:
    method read-file(self) -> String: F.read-file(self.inner-file) end,
    method close-file(self) -> Nothing: F.close-input-file(self.inner-file) end,
    method full-path(self) -> String: F.real-path(F.file-handle-path(self.inner-file)) end
  | out-fd(inner-file :: F.FileHandle) with:
    method display(self, val :: Any) -> Nothing: F.display(self.inner-file, val) end,
    method close-file(self) -> Nothing: F.close-output-file(self.inner-file) end,
    method flush(self) -> Nothing: F.flush-output-file(self.inner-file) end,
    method full-path(self) -> String: F.real-path(F.file-handle-path(self.inner-file)) end
end

fun input-file(path :: String) -> File:
  in-fd(F.open-input-file(path))
end

fun output-file(path :: String, append :: Boolean) -> File:
  out-fd(F.open-output-file(path, append))
end

fun file-exists(path :: String) -> Boolean:
  F.exists(path)
end

fun file-times(path :: String) -> { mtime :: Number, atime :: Number, ctime :: Number }:
  f = input-file(path)
  ts = cases(File) f:
    | in-fd(h) => F.file-times(h)
    | out-fd(h) => F.file-times(h)
  end
  _ = f.close-file()
  ts
end

fun file-to-string(path :: String) -> String:
  F.file-to-string(path)
end

fun real-path(path :: String) -> String:
  F.real-path(path)
end

fun list-files(directory :: String) -> List<String>:
  F.list-files(directory)
end

fun is-file(path :: String) -> Boolean:
  F.is-file(path)
end

fun is-dir(path :: String) -> Boolean:
  F.is-dir(path)
end

fun create-dir(directory :: String) -> Boolean:
  F.create-dir(directory)
end
