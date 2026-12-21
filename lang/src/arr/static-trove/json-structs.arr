use static global

provide *
provide-types *

import lists as L
import string-dict as SD

fun json-format-num(n :: Number) -> String:
  if num-is-roughnum(n):
    s = num-to-string(n)
    if string-starts-with(s, "~"):
      string-substring(s, 1, string-length(s))
    else:
      s
    end
  else if num-is-integer(n):
    num-to-string(n)
  else:
    s = num-to-string(num-to-roughnum(n))
    if string-starts-with(s, "~"):
      string-substring(s, 1, string-length(s))
    else:
      s
    end
  end
end

data JSON:
  | j-obj(dict :: SD.StringDict<JSON>)
  | j-arr(l :: L.List<JSON>)
  | j-num(n :: Number)
  | j-str(s :: String)
  | j-bool(b :: Boolean)
  | j-null
sharing:
  method serialize(self) -> String:
    fun ser(j :: JSON) -> String:
      cases (JSON) j:
        | j-obj(dict) =>
          parts = dict.keys-list().map(
            lam(k :: String) -> String:
              string-append(string-append(to-repr(k), ": "), ser(dict.get-value(k)))
            end)
          string-append(string-append("{", parts.join-str(", ")), "}")
        | j-arr(l) =>
          string-append(string-append("[", l.map(ser).join-str(", ")), "]")
        | j-num(n) => json-format-num(n)
        | j-str(s) => to-repr(s)
        | j-bool(b) => if b: "true" else: "false" end
        | j-null => "null"
      end
    end
    ser(self)
  end,
  method native(self) -> Any:
    fun nat(j :: JSON) -> Any:
      cases (JSON) j:
        | j-obj(dict) =>
          L.fold(
            lam(acc :: SD.StringDict<Any>, k :: String) -> SD.StringDict<Any>:
              acc.set(k, nat(dict.get-value(k)))
            end,
            SD.make-string-dict(),
            dict.keys-list())
        | j-arr(l) => l.map(nat)
        | j-num(n) => n
        | j-str(s) => s
        | j-bool(b) => b
        | j-null => nothing
      end
    end
    nat(self)
  end
end
