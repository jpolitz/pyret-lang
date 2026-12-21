use static global

provide from _JS:
  *,
  type *,
  data *
end
provide:
  *,
  type *,
  data *
end

include builtin-prims
import lists as L
import arrays as A
import string-dict as SD
import json-structs as _JS
import js-file("json-lib") as _JLib
include from _JS: *, type *, data * end

fun json-is-ws(ch :: String) -> Boolean:
  (ch == " ") or (ch == "\t") or (ch == "\n") or (ch == "\r")
end

fun json-skip-ws(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else if json-is-ws(string-char-at(s, idx)):
    json-skip-ws(s, idx + 1, len)
  else:
    idx
  end
end

fun json-hex-digit(ch :: String) -> Number:
  cp = string-to-code-point(ch)
  if (cp >= 48) and (cp <= 57):
    cp - 48
  else if (cp >= 65) and (cp <= 70):
    (cp - 65) + 10
  else if (cp >= 97) and (cp <= 102):
    (cp - 97) + 10
  else:
    raise(string-append("Invalid hex digit in JSON \\u escape: ", ch))
  end
end

fun json-parse-str-raw(s :: String, idx :: Number, len :: Number, acc :: String) -> {String; Number}:
  if idx >= len:
    raise("Invalid JSON: unterminated string")
  else:
    ch = string-char-at(s, idx)
    if ch == "\"":
      {acc; idx + 1}
    else if ch == "\\":
      if (idx + 1) >= len:
        raise("Invalid JSON: incomplete escape sequence")
      else:
        esc = string-char-at(s, idx + 1)
        if esc == "u":
          if (idx + 6) > len:
            raise("Invalid JSON: incomplete \\u escape")
          else:
            d0 = json-hex-digit(string-char-at(s, idx + 2))
            d1 = json-hex-digit(string-char-at(s, idx + 3))
            d2 = json-hex-digit(string-char-at(s, idx + 4))
            d3 = json-hex-digit(string-char-at(s, idx + 5))
            code = (((((d0 * 16) + d1) * 16) + d2) * 16) + d3
            json-parse-str-raw(s, idx + 6, len, string-append(acc, string-from-code-point(code)))
          end
        else:
          decoded =
            if esc == "\"": "\""
            else if esc == "\\": "\\"
            else if esc == "/": "/"
            else if esc == "b": string-from-code-point(8)
            else if esc == "f": string-from-code-point(12)
            else if esc == "n": "\n"
            else if esc == "r": "\r"
            else if esc == "t": "\t"
            else: raise(string-append("Invalid JSON escape: \\", esc))
            end
          json-parse-str-raw(s, idx + 2, len, string-append(acc, decoded))
        end
      end
    else:
      json-parse-str-raw(s, idx + 1, len, string-append(acc, ch))
    end
  end
end

fun json-is-num-char(ch :: String) -> Boolean:
  cp = string-to-code-point(ch)
  ((cp >= 48) and (cp <= 57)) or (ch == "-") or (ch == "+") or (ch == ".") or (ch == "e") or (ch == "E")
end

fun json-scan-num(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else if json-is-num-char(string-char-at(s, idx)):
    json-scan-num(s, idx + 1, len)
  else:
    idx
  end
end

fun json-parse-val(s :: String, startIdx :: Number, len :: Number) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Invalid JSON: unexpected end of input")
  else:
    ch = string-char-at(s, idx)
    if ch == "\"":
      sr = json-parse-str-raw(s, idx + 1, len, "")
      {j-str(sr.{0}); sr.{1}}
    else if ch == "[":
      idx2 = json-skip-ws(s, idx + 1, len)
      if (idx2 < len) and (string-char-at(s, idx2) == "]"):
        {j-arr(L.empty); idx2 + 1}
      else:
        json-parse-arr-rest(s, idx2, len, L.empty)
      end
    else if ch == "{":
      idx2 = json-skip-ws(s, idx + 1, len)
      if (idx2 < len) and (string-char-at(s, idx2) == "}"):
        {j-obj(SD.make-string-dict()); idx2 + 1}
      else:
        json-parse-obj-rest(s, idx2, len, SD.make-string-dict())
      end
    else if ((idx + 4) <= len) and (string-substring(s, idx, idx + 4) == "true"):
      {j-bool(true); idx + 4}
    else if ((idx + 5) <= len) and (string-substring(s, idx, idx + 5) == "false"):
      {j-bool(false); idx + 5}
    else if ((idx + 4) <= len) and (string-substring(s, idx, idx + 4) == "null"):
      {j-null; idx + 4}
    else:
      endIdx = json-scan-num(s, idx, len)
      if endIdx == idx:
        raise(string-append("Invalid JSON syntax near: ", string-substring(s, idx, num-min(len, idx + 10))))
      else:
        tok = string-substring(s, idx, endIdx)
        if string-contains(tok, "/"):
          raise(string-append("Invalid JSON number: ", tok))
        else if string-is-number(tok):
          {j-num(str-parse-num(tok)); endIdx}
        else:
          raise(string-append("Invalid JSON number: ", tok))
        end
      end
    end
  end
end

fun json-parse-arr-rest(s :: String, idx :: Number, len :: Number, revAcc :: L.List<JSON>) -> {JSON; Number}:
  vr = json-parse-val(s, idx, len)
  afterVal = json-skip-ws(s, vr.{1}, len)
  if afterVal >= len:
    raise("Invalid JSON: unclosed '['")
  else:
    sep = string-char-at(s, afterVal)
    nextAcc = L.link(vr.{0}, revAcc)
    if sep == "]":
      {j-arr(nextAcc.reverse()); afterVal + 1}
    else if sep == ",":
      json-parse-arr-rest(s, afterVal + 1, len, nextAcc)
    else:
      raise("Invalid JSON: expected ',' or ']' in array")
    end
  end
end

fun json-parse-obj-rest(s :: String, startIdx :: Number, len :: Number, acc :: SD.StringDict<JSON>) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if (idx >= len) or (string-char-at(s, idx) <> "\""):
    raise("Invalid JSON: object key must be a string")
  else:
    kr = json-parse-str-raw(s, idx + 1, len, "")
    colonIdx = json-skip-ws(s, kr.{1}, len)
    if (colonIdx >= len) or (string-char-at(s, colonIdx) <> ":"):
      raise("Invalid JSON: expected ':' after object key")
    else:
      vr = json-parse-val(s, colonIdx + 1, len)
      nextDict = acc.set(kr.{0}, vr.{0})
      afterVal = json-skip-ws(s, vr.{1}, len)
      if afterVal >= len:
        raise("Invalid JSON: unclosed '{'")
      else:
        sep = string-char-at(s, afterVal)
        if sep == "}":
          {j-obj(nextDict); afterVal + 1}
        else if sep == ",":
          json-parse-obj-rest(s, afterVal + 1, len, nextDict)
        else:
          raise("Invalid JSON: expected ',' or '}' in object")
        end
      end
    end
  end
end

fun read-json(s :: String) -> JSON:
  len = string-length(s)
  vr = json-parse-val(s, 0, len)
  rem = json-skip-ws(s, vr.{1}, len)
  if rem < len:
    raise("Invalid JSON: trailing characters")
  else:
    vr.{0}
  end
end

fun tojson(v :: Any) -> JSON:
  _JLib.tojson(v)
end

to-json = tojson
