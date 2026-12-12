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

import lists as L
import arrays as A
import string-dict as SD
import json-structs as _JS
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
    raise("Invalid hex digit in JSON \\u escape: " + ch)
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
            json-parse-str-raw(s, idx + 6, len, acc + string-from-code-point(code))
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
            else: raise("Invalid JSON escape: \\" + esc)
            end
          json-parse-str-raw(s, idx + 2, len, acc + decoded)
        end
      end
    else:
      json-parse-str-raw(s, idx + 1, len, acc + ch)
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
        raise("Invalid JSON syntax near: " + string-substring(s, idx, num-min(len, idx + 10)))
      else:
        tok = string-substring(s, idx, endIdx)
        if string-contains(tok, "/"):
          raise("Invalid JSON number: " + tok)
        else if string-is-number(tok):
          {j-num(str-parse-num(tok)); endIdx}
        else:
          raise("Invalid JSON number: " + tok)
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

fun repr-starts-at(s :: String, idx :: Number, len :: Number, pfx :: String) -> Boolean:
  plen = string-length(pfx)
  if (idx + plen) > len:
    false
  else:
    string-substring(s, idx, idx + plen) == pfx
  end
end

fun repr-is-num-char(ch :: String) -> Boolean:
  json-is-num-char(ch) or (ch == "~") or (ch == "/")
end

fun repr-scan-num(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else if repr-is-num-char(string-char-at(s, idx)):
    repr-scan-num(s, idx + 1, len)
  else:
    idx
  end
end

fun repr-scan-ident(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else:
    ch = string-char-at(s, idx)
    if (ch == ":") or (ch == ",") or (ch == "}") or (ch == ")") or (ch == "]") or (ch == ";") or json-is-ws(ch):
      idx
    else:
      repr-scan-ident(s, idx + 1, len)
    end
  end
end

fun repr-expect-char(s :: String, idx :: Number, len :: Number, expected :: String) -> Number:
  i = json-skip-ws(s, idx, len)
  if (i < len) and (string-char-at(s, i) == expected):
    i + 1
  else:
    raise("Cannot convert value to JSON")
  end
end

fun repr-parse-val(s :: String, startIdx :: Number, len :: Number) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Cannot convert value to JSON")
  else:
    ch = string-char-at(s, idx)
    if ch == "\"":
      sr = json-parse-str-raw(s, idx + 1, len, "")
      {j-str(sr.{0}); sr.{1}}
    else if repr-starts-at(s, idx, len, "nothing") or repr-starts-at(s, idx, len, "j-null"):
      plen = if repr-starts-at(s, idx, len, "nothing"): 7 else: 6 end
      {j-null; idx + plen}
    else if repr-starts-at(s, idx, len, "true"):
      {j-bool(true); idx + 4}
    else if repr-starts-at(s, idx, len, "false"):
      {j-bool(false); idx + 5}
    else if repr-starts-at(s, idx, len, "empty"):
      {j-arr(L.empty); idx + 5}
    else if repr-starts-at(s, idx, len, "link("):
      hr = repr-parse-val(s, idx + 5, len)
      afterComma = repr-expect-char(s, hr.{1}, len, ",")
      tr = repr-parse-val(s, afterComma, len)
      afterClose = repr-expect-char(s, tr.{1}, len, ")")
      cases(JSON) tr.{0}:
        | j-arr(items) => {j-arr(L.link(hr.{0}, items)); afterClose}
        | else => raise("Cannot convert non-list link to JSON")
      end
    else if repr-starts-at(s, idx, len, "[list:"):
      repr-parse-raw-arr(s, idx + 6, len, L.empty)
    else if repr-starts-at(s, idx, len, "[raw-array:"):
      repr-parse-raw-arr(s, idx + 11, len, L.empty)
    else if repr-starts-at(s, idx, len, "[array:"):
      repr-parse-raw-arr(s, idx + 7, len, L.empty)
    else if repr-starts-at(s, idx, len, "[string-dict:"):
      repr-parse-sd-collection(s, idx + 13, len, SD.make-string-dict())
    else if repr-starts-at(s, idx, len, "[mutable-string-dict:"):
      repr-parse-sd-collection(s, idx + 21, len, SD.make-string-dict())
    else if repr-starts-at(s, idx, len, "array-arr("):
      inner = repr-parse-val(s, idx + 10, len)
      afterClose = repr-expect-char(s, inner.{1}, len, ")")
      {inner.{0}; afterClose}
    else if repr-starts-at(s, idx, len, "string-dict-impl("):
      dr = repr-parse-dict-entries(s, idx + 17, len, SD.make-string-dict())
      afterClose = repr-expect-char(s, dr.{1}, len, ")")
      {j-obj(dr.{0}); afterClose}
    else if repr-starts-at(s, idx, len, "mutable-string-dict-impl(mut-cell("):
      inner = repr-parse-val(s, idx + 34, len)
      afterCell = repr-expect-char(s, inner.{1}, len, ")")
      afterComma = repr-expect-char(s, afterCell, len, ",")
      flagEnd = repr-scan-ident(s, json-skip-ws(s, afterComma, len), len)
      afterOuter = repr-expect-char(s, flagEnd, len, ")")
      {inner.{0}; afterOuter}
    else if repr-starts-at(s, idx, len, "j-num(") or repr-starts-at(s, idx, len, "j-str(") or repr-starts-at(s, idx, len, "j-arr("):
      inner = repr-parse-val(s, idx + 6, len)
      afterClose = repr-expect-char(s, inner.{1}, len, ")")
      {inner.{0}; afterClose}
    else if repr-starts-at(s, idx, len, "j-bool("):
      inner = repr-parse-val(s, idx + 7, len)
      afterClose = repr-expect-char(s, inner.{1}, len, ")")
      {inner.{0}; afterClose}
    else if repr-starts-at(s, idx, len, "j-obj("):
      inner = repr-parse-val(s, idx + 6, len)
      afterClose = repr-expect-char(s, inner.{1}, len, ")")
      {inner.{0}; afterClose}
    else if ch == "{":
      repr-parse-rec(s, idx + 1, len, SD.make-string-dict())
    else if repr-is-num-char(ch):
      endNum = repr-scan-num(s, idx, len)
      numStr = string-substring(s, idx, endNum)
      if string-is-number(numStr):
        {j-num(str-parse-num(numStr)); endNum}
      else:
        raise("Cannot convert value to JSON: " + numStr)
      end
    else:
      raise("Cannot convert value to JSON: " + s)
    end
  end
end

fun repr-parse-raw-arr(s :: String, startIdx :: Number, len :: Number, revAcc :: L.List<JSON>) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Cannot convert value to JSON")
  else if string-char-at(s, idx) == "]":
    {j-arr(revAcc.reverse()); idx + 1}
  else:
    er = repr-parse-val(s, idx, len)
    nextIdx = json-skip-ws(s, er.{1}, len)
    nextAcc = L.link(er.{0}, revAcc)
    if (nextIdx < len) and (string-char-at(s, nextIdx) == ","):
      repr-parse-raw-arr(s, nextIdx + 1, len, nextAcc)
    else if (nextIdx < len) and (string-char-at(s, nextIdx) == "]"):
      {j-arr(nextAcc.reverse()); nextIdx + 1}
    else:
      raise("Cannot convert value to JSON")
    end
  end
end

fun repr-parse-sd-collection(
  s :: String,
  startIdx :: Number,
  len :: Number,
  acc :: SD.StringDict<JSON>
) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Cannot convert dict to JSON")
  else if string-char-at(s, idx) == "]":
    {j-obj(acc); idx + 1}
  else if string-char-at(s, idx) == "{":
    iq = json-skip-ws(s, idx + 1, len)
    if (iq >= len) or (string-char-at(s, iq) <> "\""):
      raise("Cannot convert dict key to JSON")
    else:
      kr = json-parse-str-raw(s, iq + 1, len, "")
      isemi = repr-expect-char(s, kr.{1}, len, ";")
      vr = repr-parse-val(s, isemi, len)
      irbrace = repr-expect-char(s, vr.{1}, len, "}")
      nextDict = acc.set(kr.{0}, vr.{0})
      nextIdx = json-skip-ws(s, irbrace, len)
      if (nextIdx < len) and (string-char-at(s, nextIdx) == ","):
        repr-parse-sd-collection(s, nextIdx + 1, len, nextDict)
      else if (nextIdx < len) and (string-char-at(s, nextIdx) == "]"):
        {j-obj(nextDict); nextIdx + 1}
      else:
        raise("Cannot convert dict to JSON")
      end
    end
  else if string-char-at(s, idx) == "\"":
    kr = json-parse-str-raw(s, idx + 1, len, "")
    icomma = repr-expect-char(s, kr.{1}, len, ",")
    vr = repr-parse-val(s, icomma, len)
    nextDict = acc.set(kr.{0}, vr.{0})
    nextIdx = json-skip-ws(s, vr.{1}, len)
    if (nextIdx < len) and (string-char-at(s, nextIdx) == ","):
      repr-parse-sd-collection(s, nextIdx + 1, len, nextDict)
    else if (nextIdx < len) and (string-char-at(s, nextIdx) == "]"):
      {j-obj(nextDict); nextIdx + 1}
    else:
      raise("Cannot convert dict to JSON")
    end
  else:
    raise("Cannot convert dict to JSON")
  end
end

fun repr-parse-dict-entries(
  s :: String,
  startIdx :: Number,
  len :: Number,
  acc :: SD.StringDict<JSON>
) -> {SD.StringDict<JSON>; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if repr-starts-at(s, idx, len, "empty"):
    {acc; idx + 5}
  else if repr-starts-at(s, idx, len, "link("):
    ibrace = repr-expect-char(s, idx + 5, len, "{")
    iq = json-skip-ws(s, ibrace, len)
    if (iq >= len) or (string-char-at(s, iq) <> "\""):
      raise("Cannot convert dict key to JSON")
    else:
      kr = json-parse-str-raw(s, iq + 1, len, "")
      isemi = repr-expect-char(s, kr.{1}, len, ";")
      vr = repr-parse-val(s, isemi, len)
      irbrace = repr-expect-char(s, vr.{1}, len, "}")
      icomma = repr-expect-char(s, irbrace, len, ",")
      rest = repr-parse-dict-entries(s, icomma, len, acc.set(kr.{0}, vr.{0}))
      irp = repr-expect-char(s, rest.{1}, len, ")")
      {rest.{0}; irp}
    end
  else:
    raise("Cannot convert dict to JSON")
  end
end

fun repr-parse-rec(
  s :: String,
  startIdx :: Number,
  len :: Number,
  acc :: SD.StringDict<JSON>
) -> {JSON; Number}:
  idx = json-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Cannot convert record to JSON")
  else if string-char-at(s, idx) == "}":
    {j-obj(acc); idx + 1}
  else:
    keyEnd = repr-scan-ident(s, idx, len)
    k = string-substring(s, idx, keyEnd)
    icolon = repr-expect-char(s, keyEnd, len, ":")
    vr = repr-parse-val(s, icolon, len)
    nextDict = acc.set(k, vr.{0})
    afterVal = json-skip-ws(s, vr.{1}, len)
    if (afterVal < len) and (string-char-at(s, afterVal) == ","):
      repr-parse-rec(s, afterVal + 1, len, nextDict)
    else if (afterVal < len) and (string-char-at(s, afterVal) == "}"):
      {j-obj(nextDict); afterVal + 1}
    else:
      raise("Cannot convert record to JSON")
    end
  end
end

fun tojson(v :: Any) -> JSON:
  if is-nothing(v):
    j-null
  else if is-boolean(v):
    j-bool(v == true)
  else if is-number(v):
    j-num(str-parse-num(to-string(v)))
  else if is-string(v):
    j-str(to-string(v))
  else:
    r = to-repr(v)
    pr = repr-parse-val(r, 0, string-length(r))
    pr.{0}
  end
end

to-json = tojson
