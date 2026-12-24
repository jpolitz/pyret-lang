use static global

provide from _SS:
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
include lists
import s-exp-structs as _SS
include from _SS: *, type *, data * end

fun sexp-is-ws(ch :: String) -> Boolean:
  (ch == " ") or (ch == "\t") or (ch == "\n") or (ch == "\r")
end

fun sexp-skip-ws(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else:
    ch = string-char-at(s, idx)
    if sexp-is-ws(ch):
      sexp-skip-ws(s, idx + 1, len)
    else if ch == ";":
      fun skip-line(j :: Number) -> Number:
        if j >= len:
          j
        else if string-char-at(s, j) == "\n":
          sexp-skip-ws(s, j + 1, len)
        else:
          skip-line(j + 1)
        end
      end
      skip-line(idx + 1)
    else:
      idx
    end
  end
end

fun sexp-parse-string(s :: String, idx :: Number, len :: Number, acc :: String) -> {S-Exp; Number}:
  if idx >= len:
    raise("Invalid s-expression: unterminated string literal")
  else:
    ch = string-char-at(s, idx)
    if ch == "\"":
      {s-str(acc); idx + 1}
    else if ch == "\\":
      if (idx + 1) >= len:
        raise("Invalid s-expression: trailing backslash in string")
      else:
        esc = string-char-at(s, idx + 1)
        decoded =
          if esc == "n": "\n"
          else if esc == "t": "\t"
          else if esc == "r": "\r"
          else if esc == "\"": "\""
          else if esc == "\\": "\\"
          else: esc
          end
        sexp-parse-string(s, idx + 2, len, string-append(acc, decoded))
      end
    else:
      sexp-parse-string(s, idx + 1, len, string-append(acc, ch))
    end
  end
end

fun sexp-is-delim(ch :: String) -> Boolean:
  sexp-is-ws(ch) or (ch == "(") or (ch == ")") or (ch == "\"") or (ch == ";")
end

fun sexp-scan-atom(s :: String, idx :: Number, len :: Number) -> Number:
  if idx >= len:
    idx
  else if sexp-is-delim(string-char-at(s, idx)):
    idx
  else:
    sexp-scan-atom(s, idx + 1, len)
  end
end

fun sexp-parse-one(s :: String, startIdx :: Number, len :: Number) -> {S-Exp; Number}:
  idx = sexp-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Invalid s-expression: unexpected end of input")
  else:
    ch = string-char-at(s, idx)
    if ch == "(":
      sexp-parse-list(s, idx + 1, len, empty)
    else if ch == ")":
      raise("Invalid s-expression: unexpected ')'")
    else if ch == "'":
      raise("Invalid s-expression: 'quote' (') is not supported")
    else if ch == "\"":
      sexp-parse-string(s, idx + 1, len, "")
    else:
      endIdx = sexp-scan-atom(s, idx, len)
      tok = string-substring(s, idx, endIdx)
      if string-contains(tok, "'") or string-contains(tok, "\""):
        raise(string-append("Invalid s-expression token: ", tok))
      else if string-is-number(tok):
        {s-num(str-parse-num(tok)); endIdx}
      else:
        {s-sym(tok); endIdx}
      end
    end
  end
end

fun sexp-parse-list(s :: String, startIdx :: Number, len :: Number, revAcc :: List<S-Exp>) -> {S-Exp; Number}:
  idx = sexp-skip-ws(s, startIdx, len)
  if idx >= len:
    raise("Invalid s-expression: unclosed '('")
  else if string-char-at(s, idx) == ")":
    {s-list(revAcc.reverse()); idx + 1}
  else:
    res = sexp-parse-one(s, idx, len)
    sexp-parse-list(s, res.{1}, len, link(res.{0}, revAcc))
  end
end

fun read-s-exp(s :: String) -> S-Exp:
  len = string-length(s)
  res = sexp-parse-one(s, 0, len)
  rem = sexp-skip-ws(s, res.{1}, len)
  if rem < len:
    raise("Invalid s-expression: trailing characters")
  else:
    res.{0}
  end
end
