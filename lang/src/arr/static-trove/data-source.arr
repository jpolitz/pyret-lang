use static global

provide *
provide-types *

include prelude

data CellContent<A>:
  | c-empty
  | c-str(s :: String)
  | c-num(n :: Number)
  | c-bool(b :: Boolean)
  | c-custom(datum :: A)
end

type Sanitizer<A, B> = (CellContent<A>, String, Number -> B)

data DataSourceLoaderOption<A, B>:
  | sanitize-col(col :: String, sanitizer :: (CellContent<A>, String, Number -> B))
end

fun string-sanitizer(cell :: CellContent<Any>, _col :: String, _row :: Number) -> String:
  cases(CellContent<Any>) cell:
    | c-empty => ""
    | c-str(s) => s
    | c-num(n) => num-to-string(n)
    | c-bool(b) => torepr(b)
    | c-custom(d) => torepr(d)
  end
end

fun num-sanitizer(cell :: CellContent<Any>, col :: String, row :: Number) -> Number:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-num(n) => n
    | c-str(s) =>
      cases(Option<Number>) string-to-number(string-replace(s, ",", "")):
        | some(n) => n
        | none => raise([string: "Cannot sanitize the string \"", s, "\" at ", loc, " as a number"])
      end
    | c-bool(b) => if b: 1 else: 0 end
    | c-custom(d) => raise([string: "Cannot sanitize the datum ", torepr(d), " at ", loc, " as a number"])
    | c-empty => raise([string: "Cannot sanitize the empty cell at ", loc, " as a number"])
  end
end

fun strict-num-sanitizer(cell :: CellContent<Any>, col :: String, row :: Number) -> Number:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-num(n) => n
    | c-str(s) =>
      cases(Option<Number>) string-to-number(s):
        | some(n) => n
        | none => raise([string: "Cannot sanitize the string \"", s, "\" at ", loc, " as a number"])
      end
    | c-bool(b) => raise([string: "Cannot sanitize the boolean ", torepr(b), " at ", loc, " as a number in strict mode."])
    | c-custom(d) => raise([string: "Cannot sanitize the datum ", torepr(d), " at ", loc, " as a number"])
    | c-empty => raise([string: "Cannot sanitize the empty cell at ", loc, " as a number"])
  end
end

fun trim-ws(s :: String) -> String:
  fun is-ws(ch :: String) -> Boolean:
    (ch == " ") or (ch == "\t") or (ch == "\n") or (ch == "\r")
  end
  fun left-idx(i :: Number, n :: Number) -> Number:
    if (i < n) and is-ws(string-char-at(s, i)): left-idx(i + 1, n) else: i end
  end
  fun right-idx(i :: Number, lo :: Number) -> Number:
    if (i > lo) and is-ws(string-char-at(s, i - 1)): right-idx(i - 1, lo) else: i end
  end
  n = string-length(s)
  lo = left-idx(0, n)
  hi = right-idx(n, lo)
  string-substring(s, lo, hi)
end

fun bool-sanitizer(cell :: CellContent<Any>, col :: String, row :: Number) -> Boolean:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-bool(b) => b
    | c-str(s) =>
      low = string-tolower(trim-ws(s))
      if (low == "true") or (low == "yes") or (low == "1"):
        true
      else if (low == "false") or (low == "no") or (low == "0"):
        false
      else:
        raise([string: "Cannot sanitize the string \"", s, "\" at ", loc, " as a boolean"])
      end
    | c-num(n) =>
      if num-is-roughnum(n):
        if num-within-abs(0)(n, ~1):
          true
        else if num-within-abs(0)(n, ~0):
          false
        else:
          raise([string: "Cannot sanitize the number ", n, " at ", loc, " as a boolean"])
        end
      else:
        if n == 1:
          true
        else if n == 0:
          false
        else:
          raise([string: "Cannot sanitize the number ", n, " at ", loc, " as a boolean"])
        end
      end
    | c-custom(d) => raise([string: "Cannot sanitize the datum ", torepr(d), " at ", loc, " as a boolean"])
    | c-empty => raise([string: "Cannot sanitize the empty cell at ", loc, " as a boolean"])
  end
end

fun strict-bool-sanitizer(cell :: CellContent<Any>, col :: String, row :: Number) -> Boolean:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-bool(b) => b
    | c-str(s) =>
      low = string-tolower(trim-ws(s))
      if low == "true":
        true
      else if low == "false":
        false
      else:
        raise([string: "Cannot sanitize the string \"", s, "\" at ", loc, " as a boolean in strict mode."])
      end
    | else => raise([string: "Cannot sanitize cell at ", loc, " as a boolean in strict mode."])
  end
end

fun strings-only(cell :: CellContent<Any>, col :: String, row :: Number) -> String:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-str(s) => s
    | else => raise([string: "Cannot sanitize cell at ", loc, " as a string"])
  end
end

fun numbers-only(cell :: CellContent<Any>, col :: String, row :: Number) -> Number:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-num(n) => n
    | else => raise([string: "Cannot sanitize cell at ", loc, " as a number"])
  end
end

fun booleans-only(cell :: CellContent<Any>, col :: String, row :: Number) -> Boolean:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-bool(b) => b
    | else => raise([string: "Cannot sanitize cell at ", loc, " as a boolean"])
  end
end

fun empty-only(cell :: CellContent<Any>, col :: String, row :: Number) -> Option<Nothing>:
  loc = [string: "column ", col, ", row ", row]
  cases(CellContent<Any>) cell:
    | c-empty => none
    | else => raise([string: "Cannot sanitize non-empty cell at ", loc, " as empty"])
  end
end

fun id-sanitizer(cell :: CellContent<Any>, _col :: String, _row :: Number) -> Any:
  cases(CellContent<Any>) cell:
    | c-empty => nothing
    | c-str(s) => s
    | c-num(n) => n
    | c-bool(b) => b
    | c-custom(d) => d
  end
end

fun option-sanitizer<A, B>(
  san :: (CellContent<A>, String, Number -> B)
) -> (CellContent<A>, String, Number -> Option<B>):
  lam(cell :: CellContent<A>, col :: String, row :: Number) -> Option<B>:
    cases(CellContent<A>) cell:
      | c-empty => none
      | else => some(san(cell, col, row))
    end
  end
end
