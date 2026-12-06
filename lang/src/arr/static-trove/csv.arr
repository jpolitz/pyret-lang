provide *
provide-types *

include prelude
import data-source as DS
import string-dict as SD

type CSVOptions = {
  header-row :: Boolean,
  infer-content :: Boolean,
  orig-headers :: Option<RawArray<String>>
}

type TableLoader = {
  load :: (List<String>, List<DS.DataSourceLoaderOption<Any, Any>> -> {
    List<{String; (DS.CellContent<Any>, String, Number -> Any)}>;
    List<List<DS.CellContent<Any>>>;
    Option<List<String>>
  })
}

default-options :: CSVOptions = {
  header-row: true,
  infer-content: false,
  orig-headers: none
}

fun parse-csv-quoted(
  s :: String,
  n :: Number,
  idx :: Number,
  acc :: String
) -> {String; Number}:
  if idx >= n:
    raise("Error reading CSV: unterminated quoted field")
  else:
    ch = string-char-at(s, idx)
    if ch == "\"":
      if ((idx + 1) < n) and (string-char-at(s, idx + 1) == "\""):
        parse-csv-quoted(s, n, idx + 2, acc + "\"")
      else:
        {acc; idx + 1}
      end
    else:
      parse-csv-quoted(s, n, idx + 1, acc + ch)
    end
  end
end

fun parse-csv-unquoted(
  s :: String,
  n :: Number,
  idx :: Number,
  start :: Number
) -> {String; Number}:
  if idx >= n:
    {string-substring(s, start, idx); idx}
  else:
    ch = string-char-at(s, idx)
    if (ch == ",") or (ch == "\n") or (ch == "\r"):
      {string-substring(s, start, idx); idx}
    else:
      parse-csv-unquoted(s, n, idx + 1, start)
    end
  end
end

fun parse-csv-row(
  s :: String,
  n :: Number,
  idx :: Number,
  rev-cells :: List<String>
) -> {RawArray<String>; Number}:
  {cell; next-idx} = if (idx < n) and (string-char-at(s, idx) == "\""):
    {qval; after-q} = parse-csv-quoted(s, n, idx + 1, "")
    {qval; after-q}
  else:
    parse-csv-unquoted(s, n, idx, idx)
  end
  cells-now = link(cell, rev-cells)
  if next-idx >= n:
    {raw-array-from-list(cells-now.reverse()); next-idx}
  else:
    sep = string-char-at(s, next-idx)
    if sep == ",":
      parse-csv-row(s, n, next-idx + 1, cells-now)
    else if sep == "\r":
      after-nl = if ((next-idx + 1) < n) and (string-char-at(s, next-idx + 1) == "\n"):
        next-idx + 2
      else:
        next-idx + 1
      end
      {raw-array-from-list(cells-now.reverse()); after-nl}
    else if sep == "\n":
      {raw-array-from-list(cells-now.reverse()); next-idx + 1}
    else:
      parse-csv-row(s, n, next-idx + 1, cells-now)
    end
  end
end

fun parse-csv-rows(
  s :: String,
  n :: Number,
  idx :: Number,
  rev-rows :: List<RawArray<String>>
) -> List<RawArray<String>>:
  if idx >= n:
    rev-rows.reverse()
  else:
    {row-arr; next-idx} = parse-csv-row(s, n, idx, empty)
    parse-csv-rows(s, n, next-idx, link(row-arr, rev-rows))
  end
end

fun parse-string(str :: String, _opts :: {}) -> RawArray<RawArray<String>>:
  n = string-length(str)
  if n == 0:
    [raw-array:]
  else:
    rows-lst = parse-csv-rows(str, n, 0, empty)
    raw-array-from-list(rows-lst)
  end
end

fun top-level-bool-field(repr :: String, key :: String, fallback :: Boolean) -> Boolean:
  needle-true = key + ": true"
  needle-false = key + ": false"
  if string-contains(repr, needle-false):
    false
  else if string-contains(repr, needle-true):
    true
  else:
    fallback
  end
end

fun resolve-csv-opts(opts :: {}) -> {Boolean; Boolean}:
  repr = to-repr(opts)
  hr = if has-field(opts, "header-row"):
    top-level-bool-field(repr, "header-row", true)
  else:
    true
  end
  ic = if has-field(opts, "infer-content"):
    top-level-bool-field(repr, "infer-content", false)
  else:
    false
  end
  {hr; ic}
end

fun cell-from-str(val :: String, infer :: Boolean) -> DS.CellContent<Any>:
  if not(infer):
    DS.c-str(val)
  else:
    up = string-to-upper(val)
    if up == "TRUE":
      DS.c-bool(true)
    else if up == "FALSE":
      DS.c-bool(false)
    else:
      cases(Option<Number>) string-to-number(val):
        | some(num) => DS.c-num(num)
        | none => DS.c-str(val)
      end
    end
  end
end

fun build-loader(
  csv-rows :: List<List<String>>,
  infer :: Boolean,
  orig-hdrs :: Option<List<String>>
) -> TableLoader:
  contents :: List<List<DS.CellContent<Any>>> = for map(row :: List<String> from csv-rows):
    for map(v :: String from row):
      cell-from-str(v, infer)
    end
  end
  {
    load: lam(
      headers :: List<String>,
      sanis :: List<DS.DataSourceLoaderOption<Any, Any>>
    ) -> {
      List<{String; (DS.CellContent<Any>, String, Number -> Any)}>;
      List<List<DS.CellContent<Any>>>;
      Option<List<String>>
    }:
      _ = cases(Option<List<String>>) orig-hdrs:
        | none => nothing
        | some(actual-hdrs) =>
          if actual-hdrs.length() <> headers.length():
            raise("Header row length mismatch: expected " + headers.join-str(",") + " but got " + actual-hdrs.join-str(","))
          else:
            nothing
          end
      end
      sd = SD.make-mutable-string-dict()
      _ = for each(s :: DS.DataSourceLoaderOption<Any, Any> from sanis):
        cases(DS.DataSourceLoaderOption<Any, Any>) s:
          | sanitize-col(c, san) => sd.set-now(c, san)
        end
      end
      def-san :: (DS.CellContent<Any>, String, Number -> Any) = DS.id-sanitizer
      hdr-pairs = for map(h :: String from headers):
        san-fn = cases(Option<(DS.CellContent<Any>, String, Number -> Any)>) sd.get-now(h):
          | some(fn) => fn
          | none => def-san
        end
        {h; san-fn}
      end
      {hdr-pairs; contents; orig-hdrs}
    end
  }
end

fun csv-table-opt(csv :: RawArray<RawArray<String>>, opts :: {}) -> TableLoader:
  {_; infer} = resolve-csv-opts(opts)
  rows-lst = raw-array-to-list(csv).map(raw-array-to-list)
  build-loader(rows-lst, infer, none)
end

fun csv-table-options(csv :: RawArray<RawArray<String>>, opts :: {}) -> TableLoader:
  csv-table-opt(csv, opts)
end

fun csv-table(csv :: RawArray<RawArray<String>>) -> TableLoader:
  csv-table-opt(csv, default-options)
end

fun csv-table-str(csv :: String, opts :: {}) -> TableLoader:
  {hr; infer} = resolve-csv-opts(opts)
  rows-arr = parse-string(csv, {})
  rows-lst = raw-array-to-list(rows-arr).map(raw-array-to-list)
  if hr:
    cases(List<List<String>>) rows-lst:
      | empty => build-loader(empty, infer, none)
      | link(first-row, rest-rows) => build-loader(rest-rows, infer, some(first-row))
    end
  else:
    build-loader(rows-lst, infer, none)
  end
end

fun csv-table-file(path :: String, opts :: {}) -> TableLoader:
  if string-contains(path, "://"):
    raise("csv-table-file should be given the path to a file, not a url. Did you mean to use csv-table-url instead?")
  else if prim-fs-exists(path):
    contents = prim-fs-read-file(path)
    csv-table-str(contents, opts)
  else:
    raise("csv-table-file given path to a file that doesn't exist: " + path)
  end
end

fun csv-table-url(url :: String, opts :: {}) -> TableLoader:
  if not(string-contains(url, "://")):
    raise("csv-table-url should be given a url, including the part at the beginning with ://. Did you mean to use csv-table-file instead?")
  else:
    contents = prim-fs-read-file("__pyret_fetch_url__:" + url)
    csv-table-str(contents, opts)
  end
end
