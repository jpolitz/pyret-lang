use static global

provide *
provide-types *

include prelude
import data-source as DS
import string-dict as SD
import js-file("csv-lib") as CL
import js-file("filesystem-lib") as _FS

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

fun parse-string(str :: String, opts :: {}) -> RawArray<RawArray<String>>:
  CL.parse-string(str, opts)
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
            raise([string: "Header row length mismatch: expected ", headers.join-str(","), " but got ", actual-hdrs.join-str(",")])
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
  {_; infer; orig-arr-opt} = CL.read-options(opts)
  orig-lst-opt = cases(Option<RawArray<String>>) orig-arr-opt:
    | none => none
    | some(arr) => some(raw-array-to-list(arr))
  end
  rows-lst = raw-array-to-list(csv).map(raw-array-to-list)
  build-loader(rows-lst, infer, orig-lst-opt)
end

fun csv-table-options(csv :: RawArray<RawArray<String>>, opts :: {}) -> TableLoader:
  csv-table-opt(csv, opts)
end

fun csv-table(csv :: RawArray<RawArray<String>>) -> TableLoader:
  csv-table-opt(csv, default-options)
end

fun csv-table-str(csv :: String, opts :: {}) -> TableLoader:
  {hr; infer; orig-arr-opt} = CL.read-options(opts)
  rows-arr = CL.parse-string(csv, opts)
  rows-lst = raw-array-to-list(rows-arr).map(raw-array-to-list)
  if hr:
    cases(List<List<String>>) rows-lst:
      | empty => build-loader(empty, infer, none)
      | link(first-row, rest-rows) =>
        hdrs = cases(Option<RawArray<String>>) orig-arr-opt:
          | some(arr) => some(raw-array-to-list(arr))
          | none => some(first-row)
        end
        build-loader(rest-rows, infer, hdrs)
    end
  else:
    orig-lst-opt = cases(Option<RawArray<String>>) orig-arr-opt:
      | none => none
      | some(arr) => some(raw-array-to-list(arr))
    end
    build-loader(rows-lst, infer, orig-lst-opt)
  end
end

fun csv-table-file(path :: String, opts :: {}) -> TableLoader:
  if string-contains(path, "://"):
    raise("csv-table-file should be given the path to a file, not a url. Did you mean to use csv-table-url instead?")
  else if _FS.exists(path):
    contents = _FS.read-file(path)
    csv-table-str(contents, opts)
  else:
    raise([string: "csv-table-file given path to a file that doesn't exist: ", path])
  end
end

fun csv-table-url(url :: String, opts :: {}) -> TableLoader:
  if not(string-contains(url, "://")):
    raise("csv-table-url should be given a url, including the part at the beginning with ://. Did you mean to use csv-table-file instead?")
  else:
    contents = CL.fetch-url(url)
    csv-table-str(contents, opts)
  end
end
