use static global

provide *
provide-types *

include prelude
import build-list from lists
import csv as CSV
import data-source as DS
import string-dict as SD
import valueskeleton as VS
import js-file("sheets-lib") as SL

type SheetLoader = {
  load :: (List<String>, List<DS.DataSourceLoaderOption<Any, Any>> -> {
    List<{String; (DS.CellContent<Any>, String, Number -> Any)}>;
    List<List<DS.CellContent<Any>>>;
    Option<List<String>>
  }),
  infer-content :: Boolean
}

type Spreadsheet = {
  sheet-names :: (-> List<String>),
  sheet-by-name :: (String, Boolean -> SheetLoader),
  sheet-by-index :: (Number, Boolean -> SheetLoader),
  delete-sheet-by-name :: (String -> Nothing),
  delete-sheet-by-index :: (Number -> Nothing),
  add-sheet :: (String -> SheetLoader),
  _output :: (-> VS.ValueSkeleton)
}

fun is-ws-char(ch :: String) -> Boolean:
  (ch == " ") or (ch == "\t") or (ch == "\n") or (ch == "\r")
end

fun trim-str(s :: String) -> String:
  n = string-length(s)
  fun left-i(i :: Number) -> Number:
    if (i < n) and is-ws-char(string-char-at(s, i)): left-i(i + 1) else: i end
  end
  fun right-i(j :: Number, lo :: Number) -> Number:
    if (j > lo) and is-ws-char(string-char-at(s, j - 1)): right-i(j - 1, lo) else: j end
  end
  lo = left-i(0)
  hi = right-i(n, lo)
  string-substring(s, lo, hi)
end

fun has-leading-zero-digits(s :: String) -> Boolean:
  n = string-length(s)
  if (n < 2) or (string-char-at(s, 0) <> "0"):
    false
  else:
    fun all-dig(i :: Number) -> Boolean:
      if i >= n:
        true
      else:
        cp = string-to-code-point(string-char-at(s, i))
        (cp >= 48) and (cp <= 57) and all-dig(i + 1)
      end
    end
    all-dig(1)
  end
end

fun sheet-cell-from-str(val :: String) -> DS.CellContent<Any>:
  if val == "":
    DS.c-empty
  else:
    trimmed = trim-str(val)
    up = string-toupper(trimmed)
    if up == "TRUE":
      DS.c-bool(true)
    else if up == "FALSE":
      DS.c-bool(false)
    else if has-leading-zero-digits(trimmed):
      DS.c-str(val)
    else:
      cases (Option<Number>) string-to-number(trimmed):
        | some(num) => DS.c-num(num)
        | none => DS.c-str(val)
      end
    end
  end
end

fun row-is-non-empty(row :: List<String>) -> Boolean:
  row.any(lam(cell :: String) -> Boolean: cell <> "" end)
end

fun row-bounds(row :: List<String>) -> {Number; Number}:
  fun loop(rem :: List<String>, idx :: Number, minC :: Number, maxC :: Number) -> {Number; Number}:
    cases (List<String>) rem:
      | empty => {minC; maxC}
      | link(hd, tl) =>
        if hd <> "":
          nextMin = if minC < 0: idx else: num-min(minC, idx) end
          loop(tl, idx + 1, nextMin, num-max(maxC, idx))
        else:
          loop(tl, idx + 1, minC, maxC)
        end
    end
  end
  loop(row, 0, -1, -1)
end

fun slice-and-pad-row(row :: List<String>, startCol :: Number, width :: Number) -> List<String>:
  arr = raw-array-from-list(row)
  len = raw-array-length(arr)
  build-list(
    lam(i :: Number) -> String:
      srcIdx = startCol + i
      if (srcIdx >= 0) and (srcIdx < len):
        raw-array-get(arr, srcIdx)
      else:
        ""
      end
    end,
    width)
end

fun infer-column-sanitizer(rows :: List<List<DS.CellContent<Any>>>, colIdx :: Number) -> (DS.CellContent<Any>, String, Number -> Any):
  fun scan(rem :: List<List<DS.CellContent<Any>>>, hasEmpty :: Boolean, nonEmpty :: Number, allNum :: Boolean, allBool :: Boolean) -> {Boolean; Number; Boolean; Boolean}:
    cases (List<List<DS.CellContent<Any>>>) rem:
      | empty => {hasEmpty; nonEmpty; allNum; allBool}
      | link(r, tl) =>
        cell = r.get(colIdx)
        cases (DS.CellContent<Any>) cell:
          | c-empty => scan(tl, true, nonEmpty, allNum, allBool)
          | c-num(_) => scan(tl, hasEmpty, nonEmpty + 1, allNum, false)
          | c-bool(_) => scan(tl, hasEmpty, nonEmpty + 1, false, allBool)
          | else => scan(tl, hasEmpty, nonEmpty + 1, false, false)
        end
    end
  end
  st = scan(rows, false, 0, true, true)
  baseSan :: (DS.CellContent<Any>, String, Number -> Any) =
    if st.{1} == 0:
      DS.empty-only
    else if st.{2}:
      DS.strict-num-sanitizer
    else if st.{3}:
      DS.bool-sanitizer
    else:
      DS.string-sanitizer
    end
  if st.{0} and (st.{1} > 0):
    DS.option-sanitizer(baseSan)
  else:
    baseSan
  end
end

fun make-csv-url-sheet-loader(fetchUrlThunk :: (-> String), skipHeaders :: Boolean) -> SheetLoader:
  {
    infer-content: true,
    load: lam(
      headers :: List<String>,
      sanis :: List<DS.DataSourceLoaderOption<Any, Any>>
    ) -> {
      List<{String; (DS.CellContent<Any>, String, Number -> Any)}>;
      List<List<DS.CellContent<Any>>>;
      Option<List<String>>
    }:
      url = fetchUrlThunk()
      csvText = SL.fetch-url(url)
      parsedArr = CSV.parse-string(csvText, {})
      allRows = raw-array-to-list(parsedArr).map(raw-array-to-list)
      nonEmptyRows = allRows.filter(row-is-non-empty)
      cases (List<List<String>>) nonEmptyRows:
        | empty => raise("Empty worksheets cannot be imported.")
        | link(firstRow, restRows) =>
          bounds = fold(
            lam(acc :: {Number; Number}, r :: List<String>) -> {Number; Number}:
              rb = row-bounds(r)
              if rb.{0} < 0:
                acc
              else if acc.{0} < 0:
                rb
              else:
                {num-min(acc.{0}, rb.{0}); num-max(acc.{1}, rb.{1})}
              end
            end,
            {-1; -1},
            nonEmptyRows)
          startCol = if bounds.{0} < 0: 0 else: bounds.{0} end
          endCol = if bounds.{1} < startCol: startCol else: bounds.{1} end
          sheetWidth = (endCol - startCol) + 1
          expectedLen = headers.length()
          if sheetWidth <> expectedLen:
            raise([string:
              "Loaded worksheet has ", sheetWidth,
              " columns, but ", expectedLen,
              " column names were given."])
          else:
            origHdrs =
              if skipHeaders:
                some(slice-and-pad-row(firstRow, startCol, sheetWidth))
              else:
                none
              end
            dataRowsRaw = if skipHeaders: restRows else: nonEmptyRows end
            contents :: List<List<DS.CellContent<Any>>> =
              for map(r :: List<String> from dataRowsRaw):
                trimmedRow = slice-and-pad-row(r, startCol, sheetWidth)
                trimmedRow.map(sheet-cell-from-str)
              end
            sd = SD.make-mutable-string-dict()
            _ = for each(s :: DS.DataSourceLoaderOption<Any, Any> from sanis):
              cases (DS.DataSourceLoaderOption<Any, Any>) s:
                | sanitize-col(c, san) => sd.set-now(c, san)
              end
            end
            hdrPairs = build-list(
              lam(colIdx :: Number) -> {String; (DS.CellContent<Any>, String, Number -> Any)}:
                h = headers.get(colIdx)
                sanFn = cases (Option<(DS.CellContent<Any>, String, Number -> Any)>) sd.get-now(h):
                  | some(fn) => fn
                  | none => infer-column-sanitizer(contents, colIdx)
                end
                {h; sanFn}
              end,
              expectedLen)
            {hdrPairs; contents; origHdrs}
          end
      end
    end
  }
end

fun make-public-spreadsheet(rawIdOrUrl :: String) -> Spreadsheet:
  {dispId; baseUrl} = SL.resolve-spreadsheet-base(rawIdOrUrl)
  var cachedTabs :: Option<List<{String; String}>> = none
  fun get-tabs() -> List<{String; String}>:
    cases (Option<List<{String; String}>>) cachedTabs:
      | some(tabs) => tabs
      | none =>
        html = SL.fetch-url([string: baseUrl, "/htmlview"])
        parsed = SL.parse-htmlview-tabs(html)
        tabs = if is-empty(parsed): [list: {"Sheet1"; "0"}] else: parsed end
        block:
          cachedTabs := some(tabs)
          tabs
        end
    end
  end
  {
    sheet-names: lam() -> List<String>:
      get-tabs().map(lam(p :: {String; String}) -> String: p.{0} end)
    end,
    sheet-by-name: lam(name :: String, skipHeaders :: Boolean) -> SheetLoader:
      make-csv-url-sheet-loader(
        lam() -> String:
          [string: baseUrl, "/gviz/tq?tqx=out:csv&sheet=", SL.encode-uri-component(name)]
        end,
        skipHeaders)
    end,
    sheet-by-index: lam(idx :: Number, skipHeaders :: Boolean) -> SheetLoader:
      if not(num-is-integer(idx)) or num-is-roughnum(idx) or (idx < 0):
        raise([string: "sheet-by-index: index must be a non-negative integer, got ", to-repr(idx)])
      else:
        make-csv-url-sheet-loader(
          lam() -> String:
            if idx == 0:
              [string: baseUrl, "/export?format=csv"]
            else:
              tabs = get-tabs()
              if idx >= tabs.length():
                raise([string:
                  "sheet-by-index: index ", idx,
                  " out of bounds for spreadsheet with ", tabs.length(), " sheets"])
              else:
                gid = tabs.get(idx).{1}
                [string: baseUrl, "/export?format=csv&gid=", SL.encode-uri-component(gid)]
              end
            end
          end,
          skipHeaders)
      end
    end,
    delete-sheet-by-name: lam(_name :: String) -> Nothing:
      raise("gdrive-sheets: delete-sheet-by-name requires Google authentication, which is not enabled in Static Pyret")
    end,
    delete-sheet-by-index: lam(_idx :: Number) -> Nothing:
      raise("gdrive-sheets: delete-sheet-by-index requires Google authentication, which is not enabled in Static Pyret")
    end,
    add-sheet: lam(_name :: String) -> SheetLoader:
      raise("gdrive-sheets: add-sheet requires Google authentication, which is not enabled in Static Pyret")
    end,
    _output: lam() -> VS.ValueSkeleton:
      VS.vs-constr("spreadsheet", [list: VS.vs-value(dispId)])
    end
  }
end

fun create-spreadsheet(_name :: String) -> Spreadsheet:
  raise("gdrive-sheets: create-spreadsheet requires Google authentication; use load-spreadsheet with a public spreadsheet ID or URL")
end

fun my-spreadsheet(_name :: String) -> Spreadsheet:
  raise("gdrive-sheets: my-spreadsheet requires Google Drive authentication; use load-spreadsheet with a public spreadsheet ID or URL")
end

fun load-spreadsheet(id :: String) -> Spreadsheet:
  make-public-spreadsheet(id)
end

fun open-sheet(ss :: Spreadsheet, name :: String, skip-headers :: Boolean) -> SheetLoader:
  ss.sheet-by-name(name, skip-headers)
end

fun open-sheet-by-index(ss :: Spreadsheet, idx :: Number, skip-headers :: Boolean) -> SheetLoader:
  ss.sheet-by-index(idx, skip-headers)
end
