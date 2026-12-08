provide *
provide-types *

include prelude
import csv as CSV
import data-source as DS
import string-dict as SD
import valueskeleton as VS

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

fun hex-digit(n :: Number) -> String:
  string-char-at("0123456789ABCDEF", num-modulo(n, 16))
end

fun pct-byte(b :: Number) -> String:
  "%" + hex-digit(num-floor(b / 16)) + hex-digit(num-modulo(b, 16))
end

fun is-uri-unreserved(cp :: Number) -> Boolean:
  ((cp >= 65) and (cp <= 90)) or
  ((cp >= 97) and (cp <= 122)) or
  ((cp >= 48) and (cp <= 57)) or
  (cp == 45) or (cp == 95) or (cp == 46) or (cp == 126)
end

fun encode-cp-utf8(cp :: Number) -> String:
  if is-uri-unreserved(cp):
    string-from-code-point(cp)
  else if cp <= 127:
    pct-byte(cp)
  else if cp <= 2047:
    b1 = 192 + num-floor(cp / 64)
    b2 = 128 + num-modulo(cp, 64)
    pct-byte(b1) + pct-byte(b2)
  else if cp <= 65535:
    b1 = 224 + num-floor(cp / 4096)
    rem = num-modulo(cp, 4096)
    b2 = 128 + num-floor(rem / 64)
    b3 = 128 + num-modulo(rem, 64)
    pct-byte(b1) + pct-byte(b2) + pct-byte(b3)
  else:
    b1 = 240 + num-floor(cp / 262144)
    rem1 = num-modulo(cp, 262144)
    b2 = 128 + num-floor(rem1 / 4096)
    rem2 = num-modulo(rem1, 4096)
    b3 = 128 + num-floor(rem2 / 64)
    b4 = 128 + num-modulo(rem2, 64)
    pct-byte(b1) + pct-byte(b2) + pct-byte(b3) + pct-byte(b4)
  end
end

fun encode-uri-component(s :: String) -> String:
  cps = string-to-code-points(s)
  cps.map(encode-cp-utf8).join-str("")
end

fun resolve-spreadsheet-base(raw :: String) -> {String; String}:
  s = trim-str(raw)
  if s == "":
    raise("load-spreadsheet: expected a non-empty spreadsheet ID or URL")
  else:
    marker = "/spreadsheets/d/"
    mIdx = string-index-of(s, marker)
    if mIdx >= 0:
      after = string-substring(s, mIdx + string-length(marker), string-length(s))
      n = string-length(after)
      fun end-id(i :: Number) -> Number:
        if i >= n:
          n
        else:
          ch = string-char-at(after, i)
          if (ch == "/") or (ch == "?") or (ch == "#"):
            i
          else:
            end-id(i + 1)
          end
        end
      end
       extracted = string-substring(after, 0, end-id(0))
      if extracted == "":
        raise("load-spreadsheet: could not extract spreadsheet ID from URL: " + s)
      else:
        {extracted; "https://docs.google.com/spreadsheets/d/" + extracted}
      end
    else if string-starts-with(s, "http://") or string-starts-with(s, "https://"):
      clean = if string-ends-with(s, "/"): string-substring(s, 0, string-length(s) - 1) else: s end
      {clean; clean}
    else if string-contains(s, "/") or string-contains(s, " "):
      raise("load-spreadsheet: invalid Google Spreadsheet ID: " + s)
    else:
      {s; "https://docs.google.com/spreadsheets/d/" + s}
    end
  end
end

fun parse-hex4(s :: String) -> Number:
  fun hex-val(ch :: String) -> Number:
    idx = string-index-of("0123456789abcdef", string-tolower(ch))
    if idx < 0: 0 else: idx end
  end
  (((hex-val(string-char-at(s, 0)) * 4096) +
    (hex-val(string-char-at(s, 1)) * 256)) +
   (hex-val(string-char-at(s, 2)) * 16)) +
  hex-val(string-char-at(s, 3))
end

fun parse-js-quoted(html :: String, startIdx :: Number, quoteCh :: String) -> {String; Number}:
  n = string-length(html)
  fun loop(i :: Number, acc :: List<String>) -> {String; Number}:
    if i >= n:
      {acc.reverse().join-str(""); n}
    else:
      ch = string-char-at(html, i)
      if ch == quoteCh:
        {acc.reverse().join-str(""); i + 1}
      else if (ch == "\\") and ((i + 1) < n):
        esc = string-char-at(html, i + 1)
        if (esc == "u") and ((i + 6) <= n):
          cp = parse-hex4(string-substring(html, i + 2, i + 6))
          loop(i + 6, link(string-from-code-point(cp), acc))
        else if esc == "n":
          loop(i + 2, link("\n", acc))
        else if esc == "r":
          loop(i + 2, link("\r", acc))
        else if esc == "t":
          loop(i + 2, link("\t", acc))
        else:
          loop(i + 2, link(esc, acc))
        end
      else:
        loop(i + 1, link(ch, acc))
      end
    end
  end
  loop(startIdx, empty)
end

fun parse-htmlview-tabs(html :: String) -> List<{String; String}>:
  needle = "items.push({name: "
  nLen = string-length(needle)
  totalLen = string-length(html)
  fun loop(rem :: String, acc :: List<{String; String}>) -> List<{String; String}>:
    idx = string-index-of(rem, needle)
    if idx < 0:
      acc.reverse()
    else:
      afterName = string-substring(rem, idx + nLen, string-length(rem))
      if string-length(afterName) == 0:
        acc.reverse()
      else:
        q1 = string-char-at(afterName, 0)
        if (q1 <> "\"") and (q1 <> "'"):
          loop(afterName, acc)
        else:
          {tabName; posAfterName} = parse-js-quoted(afterName, 1, q1)
          tail1 = string-substring(afterName, posAfterName, string-length(afterName))
          gidMarker = "gid: "
          gIdx = string-index-of(tail1, gidMarker)
          closeIdx = string-index-of(tail1, "});")
          if (gIdx >= 0) and ((closeIdx < 0) or (gIdx < closeIdx)):
            afterGid = string-substring(tail1, gIdx + string-length(gidMarker), string-length(tail1))
            if (string-length(afterGid) > 0) and ((string-char-at(afterGid, 0) == "\"") or (string-char-at(afterGid, 0) == "'")):
              q2 = string-char-at(afterGid, 0)
              {gidVal; posAfterGid} = parse-js-quoted(afterGid, 1, q2)
              nextRem = string-substring(afterGid, posAfterGid, string-length(afterGid))
              loop(nextRem, link({tabName; gidVal}, acc))
            else:
              loop(tail1, link({tabName; "0"}, acc))
            end
          else:
            let _ = totalLen:
              loop(tail1, link({tabName; "0"}, acc))
            end
          end
        end
      end
    end
  end
  loop(html, empty)
end

fun has-leading-zero-digits(s :: String) -> Boolean:
  n = string-length(s)
  start = if (n > 0) and ((string-char-at(s, 0) == "-") or (string-char-at(s, 0) == "+")): 1 else: 0 end
  if (n - start) < 2:
    false
  else:
    c0 = string-char-at(s, start)
    c1 = string-char-at(s, start + 1)
    cp1 = string-to-code-point(c1)
    (c0 == "0") and (cp1 >= 48) and (cp1 <= 57)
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
      csvText = prim-fs-read-file("__pyret_fetch_url__:" + url)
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
            raise(
              "Loaded worksheet has " + num-to-string(sheetWidth) +
              " columns, but " + num-to-string(expectedLen) +
              " column names were given.")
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
  {dispId; baseUrl} = resolve-spreadsheet-base(rawIdOrUrl)
  var cachedTabs :: Option<List<{String; String}>> = none
  fun get-tabs() -> List<{String; String}>:
    cases (Option<List<{String; String}>>) cachedTabs:
      | some(tabs) => tabs
      | none =>
        html = prim-fs-read-file("__pyret_fetch_url__:" + baseUrl + "/htmlview")
        parsed = parse-htmlview-tabs(html)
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
          baseUrl + "/gviz/tq?tqx=out:csv&sheet=" + encode-uri-component(name)
        end,
        skipHeaders)
    end,
    sheet-by-index: lam(idx :: Number, skipHeaders :: Boolean) -> SheetLoader:
      if not(num-is-integer(idx)) or num-is-roughnum(idx) or (idx < 0):
        raise("sheet-by-index: index must be a non-negative integer, got " + to-repr(idx))
      else:
        make-csv-url-sheet-loader(
          lam() -> String:
            if idx == 0:
              baseUrl + "/export?format=csv"
            else:
              tabs = get-tabs()
              if idx >= tabs.length():
                raise(
                  "sheet-by-index: index " + num-to-string(idx) +
                  " out of bounds for spreadsheet with " + num-to-string(tabs.length()) + " sheets")
              else:
                gid = tabs.get(idx).{1}
                baseUrl + "/export?format=csv&gid=" + encode-uri-component(gid)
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
