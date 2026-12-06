provide *
provide-types *

include prelude
import csv as CSV

type Spreadsheet = {
  sheet-names :: (-> List<String>),
  sheet-by-name :: (String, Boolean -> CSV.TableLoader),
  sheet-by-index :: (Number, Boolean -> CSV.TableLoader),
  delete-sheet-by-name :: (String -> Nothing),
  delete-sheet-by-index :: (Number -> Nothing),
  add-sheet :: (String -> CSV.TableLoader)
}

fun make-stub-spreadsheet(id :: String) -> Spreadsheet:
  fail-loader :: CSV.TableLoader = {
    load: lam(_headers, _sanis):
      raise("gdrive-sheets is unavailable offline for spreadsheet: " + id)
    end
  }
  {
    sheet-names: lam() -> List<String>:
      raise("gdrive-sheets is unavailable offline for spreadsheet: " + id)
    end,
    sheet-by-name: lam(_name :: String, _skip :: Boolean) -> CSV.TableLoader:
      fail-loader
    end,
    sheet-by-index: lam(_idx :: Number, _skip :: Boolean) -> CSV.TableLoader:
      fail-loader
    end,
    delete-sheet-by-name: lam(_name :: String) -> Nothing:
      raise("gdrive-sheets is unavailable offline for spreadsheet: " + id)
    end,
    delete-sheet-by-index: lam(_idx :: Number) -> Nothing:
      raise("gdrive-sheets is unavailable offline for spreadsheet: " + id)
    end,
    add-sheet: lam(_name :: String) -> CSV.TableLoader:
      fail-loader
    end
  }
end

fun create-spreadsheet(name :: String) -> Spreadsheet:
  make-stub-spreadsheet(name)
end

fun my-spreadsheet(name :: String) -> Spreadsheet:
  make-stub-spreadsheet(name)
end

fun load-spreadsheet(id :: String) -> Spreadsheet:
  make-stub-spreadsheet(id)
end

fun open-sheet(ss :: Spreadsheet, name :: String, skip-headers :: Boolean) -> CSV.TableLoader:
  ss.sheet-by-name(name, skip-headers)
end

fun open-sheet-by-index(ss :: Spreadsheet, idx :: Number, skip-headers :: Boolean) -> CSV.TableLoader:
  ss.sheet-by-index(idx, skip-headers)
end
