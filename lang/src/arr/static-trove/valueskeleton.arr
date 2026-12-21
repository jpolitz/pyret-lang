use static global

provide *
provide-types *

data ValueSkeleton:
  | vs-str(s :: String)
  | vs-value(v :: Any)
  | vs-collection(name :: String, items :: Any)
  | vs-constr(name :: String, args :: Any)
  | vs-table(headers :: Any, rows :: Any)
  | vs-table-truncated(headers :: Any, rows :: Any, total-rows :: Number)
  | vs-row(headers :: Any, values :: Any)
  | vs-seq(items :: Any)
  | vs-matrix(rows :: Number, cols :: Number, items :: Any)
end
