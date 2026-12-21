use static global

provide *
provide-types *

include lists
import option as O
import srcloc as S
import valueskeleton as VS

data RuntimeError:
  | message-exception(message :: String)
  | user-break
  | exit(code :: Number)
  | exit-quiet(code :: Number)
  | multi-error(errors :: List<RuntimeError>)
  | numeric-binop-error(val1 :: Any, val2 :: Any, fnname :: String, methodname :: String)
  | cases-arity-mismatch(branch-loc :: Any, num-args :: Number, actual-arity :: Number)
  | cases-singleton-mismatch(branch-loc :: Any, should-be-singleton :: Boolean)
  | arity-mismatch(fun-def-loc :: Any, expected-arity :: Number, args :: List<Any>)
  | non-boolean-condition(loc :: Any, typ :: String, value :: Any)
  | non-boolean-op(loc :: Any, position :: String, typ :: String, value :: Any)
  | generic-type-mismatch(val :: Any, typ :: String)
  | outside-numeric-range(val :: Any, low :: Any, high :: Any)
  | plus-error(val1 :: Any, val2 :: Any)
  | field-not-found(loc :: Any, obj :: Any, field :: String)
  | column-not-found(loc :: Any, column :: String)
  | lookup-non-object(loc :: Any, non-obj :: Any, field :: String)
  | lookup-non-tuple(loc :: Any, non-tup :: Any, index :: Number)
  | lookup-large-index(loc :: Any, tup :: Any, index :: Number)
  | extend-non-object(loc :: Any, non-obj :: Any)
  | non-function-app(loc :: Any, non-fun-val :: Any)
  | uninitialized-id(loc :: Any, name :: String)
  | module-load-failure(names :: List<String>)
  | invalid-array-index(method-name :: String, array :: Any, index :: Number, reason :: String)
  | equality-failure(reason :: String, val1 :: Any, val2 :: Any)
  | user-exception(value :: Any)
  | row-length-mismatch(colnames :: RawArray<String>, provided-vals :: RawArray<Any>)
  | col-length-mismatch(colname :: String, expected :: Number, actual :: Number, value :: Any)
  | header-row-length-mismatch(colnames :: RawArray<String>, header-row :: RawArray<Any>, provided-row :: O.Option<RawArray<Any>>)
  | template-not-finished(loc :: Any)
  | no-cases-matched(loc :: Any, val :: Any)
  | no-branches-matched(loc :: Any, expression :: String)
  | internal-error(message :: Any, info-args :: Any)
sharing:
  method render-reason(self) -> String:
    cases(RuntimeError) self:
      | message-exception(m) => m
      | user-break => "Program stopped by user"
      | exit(c) => string-append("Exited with code ", to-string(c))
      | exit-quiet(c) => string-append("Exited quietly with code ", to-string(c))
      | field-not-found(_, _, f) => string-append("Field not found: ", f)
      | column-not-found(_, c) => string-append("Column not found: ", c)
      | uninitialized-id(_, nm) => string-append("Uninitialized identifier: ", nm)
      | invalid-array-index(m, _, idx, r) =>
        string-append(string-append(string-append(string-append(m, ": invalid index "), to-string(idx)), " ("), string-append(r, ")"))
      | user-exception(v) => to-string(v)
      | row-length-mismatch(cols, vals) =>
        string-append(
          string-append("row-length-mismatch: expected ", to-string(raw-array-length(cols))),
          string-append(", got ", to-string(raw-array-length(vals))))
      | col-length-mismatch(col, exp, act, _) =>
        string-append(
          string-append(string-append("col-length-mismatch on ", col), string-append(": expected ", to-string(exp))),
          string-append(", got ", to-string(act)))
      | template-not-finished(loc) =>
        string-append(to-string(loc), ": Evaluating unfinished template expression (...): Template expressions cannot be evaluated.")
      | else => to-repr(self)
    end
  end,
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str(self.render-reason())
  end
end

var _last-rt-err :: O.Option<RuntimeError> = O.none
var _has-rt-err :: Boolean = false

fun raise-runtime-error(e :: RuntimeError) -> Bot:
  block:
    _last-rt-err := O.some(e)
    _has-rt-err := true
    raise(e.render-reason())
  end
end

data ExnBox:
  | exn-box(err :: RuntimeError)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-str("<internal value>")
  end
end

fun runtime-error-from-catch(tag :: String, payload :: Any) -> RuntimeError:
  if (tag == "user-raise") and _has-rt-err:
    cases(O.Option<RuntimeError>) _last-rt-err:
      | some(saved) =>
        block:
          _last-rt-err := O.none
          _has-rt-err := false
          saved
        end
      | none =>
        block:
          _has-rt-err := false
          message-exception(to-string(payload))
        end
    end
  else if tag == "user-raise":
    if is-string(payload):
      message-exception(to-string(payload))
    else:
      user-exception(payload)
    end
  else if tag == "equality-failure":
    equality-failure(to-string(payload), 0, 0)
  else if tag == "uninitialized":
    s = to-string(payload)
    if string-starts-with(s, "Uninitialized identifier: "):
      uninitialized-id(false, string-substring(s, 26, string-length(s)))
    else:
      uninitialized-id(false, s)
    end
  else if tag == "field-not-found":
    s = to-string(payload)
    if string-starts-with(s, "Field not found: "):
      field-not-found(false, false, string-substring(s, 17, string-length(s)))
    else:
      field-not-found(false, false, s)
    end
  else if tag == "column-not-found":
    column-not-found(false, to-string(payload))
  else if tag == "div-by-zero":
    numeric-binop-error(0, 0, "/", tag)
  else if tag == "index-out-of-bounds":
    s = to-string(payload)
    if string-contains(s, "array"):
      invalid-array-index("index", false, 0, s)
    else:
      message-exception(s)
    end
  else:
    message-exception(to-string(payload))
  end
end

fun raises-satisfies-from-catch(tag :: String, payload :: Any) -> Any:
  if (tag == "user-raise") and _has-rt-err:
    runtime-error-from-catch(tag, payload)
  else if tag == "user-raise":
    payload
  else:
    runtime-error-from-catch(tag, payload)
  end
end

data ParseError:
  | parse-error-next-token(loc :: Any, next-token :: String)
  | parse-error-eof(loc :: Any)
  | parse-error-unterminated-string(loc :: Any)
  | parse-error-bad-number(loc :: Any)
  | parse-error-bad-operator(loc :: Any)
  | empty-block(loc :: Any)
sharing:
  method render-reason(self) -> String:
    to-repr(self)
  end
end
