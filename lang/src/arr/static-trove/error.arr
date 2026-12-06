provide *
provide-types *

include lists
import option as O
import srcloc as S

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
  | lookup-non-object(loc :: Any, non-obj :: Any, field :: String)
  | lookup-non-tuple(loc :: Any, non-tup :: Any, index :: Number)
  | lookup-large-index(loc :: Any, tup :: Any, index :: Number)
  | extend-non-object(loc :: Any, non-obj :: Any)
  | non-function-app(loc :: Any, non-fun-val :: Any)
  | uninitialized-id(loc :: Any, name :: String)
  | module-load-failure(names :: List<String>)
  | invalid-array-index(method-name :: String, array :: Any, index :: Number, reason :: String)
  | equality-failure(reason :: String, val1 :: Any, val2 :: Any)
sharing:
  method render-reason(self) -> String:
    cases(RuntimeError) self:
      | message-exception(m) => m
      | user-break => "Program stopped by user"
      | exit(c) => "Exited with code " + to-string(c)
      | exit-quiet(c) => "Exited quietly with code " + to-string(c)
      | field-not-found(_, _, f) => "Field not found: " + f
      | uninitialized-id(_, nm) => "Uninitialized identifier: " + nm
      | invalid-array-index(m, _, idx, r) => m + ": invalid index " + to-string(idx) + " (" + r + ")"
      | else => to-repr(self)
    end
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
