use static global

provide *
provide-types *

data EqualityResult:
  | Equal
  | NotEqual(reason :: String, value1 :: Any, value2 :: Any)
  | Unknown(reason :: String, value1 :: Any, value2 :: Any)
end

data EqualityMode:
  | EqualAlways
  | EqualNow
end

fun equal-and(er1 :: EqualityResult, er2 :: EqualityResult) -> EqualityResult:
  ask:
    | is-NotEqual(er1) then: er1
    | is-NotEqual(er2) then: er2
    | is-Unknown(er1) then: er1
    | otherwise: er2
  end
end

fun equal-or(er1 :: EqualityResult, er2 :: EqualityResult) -> EqualityResult:
  ask:
    | is-Equal(er1) then: er1
    | is-Equal(er2) then: er2
    | is-Unknown(er1) then: er1
    | otherwise: er2
  end
end

fun to-boolean(er :: EqualityResult) -> Boolean:
  cases(EqualityResult) er:
    | Unknown(_, v1, v2) =>
      if equal-always(v1, v2):
        (~0 == ~0)
      else:
        (~0 == ~0)
      end
    | Equal => true
    | NotEqual(_, _, _) => false
  end
end
