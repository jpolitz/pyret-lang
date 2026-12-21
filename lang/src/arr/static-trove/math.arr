use static global

provide *
provide-types *

include lists

fun sum(l :: List<Number>) -> Number:
  fold(lam(a :: Number, b :: Number) -> Number: a + b end, 0, l)
end

fun min-helper(curr-min :: Number, l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => curr-min
    | link(first, rest) =>
      if first < curr-min:
        min-helper(first, rest)
      else:
        min-helper(curr-min, rest)
      end
  end
end

fun min(l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => raise("The list is empty")
    | link(first, rest) => min-helper(first, rest)
  end
end

fun max-helper(curr-max :: Number, l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => curr-max
    | link(first, rest) =>
      if first > curr-max:
        max-helper(first, rest)
      else:
        max-helper(curr-max, rest)
      end
  end
end

fun max(l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => raise("The list is empty")
    | link(first, rest) => max-helper(first, rest)
  end
end

fun arg-min-helper(curr-min :: Number, min-ind :: Number, curr-ind :: Number, l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => min-ind
    | link(first, rest) =>
      if first < curr-min:
        arg-min-helper(first, curr-ind, curr-ind + 1, rest)
      else:
        arg-min-helper(curr-min, min-ind, curr-ind + 1, rest)
      end
  end
end

fun arg-min(l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => raise("The list is empty")
    | link(first, rest) => arg-min-helper(first, 0, 1, rest)
  end
end

fun arg-max-helper(curr-max :: Number, max-ind :: Number, curr-ind :: Number, l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => max-ind
    | link(first, rest) =>
      if first > curr-max:
        arg-max-helper(first, curr-ind, curr-ind + 1, rest)
      else:
        arg-max-helper(curr-max, max-ind, curr-ind + 1, rest)
      end
  end
end

fun arg-max(l :: List<Number>) -> Number:
  cases(List<Number>) l:
    | empty => raise("The list is empty")
    | link(first, rest) => arg-max-helper(first, 0, 1, rest)
  end
end
