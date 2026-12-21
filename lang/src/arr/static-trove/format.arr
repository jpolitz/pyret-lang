use static global

provide *
provide-types *

include lists

fun format-loop(fmt :: String, len :: Number, idx :: Number, args :: List<Any>, acc :: String) -> String:
  if idx >= len:
    cases(List<Any>) args:
      | empty => acc
      | link(_, _) => raise("format: too many arguments")
    end
  else:
    ch = string-char-at(fmt, idx)
    if ch == "~":
      if (idx + 1) >= len:
        raise("format: trailing tilde")
      else:
        spec = string-char-at(fmt, idx + 1)
        ask:
          | spec == "~" then:
            format-loop(fmt, len, idx + 2, args, string-append(acc, "~"))
          | (spec == "n") or (spec == "%") then:
            format-loop(fmt, len, idx + 2, args, string-append(acc, "\n"))
          | (spec == "s") or (spec == "S") or (spec == "a") or (spec == "A") or (spec == "e") or (spec == "E") then:
            cases(List<Any>) args:
              | empty => raise("format: not enough arguments")
              | link(hd, tl) => format-loop(fmt, len, idx + 2, tl, string-append(acc, to-string(hd)))
            end
          | spec == "v" then:
            cases(List<Any>) args:
              | empty => raise("format: not enough arguments")
              | link(hd, tl) => format-loop(fmt, len, idx + 2, tl, string-append(acc, to-repr(hd)))
            end
          | otherwise:
            raise(string-append("format: unrecognized directive ~", spec))
        end
      end
    else:
      format-loop(fmt, len, idx + 1, args, string-append(acc, ch))
    end
  end
end

fun format(fmt :: String, args :: List<Any>) -> String:
  format-loop(fmt, string-length(fmt), 0, args, "")
end
