use context static-pyret
import json as J
import string-dict as SD

check "conversion":
  p = J.read-json

  p("0") satisfies J.is-j-num
  p('"a"') satisfies J.is-j-str
  p("[]") satisfies J.is-j-arr
  p("{}") satisfies J.is-j-obj
  p("true") satisfies J.is-j-bool
  p("false") satisfies J.is-j-bool
  p("null") satisfies J.is-j-null

  p('{"foo": 1, "baz": true}') is
    J.j-obj([SD.string-dict: "foo", J.j-num(1), "baz", J.j-bool(true)])
  p('[1,2,3]') is J.j-arr([list: J.j-num(1), J.j-num(2), J.j-num(3)])
  p('[[[]]]') is J.j-arr([list: J.j-arr([list: J.j-arr([list:])])])
  p('[5, null, {"hello": "world"}]') is
    J.j-arr([list: J.j-num(5), J.j-null,
      J.j-obj([SD.string-dict: "hello", J.j-str("world")])])

end

check "serialize":
  s = lam(x): J.read-json(x).serialize() end

  s("0") is "0"
  s('5.1') is '5.1'
  s('"a"') is '"a"'
  s("[]") is "[]"
  s("{}") is "{}"
  s("true") is "true"
  s("false") is "false"
  s("null") is "null"

  foo-baz = lam(st):
    (st == '{"baz": true, "foo": 1}') or (st == '{"foo": 1, "baz": true}')
  end
  s('{"foo": 1, "baz": true}') satisfies foo-baz
  s('[1,2,3]') is '[1, 2, 3]'
  s('[[[]]]') is '[[[]]]'
  s('[5, null, {"hello": "world"}]') is
    '[5, null, {"hello": "world"}]'
end

check "tojson":
  J.tojson(0) is J.j-num(0)
  J.tojson("a") is J.j-str("a")
  mt-l :: List<Number> = [list:]
  mt-sd :: SD.StringDict<Number> = [SD.string-dict:]
  J.tojson(mt-l) is J.j-arr([list:])
  J.tojson(mt-sd) is J.j-obj([SD.string-dict:])
  J.tojson(true) is J.j-bool(true)
  J.tojson(false) is J.j-bool(false)
  J.tojson(nothing) is J.j-null

  J.tojson([SD.string-dict: "foo", 1, "baz", 2]) is
    J.j-obj([SD.string-dict: "foo", J.j-num(1), "baz", J.j-num(2)])
  J.tojson([SD.mutable-string-dict: "foo", 1, "baz", 2]) is
    J.j-obj([SD.string-dict: "foo", J.j-num(1), "baz", J.j-num(2)])
  J.tojson([list: 1, 2, 3]) is
    J.j-arr([list: J.j-num(1), J.j-num(2), J.j-num(3)])
  mt-lll :: List<List<List<Number>>> = [list: [list: [list: ]]]
  J.tojson(mt-lll) is
    J.j-arr([list: J.j-arr([list: J.j-arr([list:])])])
  J.tojson([raw-array: 1, 2, 3]) is
    J.j-arr([list: J.j-num(1), J.j-num(2), J.j-num(3)])
  J.tojson([array: 1, 2, 3]) is
    J.j-arr([list: J.j-num(1), J.j-num(2), J.j-num(3)])
end
