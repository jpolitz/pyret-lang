provide *
provide-types *

include lists

data PPItem:
  | pp-item(indent :: Number, is-flat :: Boolean, d :: PPrintDoc)
end

data PPrintDoc:
  | pp-mt-doc(flat-width :: Number, has-hardline :: Boolean)
  | pp-str(s :: String, flat-width :: Number, has-hardline :: Boolean)
  | pp-hardline(flat-width :: Number, has-hardline :: Boolean)
  | pp-blank(n :: Number, flat-width :: Number, has-hardline :: Boolean)
  | pp-concat(fst :: PPrintDoc, snd :: PPrintDoc, flat-width :: Number, has-hardline :: Boolean)
  | pp-nest(indent :: Number, d :: PPrintDoc, flat-width :: Number, has-hardline :: Boolean)
  | pp-if-flat(flat :: PPrintDoc, vert :: PPrintDoc, flat-width :: Number, has-hardline :: Boolean)
  | pp-align(d :: PPrintDoc, flat-width :: Number, has-hardline :: Boolean)
  | pp-align-spaces(n :: Number, flat-width :: Number, has-hardline :: Boolean)
  | pp-group(d :: PPrintDoc, flat-width :: Number, has-hardline :: Boolean)
sharing:
  method _fw(self) -> Number:
    cases (PPrintDoc) self:
      | pp-mt-doc(fw, _) => fw
      | pp-str(_, fw, _) => fw
      | pp-hardline(fw, _) => fw
      | pp-blank(_, fw, _) => fw
      | pp-concat(_, _, fw, _) => fw
      | pp-nest(_, _, fw, _) => fw
      | pp-if-flat(_, _, fw, _) => fw
      | pp-align(_, fw, _) => fw
      | pp-align-spaces(_, fw, _) => fw
      | pp-group(_, fw, _) => fw
    end
  end,
  method _hh(self) -> Boolean:
    cases (PPrintDoc) self:
      | pp-mt-doc(_, hh) => hh
      | pp-str(_, _, hh) => hh
      | pp-hardline(_, hh) => hh
      | pp-blank(_, _, hh) => hh
      | pp-concat(_, _, _, hh) => hh
      | pp-nest(_, _, _, hh) => hh
      | pp-if-flat(_, _, _, hh) => hh
      | pp-align(_, _, hh) => hh
      | pp-align-spaces(_, _, hh) => hh
      | pp-group(_, _, hh) => hh
    end
  end,
  method _plus(self, other :: PPrintDoc) -> PPrintDoc:
    if is-pp-mt-doc(self):
      other
    else if is-pp-mt-doc(other):
      self
    else:
      hh = self._hh() or other._hh()
      if hh:
        pp-concat(self, other, 0, true)
      else:
        pp-concat(self, other, self._fw() + other._fw(), false)
      end
    end
  end,
  method append(self, other :: PPrintDoc) -> PPrintDoc:
    self._plus(other)
  end,
  method pretty(self, width :: Number) -> List<String>:
    fun collect-concats(i :: Number, m :: Boolean, it :: PPrintDoc, rest :: List<PPItem>) -> List<PPItem>:
      cases (PPrintDoc) it:
        | pp-concat(fst, snd, _, _) => collect-concats(i, m, fst, collect-concats(i, m, snd, rest))
        | else => link(pp-item(i, m, it), rest)
      end
    end
    var cur-line :: List<String> = empty
    var output :: List<List<String>> = empty
    fun emit-text(s :: String) -> Nothing:
      cur-line := link(s, cur-line)
    end
    fun emit-spaces(n :: Number) -> Nothing:
      emit-text(string-repeat(" ", num-max(0, n)))
    end
    fun emit-newline(i :: Number) -> Nothing block:
      output := link(cur-line, output)
      cur-line := link(string-repeat(" ", num-max(0, i)), empty)
    end
    fun gen-output() -> List<String>:
      output := link(cur-line, output)
      fold(
        lam(lines :: List<String>, line :: List<String>) -> List<String>:
          l = fold(lam(acc :: String, piece :: String) -> String: piece + acc end, "", line)
          link(l, lines)
        end,
        empty,
        output)
    end
    fun process(column :: Number, items :: List<PPItem>) -> Nothing:
      cases (List<PPItem>) items:
        | empty => nothing
        | link(first, rest) =>
          i = first.indent
          m = first.is-flat
          cases (PPrintDoc) first.d:
            | pp-mt-doc(_, _) => process(column, rest)
            | pp-concat(_, _, _, _) => process(column, collect-concats(i, m, first.d, rest))
            | pp-str(s, fw, _) =>
              _ = emit-text(s)
              process(column + fw, rest)
            | pp-blank(n, _, _) =>
              _ = emit-spaces(n)
              process(column + n, rest)
            | pp-align(d, _, _) =>
              process(column, link(pp-item(column, m, d), rest))
            | pp-nest(n, d, _, _) =>
              process(column, link(pp-item(i + n, m, d), rest))
            | pp-hardline(_, _) =>
              if m:
                raise("Impossible for HardLine to be flat")
              else:
                _ = emit-newline(i)
                process(i, rest)
              end
            | pp-if-flat(flat, vert, _, _) =>
              chosen = if m: flat else: vert end
              process(column, link(pp-item(i, m, chosen), rest))
            | pp-align-spaces(n, _, _) =>
              if m:
                process(column, rest)
              else:
                _ = emit-spaces(n)
                process(column + n, rest)
              end
            | pp-group(d, fw, hh) =>
              if m:
                process(column, link(pp-item(i, true, d), rest))
              else if hh:
                process(column, link(pp-item(i, false, d), rest))
              else if (width - column) >= fw:
                process(column, link(pp-item(i, true, d), rest))
              else:
                process(column, link(pp-item(i, false, d), rest))
              end
          end
      end
    end
    _ = process(0, [list: pp-item(0, false, pp-group(self, self._fw(), self._hh()))])
    gen-output()
  end
end

fun pp-flat-width(d :: PPrintDoc) -> Number:
  d._fw()
end

fun pp-has-hardline(d :: PPrintDoc) -> Boolean:
  d._hh()
end

fun pp-plus(a :: PPrintDoc, b :: PPrintDoc) -> PPrintDoc:
  a._plus(b)
end

is-mt-doc = is-pp-mt-doc
mt-doc = pp-mt-doc(0, false)
hardline = pp-hardline(0, true)

fun str(s :: String) -> PPrintDoc:
  pp-str(s, string-length(s), false)
end

fun number(n :: Number) -> PPrintDoc:
  str(to-string(n))
end

fun blank(n :: Number) -> PPrintDoc:
  pp-blank(n, n, false)
end

fun concat(fst :: PPrintDoc, snd :: PPrintDoc) -> PPrintDoc:
  pp-plus(fst, snd)
end

fun nest(n :: Number, d :: PPrintDoc) -> PPrintDoc:
  pp-nest(n, d, pp-flat-width(d), pp-has-hardline(d))
end

fun if-flat(flat :: PPrintDoc, vert :: PPrintDoc) -> PPrintDoc:
  pp-if-flat(flat, vert, pp-flat-width(flat), pp-has-hardline(flat))
end

fun align(d :: PPrintDoc) -> PPrintDoc:
  pp-align(d, pp-flat-width(d), pp-has-hardline(d))
end

fun align-spaces(n :: Number) -> PPrintDoc:
  pp-align-spaces(n, 0, false)
end

fun group(d :: PPrintDoc) -> PPrintDoc:
  pp-group(d, pp-flat-width(d), pp-has-hardline(d))
end

fun sbreak(n :: Number) -> PPrintDoc:
  if-flat(blank(n), hardline)
end

lparen = str("(")
rparen = str(")")
lbrace = str("{")
rbrace = str("}")
lbrack = str("[")
rbrack = str("]")
langle = str("<")
rangle = str(">")
comma = str(",")
semi = str(";")
commabreak = pp-plus(comma, sbreak(1))
semibreak = pp-plus(semi, sbreak(1))
str-squote = str("'")
str-dquote = str("\"")

fun flow-map<A>(sep :: PPrintDoc, f :: (A -> PPrintDoc), items :: List<A>) -> PPrintDoc:
  fold(
    lam(acc :: PPrintDoc, it :: A) -> PPrintDoc:
      if is-mt-doc(acc):
        f(it)
      else:
        pp-plus(acc, group(pp-plus(sep, f(it))))
      end
    end,
    mt-doc,
    items)
end

fun flow(items :: List<PPrintDoc>) -> PPrintDoc:
  flow-map(sbreak(1), lam(x :: PPrintDoc) -> PPrintDoc: x end, items)
end

fun vert(items :: List<PPrintDoc>) -> PPrintDoc:
  flow-map(hardline, lam(x :: PPrintDoc) -> PPrintDoc: x end, items)
end

fun parens(d :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(pp-plus(lparen, d), rparen))
end

fun braces(d :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(pp-plus(lbrace, d), rbrace))
end

fun brackets(d :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(pp-plus(lbrack, d), rbrack))
end

fun dquote(d :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(pp-plus(str-dquote, d), str-dquote))
end

fun squote(d :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(pp-plus(str-squote, d), str-squote))
end

fun hang(i :: Number, d :: PPrintDoc) -> PPrintDoc:
  align(nest(i, d))
end

fun prefix(n :: Number, b :: Number, x :: PPrintDoc, y :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(x, nest(n, pp-plus(sbreak(b), y))))
end

fun infix(n :: Number, b :: Number, op :: PPrintDoc, x :: PPrintDoc, y :: PPrintDoc) -> PPrintDoc:
  prefix(n, b, pp-plus(pp-plus(x, blank(b)), op), y)
end

fun infix-break(n :: Number, b :: Number, op :: PPrintDoc, x :: PPrintDoc, y :: PPrintDoc) -> PPrintDoc:
  prefix(n, b, x, pp-plus(pp-plus(op, blank(b)), y))
end

fun surround(n :: Number, b :: Number, open :: PPrintDoc, contents :: PPrintDoc, close :: PPrintDoc) -> PPrintDoc:
  if is-mt-doc(close):
    group(pp-plus(open, nest(n, pp-plus(sbreak(b), contents))))
  else:
    group(pp-plus(pp-plus(open, nest(n, pp-plus(sbreak(b), contents))), pp-plus(sbreak(b), close)))
  end
end

fun soft-surround(n :: Number, b :: Number, open :: PPrintDoc, contents :: PPrintDoc, close :: PPrintDoc) -> PPrintDoc:
  if is-mt-doc(close):
    group(pp-plus(open, nest(n, group(pp-plus(sbreak(b), contents)))))
  else:
    group(pp-plus(pp-plus(open, nest(n, group(pp-plus(sbreak(b), contents)))), group(pp-plus(sbreak(b), close))))
  end
end

fun separate(sep :: PPrintDoc, docs :: List<PPrintDoc>) -> PPrintDoc:
  fold(
    lam(acc :: PPrintDoc, d :: PPrintDoc) -> PPrintDoc:
      if is-mt-doc(d):
        acc
      else if is-mt-doc(acc):
        d
      else:
        pp-plus(pp-plus(acc, sep), d)
      end
    end,
    mt-doc,
    docs)
end

fun surround-separate(n :: Number, b :: Number, void :: PPrintDoc, open :: PPrintDoc, sep :: PPrintDoc, close :: PPrintDoc, docs :: List<PPrintDoc>) -> PPrintDoc:
  if is-empty(docs):
    void
  else:
    surround(n, b, open, separate(sep, docs), close)
  end
end

fun label-align-surround(label :: PPrintDoc, open :: PPrintDoc, sep :: PPrintDoc, contents :: List<PPrintDoc>, close :: PPrintDoc) -> PPrintDoc:
  group(pp-plus(label, align(pp-plus(pp-plus(open, align(separate(sep, contents))), group(pp-plus(sbreak(0), close))))))
end
