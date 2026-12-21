use static global

provide *
provide-types *

import valueskeleton as VS

data Srcloc:
  | builtin(module-name :: String) with:
    method format(self :: Srcloc, show-file :: Boolean) -> String:
      string-append(string-append("<builtin ", self.module-name), ">")
    end,
    method key(self :: Srcloc) -> String:
      self.module-name
    end,
    method same-file(self :: Srcloc, other :: Srcloc) -> Boolean:
      is-builtin(other) and (other.module-name == self.module-name)
    end,
    method before(self :: Srcloc, other :: Srcloc) -> Boolean:
      cases(Srcloc) other:
        | builtin(m) => less(self.module-name, m)
        | srcloc(_, _, _, _, _, _, _) => false
      end
    end,
    method contains(self :: Srcloc, other :: Srcloc) -> Boolean:
      false
    end,
    method is-builtin(self :: Srcloc) -> Boolean:
      true
    end
  | srcloc(
      source :: String,
      start-line :: Number,
      start-column :: Number,
      start-char :: Number,
      end-line :: Number,
      end-column :: Number,
      end-char :: Number
    ) with:
    method format(self :: Srcloc, show-file :: Boolean) -> String:
      if show-file:
        string-append(
          string-append(
            string-append(
              string-append(
                string-append(
                  string-append(
                    string-append(
                      string-append(self.source, ":"),
                      tostring(self.start-line)),
                    ":"),
                  tostring(self.start-column)),
                "-"),
              tostring(self.end-line)),
            ":"),
          tostring(self.end-column))
      else:
        string-append(
          string-append(
            string-append("line ", tostring(self.start-line)),
            ", column "),
          tostring(self.start-column))
      end
    end,
    method key(self :: Srcloc) -> String:
      string-append(
        string-append(
          string-append(
            string-append(self.source, ":"),
            tostring(self.start-char)),
          "-"),
        tostring(self.end-char))
    end,
    method same-file(self :: Srcloc, other :: Srcloc) -> Boolean:
      is-srcloc(other) and (self.source == other.source)
    end,
    method before(self :: Srcloc, other :: Srcloc) -> Boolean:
      cases(Srcloc) other:
        | builtin(_) => true
        | else => self.start-char < other.start-char
      end
    end,
    method at-start(self :: Srcloc) -> Srcloc:
      srcloc(
        self.source,
        self.start-line, self.start-column, self.start-char,
        self.start-line, self.start-column, self.start-char)
    end,
    method at-end(self :: Srcloc) -> Srcloc:
      srcloc(
        self.source,
        self.end-line, self.end-column, self.end-char,
        self.end-line, self.end-column, self.end-char)
    end,
    method plus(self :: Srcloc, other :: Srcloc%(is-srcloc)) -> Srcloc:
      if self.start-char <= other.start-char:
        if self.end-char >= other.end-char:
          self
        else:
          srcloc(
            self.source,
            self.start-line, self.start-column, self.start-char,
            other.end-line, other.end-column, other.end-char)
        end
      else:
        if self.end-char > other.end-char:
          srcloc(
            self.source,
            other.start-line, other.start-column, other.start-char,
            self.end-line, self.end-column, self.end-char)
        else:
          other
        end
      end
    end,
    method upto(self :: Srcloc, other :: Srcloc%(is-srcloc)) -> Srcloc:
      if self.start-char <= other.end-char:
        srcloc(
          self.source,
          self.start-line, self.start-column, self.start-char,
          other.start-line, other.start-column, other.start-char)
      else:
        self
      end
    end,
    method upto-end(self :: Srcloc, other :: Srcloc%(is-srcloc)) -> Srcloc:
      if self.start-char <= other.end-char:
        srcloc(
          self.source,
          self.start-line, self.start-column, self.start-char,
          other.end-line, other.end-column, other.end-char)
      else:
        self
      end
    end,
    method contains(self :: Srcloc, other :: Srcloc) -> Boolean:
      is-srcloc(other)
        and (self.start-line <= other.start-line)
        and (self.start-char <= other.start-char)
        and (self.end-line >= other.end-line)
        and (self.end-char >= other.end-char)
    end,
    method is-builtin(self :: Srcloc) -> Boolean:
      false
    end
sharing:
  method after(self :: Srcloc, other :: Srcloc) -> Boolean:
    other.before(self)
  end,
  method _output(self :: Srcloc) -> VS.ValueSkeleton:
    VS.vs-str(self.format(true))
  end
end
