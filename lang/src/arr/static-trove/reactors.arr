provide *
provide-types *

include option
include lists
include tables
include reactor-events
import image as I
import valueskeleton as VS

fun trace-list-to-table<W>(states :: List<W>) -> OrderedTable<{ tick :: Number, state :: W }>:
  ticks = range(0, states.length())
  [table-from-columns: {"tick"; ticks}, {"state"; states}]
end

data Reactor<W>:
  | reactor-impl(
      value :: W,
      on-tick :: Option<(W -> W)>,
      seconds-per-tick :: Number,
      to-draw :: Option<(W -> I.Image)>,
      on-key :: Option<(W, String -> W)>,
      on-mouse :: Option<(W, Number, Number, String -> W)>,
      stop-when :: Option<(W -> Boolean)>,
      close-when-stop :: Boolean,
      title :: String,
      trace :: Option<List<W>>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-constr("reactor", [list: VS.vs-value(self.get-value())])
  end,
  method get-value(self) -> W:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, _, _, _, _, _, _, _) => w
    end
  end,
  method is-stopped(self) -> Boolean:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, _, _, _, stopWhenOpt, _, _, _) =>
        cases (Option<(W -> Boolean)>) stopWhenOpt:
          | none => false
          | some(pred) => pred(w)
        end
    end
  end,
  method draw(self) -> I.Image:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, toDrawOpt, _, _, _, _, _, _) =>
        cases (Option<(W -> I.Image)>) toDrawOpt:
          | none => I.text(to-repr(w), 16, I.black)
          | some(drawFn) => drawFn(w)
        end
    end
  end,
  method react(self, ev :: Event) -> Reactor<W>:
    cases (Reactor<W>) self:
      | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, traceOpt) =>
        nextW =
          if self.is-stopped():
            w
          else:
            cases (Event) ev:
              | time-tick =>
                cases (Option<(W -> W)>) onTickOpt:
                  | none => w
                  | some(f) => f(w)
                end
              | keypress(k) =>
                cases (Option<(W, String -> W)>) onKeyOpt:
                  | none => raise("No on-key handler defined")
                  | some(f) => f(w, k)
                end
              | mouse(mx, my, kind) =>
                cases (Option<(W, Number, Number, String -> W)>) onMouseOpt:
                  | none => raise("No on-mouse handler defined")
                  | some(f) => f(w, mx, my, kind)
                end
              | raw-key(_, _, k, _, _) =>
                cases (Option<(W, String -> W)>) onKeyOpt:
                  | none => raise("No on-key handler defined")
                  | some(f) => f(w, k)
                end
            end
          end
        nextTrace =
          cases (Option<List<W>>) traceOpt:
            | none => none
            | some(revHist) => some(link(nextW, revHist))
          end
        reactor-impl(nextW, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, nextTrace)
    end
  end,
  method start-trace(self) -> Reactor<W>:
    cases (Reactor<W>) self:
      | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, _) =>
        reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, some([list: w]))
    end
  end,
  method stop-trace(self) -> Reactor<W>:
    cases (Reactor<W>) self:
      | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, _) =>
        reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, none)
    end
  end,
  method get-trace(self) -> List<W>:
    cases (Reactor<W>) self:
      | reactor-impl(_, _, _, _, _, _, _, _, _, traceOpt) =>
        cases (Option<List<W>>) traceOpt:
          | none => raise("Tried to get trace of a reactor when tracing was not started")
          | some(revHist) => revHist.reverse()
        end
    end
  end,
  method get-trace-as-table(self) -> OrderedTable<{ tick :: Number, state :: W }>:
    trace-list-to-table(self.get-trace())
  end,
  method simulate-trace(self, maxSteps :: Number) -> OrderedTable<{ tick :: Number, state :: W }>:
    traced = self.start-trace()
    fun loop(cur :: Reactor<W>, rem :: Number) -> Reactor<W>:
      if (rem <= 0) or cur.is-stopped():
        cur
      else:
        loop(cur.react(time-tick), rem - 1)
      end
    end
    done = loop(traced, maxSteps)
    done.get-trace-as-table()
  end,
  method interact(self) -> Reactor<W>:
    fun step-loop(handle :: Number, cur :: Reactor<W>, img :: I.Image) -> Reactor<W>:
      stopped = cur.is-stopped()
      cases (Reactor<W>) cur:
        | reactor-impl(_, _, spt, _, onKeyOpt, onMouseOpt, _, cws, _, _) =>
          ev = prim-host-reactor-step(handle, img, spt, stopped, cws)
          kind = ev.{0}
          if stopped or (kind == "stop"):
            cur
          else if kind == "tick":
            next = cur.react(time-tick)
            step-loop(handle, next, next.draw())
          else if kind == "keypress":
            cases (Option<(W, String -> W)>) onKeyOpt:
              | none => step-loop(handle, cur, img)
              | some(_) =>
                next = cur.react(keypress(ev.{1}))
                step-loop(handle, next, next.draw())
            end
          else if kind == "mouse":
            cases (Option<(W, Number, Number, String -> W)>) onMouseOpt:
              | none => step-loop(handle, cur, img)
              | some(_) =>
                next = cur.react(mouse(ev.{2}, ev.{3}, ev.{1}))
                step-loop(handle, next, next.draw())
            end
          else:
            cur
          end
      end
    end
    cases (Reactor<W>) self:
      | reactor-impl(_, _, _, _, _, _, _, _, ttl, _) =>
        initImg = self.draw()
        h = prim-host-reactor-open(ttl, initImg)
        step-loop(h, self, initImg)
    end
  end,
  method interact-trace(self) -> OrderedTable<{ tick :: Number, state :: W }>:
    r1 = self.start-trace()
    r2 = r1.interact()
    r2.get-trace-as-table()
  end
end

fun make-reactor<W>(
    init :: W,
    on-tick :: Option<(W -> W)>,
    seconds-per-tick :: Number,
    to-draw :: Option<(W -> I.Image)>,
    on-key :: Option<(W, String -> W)>,
    on-mouse :: Option<(W, Number, Number, String -> W)>,
    stop-when :: Option<(W -> Boolean)>,
    close-when-stop :: Boolean,
    title :: String) -> Reactor<W>:
  reactor-impl(init, on-tick, seconds-per-tick, to-draw, on-key, on-mouse, stop-when, close-when-stop, title, none)
end

fun get-value<W>(r :: Reactor<W>) -> W:
  r.get-value()
end

fun get-instance<W>(r :: Reactor<W>) -> W:
  r.get-value()
end

fun is-stopped<W>(r :: Reactor<W>) -> Boolean:
  r.is-stopped()
end

fun draw<W>(r :: Reactor<W>) -> I.Image:
  r.draw()
end

fun react<W>(r :: Reactor<W>, ev :: Event) -> Reactor<W>:
  r.react(ev)
end

fun start-trace<W>(r :: Reactor<W>) -> Reactor<W>:
  r.start-trace()
end

fun stop-trace<W>(r :: Reactor<W>) -> Reactor<W>:
  r.stop-trace()
end

fun get-trace<W>(r :: Reactor<W>) -> List<W>:
  r.get-trace()
end

fun get-trace-as-table<W>(r :: Reactor<W>) -> OrderedTable<{ tick :: Number, state :: W }>:
  r.get-trace-as-table()
end

fun simulate-trace<W>(r :: Reactor<W>, steps :: Number) -> OrderedTable<{ tick :: Number, state :: W }>:
  r.simulate-trace(steps)
end

fun interact<W>(r :: Reactor<W>) -> Reactor<W>:
  r.interact()
end

fun interact-trace<W>(r :: Reactor<W>) -> OrderedTable<{ tick :: Number, state :: W }>:
  r.interact-trace()
end
