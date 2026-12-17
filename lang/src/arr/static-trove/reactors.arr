provide from _RE:
  * hiding (custom-event),
  type *,
  data RawKeyEventType
end
provide:
  * hiding (
    _next-id,
    alloc-id,
    trace-list-to-table,
    msg-trace-list-to-table,
    unpack-modifiers,
    erase-source,
    erase-sink,
    decode-every-count,
    source-id-of,
    sink-id-of,
    event-source-impl,
    is-event-source-impl,
    event-sink-impl,
    is-event-sink-impl,
    on-handler,
    is-on-handler,
    to-handler,
    is-to-handler,
    on-to-handler,
    is-on-to-handler,
    reactor-impl,
    is-reactor-impl,
    reactor-view-image,
    is-reactor-view-image,
    reactor-view-state,
    is-reactor-view-state,
    is-ReactorHostView,
    apply-transition-and-project,
    project-only-live,
    build-binding-specs
  ),
  type * hiding (ReactorHostView)
end

include option
include lists
include tables
import equality as EQ
import reactor-events as _RE
include from _RE: * hiding (custom-event), type *, data RawKeyEventType end
import image as I
import valueskeleton as VS
import js-file("reactor-lib") as RL

var _next-id :: Number = 1
fun alloc-id() -> Number block:
  n = _next-id
  _next-id := n + 1
  n
end

data EventSource<E>:
  | event-source-impl(
      _id :: Number,
      name :: String,
      _constr :: String,
      _args :: List<Any>,
      _slot :: RawArray<Option<E>>,
      _decode-host :: (Any -> E))
sharing:
  method _output(self) -> VS.ValueSkeleton:
    cases (EventSource<E>) self:
      | event-source-impl(_, _, c, argVals, _, _) =>
        VS.vs-constr(c, argVals.map(VS.vs-value))
    end
  end,
  method _equals(self, other :: EventSource<E>, _eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    cases (EventSource<E>) self:
      | event-source-impl(id1, _, _, _, _, _) =>
        cases (EventSource<E>) other:
          | event-source-impl(id2, _, _, _, _, _) =>
            if id1 == id2: EQ.Equal else: EQ.NotEqual("event-source", self, other) end
        end
    end
  end
end

data EventSink<M>:
  | event-sink-impl(
      _id :: Number,
      name :: String,
      _constr :: String,
      _args :: List<Any>,
      _inv :: RawArray<M>)
  | spy-on
sharing:
  method _output(self) -> VS.ValueSkeleton:
    cases (EventSink<M>) self:
      | event-sink-impl(_, _, c, argVals, _) =>
        VS.vs-constr(c, argVals.map(VS.vs-value))
      | spy-on =>
        VS.vs-constr("event-sink", [list: VS.vs-value("spy-on")])
    end
  end,
  method _equals(self, other :: EventSink<M>, _eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    id1 = cases (EventSink<M>) self:
      | event-sink-impl(i, _, _, _, _) => i
      | spy-on => 0
    end
    id2 = cases (EventSink<M>) other:
      | event-sink-impl(i, _, _, _, _) => i
      | spy-on => 0
    end
    if id1 == id2: EQ.Equal else: EQ.NotEqual("event-sink", self, other) end
  end
end

data EventHandler<W>:
  | on-handler(
      _id :: Number,
      source :: EventSource<Any>,
      _step-slot :: (W -> W),
      _deliver-host :: (Any -> Nothing),
      handler :: Any,
      _inv :: RawArray<W>)
  | to-handler(
      _id :: Number,
      sink :: EventSink<Any>,
      _project :: (W -> Any),
      handler :: Any,
      _inv :: RawArray<W>)
  | on-to-handler(
      _id :: Number,
      source :: EventSource<Any>,
      sink :: EventSink<Any>,
      _step-reply-slot :: (W -> {W; Any}),
      _deliver-host :: (Any -> Nothing),
      handler :: Any,
      _inv :: RawArray<W>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    cases (EventHandler<W>) self:
      | on-handler(_, src, _, _, h, _) =>
        VS.vs-constr("on", [list: VS.vs-value(src), VS.vs-value(h)])
      | to-handler(_, snk, _, h, _) =>
        VS.vs-constr("to", [list: VS.vs-value(snk), VS.vs-value(h)])
      | on-to-handler(_, src, snk, _, _, h, _) =>
        VS.vs-constr("on-to", [list: VS.vs-value(src), VS.vs-value(snk), VS.vs-value(h)])
    end
  end,
  method _equals(self, other :: EventHandler<W>, _eq :: (Any, Any -> EQ.EqualityResult)) -> EQ.EqualityResult:
    id1 = cases (EventHandler<W>) self:
      | on-handler(i, _, _, _, _, _) => i
      | to-handler(i, _, _, _, _) => i
      | on-to-handler(i, _, _, _, _, _, _) => i
    end
    id2 = cases (EventHandler<W>) other:
      | on-handler(i, _, _, _, _, _) => i
      | to-handler(i, _, _, _, _) => i
      | on-to-handler(i, _, _, _, _, _, _) => i
    end
    if id1 == id2: EQ.Equal else: EQ.NotEqual("event-handler", self, other) end
  end
end

fun source-id-of<E>(s :: EventSource<E>) -> Number:
  cases (EventSource<E>) s:
    | event-source-impl(i, _, _, _, _, _) => i
  end
end

fun sink-id-of<M>(s :: EventSink<M>) -> Number:
  cases (EventSink<M>) s:
    | event-sink-impl(i, _, _, _, _) => i
    | spy-on => 0
  end
end

fun erase-source<E>(s :: EventSource<E>) -> EventSource<Any>:
  cases (EventSource<E>) s:
    | event-source-impl(i, nm, c, argVals, _, _) =>
      event-source-impl(i, nm, c, argVals, [raw-array: none], lam(x :: Any) -> Any: x end)
  end
end

fun erase-sink<M>(s :: EventSink<M>) -> EventSink<Any>:
  cases (EventSink<M>) s:
    | event-sink-impl(i, nm, c, argVals, _) =>
      event-sink-impl(i, nm, c, argVals, [raw-array:])
    | spy-on => spy-on
  end
end

fun event-source-name<E>(src :: EventSource<E>) -> String:
  cases (EventSource<E>) src:
    | event-source-impl(_, nm, _, _, _, _) => nm
  end
end

fun event-sink-name<M>(sink :: EventSink<M>) -> String:
  cases (EventSink<M>) sink:
    | event-sink-impl(_, nm, _, _, _) => nm
    | spy-on => "spy-on"
  end
end

fun decode-every-count(rawVal :: Any) -> Number:
  if is-number(rawVal):
    rawVal
  else:
    raise("every: expected Number event payload")
  end
end

fun every(seconds :: Number) -> EventSource<Number>:
  if seconds <= 0:
    raise("NumPositive: every expects a positive number, got " + to-string(seconds))
  else:
    id = alloc-id()
    lbl = to-string(seconds)
    event-source-impl(id, "every " + lbl + "s", "every", [list: seconds], [raw-array: none], decode-every-count)
  end
end

fun custom-event<E>(src :: EventSource<E>, value :: E) -> Event:
  slotArr = cases (EventSource<E>) src:
    | event-source-impl(_, _, _, _, sb, _) => sb
  end
  _RE.custom-event(
    source-id-of(src),
    event-source-name(src),
    lam() -> Nothing:
      block:
        _ = raw-array-set(slotArr, 0, some(value))
        nothing
      end
    end,
    lam() -> Nothing:
      block:
        _ = raw-array-set(slotArr, 0, none)
        nothing
      end
    end)
end

fun on<W, E>(src :: EventSource<E>, handler :: (W, E -> W)) -> EventHandler<W>:
  cases (EventSource<E>) src:
    | event-source-impl(_, _, _, _, slotArr, decodeHost) =>
      step-slot = lam(w :: W) -> W:
        cases (Option<E>) raw-array-get(slotArr, 0):
          | none => raise("internal: missing custom event payload")
          | some(evVal) => handler(w, evVal)
        end
      end
      deliver-host = lam(rawVal :: Any) -> Nothing block:
        _ = raw-array-set(slotArr, 0, some(decodeHost(rawVal)))
        nothing
      end
      on-handler(
        alloc-id(),
        erase-source(src),
        step-slot,
        deliver-host,
        handler,
        [raw-array:])
  end
end

fun to<W, M>(sink :: EventSink<M>, handler :: (W -> M)) -> EventHandler<W>:
  to-handler(
    alloc-id(),
    erase-sink(sink),
    handler,
    handler,
    [raw-array:])
end

fun on-to<W, E, M>(
    src :: EventSource<E>,
    sink :: EventSink<M>,
    handler :: (W, E -> {W; M})) -> EventHandler<W>:
  cases (EventSource<E>) src:
    | event-source-impl(_, _, _, _, slotArr, decodeHost) =>
      step-reply-slot = lam(w :: W) -> {W; Any}:
        cases (Option<E>) raw-array-get(slotArr, 0):
          | none => raise("internal: missing custom event payload")
          | some(evVal) =>
            pair = handler(w, evVal)
            { pair.{0}; pair.{1} }
        end
      end
      deliver-host = lam(rawVal :: Any) -> Nothing block:
        _ = raw-array-set(slotArr, 0, some(decodeHost(rawVal)))
        nothing
      end
      on-to-handler(
        alloc-id(),
        erase-source(src),
        erase-sink(sink),
        step-reply-slot,
        deliver-host,
        handler,
        [raw-array:])
  end
end

fun trace-list-to-table<W>(states :: List<W>) -> OrderedTable<{ tick :: Number, state :: W }>:
  ticks = range(0, states.length())
  [table-from-columns: {"tick"; ticks}, {"state"; states}]
end

fun msg-trace-list-to-table<W>(
    entries :: List<{ Number; EventHandler<W>; Any }>
  ) -> OrderedTable<{ tick :: Number, handler :: EventHandler<W>, message :: Any }>:
  ticks = entries.map(lam(e): e.{0} end)
  handlers = entries.map(lam(e): e.{1} end)
  payloads = entries.map(lam(e): e.{2} end)
  [table-from-columns: {"tick"; ticks}, {"handler"; handlers}, {"message"; payloads}]
end

fun unpack-modifiers(bits :: Number) -> Modifiers:
  b0 = num-floor(num-max(0, bits))
  shift = num-modulo(b0, 2) == 1
  b1 = num-floor(b0 / 2)
  alt = num-modulo(b1, 2) == 1
  b2 = num-floor(b1 / 2)
  meta = num-modulo(b2, 2) == 1
  b3 = num-floor(b2 / 2)
  control = num-modulo(b3, 2) == 1
  { shift: shift, alt: alt, meta: meta, control: control }
end

fun build-binding-specs<W>(evHandlers :: List<EventHandler<W>>) -> List<{ String; EventHandler<W>; Any; Any; Any }>:
  evHandlers.map(lam(h :: EventHandler<W>):
    cases (EventHandler<W>) h:
      | on-handler(_, src, _, _, rawFn, _) => {"on"; h; src; nothing; rawFn}
      | to-handler(_, snk, _, rawFn, _) => {"to"; h; nothing; snk; rawFn}
      | on-to-handler(_, src, snk, _, _, rawFn, _) => {"on-to"; h; src; snk; rawFn}
    end
  end)
end

data ReactorHostView:
  | reactor-view-image(img :: I.Image)
  | reactor-view-state(val :: Any)
end

data Reactor<W>:
  | reactor-impl(
      value :: W,
      on-tick :: Option<(W -> W)>,
      seconds-per-tick :: Number,
      to-draw :: Option<(W -> I.Image)>,
      on-key :: Option<(W, String -> W)>,
      on-key-release :: Option<(W, String -> W)>,
      on-raw-key :: Option<(W, RawKeyEvent -> W)>,
      on-mouse :: Option<(W, Number, Number, String -> W)>,
      stop-when :: Option<(W -> Boolean)>,
      close-when-stop :: Boolean,
      title :: String,
      event-handlers :: List<EventHandler<W>>,
      trace :: Option<List<W>>,
      msg-trace :: List<{ Number; EventHandler<W>; Any }>)
sharing:
  method _output(self) -> VS.ValueSkeleton:
    VS.vs-constr("reactor", [list: VS.vs-value(self.get-value())])
  end,
  method get-value(self) -> W:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, _, _, _, _, _, _, _, _, _, _, _) => w
    end
  end,
  method is-stopped(self) -> Boolean:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, _, _, _, _, _, stopWhenOpt, _, _, _, _, _) =>
        cases (Option<(W -> Boolean)>) stopWhenOpt:
          | none => false
          | some(pred) => pred(w)
        end
    end
  end,
  method draw(self) -> I.Image:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, toDrawOpt, _, _, _, _, _, _, _, _, _, _) =>
        cases (Option<(W -> I.Image)>) toDrawOpt:
          | none => I.text(to-repr(w), 16, "black")
          | some(drawFn) => drawFn(w)
        end
    end
  end,
  method _host-view(self) -> ReactorHostView:
    cases (Reactor<W>) self:
      | reactor-impl(w, _, _, toDrawOpt, _, _, _, _, _, _, _, _, _, _) =>
        cases (Option<(W -> I.Image)>) toDrawOpt:
          | none => reactor-view-state(w)
          | some(drawFn) => reactor-view-image(drawFn(w))
        end
    end
  end,
  method react(self, ev :: Event) -> Reactor<W>:
    if self.is-stopped():
      self
    else:
      cases (Reactor<W>) self:
        | reactor-impl(w, onTickOpt, spt, _, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, _, _, _, evHandlers, _, _) =>
          cases (Event) ev:
            | time-tick =>
              nextW = cases (Option<(W -> W)>) onTickOpt:
                | none => w
                | some(f) => f(w)
              end
              apply-transition-and-project(self, nextW, none, none)
            | keypress(k) =>
              nextW = cases (Option<(W, String -> W)>) onKeyOpt:
                | none => raise("No on-key handler defined")
                | some(f) => f(w, k)
              end
              apply-transition-and-project(self, nextW, none, none)
            | mouse(mx, my, kind) =>
              nextW = cases (Option<(W, Number, Number, String -> W)>) onMouseOpt:
                | none => raise("No on-mouse handler defined")
                | some(f) => f(w, mx, my, kind)
              end
              apply-transition-and-project(self, nextW, none, none)
            | raw-key(sym, code, k, action, mods) =>
              nextW = cases (Option<(W, RawKeyEvent -> W)>) onRawKeyOpt:
                | some(rawFn) =>
                  rawFn(w, { symbol: sym, code: code, key: k, action: action, modifiers: mods })
                | none =>
                  if (action == "keyup") or (action == "key-up"):
                    cases (Option<(W, String -> W)>) onKeyRelOpt:
                      | none => w
                      | some(f) => f(w, k)
                    end
                  else:
                    cases (Option<(W, String -> W)>) onKeyOpt:
                      | none => raise("No on-key handler defined")
                      | some(f) => f(w, k)
                    end
                  end
              end
              apply-transition-and-project(self, nextW, none, none)
            | custom-event(targetId, srcName, deliverFn, clearFn) =>
              fun collect-matching(
                  rem :: List<EventHandler<W>>,
                  idx :: Number
                ) -> List<{ Number; EventHandler<W> }>:
                cases (List<EventHandler<W>>) rem:
                  | empty => empty
                  | link(hd, tl) =>
                    matches = cases (EventHandler<W>) hd:
                      | on-handler(_, s, _, _, _, _) => source-id-of(s) == targetId
                      | on-to-handler(_, s, _, _, _, _, _) => source-id-of(s) == targetId
                      | to-handler(_, _, _, _, _) => false
                    end
                    if matches:
                      link({ idx; hd }, collect-matching(tl, idx + 1))
                    else:
                      collect-matching(tl, idx + 1)
                    end
                end
              end
              matched = collect-matching(evHandlers, 0)
              cases (List<{ Number; EventHandler<W> }>) matched:
                | empty =>
                  raise("No on-event handler defined for the event source \"" + srcName + "\"")
                | link(_, _) =>
                  block:
                    deliverFn()
                    fun dispatch-all(
                        rem :: List<{ Number; EventHandler<W> }>,
                        curR :: Reactor<W>
                      ) -> Reactor<W>:
                      cases (List<{ Number; EventHandler<W> }>) rem:
                        | empty => curR
                        | link(pair, tl) =>
                          bIdx = pair.{0}
                          bHandler = pair.{1}
                          curW = curR.get-value()
                          nextR = cases (EventHandler<W>) bHandler:
                            | on-handler(_, _, stepSlotFn, _, _, _) =>
                              nw = stepSlotFn(curW)
                              apply-transition-and-project(curR, nw, none, none)
                            | on-to-handler(_, _, _, stepReplySlotFn, _, _, _) =>
                              res = stepReplySlotFn(curW)
                              apply-transition-and-project(curR, res.{0}, some({ bIdx; bHandler; res.{1} }), none)
                            | to-handler(_, _, _, _, _) => curR
                          end
                          dispatch-all(tl, nextR)
                      end
                    end
                    finalR = dispatch-all(matched, self)
                    clearFn()
                    finalR
                  end
              end
          end
      end
    end
  end,
  method start-trace(self) -> Reactor<W>:
    cases (Reactor<W>) self:
      | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, _, _) =>
        reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, some([list: w]), empty)
    end
  end,
  method stop-trace(self) -> Reactor<W>:
    cases (Reactor<W>) self:
      | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, _, _) =>
        reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, none, empty)
    end
  end,
  method get-trace(self) -> List<W>:
    cases (Reactor<W>) self:
      | reactor-impl(_, _, _, _, _, _, _, _, _, _, _, _, traceOpt, _) =>
        cases (Option<List<W>>) traceOpt:
          | none => raise("Tried to get trace of a reactor when tracing was not started")
          | some(revHist) => revHist.reverse()
        end
    end
  end,
  method get-trace-as-table(self) -> OrderedTable<{ tick :: Number, state :: W }>:
    trace-list-to-table(self.get-trace())
  end,
  method get-message-trace-as-table(self) -> OrderedTable<{ tick :: Number, handler :: EventHandler<W>, message :: Any }>:
    cases (Reactor<W>) self:
      | reactor-impl(_, _, _, _, _, _, _, _, _, _, _, _, traceOpt, revMsgs) =>
        cases (Option<List<W>>) traceOpt:
          | none => raise("Tried to get the message trace of a reactor that isn't tracing; try calling start-trace() first")
          | some(_) => msg-trace-list-to-table(revMsgs.reverse())
        end
    end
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
    cases (Reactor<W>) self:
      | reactor-impl(w0, _, _, _, _, _, _, _, _, _, ttl, evHandlers, traceOpt0, revMsgs0) =>
        bindingSpecs = build-binding-specs(evHandlers)
        if RL.has-custom-interact():
          isTr = is-some(traceOpt0)
          baseLen = cases (Option<List<W>>) traceOpt0:
            | none => 0
            | some(rh) => rh.length()
          end
          customRes = RL.run-custom-interact(w0, bindingSpecs, isTr, baseLen)
          finalW = customRes.{0}
          nextTraceOpt = cases (Option<List<W>>) traceOpt0:
            | none => none
            | some(rh) =>
              some(customRes.{1}.reverse().append(rh))
          end
          nextRevMsgs =
            if isTr and is-link(evHandlers):
              customRes.{2}.reverse().append(revMsgs0)
            else:
              revMsgs0
            end
          cases (Reactor<W>) self:
            | reactor-impl(_, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, _, _, _, _) =>
              reactor-impl(finalW, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, nextTraceOpt, nextRevMsgs)
          end
        else:
          fun step-loop(handle :: Number, cur :: Reactor<W>, view :: Any) -> Reactor<W>:
            stopped = cur.is-stopped()
            cases (Reactor<W>) cur:
              | reactor-impl(curW, onTickOpt, spt, _, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, _, cws, _, curHandlers, _, _) =>
                effSpt = cases (Option<(W -> W)>) onTickOpt:
                  | none => 0
                  | some(_) => spt
                end
                ev = RL.reactor-step(handle, view, effSpt, stopped, cws)
                kind = ev.{0}
                if stopped or (kind == "stop"):
                  cur
                else if kind == "tick":
                  nextW = cases (Option<(W -> W)>) onTickOpt:
                    | none => curW
                    | some(f) => f(curW)
                  end
                  next = apply-transition-and-project(cur, nextW, none, some(handle))
                  step-loop(handle, next, next._host-view())
                else if kind == "custom":
                  bIdx = ev.{2}
                  payload = ev.{5}
                  if (bIdx >= 0) and (bIdx < curHandlers.length()):
                    bHandler = curHandlers.get(bIdx)
                    next = cases (EventHandler<W>) bHandler:
                      | on-handler(_, _, stepSlotFn, deliverHostFn, _, _) =>
                        block:
                          deliverHostFn(payload)
                          nw = stepSlotFn(curW)
                          apply-transition-and-project(cur, nw, none, some(handle))
                        end
                      | on-to-handler(_, _, _, stepReplySlotFn, deliverHostFn, _, _) =>
                        block:
                          deliverHostFn(payload)
                          res = stepReplySlotFn(curW)
                          apply-transition-and-project(cur, res.{0}, some({ bIdx; bHandler; res.{1} }), some(handle))
                        end
                      | to-handler(_, _, _, _, _) => cur
                    end
                    step-loop(handle, next, next._host-view())
                  else:
                    step-loop(handle, cur, view)
                  end
                else if kind == "keypress":
                  k = ev.{1}
                  sym = if ev.{4} == "": k else: ev.{4} end
                  mods = unpack-modifiers(ev.{3})
                  afterKey = cases (Option<(W, String -> W)>) onKeyOpt:
                    | none => cur
                    | some(f) => apply-transition-and-project(cur, f(curW, k), none, some(handle))
                  end
                  afterRaw = cases (Option<(W, RawKeyEvent -> W)>) onRawKeyOpt:
                    | none => afterKey
                    | some(rawFn) =>
                      nw = rawFn(afterKey.get-value(), { symbol: sym, code: ev.{2}, key: k, action: "keydown", modifiers: mods })
                      apply-transition-and-project(afterKey, nw, none, some(handle))
                  end
                  if is-some(onKeyOpt) or is-some(onRawKeyOpt):
                    step-loop(handle, afterRaw, afterRaw._host-view())
                  else:
                    step-loop(handle, cur, view)
                  end
                else if kind == "keyup":
                  k = ev.{1}
                  sym = if ev.{4} == "": k else: ev.{4} end
                  mods = unpack-modifiers(ev.{3})
                  afterRel = cases (Option<(W, String -> W)>) onKeyRelOpt:
                    | none => cur
                    | some(f) => apply-transition-and-project(cur, f(curW, k), none, some(handle))
                  end
                  afterRaw = cases (Option<(W, RawKeyEvent -> W)>) onRawKeyOpt:
                    | none => afterRel
                    | some(rawFn) =>
                      nw = rawFn(afterRel.get-value(), { symbol: sym, code: ev.{2}, key: k, action: "keyup", modifiers: mods })
                      apply-transition-and-project(afterRel, nw, none, some(handle))
                  end
                  if is-some(onKeyRelOpt) or is-some(onRawKeyOpt):
                    step-loop(handle, afterRaw, afterRaw._host-view())
                  else:
                    step-loop(handle, cur, view)
                  end
                else if kind == "mouse":
                  cases (Option<(W, Number, Number, String -> W)>) onMouseOpt:
                    | none => step-loop(handle, cur, view)
                    | some(f) =>
                      next = apply-transition-and-project(cur, f(curW, ev.{2}, ev.{3}, ev.{1}), none, some(handle))
                      step-loop(handle, next, next._host-view())
                  end
                else:
                  cur
                end
            end
          end
          initView = self._host-view()
          h = RL.reactor-open(ttl, initView, bindingSpecs)
          RL.reactor-guard(h, lam() -> Reactor<W>:
            afterInitProj =
              if h >= 0:
                project-only-live(self, h)
              else:
                self
              end
            step-loop(h, afterInitProj, initView)
          end)
        end
    end
  end,
  method interact-trace(self) -> OrderedTable<{ tick :: Number, state :: W }>:
    r1 = self.start-trace()
    r2 = r1.interact()
    r2.get-trace-as-table()
  end
end

fun project-only-live<W>(cur :: Reactor<W>, handle :: Number) -> Reactor<W>:
  cases (Reactor<W>) cur:
    | reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, traceOpt, revMsgs) =>
      isTr = is-some(traceOpt)
      curTick = cases (Option<List<W>>) traceOpt:
        | none => 0
        | some(rh) => rh.length() - 1
      end
      fun run-tos(
          rem :: List<EventHandler<W>>,
          idx :: Number,
          accMsgs :: List<{ Number; EventHandler<W>; Any }>
        ) -> List<{ Number; EventHandler<W>; Any }>:
        cases (List<EventHandler<W>>) rem:
          | empty => accMsgs
          | link(hd, tl) =>
            cases (EventHandler<W>) hd:
              | to-handler(_, _, projFn, _, _) =>
                block:
                  msg = projFn(w)
                  _ = RL.reactor-send-sink(handle, idx, msg)
                  nextAcc = if isTr: link({ curTick; hd; msg }, accMsgs) else: accMsgs end
                  run-tos(tl, idx + 1, nextAcc)
                end
              | else => run-tos(tl, idx + 1, accMsgs)
            end
        end
      end
      nextMsgs = run-tos(evHandlers, 0, revMsgs)
      reactor-impl(w, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, traceOpt, nextMsgs)
  end
end

fun apply-transition-and-project<W>(
    cur :: Reactor<W>,
    nextW :: W,
    extraReplyOpt :: Option<{ Number; EventHandler<W>; Any }>,
    liveHandleOpt :: Option<Number>
  ) -> Reactor<W>:
  cases (Reactor<W>) cur:
    | reactor-impl(_, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, traceOpt, revMsgs0) =>
      nextTrace = cases (Option<List<W>>) traceOpt:
        | none => none
        | some(rh) => some(link(nextW, rh))
      end
      isTr = is-some(nextTrace)
      nextTick = cases (Option<List<W>>) nextTrace:
        | none => 0
        | some(rh) => rh.length() - 1
      end
      revMsgs1 = cases (Option<{ Number; EventHandler<W>; Any }>) extraReplyOpt:
        | none => revMsgs0
        | some(rep) =>
          block:
            _ = cases (Option<Number>) liveHandleOpt:
              | none => nothing
              | some(h) => RL.reactor-send-sink(h, rep.{0}, rep.{2})
            end
            if isTr: link({ nextTick; rep.{1}; rep.{2} }, revMsgs0) else: revMsgs0 end
          end
      end
      fun run-tos(
          rem :: List<EventHandler<W>>,
          idx :: Number,
          accMsgs :: List<{ Number; EventHandler<W>; Any }>
        ) -> List<{ Number; EventHandler<W>; Any }>:
        cases (List<EventHandler<W>>) rem:
          | empty => accMsgs
          | link(hd, tl) =>
            cases (EventHandler<W>) hd:
              | to-handler(_, _, projFn, _, _) =>
                block:
                  msg = projFn(nextW)
                  _ = cases (Option<Number>) liveHandleOpt:
                    | none => nothing
                    | some(h) => RL.reactor-send-sink(h, idx, msg)
                  end
                  nextAcc = if isTr: link({ nextTick; hd; msg }, accMsgs) else: accMsgs end
                  run-tos(tl, idx + 1, nextAcc)
                end
              | else => run-tos(tl, idx + 1, accMsgs)
            end
        end
      end
      revMsgs2 = run-tos(evHandlers, 0, revMsgs1)
      reactor-impl(nextW, onTickOpt, spt, toDrawOpt, onKeyOpt, onKeyRelOpt, onRawKeyOpt, onMouseOpt, stopWhenOpt, cws, ttl, evHandlers, nextTrace, revMsgs2)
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
  reactor-impl(init, on-tick, seconds-per-tick, to-draw, on-key, none, none, on-mouse, stop-when, close-when-stop, title, empty, none, empty)
end

fun make-reactor-raw<W>(
    init :: W,
    on-tick :: Option<(W -> W)>,
    seconds-per-tick :: Number,
    to-draw :: Option<(W -> I.Image)>,
    on-key :: Option<(W, String -> W)>,
    on-raw-key :: Option<(W, RawKeyEvent -> W)>,
    on-mouse :: Option<(W, Number, Number, String -> W)>,
    stop-when :: Option<(W -> Boolean)>,
    close-when-stop :: Boolean,
    title :: String) -> Reactor<W>:
  reactor-impl(init, on-tick, seconds-per-tick, to-draw, on-key, none, on-raw-key, on-mouse, stop-when, close-when-stop, title, empty, none, empty)
end

fun make-reactor-events<W>(
    init :: W,
    on-tick :: Option<(W -> W)>,
    seconds-per-tick :: Number,
    to-draw :: Option<(W -> I.Image)>,
    on-key :: Option<(W, String -> W)>,
    on-raw-key :: Option<(W, RawKeyEvent -> W)>,
    on-mouse :: Option<(W, Number, Number, String -> W)>,
    stop-when :: Option<(W -> Boolean)>,
    close-when-stop :: Boolean,
    title :: String,
    event-handlers :: List<EventHandler<W>>) -> Reactor<W>:
  reactor-impl(init, on-tick, seconds-per-tick, to-draw, on-key, none, on-raw-key, on-mouse, stop-when, close-when-stop, title, event-handlers, none, empty)
end

fun make-reactor-ext<W>(
    init :: W,
    on-tick :: Option<(W -> W)>,
    seconds-per-tick :: Number,
    to-draw :: Option<(W -> I.Image)>,
    on-key :: Option<(W, String -> W)>,
    on-key-release :: Option<(W, String -> W)>,
    on-mouse :: Option<(W, Number, Number, String -> W)>,
    stop-when :: Option<(W -> Boolean)>,
    close-when-stop :: Boolean,
    title :: String) -> Reactor<W>:
  reactor-impl(init, on-tick, seconds-per-tick, to-draw, on-key, on-key-release, none, on-mouse, stop-when, close-when-stop, title, empty, none, empty)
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

fun get-message-trace-as-table<W>(r :: Reactor<W>) -> OrderedTable<{ tick :: Number, handler :: EventHandler<W>, message :: Any }>:
  r.get-message-trace-as-table()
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

_internal-hooks :: Any = {
  alloc-id: alloc-id,
  mk-source: lam(id :: Number, nm :: String, constr :: String, args :: List<Any>, decode :: (Any -> Any)) -> EventSource<Any>:
    event-source-impl(id, nm, constr, args, [raw-array: none], decode)
  end,
  source-id: lam(v :: EventSource<Any>) -> Number:
    source-id-of(v)
  end,
  is-source: is-EventSource,
  mk-sink: lam(id :: Number, nm :: String, constr :: String, args :: List<Any>) -> EventSink<Any>:
    event-sink-impl(id, nm, constr, args, [raw-array:])
  end,
  sink-id: lam(v :: EventSink<Any>) -> Number:
    sink-id-of(v)
  end,
  is-sink: is-EventSink,
  is-reactor: is-Reactor,
  methods: {
    interact: interact<Any>,
    react: react<Any>,
    get-value: get-value<Any>,
    get-instance: get-instance<Any>,
    is-stopped: is-stopped<Any>,
    draw: draw<Any>,
    start-trace: start-trace<Any>,
    stop-trace: stop-trace<Any>,
    get-trace: get-trace<Any>,
    get-trace-as-table: get-trace-as-table<Any>,
    get-message-trace-as-table: get-message-trace-as-table<Any>,
    simulate-trace: simulate-trace<Any>,
    interact-trace: interact-trace<Any>
  }
}
