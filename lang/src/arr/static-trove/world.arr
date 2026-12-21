use static global

provide *
provide-types *

include image
include option
include lists
include reactors

data WorldConfig<W>:
  | wc-on-tick(fn :: (W -> W), secs :: Number)
  | wc-to-draw(fn :: (W -> Image))
  | wc-on-key(fn :: (W, String -> W))
  | wc-on-key-release(fn :: (W, String -> W))
  | wc-on-mouse(fn :: (W, Number, Number, String -> W))
  | wc-stop-when(fn :: (W -> Boolean))
  | wc-close-when-stop(close :: Boolean)
end

fun is-world-config(v :: Any) -> Boolean:
  is-WorldConfig(v)
end

fun on-tick<W>(fn :: (W -> W)) -> WorldConfig<W>:
  wc-on-tick(fn, 1 / 28)
end

fun on-tick-n<W>(fn :: (W -> W), secs :: Number) -> WorldConfig<W>:
  wc-on-tick(fn, secs)
end

fun to-draw<W>(fn :: (W -> Image)) -> WorldConfig<W>:
  wc-to-draw(fn)
end

fun on-key<W>(fn :: (W, String -> W)) -> WorldConfig<W>:
  wc-on-key(fn)
end

fun on-key-release<W>(fn :: (W, String -> W)) -> WorldConfig<W>:
  wc-on-key-release(fn)
end

fun on-mouse<W>(fn :: (W, Number, Number, String -> W)) -> WorldConfig<W>:
  wc-on-mouse(fn)
end

fun stop-when<W>(fn :: (W -> Boolean)) -> WorldConfig<W>:
  wc-stop-when(fn)
end

fun close-when-stop<W>(close :: Boolean) -> WorldConfig<W>:
  wc-close-when-stop(close)
end

fun big-bang<W>(init :: W, handlers :: List<WorldConfig<W>>) -> W block:
  var tick-opt :: Option<(W -> W)> = none
  var secs :: Number = 1 / 28
  var draw-opt :: Option<(W -> Image)> = none
  var key-opt :: Option<(W, String -> W)> = none
  var key-rel-opt :: Option<(W, String -> W)> = none
  var mouse-opt :: Option<(W, Number, Number, String -> W)> = none
  var stop-opt :: Option<(W -> Boolean)> = none
  var cws :: Boolean = false
  fun walk(rem :: List<WorldConfig<W>>) -> Nothing:
    cases (List<WorldConfig<W>>) rem:
      | empty => nothing
      | link(hd, tl) =>
        block:
          cases (WorldConfig<W>) hd:
            | wc-on-tick(f, s) =>
              block:
                tick-opt := some(f)
                secs := s
              end
            | wc-to-draw(f) => draw-opt := some(f)
            | wc-on-key(f) => key-opt := some(f)
            | wc-on-key-release(f) => key-rel-opt := some(f)
            | wc-on-mouse(f) => mouse-opt := some(f)
            | wc-stop-when(f) => stop-opt := some(f)
            | wc-close-when-stop(b) => cws := b
          end
          walk(tl)
        end
    end
  end
  walk(handlers)
  r = make-reactor-ext(init, tick-opt, secs, draw-opt, key-opt, key-rel-opt, mouse-opt, stop-opt, cws, "pyret-world")
  r.interact().get-value()
end
