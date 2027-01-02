use static global

provide *
provide-types *

type Modifiers = {
  shift :: Boolean,
  alt :: Boolean,
  meta :: Boolean,
  control :: Boolean
}

type RawKeyEvent = {
  symbol :: String,
  code :: Number,
  key :: String,
  action :: String,
  modifiers :: Modifiers
}

data Event:
  | time-tick
  | mouse(x :: Number, y :: Number, kind :: String)
  | keypress(key :: String)
  | raw-key(symbol :: String, code :: Number, key :: String, action :: String, modifiers :: Modifiers)
  | custom-event(source-id :: Number, source-name :: String, deliver :: (-> Nothing), clear :: (-> Nothing))
end

data RawKeyEventType:
  | key-up
  | key-down
  | key-press
end
