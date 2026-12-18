use context static-pyret
provide: f end

data Data:
  | c(x :: Number)
end

fun f() -> Data:
  c(10)
end
