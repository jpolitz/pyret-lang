use context static-pyret
import file("provide-data-star.arr") as Data

include from Data:
  data *
end

check:
  d :: D = x
  e :: E = y(1, 2)
  is-x satisfies is-function
  is-y satisfies is-function
end
