use context static-pyret
provide:
  d, is-d,
  type D as Q, type N
end

data D:
  | d
end

type N = D
