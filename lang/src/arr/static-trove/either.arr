use static global

provide *
provide-types *

data Either<A, B>:
  | left(v :: A)
  | right(v :: B)
end
