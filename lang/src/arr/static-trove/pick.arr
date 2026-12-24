use static global

provide *
provide-types *

data Pick<A, B>:
  | pick-none
  | pick-some(elt :: A, rest :: B)
end
