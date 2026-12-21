use static global

provide *
provide-types *

data Option<A>:
  | none with:
    method or-else(self :: Option<A>, v :: A) -> A:
      v
    end,
    method and-then<B>(self :: Option<A>, f :: (A -> B)) -> Option<B>:
      none
    end
  | some(value :: A) with:
    method or-else(self :: Option<A>, v :: A) -> A:
      self.value
    end,
    method and-then<B>(self :: Option<A>, f :: (A -> B)) -> Option<B>:
      some(f(self.value))
    end
end
