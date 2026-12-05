namespace StaticPyret

inductive Ty where
  | num     : Ty
  | str     : Ty
  | bool    : Ty
  | nothing : Ty
  | top     : Ty
  | bot     : Ty
  | arrow   : List Ty → Ty → Ty
  | union   : Ty → Ty → Ty
  deriving Repr, BEq, Inhabited

end StaticPyret
