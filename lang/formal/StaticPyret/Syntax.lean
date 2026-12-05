import StaticPyret.Types
import StaticPyret.PrimId

namespace StaticPyret

inductive NumVal where
  | exact : Int → Nat → NumVal
  | rough : UInt64 → NumVal
  deriving Repr, DecidableEq, BEq, Inhabited

def mkExact (n : Int) (d : Nat) : NumVal :=
  let d' := if d == 0 then 1 else d
  if n == 0 then
    .exact 0 1
  else
    let g := Nat.gcd n.natAbs d'
    .exact (n / Int.ofNat g) (d' / g)

inductive Lit where
  | num     : NumVal → Lit
  | str     : String → Lit
  | bool    : Bool → Lit
  | nothing : Lit
  deriving Repr, DecidableEq, BEq, Inhabited

inductive Expr where
  | bvar    : Nat → Expr
  | gvar    : Nat → Expr
  | lit     : Lit → Expr
  | lam     : List Ty → Expr → Expr
  | recLam  : List (List Ty × Ty) → List Expr → Nat → Expr
  | letrec  : List (List Ty × Ty) → List Expr → Expr → Expr
  | app     : Expr → List Expr → Expr
  | primApp : Prim → List Expr → Expr
  | let_    : Ty → Expr → Expr → Expr
  | if_     : Expr → Expr → Expr → Expr
  | seq     : Expr → Expr → Expr
  | sub     : Expr → Ty → Expr
  | raise   : Expr → Expr
  deriving Repr, BEq, Inhabited

def isVal : Expr → Bool
  | .lit _          => true
  | .lam _ _        => true
  | .recLam _ _ _   => true
  | _               => false

structure DefEntry where
  ty   : Ty
  body : Expr
  deriving Repr, BEq, Inhabited

abbrev Defs := List DefEntry

structure Program where
  defs   : Defs
  main   : Expr
  mainTy : Ty
  deriving Repr, BEq, Inhabited

end StaticPyret
