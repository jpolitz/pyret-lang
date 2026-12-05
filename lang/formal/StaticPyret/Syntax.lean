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

structure VariantDecl where
  name        : String
  isSingleton : Bool
  fields      : List (String × Ty)
  deriving Repr, BEq, Inhabited

structure AdtDecl where
  name      : String
  variances : List Variance
  variants  : List VariantDecl
  deriving Repr, BEq, Inhabited

abbrev Adts := List AdtDecl

inductive Expr where
  | bvar      : Nat → Expr
  | gvar      : Nat → Expr
  | lit       : Lit → Expr
  | lam       : List Ty → Expr → Expr
  | recLam    : List (Nat × List Ty × Ty) → List Expr → Nat → List Ty → Expr
  | letrec    : List (Nat × List Ty × Ty) → List Expr → Expr → Expr
  | methVal   : Ty → List Ty → Expr → Expr
  | tyLam     : Expr → Expr
  | tyApp     : Expr → Ty → Expr
  | fold      : Ty → Expr → Expr
  | unfold    : Expr → Expr
  | tuple     : Option Nat → List Expr → Expr
  | tupleGet  : Expr → Nat → Expr
  | record    : Option Nat → List (String × Expr) → Expr
  | getField  : Expr → String → Expr
  | adtCtor   : Nat → Nat → List Ty → Option Nat → List Expr → Expr
  | cases_    : Nat → List Ty → Ty → Expr → List (Nat × Expr) → Option Expr → Expr
  | isAdt     : Nat → Expr → Expr
  | isVariant : Nat → Nat → Expr → Expr
  | app       : Expr → List Expr → Expr
  | primApp   : Prim → List Expr → Expr
  | let_      : Ty → Expr → Expr → Expr
  | if_       : Expr → Expr → Expr → Expr
  | seq       : Expr → Expr → Expr
  | sub       : Expr → Ty → Expr
  | raise     : Expr → Expr
  deriving Repr, BEq, Inhabited

mutual
def isVal : Expr → Bool
  | .lit _                 => true
  | .lam _ _               => true
  | .recLam _ _ _ _        => true
  | .methVal _ _ _         => true
  | .tyLam _               => true
  | .fold _ e              => isVal e
  | .tuple (some _) es     => isValList es
  | .record (some _) fs    => isValFields fs
  | .adtCtor _ _ _ (some _) es => isValList es
  | _                      => false

def isValList : List Expr → Bool
  | [] => true
  | e :: es => isVal e && isValList es

def isValFields : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: fs => isVal e && isValFields fs
end

mutual
def isPolySafe : Expr → Bool
  | .lit _               => true
  | .lam _ _             => true
  | .recLam _ _ _ _      => true
  | .methVal _ _ _       => true
  | .tyLam e             => isPolySafe e
  | .fold _ e            => isPolySafe e
  | .sub e _             => isPolySafe e
  | .adtCtor _ _ _ _ []  => true
  | _                    => false
end

structure DefEntry where
  ty   : Ty
  body : Expr
  deriving Repr, BEq, Inhabited

abbrev Defs := List DefEntry

structure Program where
  adts   : Adts
  defs   : Defs
  main   : Expr
  mainTy : Ty
  deriving Repr, BEq, Inhabited

end StaticPyret
