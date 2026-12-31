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
  | str     : PString → Lit
  | bool    : Bool → Lit
  | nothing : Lit
  deriving Repr, DecidableEq, BEq, Inhabited

structure VariantDecl where
  name        : PString
  isSingleton : Bool
  fields      : List (PString × Ty)
  deriving Repr, BEq, Inhabited

structure AdtEqualsHook where
  defIdx      : Nat
  eqResAdtId  : Nat
  eqModeAdtId : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

structure AdtDecl where
  name       : PString
  variances  : List Variance
  variants   : List VariantDecl
  equalsHook : Option AdtEqualsHook := none
  deriving Repr, BEq, Inhabited

abbrev Adts := List AdtDecl

structure RefineDecl where
  name        : PString
  variances   : List Variance
  valParamTys : List Ty
  baseTy      : Ty
  predDefIdx  : Option Nat := none
  deriving Repr, BEq, Inhabited

abbrev Refines := List RefineDecl

inductive GroundTag where
  | num
  | str
  | bool
  | nothing
  | adt0 : Nat → GroundTag
  deriving Repr, DecidableEq, BEq, Inhabited

def GroundTag.toTy : GroundTag → Ty
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .adt0 adtId => .data adtId []

def validGroundTag (Δ : Adts) : GroundTag → Bool
  | .num | .str | .bool | .nothing => true
  | .adt0 adtId =>
    match Δ[adtId]? with
    | some adt => adt.variances.isEmpty
    | none => false

abbrev RecSig := List PolyBinder × List Ty × Ty

abbrev FieldPolyInst := PString × List PolyArg × List Ty

def lookupFieldInst : List FieldPolyInst → PString → Option (List PolyArg × List Ty)
  | [], _ => none
  | (k', pArgs, ps) :: rest, k =>
    if k' == k then some (pArgs, ps) else lookupFieldInst rest k

inductive Expr where
  | bvar              : Nat → Expr
  | gvar              : Nat → Expr
  | lit               : Lit → Expr
  | lam               : List Ty → Expr → Expr
  | recLam            : List RecSig → List Expr → Nat → List PolyArg → Expr
  | letrec            : List RecSig → List Expr → Expr → Expr
  | methVal           : Ty → Expr → Expr
  | tyLam             : Expr → Expr
  | tyApp             : Expr → Ty → Expr
  | keyLam            : List ColKey → Expr → Expr
  | keyApp            : Expr → ColKey → Expr
  | rowLam            : List ColKey → Expr → Expr
  | rowApp            : Expr → Schema → Expr
  | fold              : Ty → Expr → Expr
  | unfold            : Expr → Expr
  | tuple             : Option Nat → List Expr → Expr
  | tupleGet          : Expr → Nat → Expr
  | record            : Option Nat → List (PString × Expr) → Expr
  | recExtend         : Expr → List (PString × Expr) → Expr
  | instFields        : Expr → List FieldPolyInst → Expr
  | getField          : Expr → PString → Expr
  | getFieldDirect    : Expr → PString → Expr
  | rowLit            : Option Nat → List (PString × Expr) → Expr
  | rowLit1           : Expr → Expr → Expr
  | rowGet            : Expr → Expr → Expr
  | rowHas            : Expr → Expr → Expr
  | rowColCount       : Expr → Expr
  | rowColNameN       : Expr → Expr → Expr
  | tableLit          : Option Nat → List PString → List Ty → List (List Expr) → Expr
  | tableEmpty1       : Expr → Ty → Expr
  | tableEmptyFromRow : Expr → Expr
  | tableLen          : Expr → Expr
  | tableColCount     : Expr → Expr
  | tableColNameN     : Expr → Expr → Expr
  | tableRowN         : Expr → Expr → Expr
  | tableCell         : Expr → Expr → Expr → Expr
  | tableCellIndex    : Expr → Expr → Expr → Expr
  | tableRow          : Expr → List Expr → Expr
  | tableEmpty        : Expr → Expr
  | tableAddRow       : Expr → Expr → Expr
  | tableStack        : Expr → Expr → Expr
  | tableHConcat      : Expr → Expr → Expr
  | tableReplaceCol   : Expr → Expr → Expr → Expr
  | tableDrop         : Expr → Expr → Expr
  | tableRename       : Expr → Expr → Expr → Expr
  | tableSelect       : Expr → List Expr → Expr
  | refVal            : Nat → Expr
  | allocRef          : Ty → Expr → Expr
  | allocUninit       : Ty → Expr
  | deref             : Expr → Expr
  | setRef            : Expr → Expr → Expr
  | arrVal            : Nat → Expr
  | rawArrayLit       : Ty → List Expr → Expr
  | rawArrayOf        : Ty → Expr → Expr → Expr
  | rawArrayGet       : Expr → Expr → Expr
  | rawArraySet       : Expr → Expr → Expr → Expr
  | rawArrayLen       : Expr → Expr
  | adtCtor           : Nat → Nat → List Ty → Option Nat → List Expr → Expr
  | cases_            : Nat → List Ty → Ty → Expr → List (Nat × Expr) → Option Expr → Expr
  | isAdt             : Nat → Expr → Expr
  | isVariant         : Nat → Nat → Expr → Expr
  | asTag             : GroundTag → Expr → Expr → Expr
  | app               : Expr → List Expr → Expr
  | primApp           : Prim → List Expr → Expr
  | eqStep            : Nat → Nat → Nat → List Expr → Expr
  | let_              : Ty → Expr → Expr → Expr
  | if_               : Expr → Expr → Expr → Expr
  | seq               : Expr → Expr → Expr
  | sub               : Expr → Ty → Expr
  | tryCatch          : Expr → Expr → Expr
  | raise             : Expr → Expr
  | unverifiedCast    : Ty → PString → Expr → Expr → Expr
  | verifiedCast      : Ty → PString → Expr → Expr → Expr
  deriving Repr, BEq, Inhabited

def predicateFailureMsg (lbl : PString) : PString :=
  "Predicate failure for " ++ lbl

mutual
def isVal : Expr → Bool
  | .lit _                     => true
  | .lam _ _                   => true
  | .recLam _ _ _ _            => true
  | .methVal _ _               => true
  | .tyLam _                   => true
  | .keyLam _ _                => true
  | .rowLam _ _                => true
  | .fold _ e                  => isVal e
  | .tuple (some _) es         => isValList es
  | .record (some _) fs        => isValFields fs
  | .rowLit (some _) fs        => isValFields fs
  | .tableLit (some _) _ _ rs  => isValRows rs
  | .refVal _                  => true
  | .arrVal _                  => true
  | .adtCtor _ _ _ (some _) es => isValList es
  | _                          => false

def isValList : List Expr → Bool
  | [] => true
  | e :: es => isVal e && isValList es

def isValFields : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => isVal e && isValFields fs

def isValRows : List (List Expr) → Bool
  | [] => true
  | r :: rs => isValList r && isValRows rs
end

def lookupFieldExpr : List (PString × Expr) → PString → Option Expr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupFieldExpr rest k

def pickRecordFields (vfs : List (PString × Expr)) : List PString → Option (List (PString × Expr))
  | [] => some []
  | k :: ks =>
    match lookupFieldExpr vfs k, pickRecordFields vfs ks with
    | some v, some rest => some ((k, v) :: rest)
    | _, _ => none

def peelWrappers : Expr → Expr
  | .fold _ e => peelWrappers e
  | .tyLam e => peelWrappers e
  | .keyLam _ e => peelWrappers e
  | .rowLam _ e => peelWrappers e
  | e => e

def isFuncVal (v : Expr) : Bool :=
  match peelWrappers v with
  | .lam _ _ => true
  | .recLam _ _ _ _ => true
  | _ => false

def isMethVal (v : Expr) : Bool :=
  match peelWrappers v with
  | .methVal _ _ => true
  | _ => false

def isMethFnLam : Expr → Bool
  | .lam _ _ => true
  | .sub e _ | .instFields e _ | .tyApp e _ | .keyApp e _ | .rowApp e _ | .fold _ e | .unfold e => isMethFnLam e
  | .tyLam e | .keyLam _ e | .rowLam _ e => isMethFnLam e
  | _ => false

def filterTypedRecordVals : List (PString × Expr) → List Expr
  | [] => []
  | (_, e) :: rest =>
    if isFuncVal e || isMethVal e then filterTypedRecordVals rest
    else e :: filterTypedRecordVals rest

def noWrapperBVar : Expr → Bool
  | .bvar _ => false
  | .fold _ e | .tyLam e | .keyLam _ e | .rowLam _ e => noWrapperBVar e
  | _ => true

def noWrapperBVarFields : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => noWrapperBVar e && noWrapperBVarFields fs

mutual
def isPolySafe : Expr → Bool
  | .lit _               => true
  | .lam _ _             => true
  | .recLam _ _ _ _      => true
  | .methVal _ _         => true
  | .tyLam e             => isPolySafe e
  | .keyLam _ e          => isPolySafe e
  | .rowLam _ e          => isPolySafe e
  | .fold _ e            => isPolySafe e
  | .sub e _             => isPolySafe e
  | .adtCtor _ _ _ (some _) [] => true
  | _                    => false
end

structure DefEntry where
  ty   : Ty
  body : Expr
  deriving Repr, BEq, Inhabited

abbrev Defs := List DefEntry

inductive StoreCell where
  | refCell : Ty → Option Expr → StoreCell
  | arrCell : Ty → List Expr → StoreCell
  deriving Repr, BEq, Inhabited

abbrev Store := List StoreCell

structure Program where
  adts    : Adts
  refines : Refines := []
  defs    : Defs
  main    : Expr
  mainTy  : Ty
  deriving Repr, BEq, Inhabited

inductive TopDecl where
  | funGroup (defs : List DefEntry)
  | valDecl  (ty : Ty) (init : Expr)
  deriving Repr, BEq, Inhabited

structure ModuleUnit where
  name        : PString
  baseAdts    : Nat
  baseRefines : Nat := 0
  baseDefs    : Nat
  adts        : Adts
  refines     : Refines := []
  decls       : List TopDecl
  main        : Option (Expr × Ty)
  deriving Repr, BEq, Inhabited

end StaticPyret
