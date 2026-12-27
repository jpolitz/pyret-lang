namespace StaticPyret

structure PString where
  units : Array UInt16
  deriving Repr, DecidableEq, Inhabited

instance : BEq PString where
  beq a b := decide (a = b)

instance : LawfulBEq PString where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace PString

def empty : PString := ⟨#[]⟩

def size (s : PString) : Nat := s.units.size

def length (s : PString) : Nat := s.units.size

def isEmpty (s : PString) : Bool := s.units.isEmpty

def singleton (u : UInt16) : PString := ⟨#[u]⟩

def repeatUnit (n : Nat) (u : UInt16) : PString :=
  ⟨Array.mk (List.replicate n u)⟩

@[simp] theorem length_repeatUnit (n : Nat) (u : UInt16) :
    (repeatUnit n u).length = n := by
  simp [length, repeatUnit]

def ofString (s : String) : PString := Id.run do
  let mut out : Array UInt16 := #[]
  for c in s.toList do
    let cp := c.toNat
    if cp ≤ 0xFFFF then
      out := out.push cp.toUInt16
    else
      let adj := cp - 0x10000
      out := out.push (0xD800 + (adj >>> 10)).toUInt16
      out := out.push (0xDC00 + (adj &&& 0x3FF)).toUInt16
  return ⟨out⟩

def toAsciiString? (s : PString) : Option String := Id.run do
  let mut cs : List Char := []
  for i in [0:s.units.size] do
    let w := s.units[i]!.toNat
    if w ≤ 0x7F then
      cs := Char.ofNat w :: cs
    else
      return none
  return some (String.ofList cs.reverse)

def append (a b : PString) : PString := ⟨a.units ++ b.units⟩

def intercalate (sep : PString) : List PString → PString
  | [] => empty
  | [x] => x
  | x :: xs =>
    Id.run do
      let mut out := x.units
      for y in xs do
        out := out ++ sep.units
        out := out ++ y.units
      return ⟨out⟩

private def cmpLoop (a b : Array UInt16) : Nat → Nat → Ordering
  | 0, _ => compare a.size b.size
  | fuel + 1, i =>
    if ha : i < a.size then
      if hb : i < b.size then
        if a[i] < b[i] then .lt
        else if a[i] > b[i] then .gt
        else cmpLoop a b fuel (i + 1)
      else .gt
    else
      if i < b.size then .lt else .eq

def cmp (a b : PString) : Ordering :=
  cmpLoop a.units b.units (Nat.min a.units.size b.units.size + 1) 0

end PString

instance : Coe String PString where
  coe := PString.ofString

instance : Append PString where
  append := PString.append

instance : HAppend String PString PString where
  hAppend a b := PString.append (PString.ofString a) b

instance : HAppend PString String PString where
  hAppend a b := PString.append a (PString.ofString b)

inductive Variance where
  | cov
  | contra
  | inv
  | bivar
  deriving Repr, DecidableEq, BEq, Inhabited

inductive ColKey where
  | lit  : PString → ColKey
  | kvar : Nat → ColKey
  deriving Repr, DecidableEq, BEq, Inhabited

mutual
inductive RowTail where
  | closed : RowTail
  | slush  : Ty → RowTail
  | rvar   : Nat → RowTail
  deriving Repr, BEq, Inhabited

inductive Schema where
  | mk : List (ColKey × Ty) → RowTail → Bool → Schema
  deriving Repr, BEq, Inhabited

inductive Ty where
  | num       : Ty
  | str       : Ty
  | singStr   : ColKey → Ty
  | bool      : Ty
  | nothing   : Ty
  | top       : Ty
  | bot       : Ty
  | tvar      : Nat → Ty
  | arrow     : List Ty → Ty → Ty
  | meth      : Ty → Ty → Ty
  | forall_   : Ty → Ty
  | forallKey : List ColKey → Ty → Ty
  | forallRow : List ColKey → Ty → Ty
  | mu        : Ty → Ty
  | tuple     : List Ty → Ty
  | record    : List (PString × Ty) → Ty
  | openRec   : Schema → Ty
  | table     : Schema → Ty
  | row       : Schema → Ty
  | ref       : Ty → Ty
  | rawArray  : Ty → Ty
  | data      : Nat → List (Variance × Ty) → Ty
  | union     : Ty → Ty → Ty
  deriving Repr, BEq, Inhabited
end

def Schema.entries : Schema → List (ColKey × Ty)
  | .mk es _ _ => es

def Schema.tail : Schema → RowTail
  | .mk _ tl _ => tl

def Schema.ordered : Schema → Bool
  | .mk _ _ ord => ord

def Schema.withOrdered (s : Schema) (ord : Bool) : Schema :=
  match s with
  | .mk es tl _ => .mk es tl ord

inductive PolyBinder where
  | ty  : PolyBinder
  | key : List ColKey → PolyBinder
  | row : List ColKey → PolyBinder
  deriving Repr, BEq, Inhabited

inductive PolyArg where
  | ty  : Ty → PolyArg
  | key : ColKey → PolyArg
  | row : Schema → PolyArg
  deriving Repr, BEq, Inhabited

def liftTyRen (k : Nat) (ρ : Nat → Nat) : Nat → Nat :=
  fun i => if i < k then i else k + ρ (i - k)

def renameColKey (ρK : Nat → Nat) : ColKey → ColKey
  | .lit s => .lit s
  | .kvar i => .kvar (ρK i)

def renameColKeyList (ρK : Nat → Nat) : List ColKey → List ColKey
  | [] => []
  | k :: ks => renameColKey ρK k :: renameColKeyList ρK ks

def shiftKey (n : Nat) (k : ColKey) : ColKey :=
  renameColKey (fun i => i + n) k

def shiftKeyList (n : Nat) (ks : List ColKey) : List ColKey :=
  renameColKeyList (fun i => i + n) ks

mutual
def renameAll (ρT ρK ρR : Nat → Nat) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr k => .singStr (renameColKey ρK k)
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar (ρT i)
  | .arrow ps r => .arrow (renameAllList ρT ρK ρR ps) (renameAll ρT ρK ρR r)
  | .meth s fn => .meth (renameAll ρT ρK ρR s) (renameAll ρT ρK ρR fn)
  | .forall_ b => .forall_ (renameAll (liftTyRen 1 ρT) ρK ρR b)
  | .forallKey avoid b =>
    .forallKey (renameColKeyList ρK avoid) (renameAll ρT (liftTyRen 1 ρK) ρR b)
  | .forallRow avoid b =>
    .forallRow (renameColKeyList ρK avoid) (renameAll ρT ρK (liftTyRen 1 ρR) b)
  | .mu b => .mu (renameAll (liftTyRen 1 ρT) ρK ρR b)
  | .tuple ts => .tuple (renameAllList ρT ρK ρR ts)
  | .record fs => .record (renameAllFields ρT ρK ρR fs)
  | .openRec s => .openRec (renameAllSchema ρT ρK ρR s)
  | .table s => .table (renameAllSchema ρT ρK ρR s)
  | .row s => .row (renameAllSchema ρT ρK ρR s)
  | .ref t => .ref (renameAll ρT ρK ρR t)
  | .rawArray t => .rawArray (renameAll ρT ρK ρR t)
  | .data id args => .data id (renameAllVarList ρT ρK ρR args)
  | .union a b => .union (renameAll ρT ρK ρR a) (renameAll ρT ρK ρR b)

def renameAllRowTail (ρT ρK ρR : Nat → Nat) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (renameAll ρT ρK ρR t)
  | .rvar i => .rvar (ρR i)

def renameAllSchema (ρT ρK ρR : Nat → Nat) : Schema → Schema
  | .mk es tl ord =>
    .mk (renameAllKeyFields ρT ρK ρR es) (renameAllRowTail ρT ρK ρR tl) ord

def renameAllKeyFields (ρT ρK ρR : Nat → Nat) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (k, t) :: fs => (renameColKey ρK k, renameAll ρT ρK ρR t) :: renameAllKeyFields ρT ρK ρR fs

def renameAllList (ρT ρK ρR : Nat → Nat) : List Ty → List Ty
  | [] => []
  | t :: ts => renameAll ρT ρK ρR t :: renameAllList ρT ρK ρR ts

def renameAllFields (ρT ρK ρR : Nat → Nat) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: fs => (k, renameAll ρT ρK ρR t) :: renameAllFields ρT ρK ρR fs

def renameAllVarList (ρT ρK ρR : Nat → Nat) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs => (v, renameAll ρT ρK ρR t) :: renameAllVarList ρT ρK ρR vs
end

def renameTy (ρ : Nat → Nat) (t : Ty) : Ty :=
  renameAll ρ (fun i => i) (fun i => i) t

def renameTyList (ρ : Nat → Nat) (ts : List Ty) : List Ty :=
  renameAllList ρ (fun i => i) (fun i => i) ts

def renameTyFields (ρ : Nat → Nat) (fs : List (PString × Ty)) : List (PString × Ty) :=
  renameAllFields ρ (fun i => i) (fun i => i) fs

def renameTyVarList (ρ : Nat → Nat) (vs : List (Variance × Ty)) : List (Variance × Ty) :=
  renameAllVarList ρ (fun i => i) (fun i => i) vs

def shiftAll (dt dk dr : Nat) (t : Ty) : Ty :=
  renameAll (fun i => i + dt) (fun i => i + dk) (fun i => i + dr) t

def shiftSchemaAll (dt dk dr : Nat) (s : Schema) : Schema :=
  renameAllSchema (fun i => i + dt) (fun i => i + dk) (fun i => i + dr) s

def shiftTy (n : Nat) (t : Ty) : Ty :=
  shiftAll n 0 0 t

def idRowSubst : Nat → Schema :=
  fun i => .mk [] (.rvar i) false

def substColKey (σK : Nat → ColKey) : ColKey → ColKey
  | .lit s => .lit s
  | .kvar i => σK i

def substColKeyList (σK : Nat → ColKey) : List ColKey → List ColKey
  | [] => []
  | k :: ks => substColKey σK k :: substColKeyList σK ks

def liftTySubstAll (dt dk dr : Nat) (σT : Nat → Ty) : Nat → Ty :=
  fun i => if i < dt then .tvar i else shiftAll dt dk dr (σT (i - dt))

def liftKeySubstAll (dk : Nat) (σK : Nat → ColKey) : Nat → ColKey :=
  fun i => if i < dk then .kvar i else shiftKey dk (σK (i - dk))

def liftRowSubstAll (dt dk dr : Nat) (σR : Nat → Schema) : Nat → Schema :=
  fun i => if i < dr then .mk [] (.rvar i) false else shiftSchemaAll dt dk dr (σR (i - dr))

def liftTySubst (k : Nat) (σ : Nat → Ty) : Nat → Ty :=
  liftTySubstAll k 0 0 σ

mutual
def substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr k => .singStr (substColKey σK k)
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => σT i
  | .arrow ps r => .arrow (substAllList σT σK σR ps) (substAll σT σK σR r)
  | .meth s fn => .meth (substAll σT σK σR s) (substAll σT σK σR fn)
  | .forall_ b =>
    .forall_ (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) b)
  | .forallKey avoid b =>
    .forallKey (substColKeyList σK avoid)
      (substAll (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) b)
  | .forallRow avoid b =>
    .forallRow (substColKeyList σK avoid)
      (substAll (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) b)
  | .mu b =>
    .mu (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) b)
  | .tuple ts => .tuple (substAllList σT σK σR ts)
  | .record fs => .record (substAllFields σT σK σR fs)
  | .openRec s => .openRec (substAllSchema σT σK σR s)
  | .table s => .table (substAllSchema σT σK σR s)
  | .row s => .row (substAllSchema σT σK σR s)
  | .ref t => .ref (substAll σT σK σR t)
  | .rawArray t => .rawArray (substAll σT σK σR t)
  | .data id args => .data id (substAllVarList σT σK σR args)
  | .union a b => .union (substAll σT σK σR a) (substAll σT σK σR b)

def substAllSchema (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Schema → Schema
  | .mk es tl ord =>
    let es' := substAllKeyFields σT σK σR es
    match tl with
    | .closed => .mk es' .closed ord
    | .slush t => .mk es' (.slush (substAll σT σK σR t)) ord
    | .rvar i =>
      match σR i with
      | .mk res rtl _ => .mk (es' ++ res) rtl ord

def substAllKeyFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (k, t) :: fs => (substColKey σK k, substAll σT σK σR t) :: substAllKeyFields σT σK σR fs

def substAllList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : List Ty → List Ty
  | [] => []
  | t :: ts => substAll σT σK σR t :: substAllList σT σK σR ts

def substAllFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: fs => (k, substAll σT σK σR t) :: substAllFields σT σK σR fs

def substAllVarList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs => (v, substAll σT σK σR t) :: substAllVarList σT σK σR vs
end

def substTy (σ : Nat → Ty) (t : Ty) : Ty :=
  substAll σ ColKey.kvar idRowSubst t

def substTyListMap (σ : Nat → Ty) (ts : List Ty) : List Ty :=
  substAllList σ ColKey.kvar idRowSubst ts

def substTyFields (σ : Nat → Ty) (fs : List (PString × Ty)) : List (PString × Ty) :=
  substAllFields σ ColKey.kvar idRowSubst fs

def substTyVarList (σ : Nat → Ty) (vs : List (Variance × Ty)) : List (Variance × Ty) :=
  substAllVarList σ ColKey.kvar idRowSubst vs

def substTyList (ts : List Ty) (t : Ty) : Ty :=
  substTy (fun i => match ts[i]? with | some u => u | none => .tvar (i - ts.length)) t

def substTy0 (u : Ty) (t : Ty) : Ty :=
  substTyList [u] t

def substKeyEnv0 (k0 : ColKey) : Nat → ColKey
  | 0 => k0
  | i + 1 => .kvar i

def substKey0Col (k0 : ColKey) (k : ColKey) : ColKey :=
  substColKey (substKeyEnv0 k0) k

def substKey0 (k0 : ColKey) (t : Ty) : Ty :=
  substAll Ty.tvar (substKeyEnv0 k0) idRowSubst t

def substRowEnv0 (s0 : Schema) : Nat → Schema
  | 0 => s0.withOrdered false
  | i + 1 => .mk [] (.rvar i) false

def substRow0 (s0 : Schema) (t : Ty) : Ty :=
  substAll Ty.tvar ColKey.kvar (substRowEnv0 s0) t

def countPolyBinders : List PolyBinder → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | b :: bs =>
    let (nt, nk, nr) := countPolyBinders bs
    match b with
    | .ty => (nt + 1, nk, nr)
    | .key _ => (nt, nk + 1, nr)
    | .row _ => (nt, nk, nr + 1)

def wrapPolyBinders : List PolyBinder → Ty → Ty
  | [], t => t
  | .ty :: bs, t => .forall_ (wrapPolyBinders bs t)
  | .key avoid :: bs, t => .forallKey avoid (wrapPolyBinders bs t)
  | .row avoid :: bs, t => .forallRow avoid (wrapPolyBinders bs t)

def wrapForall (n : Nat) (t : Ty) : Ty :=
  wrapPolyBinders (List.replicate n .ty) t

end StaticPyret
