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

inductive ValIndex where
  | global : Nat → Bool → ValIndex
  | local  : Nat → ValIndex
  | param  : Nat → Nat → ValIndex
  | unres  : ValIndex
  deriving Repr, DecidableEq, Inhabited

instance : BEq ValIndex where
  beq a b := decide (a = b)

instance : LawfulBEq ValIndex where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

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
  | refine    : Nat → List (Variance × Ty) → List ValIndex → Ty → Ty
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
  | .refine id args vas u => .refine id (renameAllVarList ρT ρK ρR args) vas (renameAll ρT ρK ρR u)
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
  | .refine id args vas u => .refine id (substAllVarList σT σK σR args) vas (substAll σT σK σR u)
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

def distinctStrings : List PString → Bool
  | [] => true
  | s :: ss => !(ss.contains s) && distinctStrings ss

def isSlushTail : RowTail → Bool
  | .slush _ => true
  | _ => false

inductive EscapePol where
  | cov
  | contra
  | inv
  deriving Repr, DecidableEq, BEq, Inhabited

def flipEscapePol : EscapePol → EscapePol
  | .cov => .contra
  | .contra => .cov
  | .inv => .inv

def combineEscapePol (outer : EscapePol) (v : Variance) : EscapePol :=
  match outer with
  | .inv => .inv
  | _ =>
    match v with
    | .bivar | .cov => outer
    | .contra => flipEscapePol outer
    | .inv => .inv

mutual
def mapValIdxInTy (f : Nat → ValIndex → ValIndex) (d : Nat) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr k => .singStr k
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r => .arrow (mapValIdxInTyList f (d + 1) ps) (mapValIdxInTy f (d + 1) r)
  | .meth s fn => .meth (mapValIdxInTy f d s) (mapValIdxInTy f d fn)
  | .forall_ b => .forall_ (mapValIdxInTy f d b)
  | .forallKey av b => .forallKey av (mapValIdxInTy f d b)
  | .forallRow av b => .forallRow av (mapValIdxInTy f d b)
  | .mu b => .mu b
  | .tuple ts => .tuple (mapValIdxInTyList f d ts)
  | .record fs =>
    if distinctStrings (fs.map Prod.fst) then .record (mapValIdxInFields f d fs)
    else .record fs
  | .openRec s =>
    if !s.ordered && !isSlushTail s.tail then .openRec (mapValIdxInSchema f d s)
    else .openRec s
  | .table s => .table (mapValIdxInSchema f d s)
  | .row s => .row (mapValIdxInSchema f d s)
  | .ref t => .ref (mapValIdxInTy f d t)
  | .rawArray t => .rawArray (mapValIdxInTy f d t)
  | .data id args => .data id (mapValIdxInVarList f d args)
  | .refine id args vas u =>
    .refine id (mapValIdxInVarList f d args) (vas.map (f d)) (mapValIdxInTy f d u)
  | .union a b => .union (mapValIdxInTy f d a) (mapValIdxInTy f d b)

def mapValIdxInRowTail (f : Nat → ValIndex → ValIndex) (d : Nat) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (mapValIdxInTy f d t)
  | .rvar i => .rvar i

def mapValIdxInSchema (f : Nat → ValIndex → ValIndex) (d : Nat) : Schema → Schema
  | .mk es tl ord => .mk (mapValIdxInKeyFields f d es) (mapValIdxInRowTail f d tl) ord

def mapValIdxInKeyFields (f : Nat → ValIndex → ValIndex) (d : Nat) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (k, t) :: fs => (k, mapValIdxInTy f d t) :: mapValIdxInKeyFields f d fs

def mapValIdxInTyList (f : Nat → ValIndex → ValIndex) (d : Nat) : List Ty → List Ty
  | [] => []
  | t :: ts => mapValIdxInTy f d t :: mapValIdxInTyList f d ts

def mapValIdxInFields (f : Nat → ValIndex → ValIndex) (d : Nat) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: fs => (k, mapValIdxInTy f d t) :: mapValIdxInFields f d fs

def mapValIdxInVarList (f : Nat → ValIndex → ValIndex) (d : Nat) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs => (v, mapValIdxInTy f d t) :: mapValIdxInVarList f d vs
end

def shiftValIdx (n : Nat) : ValIndex → ValIndex
  | .local i => .local (i + n)
  | vi => vi

def shiftValTy (n : Nat) (t : Ty) : Ty :=
  if n == 0 then t else mapValIdxInTy (fun _ => shiftValIdx n) 0 t

def openArrowValIdx (m targetDepth curDepth : Nat) : ValIndex → ValIndex
  | .local k => .local (m + k)
  | .param ad p =>
    if ad < targetDepth + curDepth then .param ad p
    else if ad == targetDepth + curDepth then .local p
    else .param (ad - 1) p
  | vi => vi

def openArrowTy (m targetDepth : Nat) (t : Ty) : Ty :=
  mapValIdxInTy (openArrowValIdx m targetDepth) 0 t

def closeArrowValIdx (m targetDepth curDepth : Nat) : ValIndex → ValIndex
  | .local i =>
    if i < m then .param (targetDepth + curDepth) i
    else .local (i - m)
  | .param ad p =>
    if ad < targetDepth + curDepth then .param ad p
    else .param (ad + 1) p
  | vi => vi

def closeArrowTy (m targetDepth : Nat) (t : Ty) : Ty :=
  mapValIdxInTy (closeArrowValIdx m targetDepth) 0 t

def substRefineDeclValIdx (valArgs : List ValIndex) (curDepth : Nat) : ValIndex → ValIndex
  | .param ad p =>
    if ad < curDepth then .param ad p
    else if ad == curDepth then
      match valArgs[p]? with
      | some (.param outerAd outerP) => .param (outerAd + curDepth) outerP
      | some repl => repl
      | none => .unres
    else .param (ad - 1) p
  | vi => vi

def substRefineDeclValParams (valArgs : List ValIndex) (t : Ty) : Ty :=
  mapValIdxInTy (substRefineDeclValIdx valArgs) 0 t

mutual
def exitValBindersInTy (k : Nat) (pol : EscapePol) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr ck => .singStr ck
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r =>
    .arrow (exitValBindersInTyList k (flipEscapePol pol) ps) (exitValBindersInTy k pol r)
  | .meth s fn =>
    .meth (exitValBindersInTy k (flipEscapePol pol) s) (exitValBindersInTy k pol fn)
  | .forall_ b => .forall_ (exitValBindersInTy k pol b)
  | .forallKey av b => .forallKey av (exitValBindersInTy k pol b)
  | .forallRow av b => .forallRow av (exitValBindersInTy k pol b)
  | .mu b => .mu b
  | .tuple ts => .tuple (exitValBindersInTyList k pol ts)
  | .record fs =>
    if distinctStrings (fs.map Prod.fst) then .record (exitValBindersInFields k pol fs)
    else .record fs
  | .openRec s =>
    if !s.ordered && !isSlushTail s.tail then .openRec (exitValBindersInSchema k .inv s)
    else .openRec s
  | .table s => .table (exitValBindersInSchema k pol s)
  | .row s => .row (exitValBindersInSchema k pol s)
  | .ref t => .ref (exitValBindersInTy k .inv t)
  | .rawArray t => .rawArray (exitValBindersInTy k .inv t)
  | .data id args => .data id (exitValBindersInVarList k pol args)
  | .refine id args vas u =>
    let u' := exitValBindersInTy k pol u
    let escapes := vas.any (fun | .local i => i < k | _ => false)
    if escapes && pol == .cov then u'
    else
      let vas' := vas.map (fun
        | .local i => if i < k then .unres else .local (i - k)
        | vi => vi)
      .refine id (exitValBindersInVarList k pol args) vas' u'
  | .union a b => .union (exitValBindersInTy k pol a) (exitValBindersInTy k pol b)

def exitValBindersInRowTail (k : Nat) (pol : EscapePol) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (exitValBindersInTy k pol t)
  | .rvar i => .rvar i

def exitValBindersInSchema (k : Nat) (pol : EscapePol) : Schema → Schema
  | .mk es tl ord => .mk (exitValBindersInKeyFields k pol es) (exitValBindersInRowTail k pol tl) ord

def exitValBindersInKeyFields (k : Nat) (pol : EscapePol) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ck, t) :: fs => (ck, exitValBindersInTy k pol t) :: exitValBindersInKeyFields k pol fs

def exitValBindersInTyList (k : Nat) (pol : EscapePol) : List Ty → List Ty
  | [] => []
  | t :: ts => exitValBindersInTy k pol t :: exitValBindersInTyList k pol ts

def exitValBindersInFields (k : Nat) (pol : EscapePol) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (nm, t) :: fs => (nm, exitValBindersInTy k pol t) :: exitValBindersInFields k pol fs

def exitValBindersInVarList (k : Nat) (pol : EscapePol) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs =>
    (v, exitValBindersInTy k (combineEscapePol pol v) t) :: exitValBindersInVarList k pol vs
end

mutual
def substArrowParamsInTy (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr ck => .singStr ck
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r =>
    .arrow (substArrowParamsInTyList actuals (targetDepth + 1) (flipEscapePol pol) ps)
      (substArrowParamsInTy actuals (targetDepth + 1) pol r)
  | .meth s fn =>
    .meth (substArrowParamsInTy actuals targetDepth (flipEscapePol pol) s)
      (substArrowParamsInTy actuals targetDepth pol fn)
  | .forall_ b => .forall_ (substArrowParamsInTy actuals targetDepth pol b)
  | .forallKey av b => .forallKey av (substArrowParamsInTy actuals targetDepth pol b)
  | .forallRow av b => .forallRow av (substArrowParamsInTy actuals targetDepth pol b)
  | .mu b => .mu b
  | .tuple ts => .tuple (substArrowParamsInTyList actuals targetDepth pol ts)
  | .record fs =>
    if distinctStrings (fs.map Prod.fst) then .record (substArrowParamsInFields actuals targetDepth pol fs)
    else .record fs
  | .openRec s =>
    if !s.ordered && !isSlushTail s.tail then .openRec (substArrowParamsInSchema actuals targetDepth .inv s)
    else .openRec s
  | .table s => .table (substArrowParamsInSchema actuals targetDepth pol s)
  | .row s => .row (substArrowParamsInSchema actuals targetDepth pol s)
  | .ref t => .ref (substArrowParamsInTy actuals targetDepth .inv t)
  | .rawArray t => .rawArray (substArrowParamsInTy actuals targetDepth .inv t)
  | .data id args => .data id (substArrowParamsInVarList actuals targetDepth pol args)
  | .refine id args vas u =>
    let u' := substArrowParamsInTy actuals targetDepth pol u
    let hasMissing := vas.any (fun
      | .param ad p =>
        if ad == targetDepth then
          match actuals[p]? with
          | some (some _) => false
          | _ => true
        else false
      | _ => false)
    if hasMissing && pol == .cov then u'
    else
      let vas' := vas.map (fun
        | .param ad p =>
          if ad < targetDepth then .param ad p
          else if ad == targetDepth then
            match actuals[p]? with
            | some (some (.param outerAd outerP)) => .param (outerAd + targetDepth) outerP
            | some (some repl) => repl
            | _ => .unres
          else .param (ad - 1) p
        | vi => vi)
      .refine id (substArrowParamsInVarList actuals targetDepth pol args) vas' u'
  | .union a b =>
    .union (substArrowParamsInTy actuals targetDepth pol a)
      (substArrowParamsInTy actuals targetDepth pol b)

def substArrowParamsInRowTail (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (substArrowParamsInTy actuals targetDepth pol t)
  | .rvar i => .rvar i

def substArrowParamsInSchema (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) : Schema → Schema
  | .mk es tl ord =>
    .mk (substArrowParamsInKeyFields actuals targetDepth pol es)
      (substArrowParamsInRowTail actuals targetDepth pol tl) ord

def substArrowParamsInKeyFields (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) :
    List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ck, t) :: fs =>
    (ck, substArrowParamsInTy actuals targetDepth pol t) ::
      substArrowParamsInKeyFields actuals targetDepth pol fs

def substArrowParamsInTyList (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) :
    List Ty → List Ty
  | [] => []
  | t :: ts =>
    substArrowParamsInTy actuals targetDepth pol t ::
      substArrowParamsInTyList actuals targetDepth pol ts

def substArrowParamsInFields (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) :
    List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (nm, t) :: fs =>
    (nm, substArrowParamsInTy actuals targetDepth pol t) ::
      substArrowParamsInFields actuals targetDepth pol fs

def substArrowParamsInVarList (actuals : List (Option ValIndex)) (targetDepth : Nat) (pol : EscapePol) :
    List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs =>
    (v, substArrowParamsInTy actuals targetDepth (combineEscapePol pol v) t) ::
      substArrowParamsInVarList actuals targetDepth pol vs
end

mutual
def noInvUnresTy (inInv : Bool) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => noInvUnresTyList inInv ps && noInvUnresTy inInv r
  | .meth s fn => noInvUnresTy inInv s && noInvUnresTy inInv fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => noInvUnresTy inInv b
  | .mu b => noInvUnresTy true b
  | .tuple ts => noInvUnresTyList inInv ts
  | .record fs => noInvUnresFields inInv fs
  | .openRec s => noInvUnresSchema true s
  | .table s | .row s => noInvUnresSchema inInv s
  | .ref t | .rawArray t => noInvUnresTy true t
  | .data _ args => noInvUnresVarList inInv args
  | .refine _ args vas u =>
    (!inInv || vas.all (fun | .unres => false | _ => true)) &&
    noInvUnresVarList inInv args &&
    noInvUnresTy inInv u
  | .union a b => noInvUnresTy inInv a && noInvUnresTy inInv b

def noInvUnresRowTail (inInv : Bool) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => noInvUnresTy inInv t

def noInvUnresSchema (inInv : Bool) : Schema → Bool
  | .mk es tl _ => noInvUnresKeyFields inInv es && noInvUnresRowTail inInv tl

def noInvUnresKeyFields (inInv : Bool) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => noInvUnresTy inInv t && noInvUnresKeyFields inInv fs

def noInvUnresTyList (inInv : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => noInvUnresTy inInv t && noInvUnresTyList inInv ts

def noInvUnresFields (inInv : Bool) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => noInvUnresTy inInv t && noInvUnresFields inInv fs

def noInvUnresVarList (inInv : Bool) : List (Variance × Ty) → Bool
  | [] => true
  | (v, t) :: vs =>
    noInvUnresTy (inInv || v == .inv) t && noInvUnresVarList inInv vs
end

def isClosedMuValIdx (ar : List Nat) : ValIndex → Bool
  | .global _ false => true
  | .global _ true => false
  | .local _ => false
  | .param ad p =>
    match ar[ad]? with
    | some m => p < m
    | none => false
  | .unres => false

mutual
def wfClosedMuBody (ar : List Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfClosedMuBodyList (ps.length :: ar) ps && wfClosedMuBody (ps.length :: ar) r
  | .meth s fn => wfClosedMuBody ar s && wfClosedMuBody ar fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => wfClosedMuBody ar b
  | .mu b => wfClosedMuBody [] b
  | .tuple ts => wfClosedMuBodyList ar ts
  | .record fs => wfClosedMuBodyFields ar fs
  | .openRec s => !s.ordered && !isSlushTail s.tail && wfClosedMuBodySchema ar s
  | .table s | .row s => wfClosedMuBodySchema ar s
  | .ref t | .rawArray t => wfClosedMuBody ar t
  | .data _ args => wfClosedMuBodyVars ar args
  | .refine _ args vas u =>
    vas.all (isClosedMuValIdx ar) && wfClosedMuBodyVars ar args && wfClosedMuBody ar u
  | .union a b => wfClosedMuBody ar a && wfClosedMuBody ar b

def wfClosedMuBodyRowTail (ar : List Nat) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfClosedMuBody ar t

def wfClosedMuBodySchema (ar : List Nat) : Schema → Bool
  | .mk es tl _ => wfClosedMuBodyKeyFields ar es && wfClosedMuBodyRowTail ar tl

def wfClosedMuBodyKeyFields (ar : List Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => wfClosedMuBody ar t && wfClosedMuBodyKeyFields ar fs

def wfClosedMuBodyList (ar : List Nat) : List Ty → Bool
  | [] => true
  | t :: ts => wfClosedMuBody ar t && wfClosedMuBodyList ar ts

def wfClosedMuBodyFields (ar : List Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => wfClosedMuBody ar t && wfClosedMuBodyFields ar fs

def wfClosedMuBodyVars (ar : List Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: vs => wfClosedMuBody ar t && wfClosedMuBodyVars ar vs
end

mutual
def wfMuValClosed : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfMuValClosedList ps && wfMuValClosed r
  | .meth s fn => wfMuValClosed s && wfMuValClosed fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => wfMuValClosed b
  | .mu b => wfClosedMuBody [] b
  | .tuple ts => wfMuValClosedList ts
  | .record fs => wfMuValClosedFields fs
  | .openRec s => !s.ordered && !isSlushTail s.tail && wfMuValClosedSchema s
  | .table s | .row s => wfMuValClosedSchema s
  | .ref t | .rawArray t => wfMuValClosed t
  | .data _ args => wfMuValClosedVars args
  | .refine _ args _ u => wfMuValClosedVars args && wfMuValClosed u
  | .union a b => wfMuValClosed a && wfMuValClosed b

def wfMuValClosedRowTail : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfMuValClosed t

def wfMuValClosedSchema : Schema → Bool
  | .mk es tl _ => wfMuValClosedKeyFields es && wfMuValClosedRowTail tl

def wfMuValClosedKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => wfMuValClosed t && wfMuValClosedKeyFields fs

def wfMuValClosedList : List Ty → Bool
  | [] => true
  | t :: ts => wfMuValClosed t && wfMuValClosedList ts

def wfMuValClosedFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => wfMuValClosed t && wfMuValClosedFields fs

def wfMuValClosedVars : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: vs => wfMuValClosed t && wfMuValClosedVars vs
end

end StaticPyret
