namespace StaticPyret

inductive Variance where
  | cov
  | contra
  | inv
  | bivar
  deriving Repr, DecidableEq, BEq, Inhabited

inductive Ty where
  | num     : Ty
  | str     : Ty
  | bool    : Ty
  | nothing : Ty
  | top     : Ty
  | bot     : Ty
  | tvar    : Nat → Ty
  | arrow   : List Ty → Ty → Ty
  | meth    : Ty → List Ty → Ty → Ty
  | forall_ : Ty → Ty
  | mu      : Ty → Ty
  | tuple   : List Ty → Ty
  | record  : List (String × Ty) → Ty
  | data    : Nat → List (Variance × Ty) → Ty
  | union   : Ty → Ty → Ty
  deriving Repr, BEq, Inhabited

def liftTyRen (k : Nat) (ρ : Nat → Nat) : Nat → Nat :=
  fun i => if i < k then i else k + ρ (i - k)

mutual
def renameTy (ρ : Nat → Nat) : Ty → Ty
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar (ρ i)
  | .arrow ps r => .arrow (renameTyList ρ ps) (renameTy ρ r)
  | .meth s ps r => .meth (renameTy ρ s) (renameTyList ρ ps) (renameTy ρ r)
  | .forall_ b => .forall_ (renameTy (liftTyRen 1 ρ) b)
  | .mu b => .mu (renameTy (liftTyRen 1 ρ) b)
  | .tuple ts => .tuple (renameTyList ρ ts)
  | .record fs => .record (renameTyFields ρ fs)
  | .data id args => .data id (renameTyVarList ρ args)
  | .union a b => .union (renameTy ρ a) (renameTy ρ b)

def renameTyList (ρ : Nat → Nat) : List Ty → List Ty
  | [] => []
  | t :: ts => renameTy ρ t :: renameTyList ρ ts

def renameTyFields (ρ : Nat → Nat) : List (String × Ty) → List (String × Ty)
  | [] => []
  | (k, t) :: fs => (k, renameTy ρ t) :: renameTyFields ρ fs

def renameTyVarList (ρ : Nat → Nat) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs => (v, renameTy ρ t) :: renameTyVarList ρ vs
end

def shiftTy (n : Nat) (t : Ty) : Ty :=
  renameTy (fun i => i + n) t

def liftTySubst (k : Nat) (σ : Nat → Ty) : Nat → Ty :=
  fun i => if i < k then .tvar i else shiftTy k (σ (i - k))

mutual
def substTy (σ : Nat → Ty) : Ty → Ty
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => σ i
  | .arrow ps r => .arrow (substTyListMap σ ps) (substTy σ r)
  | .meth s ps r => .meth (substTy σ s) (substTyListMap σ ps) (substTy σ r)
  | .forall_ b => .forall_ (substTy (liftTySubst 1 σ) b)
  | .mu b => .mu (substTy (liftTySubst 1 σ) b)
  | .tuple ts => .tuple (substTyListMap σ ts)
  | .record fs => .record (substTyFields σ fs)
  | .data id args => .data id (substTyVarList σ args)
  | .union a b => .union (substTy σ a) (substTy σ b)

def substTyListMap (σ : Nat → Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => substTy σ t :: substTyListMap σ ts

def substTyFields (σ : Nat → Ty) : List (String × Ty) → List (String × Ty)
  | [] => []
  | (k, t) :: fs => (k, substTy σ t) :: substTyFields σ fs

def substTyVarList (σ : Nat → Ty) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs => (v, substTy σ t) :: substTyVarList σ vs
end

def substTyList (ts : List Ty) (t : Ty) : Ty :=
  substTy (fun i => match ts[i]? with | some u => u | none => .tvar (i - ts.length)) t

def substTy0 (u : Ty) (t : Ty) : Ty :=
  substTyList [u] t

def wrapForall : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .forall_ (wrapForall n t)

end StaticPyret
