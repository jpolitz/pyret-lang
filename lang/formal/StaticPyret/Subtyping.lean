import StaticPyret.Types

inductive List.Forall₂ {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop where
  | nil : List.Forall₂ R [] []
  | cons {a b as_ bs} : R a b → List.Forall₂ R as_ bs → List.Forall₂ R (a :: as_) (b :: bs)

theorem List.Forall₂.length_eq {α : Type u} {β : Type v} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

namespace StaticPyret

instance : LawfulBEq Variance where
  eq_of_beq {a b} h := by cases a <;> cases b <;> cases h <;> rfl
  rfl {a} := by cases a <;> rfl

def lookupField : List (String × Ty) → String → Option Ty
  | [], _ => none
  | (k', t) :: rest, k => if k' == k then some t else lookupField rest k

def noSurfaceMeth : Ty → Bool
  | .meth _ _ _ => false
  | .union a b => noSurfaceMeth a && noSurfaceMeth b
  | _ => true

mutual
def tyEq : Ty → Ty → Bool
  | .num, .num => true
  | .str, .str => true
  | .bool, .bool => true
  | .nothing, .nothing => true
  | .top, .top => true
  | .bot, .bot => true
  | .tvar i, .tvar j => i == j
  | .arrow ps1 r1, .arrow ps2 r2 => tyEqList ps1 ps2 && tyEq r1 r2
  | .meth s1 ps1 r1, .meth s2 ps2 r2 => tyEq s1 s2 && tyEqList ps1 ps2 && tyEq r1 r2
  | .forall_ b1, .forall_ b2 => tyEq b1 b2
  | .mu b1, .mu b2 => tyEq b1 b2
  | .tuple ts1, .tuple ts2 => tyEqList ts1 ts2
  | .record fs1, .record fs2 => tyEqFields fs1 fs2
  | .data id1 as1, .data id2 as2 => id1 == id2 && tyEqVarList as1 as2
  | .union a1 b1, .union a2 b2 => tyEq a1 a2 && tyEq b1 b2
  | _, _ => false

def tyEqList : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => tyEq x y && tyEqList xs ys
  | _, _ => false

def tyEqFields : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (k1, t1) :: fs1, (k2, t2) :: fs2 => k1 == k2 && tyEq t1 t2 && tyEqFields fs1 fs2
  | _, _ => false

def tyEqVarList : List (Variance × Ty) → List (Variance × Ty) → Bool
  | [], [] => true
  | (v1, t1) :: as1, (v2, t2) :: as2 => v1 == v2 && tyEq t1 t2 && tyEqVarList as1 as2
  | _, _ => false
end

mutual
theorem tyEq_sound : ∀ {t1 t2 : Ty}, tyEq t1 t2 = true → t1 = t2
  | .num, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .str, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .bool, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .nothing, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .top, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .bot, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .tvar i, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h]
  | .arrow ps1 r1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEqList_sound h.1, tyEq_sound h.2]
  | .meth s1 ps1 r1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound h.1.1, tyEqList_sound h.1.2, tyEq_sound h.2]
  | .forall_ b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound h]
  | .mu b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound h]
  | .tuple ts1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEqList_sound h]
  | .record fs1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEqFields_sound h]
  | .data id1 as1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h.1, tyEqVarList_sound h.2]
  | .union a1 b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound h.1, tyEq_sound h.2]

theorem tyEqList_sound : ∀ {l1 l2 : List Ty}, tyEqList l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqList] at h
  | _ :: _, [], h => by simp [tyEqList] at h
  | x :: xs, y :: ys, h => by
    simp [tyEqList] at h
    rw [tyEq_sound h.1, tyEqList_sound h.2]

theorem tyEqFields_sound : ∀ {f1 f2 : List (String × Ty)}, tyEqFields f1 f2 = true → f1 = f2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqFields] at h
  | _ :: _, [], h => by simp [tyEqFields] at h
  | (k1, t1) :: fs1, (k2, t2) :: fs2, h => by
    simp [tyEqFields] at h
    rw [h.1.1, tyEq_sound h.1.2, tyEqFields_sound h.2]

theorem tyEqVarList_sound : ∀ {v1 v2 : List (Variance × Ty)}, tyEqVarList v1 v2 = true → v1 = v2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqVarList] at h
  | _ :: _, [], h => by simp [tyEqVarList] at h
  | (vr1, t1) :: as1, (vr2, t2) :: as2, h => by
    simp [tyEqVarList] at h
    rw [h.1.1, tyEq_sound h.1.2, tyEqVarList_sound h.2]
end

private theorem liftTyRen_ext {k : Nat} {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ i, liftTyRen k ρ1 i = liftTyRen k ρ2 i := by
  intro i
  simp [liftTyRen, h]

mutual
theorem renameTy_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (t : Ty), renameTy ρ1 t = renameTy ρ2 t
  | .num | .str | .bool | .nothing | .top | .bot => rfl
  | .tvar i => congrArg Ty.tvar (h i)
  | .arrow ps r => by simp [renameTy, renameTyList_ext h ps, renameTy_ext h r]
  | .meth s ps r => by simp [renameTy, renameTy_ext h s, renameTyList_ext h ps, renameTy_ext h r]
  | .forall_ b => by simp [renameTy, renameTy_ext (liftTyRen_ext h) b]
  | .mu b => by simp [renameTy, renameTy_ext (liftTyRen_ext h) b]
  | .tuple ts => by simp [renameTy, renameTyList_ext h ts]
  | .record fs => by simp [renameTy, renameTyFields_ext h fs]
  | .data _ as_ => by simp [renameTy, renameTyVarList_ext h as_]
  | .union a b => by simp [renameTy, renameTy_ext h a, renameTy_ext h b]

theorem renameTyList_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (l : List Ty), renameTyList ρ1 l = renameTyList ρ2 l
  | [] => rfl
  | x :: xs => by simp [renameTyList, renameTy_ext h x, renameTyList_ext h xs]

theorem renameTyFields_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (f : List (String × Ty)), renameTyFields ρ1 f = renameTyFields ρ2 f
  | [] => rfl
  | (_, t) :: fs => by simp [renameTyFields, renameTy_ext h t, renameTyFields_ext h fs]

theorem renameTyVarList_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (v : List (Variance × Ty)), renameTyVarList ρ1 v = renameTyVarList ρ2 v
  | [] => rfl
  | (_, t) :: vs => by simp [renameTyVarList, renameTy_ext h t, renameTyVarList_ext h vs]
end

private theorem liftTyRen_id (i : Nat) : liftTyRen 1 (fun j => j) i = i := by
  dsimp only [liftTyRen]
  split <;> omega

mutual
theorem renameTy_id : ∀ (t : Ty), renameTy (fun i => i) t = t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [renameTy, renameTyList_id ps, renameTy_id r]
  | .meth s ps r => by simp [renameTy, renameTy_id s, renameTyList_id ps, renameTy_id r]
  | .forall_ b => by simp [renameTy, renameTy_ext liftTyRen_id b, renameTy_id b]
  | .mu b => by simp [renameTy, renameTy_ext liftTyRen_id b, renameTy_id b]
  | .tuple ts => by simp [renameTy, renameTyList_id ts]
  | .record fs => by simp [renameTy, renameTyFields_id fs]
  | .data _ as_ => by simp [renameTy, renameTyVarList_id as_]
  | .union a b => by simp [renameTy, renameTy_id a, renameTy_id b]

theorem renameTyList_id : ∀ (l : List Ty), renameTyList (fun i => i) l = l
  | [] => rfl
  | x :: xs => by simp [renameTyList, renameTy_id x, renameTyList_id xs]

theorem renameTyFields_id : ∀ (f : List (String × Ty)), renameTyFields (fun i => i) f = f
  | [] => rfl
  | (_, t) :: fs => by simp [renameTyFields, renameTy_id t, renameTyFields_id fs]

theorem renameTyVarList_id : ∀ (v : List (Variance × Ty)), renameTyVarList (fun i => i) v = v
  | [] => rfl
  | (_, t) :: vs => by simp [renameTyVarList, renameTy_id t, renameTyVarList_id vs]
end

theorem shiftTy_zero (t : Ty) : shiftTy 0 t = t :=
  renameTy_id t

private theorem liftTyRen_comp (ρ1 ρ2 : Nat → Nat) (i : Nat) :
    liftTyRen 1 ρ2 (liftTyRen 1 ρ1 i) = liftTyRen 1 (fun j => ρ2 (ρ1 j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, hlt]
  · have hlt2 : ¬ (1 + ρ1 (i - 1) < 1) := by omega
    simp [liftTyRen, hlt, hlt2]

mutual
theorem renameTy_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (t : Ty), renameTy ρ2 (renameTy ρ1 t) = renameTy (fun i => ρ2 (ρ1 i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [renameTy, renameTyList_comp ρ1 ρ2 ps, renameTy_comp ρ1 ρ2 r]
  | .meth s ps r => by simp [renameTy, renameTy_comp ρ1 ρ2 s, renameTyList_comp ρ1 ρ2 ps, renameTy_comp ρ1 ρ2 r]
  | .forall_ b => by
    simp only [renameTy, renameTy_comp (liftTyRen 1 ρ1) (liftTyRen 1 ρ2) b]
    exact congrArg Ty.forall_ (renameTy_ext (liftTyRen_comp ρ1 ρ2) b)
  | .mu b => by
    simp only [renameTy, renameTy_comp (liftTyRen 1 ρ1) (liftTyRen 1 ρ2) b]
    exact congrArg Ty.mu (renameTy_ext (liftTyRen_comp ρ1 ρ2) b)
  | .tuple ts => by simp [renameTy, renameTyList_comp ρ1 ρ2 ts]
  | .record fs => by simp [renameTy, renameTyFields_comp ρ1 ρ2 fs]
  | .data _ as_ => by simp [renameTy, renameTyVarList_comp ρ1 ρ2 as_]
  | .union a b => by simp [renameTy, renameTy_comp ρ1 ρ2 a, renameTy_comp ρ1 ρ2 b]

theorem renameTyList_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (l : List Ty), renameTyList ρ2 (renameTyList ρ1 l) = renameTyList (fun i => ρ2 (ρ1 i)) l
  | [] => rfl
  | x :: xs => by simp [renameTyList, renameTy_comp ρ1 ρ2 x, renameTyList_comp ρ1 ρ2 xs]

theorem renameTyFields_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (f : List (String × Ty)), renameTyFields ρ2 (renameTyFields ρ1 f) = renameTyFields (fun i => ρ2 (ρ1 i)) f
  | [] => rfl
  | (_, t) :: fs => by simp [renameTyFields, renameTy_comp ρ1 ρ2 t, renameTyFields_comp ρ1 ρ2 fs]

theorem renameTyVarList_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (v : List (Variance × Ty)), renameTyVarList ρ2 (renameTyVarList ρ1 v) = renameTyVarList (fun i => ρ2 (ρ1 i)) v
  | [] => rfl
  | (_, t) :: vs => by simp [renameTyVarList, renameTy_comp ρ1 ρ2 t, renameTyVarList_comp ρ1 ρ2 vs]
end

private theorem liftTySubst_ext {k : Nat} {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ i, liftTySubst k σ1 i = liftTySubst k σ2 i := by
  intro i
  simp [liftTySubst, h]

mutual
theorem substTy_ext {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (t : Ty), substTy σ1 t = substTy σ2 t
  | .num | .str | .bool | .nothing | .top | .bot => rfl
  | .tvar i => h i
  | .arrow ps r => by simp [substTy, substTyListMap_ext h ps, substTy_ext h r]
  | .meth s ps r => by simp [substTy, substTy_ext h s, substTyListMap_ext h ps, substTy_ext h r]
  | .forall_ b => by simp [substTy, substTy_ext (liftTySubst_ext h) b]
  | .mu b => by simp [substTy, substTy_ext (liftTySubst_ext h) b]
  | .tuple ts => by simp [substTy, substTyListMap_ext h ts]
  | .record fs => by simp [substTy, substTyFields_ext h fs]
  | .data _ as_ => by simp [substTy, substTyVarList_ext h as_]
  | .union a b => by simp [substTy, substTy_ext h a, substTy_ext h b]

theorem substTyListMap_ext {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (l : List Ty), substTyListMap σ1 l = substTyListMap σ2 l
  | [] => rfl
  | x :: xs => by simp [substTyListMap, substTy_ext h x, substTyListMap_ext h xs]

theorem substTyFields_ext {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (f : List (String × Ty)), substTyFields σ1 f = substTyFields σ2 f
  | [] => rfl
  | (_, t) :: fs => by simp [substTyFields, substTy_ext h t, substTyFields_ext h fs]

theorem substTyVarList_ext {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (v : List (Variance × Ty)), substTyVarList σ1 v = substTyVarList σ2 v
  | [] => rfl
  | (_, t) :: vs => by simp [substTyVarList, substTy_ext h t, substTyVarList_ext h vs]
end

private theorem liftTySubst_id (i : Nat) : liftTySubst 1 Ty.tvar i = Ty.tvar i := by
  dsimp only [liftTySubst, shiftTy]
  split
  · rfl
  · simp [renameTy]; omega

mutual
theorem substTy_id : ∀ (t : Ty), substTy Ty.tvar t = t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [substTy, substTyListMap_id ps, substTy_id r]
  | .meth s ps r => by simp [substTy, substTy_id s, substTyListMap_id ps, substTy_id r]
  | .forall_ b => by simp [substTy, substTy_ext liftTySubst_id b, substTy_id b]
  | .mu b => by simp [substTy, substTy_ext liftTySubst_id b, substTy_id b]
  | .tuple ts => by simp [substTy, substTyListMap_id ts]
  | .record fs => by simp [substTy, substTyFields_id fs]
  | .data _ as_ => by simp [substTy, substTyVarList_id as_]
  | .union a b => by simp [substTy, substTy_id a, substTy_id b]

theorem substTyListMap_id : ∀ (l : List Ty), substTyListMap Ty.tvar l = l
  | [] => rfl
  | x :: xs => by simp [substTyListMap, substTy_id x, substTyListMap_id xs]

theorem substTyFields_id : ∀ (f : List (String × Ty)), substTyFields Ty.tvar f = f
  | [] => rfl
  | (_, t) :: fs => by simp [substTyFields, substTy_id t, substTyFields_id fs]

theorem substTyVarList_id : ∀ (v : List (Variance × Ty)), substTyVarList Ty.tvar v = v
  | [] => rfl
  | (_, t) :: vs => by simp [substTyVarList, substTy_id t, substTyVarList_id vs]
end

private theorem lift_renameTy_substTy (ρ : Nat → Nat) (σ : Nat → Ty) (i : Nat) :
    renameTy (liftTyRen 1 ρ) (liftTySubst 1 σ i) = liftTySubst 1 (fun j => renameTy ρ (σ j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    rfl
  · dsimp only [liftTySubst, shiftTy]
    simp only [hlt, ↓reduceIte]
    rw [renameTy_comp, renameTy_comp]
    apply renameTy_ext
    intro k
    have hlt2 : ¬ (k + 1 < 1) := by omega
    simp [liftTyRen, hlt2]
    omega

mutual
theorem renameTy_substTy (ρ : Nat → Nat) (σ : Nat → Ty) :
    ∀ (t : Ty), renameTy ρ (substTy σ t) = substTy (fun i => renameTy ρ (σ i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [substTy, renameTy, renameTyList_substTy ρ σ ps, renameTy_substTy ρ σ r]
  | .meth s ps r => by simp [substTy, renameTy, renameTy_substTy ρ σ s, renameTyList_substTy ρ σ ps, renameTy_substTy ρ σ r]
  | .forall_ b => by
    simp only [substTy, renameTy, renameTy_substTy (liftTyRen 1 ρ) (liftTySubst 1 σ) b]
    exact congrArg Ty.forall_ (substTy_ext (lift_renameTy_substTy ρ σ) b)
  | .mu b => by
    simp only [substTy, renameTy, renameTy_substTy (liftTyRen 1 ρ) (liftTySubst 1 σ) b]
    exact congrArg Ty.mu (substTy_ext (lift_renameTy_substTy ρ σ) b)
  | .tuple ts => by simp [substTy, renameTy, renameTyList_substTy ρ σ ts]
  | .record fs => by simp [substTy, renameTy, renameTyFields_substTy ρ σ fs]
  | .data _ as_ => by simp [substTy, renameTy, renameTyVarList_substTy ρ σ as_]
  | .union a b => by simp [substTy, renameTy, renameTy_substTy ρ σ a, renameTy_substTy ρ σ b]

theorem renameTyList_substTy (ρ : Nat → Nat) (σ : Nat → Ty) :
    ∀ (l : List Ty), renameTyList ρ (substTyListMap σ l) = substTyListMap (fun i => renameTy ρ (σ i)) l
  | [] => rfl
  | x :: xs => by simp [substTyListMap, renameTyList, renameTy_substTy ρ σ x, renameTyList_substTy ρ σ xs]

theorem renameTyFields_substTy (ρ : Nat → Nat) (σ : Nat → Ty) :
    ∀ (f : List (String × Ty)), renameTyFields ρ (substTyFields σ f) = substTyFields (fun i => renameTy ρ (σ i)) f
  | [] => rfl
  | (_, t) :: fs => by simp [substTyFields, renameTyFields, renameTy_substTy ρ σ t, renameTyFields_substTy ρ σ fs]

theorem renameTyVarList_substTy (ρ : Nat → Nat) (σ : Nat → Ty) :
    ∀ (v : List (Variance × Ty)), renameTyVarList ρ (substTyVarList σ v) = substTyVarList (fun i => renameTy ρ (σ i)) v
  | [] => rfl
  | (_, t) :: vs => by simp [substTyVarList, renameTyVarList, renameTy_substTy ρ σ t, renameTyVarList_substTy ρ σ vs]
end

private theorem lift_substTy_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) (i : Nat) :
    liftTySubst 1 σ (liftTyRen 1 ρ i) = liftTySubst 1 (fun j => σ (ρ j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, liftTySubst, hlt]
  · have hlt2 : ¬ (1 + ρ (i - 1) < 1) := by omega
    simp [liftTyRen, liftTySubst, hlt, hlt2]

mutual
theorem substTy_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) :
    ∀ (t : Ty), substTy σ (renameTy ρ t) = substTy (fun i => σ (ρ i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [renameTy, substTy, substTyListMap_renameTy σ ρ ps, substTy_renameTy σ ρ r]
  | .meth s ps r => by simp [renameTy, substTy, substTy_renameTy σ ρ s, substTyListMap_renameTy σ ρ ps, substTy_renameTy σ ρ r]
  | .forall_ b => by
    simp only [renameTy, substTy, substTy_renameTy (liftTySubst 1 σ) (liftTyRen 1 ρ) b]
    exact congrArg Ty.forall_ (substTy_ext (lift_substTy_renameTy σ ρ) b)
  | .mu b => by
    simp only [renameTy, substTy, substTy_renameTy (liftTySubst 1 σ) (liftTyRen 1 ρ) b]
    exact congrArg Ty.mu (substTy_ext (lift_substTy_renameTy σ ρ) b)
  | .tuple ts => by simp [renameTy, substTy, substTyListMap_renameTy σ ρ ts]
  | .record fs => by simp [renameTy, substTy, substTyFields_renameTy σ ρ fs]
  | .data _ as_ => by simp [renameTy, substTy, substTyVarList_renameTy σ ρ as_]
  | .union a b => by simp [renameTy, substTy, substTy_renameTy σ ρ a, substTy_renameTy σ ρ b]

theorem substTyListMap_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) :
    ∀ (l : List Ty), substTyListMap σ (renameTyList ρ l) = substTyListMap (fun i => σ (ρ i)) l
  | [] => rfl
  | x :: xs => by simp [renameTyList, substTyListMap, substTy_renameTy σ ρ x, substTyListMap_renameTy σ ρ xs]

theorem substTyFields_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) :
    ∀ (f : List (String × Ty)), substTyFields σ (renameTyFields ρ f) = substTyFields (fun i => σ (ρ i)) f
  | [] => rfl
  | (_, t) :: fs => by simp [renameTyFields, substTyFields, substTy_renameTy σ ρ t, substTyFields_renameTy σ ρ fs]

theorem substTyVarList_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) :
    ∀ (v : List (Variance × Ty)), substTyVarList σ (renameTyVarList ρ v) = substTyVarList (fun i => σ (ρ i)) v
  | [] => rfl
  | (_, t) :: vs => by simp [renameTyVarList, substTyVarList, substTy_renameTy σ ρ t, substTyVarList_renameTy σ ρ vs]
end

private theorem lift_substTy_substTy (τ σ : Nat → Ty) (i : Nat) :
    substTy (liftTySubst 1 τ) (liftTySubst 1 σ i) = liftTySubst 1 (fun j => substTy τ (σ j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    rfl
  · dsimp only [liftTySubst, shiftTy]
    simp only [hlt, ↓reduceIte]
    rw [substTy_renameTy, renameTy_substTy]
    apply substTy_ext
    intro k
    have hlt2 : ¬ (k + 1 < 1) := by omega
    dsimp only [liftTySubst, shiftTy]
    simp only [hlt2, ↓reduceIte, Nat.add_sub_cancel]

mutual
theorem substTy_substTy (τ σ : Nat → Ty) :
    ∀ (t : Ty), substTy τ (substTy σ t) = substTy (fun i => substTy τ (σ i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [substTy, substTyListMap_substTy τ σ ps, substTy_substTy τ σ r]
  | .meth s ps r => by simp [substTy, substTy_substTy τ σ s, substTyListMap_substTy τ σ ps, substTy_substTy τ σ r]
  | .forall_ b => by
    simp only [substTy, substTy_substTy (liftTySubst 1 τ) (liftTySubst 1 σ) b]
    exact congrArg Ty.forall_ (substTy_ext (lift_substTy_substTy τ σ) b)
  | .mu b => by
    simp only [substTy, substTy_substTy (liftTySubst 1 τ) (liftTySubst 1 σ) b]
    exact congrArg Ty.mu (substTy_ext (lift_substTy_substTy τ σ) b)
  | .tuple ts => by simp [substTy, substTyListMap_substTy τ σ ts]
  | .record fs => by simp [substTy, substTyFields_substTy τ σ fs]
  | .data _ as_ => by simp [substTy, substTyVarList_substTy τ σ as_]
  | .union a b => by simp [substTy, substTy_substTy τ σ a, substTy_substTy τ σ b]

theorem substTyListMap_substTy (τ σ : Nat → Ty) :
    ∀ (l : List Ty), substTyListMap τ (substTyListMap σ l) = substTyListMap (fun i => substTy τ (σ i)) l
  | [] => rfl
  | x :: xs => by simp [substTyListMap, substTy_substTy τ σ x, substTyListMap_substTy τ σ xs]

theorem substTyFields_substTy (τ σ : Nat → Ty) :
    ∀ (f : List (String × Ty)), substTyFields τ (substTyFields σ f) = substTyFields (fun i => substTy τ (σ i)) f
  | [] => rfl
  | (_, t) :: fs => by simp [substTyFields, substTy_substTy τ σ t, substTyFields_substTy τ σ fs]

theorem substTyVarList_substTy (τ σ : Nat → Ty) :
    ∀ (v : List (Variance × Ty)), substTyVarList τ (substTyVarList σ v) = substTyVarList (fun i => substTy τ (σ i)) v
  | [] => rfl
  | (_, t) :: vs => by simp [substTyVarList, substTy_substTy τ σ t, substTyVarList_substTy τ σ vs]
end

theorem renameTy_substTy0 (ρ : Nat → Nat) (u b : Ty) :
    renameTy ρ (substTy0 u b) = substTy0 (renameTy ρ u) (renameTy (liftTyRen 1 ρ) b) := by
  unfold substTy0 substTyList
  rw [renameTy_substTy, substTy_renameTy]
  apply substTy_ext
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have hlt : ¬ (j + 1 < 1) := by omega
    simp [liftTyRen, hlt, renameTy]

theorem substTy_substTy0 (τ : Nat → Ty) (u b : Ty) :
    substTy τ (substTy0 u b) = substTy0 (substTy τ u) (substTy (liftTySubst 1 τ) b) := by
  unfold substTy0 substTyList
  rw [substTy_substTy, substTy_substTy]
  apply substTy_ext
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have hlt : ¬ (j + 1 < 1) := by omega
    dsimp only [liftTySubst, shiftTy]
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
    rw [substTy_renameTy]
    symm
    calc substTy (fun k => match [substTy τ u][k + 1]? with | some v => v | none => .tvar (k + 1 - [substTy τ u].length)) (τ j)
      _ = substTy Ty.tvar (τ j) := substTy_ext (fun _ => by simp) (τ j)
      _ = τ j := substTy_id (τ j)

theorem substTy0_shiftTy1 (u t : Ty) : substTy0 u (shiftTy 1 t) = t := by
  unfold substTy0 substTyList shiftTy
  rw [substTy_renameTy]
  calc substTy (fun i => match [u][i + 1]? with | some v => v | none => .tvar (i + 1 - [u].length)) t
    _ = substTy Ty.tvar t := substTy_ext (fun _ => by simp) t
    _ = t := substTy_id t

theorem lookupField_renameTyFields (ρ : Nat → Nat) :
    ∀ (fs : List (String × Ty)) (k : String),
      lookupField (renameTyFields ρ fs) k = (lookupField fs k).map (renameTy ρ)
  | [], _ => rfl
  | (k', t) :: rest, k => by
    simp only [renameTyFields, lookupField]
    split
    · rfl
    · exact lookupField_renameTyFields ρ rest k

theorem lookupField_substTyFields (σ : Nat → Ty) :
    ∀ (fs : List (String × Ty)) (k : String),
      lookupField (substTyFields σ fs) k = (lookupField fs k).map (substTy σ)
  | [], _ => rfl
  | (k', t) :: rest, k => by
    simp only [substTyFields, lookupField]
    split
    · rfl
    · exact lookupField_substTyFields σ rest k

mutual
inductive Sub : Ty → Ty → Prop where
  | sub_refl {t} : Sub t t
  | sub_bot {t} : Sub .bot t
  | sub_top {t} : Sub t .top
  | sub_arrow {ps1 ps2 r1 r2} :
      SubContraList ps1 ps2 →
      Sub r1 r2 →
      Sub (.arrow ps1 r1) (.arrow ps2 r2)
  | sub_meth {s1 s2 ps1 ps2 r1 r2} :
      Sub s2 s1 →
      SubContraList ps1 ps2 →
      Sub r1 r2 →
      Sub (.meth s1 ps1 r1) (.meth s2 ps2 r2)
  | sub_forall {b1 b2} :
      Sub b1 b2 →
      Sub (.forall_ b1) (.forall_ b2)
  | sub_tuple {ts1 ts2} :
      SubCovList ts1 ts2 →
      Sub (.tuple ts1) (.tuple ts2)
  | sub_data {id args1 args2} :
      SubDataArgs args1 args2 →
      Sub (.data id args1) (.data id args2)
  | sub_record {fs1 fs2} :
      SubRecFields fs1 fs2 →
      Sub (.record fs1) (.record fs2)
  | sub_record_cov {fs1 fs2} :
      SubCovFields fs1 fs2 →
      Sub (.record fs1) (.record fs2)
  | sub_union_l {t u1 u2} :
      Sub t u1 →
      Sub t (.union u1 u2)
  | sub_union_r {t u1 u2} :
      Sub t u2 →
      Sub t (.union u1 u2)
  | sub_union_elim {t1 t2 u} :
      Sub t1 u →
      Sub t2 u →
      Sub (.union t1 t2) u
  | sub_trans {t1 t2 t3} :
      Sub t1 t2 →
      Sub t2 t3 →
      Sub t1 t3

inductive SubCovList : List Ty → List Ty → Prop where
  | nil : SubCovList [] []
  | cons {a b as_ bs} : Sub a b → SubCovList as_ bs → SubCovList (a :: as_) (b :: bs)

inductive SubContraList : List Ty → List Ty → Prop where
  | nil : SubContraList [] []
  | cons {a b as_ bs} : Sub b a → SubContraList as_ bs → SubContraList (a :: as_) (b :: bs)

inductive SubDataArgs : List (Variance × Ty) → List (Variance × Ty) → Prop where
  | nil : SubDataArgs [] []
  | cons_cov {t1 t2 as1 as2} : Sub t1 t2 → SubDataArgs as1 as2 → SubDataArgs ((.cov, t1) :: as1) ((.cov, t2) :: as2)
  | cons_contra {t1 t2 as1 as2} : Sub t2 t1 → SubDataArgs as1 as2 → SubDataArgs ((.contra, t1) :: as1) ((.contra, t2) :: as2)
  | cons_inv {t1 t2 as1 as2} : Sub t1 t2 → Sub t2 t1 → SubDataArgs as1 as2 → SubDataArgs ((.inv, t1) :: as1) ((.inv, t2) :: as2)
  | cons_bivar {t1 t2 as1 as2} : SubDataArgs as1 as2 → SubDataArgs ((.bivar, t1) :: as1) ((.bivar, t2) :: as2)

inductive SubCovFields : List (String × Ty) → List (String × Ty) → Prop where
  | nil : SubCovFields [] []
  | cons {k t1 t2 r1 r2} : Sub t1 t2 → SubCovFields r1 r2 → SubCovFields ((k, t1) :: r1) ((k, t2) :: r2)

inductive SubRecFields : List (String × Ty) → List (String × Ty) → Prop where
  | nil {fs1} : SubRecFields fs1 []
  | cons_keep {fs1 k t1 t2 rest} :
      lookupField fs1 k = some t1 →
      Sub t1 t2 →
      SubRecFields fs1 rest →
      SubRecFields fs1 ((k, t2) :: rest)
  | cons_erase_direct {fs1 k t1 selfTy ps r t2 rest} :
      lookupField fs1 k = some t1 →
      Sub t1 (.meth selfTy ps r) →
      Sub (.record fs1) selfTy →
      Sub (.arrow ps r) t2 →
      SubRecFields fs1 rest →
      SubRecFields fs1 ((k, t2) :: rest)
  | cons_erase_mu {fs1 k t1 selfTy ps r muBody t2 rest} :
      lookupField fs1 k = some t1 →
      Sub t1 (.meth selfTy ps r) →
      Sub (.mu muBody) selfTy →
      Sub (.record fs1) (substTy0 (.mu muBody) muBody) →
      Sub (.arrow ps r) t2 →
      SubRecFields fs1 rest →
      SubRecFields fs1 ((k, t2) :: rest)
end

def ValidSelf (recTy selfTy : Ty) : Prop :=
  Sub recTy selfTy ∨ ∃ muBody, Sub (.mu muBody) selfTy ∧ Sub recTy (substTy0 (.mu muBody) muBody)

theorem sub_trans {t1 t2 t3 : Ty} (h12 : Sub t1 t2) (h23 : Sub t2 t3) : Sub t1 t3 :=
  .sub_trans h12 h23

private def canBeArrowLike : Ty → Bool
  | .arrow _ _ => true
  | .top => true
  | .union a b => canBeArrowLike a || canBeArrowLike b
  | _ => false

private theorem sub_preserves_arrowLike {t u : Ty} (h : Sub t u) :
    canBeArrowLike t = true → canBeArrowLike u = true := by
  refine Sub.rec
    (motive_1 := fun t u _ => canBeArrowLike t = true → canBeArrowLike u = true)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (fun h => h)
    (fun h => by simp [canBeArrowLike] at h)
    (fun _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ ih ht => by simp [canBeArrowLike, ih ht])
    (fun _ ih ht => by simp [canBeArrowLike, ih ht])
    (fun _ _ ih1 ih2 ht => by
      simp [canBeArrowLike] at ht
      cases ht with
      | inl h1 => exact ih1 h1
      | inr h2 => exact ih2 h2)
    (fun _ _ ih1 ih2 ht => ih2 (ih1 ht))
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    h

theorem not_sub_arrow_meth {ps1 ps2 : List Ty} {r1 r2 s2 : Ty}
    (h : Sub (.arrow ps1 r1) (.meth s2 ps2 r2)) : False := by
  have hc := sub_preserves_arrowLike h rfl
  simp [canBeArrowLike] at hc

inductive DataArgSub : (Variance × Ty) → (Variance × Ty) → Prop where
  | cov {t1 t2} : Sub t1 t2 → DataArgSub (.cov, t1) (.cov, t2)
  | contra {t1 t2} : Sub t2 t1 → DataArgSub (.contra, t1) (.contra, t2)
  | inv {t1 t2} : Sub t1 t2 → Sub t2 t1 → DataArgSub (.inv, t1) (.inv, t2)
  | bivar {t1 t2} : DataArgSub (.bivar, t1) (.bivar, t2)

theorem subCovList_to_forall2 :
    ∀ {xs ys : List Ty}, SubCovList xs ys → List.Forall₂ Sub xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subCovList_to_forall2 hs)

theorem forall2_to_subCovList :
    ∀ {xs ys : List Ty}, List.Forall₂ Sub xs ys → SubCovList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall2_to_subCovList hs)

theorem subContraList_to_forall2 :
    ∀ {xs ys : List Ty}, SubContraList xs ys → List.Forall₂ (fun a b => Sub b a) xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subContraList_to_forall2 hs)

theorem forall2_to_subContraList :
    ∀ {xs ys : List Ty}, List.Forall₂ (fun a b => Sub b a) xs ys → SubContraList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall2_to_subContraList hs)

theorem subCovList_to_contra :
    ∀ {xs ys : List Ty}, SubCovList ys xs → SubContraList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subCovList_to_contra hs)

theorem subDataArgs_to_forall2 :
    ∀ {xs ys : List (Variance × Ty)}, SubDataArgs xs ys → List.Forall₂ DataArgSub xs ys
  | [], [], .nil => .nil
  | _, _, .cons_cov h hs => .cons (.cov h) (subDataArgs_to_forall2 hs)
  | _, _, .cons_contra h hs => .cons (.contra h) (subDataArgs_to_forall2 hs)
  | _, _, .cons_inv h1 h2 hs => .cons (.inv h1 h2) (subDataArgs_to_forall2 hs)
  | _, _, .cons_bivar hs => .cons .bivar (subDataArgs_to_forall2 hs)

theorem forall2_to_subDataArgs :
    ∀ {xs ys : List (Variance × Ty)}, List.Forall₂ DataArgSub xs ys → SubDataArgs xs ys
  | [], [], .nil => .nil
  | _, _, .cons (.cov h) hs => .cons_cov h (forall2_to_subDataArgs hs)
  | _, _, .cons (.contra h) hs => .cons_contra h (forall2_to_subDataArgs hs)
  | _, _, .cons (.inv h1 h2) hs => .cons_inv h1 h2 (forall2_to_subDataArgs hs)
  | _, _, .cons .bivar hs => .cons_bivar (forall2_to_subDataArgs hs)

def RecFieldRel (fs1 : List (String × Ty)) (k : String) (t2 : Ty) : Prop :=
  ∃ t1, lookupField fs1 k = some t1 ∧
    (Sub t1 t2 ∨ ∃ selfTy ps r, Sub t1 (.meth selfTy ps r) ∧ ValidSelf (.record fs1) selfTy ∧ Sub (.arrow ps r) t2)

theorem subRecFields_to_forall :
    ∀ {fs1 fs2 : List (String × Ty)}, SubRecFields fs1 fs2 →
      ∀ k t2, lookupField fs2 k = some t2 → RecFieldRel fs1 k t2
  | _, [], .nil, _, _, h => by simp [lookupField] at h
  | _, (k', _) :: _, .cons_keep hlk hsub hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact ⟨_, hlk, Or.inl hsub⟩
    · exact subRecFields_to_forall hrest k t2 h
  | _, (k', _) :: _, .cons_erase_direct hlk hmeth hself harr hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact ⟨_, hlk, Or.inr ⟨_, _, _, hmeth, Or.inl hself, harr⟩⟩
    · exact subRecFields_to_forall hrest k t2 h
  | _, (k', _) :: _, .cons_erase_mu hlk hmeth hmu hunf harr hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact ⟨_, hlk, Or.inr ⟨_, _, _, hmeth, Or.inr ⟨_, hmu, hunf⟩, harr⟩⟩
    · exact subRecFields_to_forall hrest k t2 h

theorem list_rel_to_subRecFields (fs1 : List (String × Ty)) :
    ∀ (fs2 : List (String × Ty)),
      (∀ p ∈ fs2, RecFieldRel fs1 p.1 p.2) → SubRecFields fs1 fs2
  | [], _ => .nil
  | (k, t2) :: rest, hall => by
    have hhead := hall (k, t2) List.mem_cons_self
    have htail := list_rel_to_subRecFields fs1 rest (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    rcases hhead with ⟨t1, hlk, hsub | ⟨selfTy, ps, r, hmeth, hvself, harr⟩⟩
    · exact .cons_keep hlk hsub htail
    · rcases hvself with hself | ⟨muBody, hmu, hunf⟩
      · exact .cons_erase_direct hlk hmeth hself harr htail
      · exact .cons_erase_mu hlk hmeth hmu hunf harr htail

private theorem subCovFields_lookup :
    ∀ {fs1 fs2 : List (String × Ty)}, SubCovFields fs1 fs2 →
      ∀ k t2, lookupField fs2 k = some t2 → ∃ t1, lookupField fs1 k = some t1 ∧ Sub t1 t2
  | [], [], .nil, _, _, h => by simp [lookupField] at h
  | (k', t1) :: _, (_, _) :: _, .cons hsub hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨t1, by simp [lookupField, heq], hsub⟩
    · rename_i hne
      obtain ⟨u1, hlk1, hsubU⟩ := subCovFields_lookup hrest k t2 h
      exact ⟨u1, by simp [lookupField, hne, hlk1], hsubU⟩

theorem subCovFields_to_forall {fs1 fs2 : List (String × Ty)} (hcf : SubCovFields fs1 fs2)
    (k : String) (t2 : Ty) (h : lookupField fs2 k = some t2) : RecFieldRel fs1 k t2 := by
  obtain ⟨t1, hlk1, hsub⟩ := subCovFields_lookup hcf k t2 h
  exact ⟨t1, hlk1, Or.inl hsub⟩

theorem validSelf_contra_cov {r1 r2 s1 s2 : Ty}
    (hr : Sub r1 r2) (hs : Sub s1 s2) (hv : ValidSelf r2 s1) : ValidSelf r1 s2 := by
  rcases hv with hdir | ⟨muBody, hmu, hunf⟩
  · exact Or.inl (.sub_trans hr (.sub_trans hdir hs))
  · exact Or.inr ⟨muBody, .sub_trans hmu hs, .sub_trans hr hunf⟩

inductive SubHead : Ty → Ty → Prop where
  | sh_bot {u} : SubHead .bot u
  | sh_top {t} : SubHead t .top
  | sh_num : SubHead .num .num
  | sh_str : SubHead .str .str
  | sh_bool : SubHead .bool .bool
  | sh_nothing : SubHead .nothing .nothing
  | sh_tvar {i} : SubHead (.tvar i) (.tvar i)
  | sh_arrow {ps1 ps2 r1 r2} :
      List.Forall₂ (fun a b => Sub b a) ps1 ps2 →
      Sub r1 r2 →
      SubHead (.arrow ps1 r1) (.arrow ps2 r2)
  | sh_meth {s1 s2 ps1 ps2 r1 r2} :
      Sub s2 s1 →
      List.Forall₂ (fun a b => Sub b a) ps1 ps2 →
      Sub r1 r2 →
      SubHead (.meth s1 ps1 r1) (.meth s2 ps2 r2)
  | sh_forall {b1 b2} :
      Sub b1 b2 →
      SubHead (.forall_ b1) (.forall_ b2)
  | sh_mu {b} : SubHead (.mu b) (.mu b)
  | sh_tuple {ts1 ts2} :
      List.Forall₂ Sub ts1 ts2 →
      SubHead (.tuple ts1) (.tuple ts2)
  | sh_data {id args1 args2} :
      List.Forall₂ DataArgSub args1 args2 →
      SubHead (.data id args1) (.data id args2)
  | sh_record {fs1 fs2} :
      Sub (.record fs1) (.record fs2) →
      (∀ k t2, lookupField fs2 k = some t2 → RecFieldRel fs1 k t2) →
      SubHead (.record fs1) (.record fs2)
  | sh_union_l {t u1 u2} :
      SubHead t u1 →
      SubHead t (.union u1 u2)
  | sh_union_r {t u1 u2} :
      SubHead t u2 →
      SubHead t (.union u1 u2)
  | sh_union_elim {t1 t2 u} :
      SubHead t1 u →
      SubHead t2 u →
      SubHead (.union t1 t2) u

private theorem forall2_refl_sub : ∀ (ts : List Ty), List.Forall₂ Sub ts ts
  | [] => .nil
  | _ :: ts => .cons .sub_refl (forall2_refl_sub ts)

private theorem forall2_refl_contra : ∀ (ts : List Ty), List.Forall₂ (fun a b => Sub b a) ts ts
  | [] => .nil
  | _ :: ts => .cons .sub_refl (forall2_refl_contra ts)

private theorem forall2_refl_dataArgs : ∀ (as_ : List (Variance × Ty)), List.Forall₂ DataArgSub as_ as_
  | [] => .nil
  | (.cov, _) :: rest => .cons (.cov .sub_refl) (forall2_refl_dataArgs rest)
  | (.contra, _) :: rest => .cons (.contra .sub_refl) (forall2_refl_dataArgs rest)
  | (.inv, _) :: rest => .cons (.inv .sub_refl .sub_refl) (forall2_refl_dataArgs rest)
  | (.bivar, _) :: rest => .cons .bivar (forall2_refl_dataArgs rest)

theorem subHead_refl : ∀ (t : Ty), SubHead t t
  | .num => .sh_num
  | .str => .sh_str
  | .bool => .sh_bool
  | .nothing => .sh_nothing
  | .top => .sh_top
  | .bot => .sh_bot
  | .tvar _ => .sh_tvar
  | .arrow ps _ => .sh_arrow (forall2_refl_contra ps) .sub_refl
  | .meth _ ps _ => .sh_meth .sub_refl (forall2_refl_contra ps) .sub_refl
  | .forall_ _ => .sh_forall .sub_refl
  | .mu _ => .sh_mu
  | .tuple ts => .sh_tuple (forall2_refl_sub ts)
  | .data _ as_ => .sh_data (forall2_refl_dataArgs as_)
  | .record _ => .sh_record .sub_refl (fun _ t2 hlk => ⟨t2, hlk, Or.inl .sub_refl⟩)
  | .union t1 t2 => .sh_union_elim (.sh_union_l (subHead_refl t1)) (.sh_union_r (subHead_refl t2))

private theorem forall2_trans_sub :
    ∀ {xs ys zs : List Ty}, List.Forall₂ Sub xs ys → List.Forall₂ Sub ys zs → List.Forall₂ Sub xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sub_trans h1 h2) (forall2_trans_sub hs1 hs2)

private theorem forall2_trans_contra :
    ∀ {xs ys zs : List Ty},
      List.Forall₂ (fun a b => Sub b a) xs ys →
      List.Forall₂ (fun a b => Sub b a) ys zs →
      List.Forall₂ (fun a b => Sub b a) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sub_trans h2 h1) (forall2_trans_contra hs1 hs2)

private theorem dataArgSub_trans {a b c : Variance × Ty}
    (h1 : DataArgSub a b) (h2 : DataArgSub b c) : DataArgSub a c := by
  cases h1 with
  | cov s1 => cases h2 with | cov s2 => exact .cov (.sub_trans s1 s2)
  | contra s1 => cases h2 with | contra s2 => exact .contra (.sub_trans s2 s1)
  | inv s1a s1b => cases h2 with | inv s2a s2b => exact .inv (.sub_trans s1a s2a) (.sub_trans s2b s1b)
  | bivar => cases h2 with | bivar => exact .bivar

private theorem forall2_trans_dataArgs :
    ∀ {xs ys zs : List (Variance × Ty)},
      List.Forall₂ DataArgSub xs ys →
      List.Forall₂ DataArgSub ys zs →
      List.Forall₂ DataArgSub xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (dataArgSub_trans h1 h2) (forall2_trans_dataArgs hs1 hs2)

private def isNonBotNonUnion : Ty → Bool
  | .bot => false
  | .union _ _ => false
  | _ => true

private def unionSize : Ty → Nat
  | .union a b => 1 + unionSize a + unionSize b
  | _ => 0

private theorem subHead_union_r1 {u1 u2 : Ty} : ∀ {t : Ty}, SubHead t u1 → SubHead t (.union u1 u2)
  | .union _ _, .sh_union_elim ha hb => .sh_union_elim (subHead_union_r1 ha) (subHead_union_r1 hb)
  | .union _ _, .sh_union_l hl => .sh_union_l (.sh_union_l hl)
  | .union _ _, .sh_union_r hr => .sh_union_l (.sh_union_r hr)
  | .union _ _, .sh_top => .sh_union_l .sh_top
  | .num, h | .str, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _ _, h | .forall_ _, h
  | .mu _, h | .tuple _, h | .record _, h | .data _ _, h => .sh_union_l h

private theorem subHead_union_r2 {u1 u2 : Ty} : ∀ {t : Ty}, SubHead t u2 → SubHead t (.union u1 u2)
  | .union _ _, .sh_union_elim ha hb => .sh_union_elim (subHead_union_r2 ha) (subHead_union_r2 hb)
  | .union _ _, .sh_union_l hl => .sh_union_r (.sh_union_l hl)
  | .union _ _, .sh_union_r hr => .sh_union_r (.sh_union_r hr)
  | .union _ _, .sh_top => .sh_union_r .sh_top
  | .num, h | .str, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _ _, h | .forall_ _, h
  | .mu _, h | .tuple _, h | .record _, h | .data _ _, h => .sh_union_r h

private theorem subHead_trans_aux :
    ∀ n : Nat, ∀ t1 t2 t3 : Ty,
      1 + unionSize t1 + unionSize t2 + unionSize t3 ≤ n →
      SubHead t1 t2 → SubHead t2 t3 → SubHead t1 t3
  | 0, _, _, _, hsz, _, _ => by omega
  | n + 1, t1, t2, t3, hsz, h12, h23 => by
    have ih := subHead_trans_aux n
    cases hnb1 : isNonBotNonUnion t1 with
    | false =>
      cases t1 with
      | bot => exact .sh_bot
      | union a b =>
        cases h12 with
        | sh_union_elim ha hb =>
          exact .sh_union_elim
            (ih a t2 t3 (by simp only [unionSize] at hsz; omega) ha h23)
            (ih b t2 t3 (by simp only [unionSize] at hsz; omega) hb h23)
        | sh_top =>
          exact .sh_union_elim
            (ih a .top t3 (by simp only [unionSize] at hsz ⊢; omega) .sh_top h23)
            (ih b .top t3 (by simp only [unionSize] at hsz ⊢; omega) .sh_top h23)
        | sh_union_l h1 =>
          cases h23 with
          | sh_top => exact .sh_top
          | sh_union_l hu1 =>
            exact subHead_union_r1 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu1)
          | sh_union_r hu2 =>
            exact subHead_union_r2 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu2)
          | sh_union_elim hm1 _ =>
            exact ih (.union a b) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h1 hm1
        | sh_union_r h2 =>
          cases h23 with
          | sh_top => exact .sh_top
          | sh_union_l hu1 =>
            exact subHead_union_r1 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu1)
          | sh_union_r hu2 =>
            exact subHead_union_r2 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu2)
          | sh_union_elim _ hm2 =>
            exact ih (.union a b) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h2 hm2
      | _ => simp [isNonBotNonUnion] at hnb1
    | true =>
      cases h23 with
      | sh_top => exact .sh_top
      | sh_union_l hu1 =>
        exact subHead_union_r1 (ih t1 t2 _ (by simp only [unionSize] at hsz; omega) h12 hu1)
      | sh_union_r hu2 =>
        exact subHead_union_r2 (ih t1 t2 _ (by simp only [unionSize] at hsz; omega) h12 hu2)
      | sh_union_elim hm1 hm2 =>
        cases h12 with
        | sh_union_l h1 =>
          exact ih t1 _ t3 (by simp only [unionSize] at hsz; omega) h1 hm1
        | sh_union_r h2 =>
          exact ih t1 _ t3 (by simp only [unionSize] at hsz; omega) h2 hm2
        | sh_bot => simp [isNonBotNonUnion] at hnb1
        | sh_union_elim _ _ => simp [isNonBotNonUnion] at hnb1
      | sh_bot =>
        cases h12 <;> simp [isNonBotNonUnion] at hnb1
      | sh_num => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_num
      | sh_str => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_str
      | sh_bool => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_bool
      | sh_nothing => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_nothing
      | sh_tvar => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_tvar
      | sh_mu => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_mu
      | sh_forall hb23 =>
        cases h12 with
        | sh_forall hb12 => exact .sh_forall (.sub_trans hb12 hb23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_arrow hps23 hr23 =>
        cases h12 with
        | sh_arrow hps12 hr12 =>
          exact .sh_arrow (forall2_trans_contra hps12 hps23) (.sub_trans hr12 hr23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_meth hs23 hps23 hr23 =>
        cases h12 with
        | sh_meth hs12 hps12 hr12 =>
          exact .sh_meth (.sub_trans hs23 hs12) (forall2_trans_contra hps12 hps23) (.sub_trans hr12 hr23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_tuple hts23 =>
        cases h12 with
        | sh_tuple hts12 => exact .sh_tuple (forall2_trans_sub hts12 hts23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_data has23 =>
        cases h12 with
        | sh_data has12 => exact .sh_data (forall2_trans_dataArgs has12 has23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_record hsub23 hrel23 =>
        cases h12 with
        | sh_record hsub12 hrel12 =>
          refine .sh_record (.sub_trans hsub12 hsub23) (fun k t3Field hlk3 => ?_)
          rcases hrel23 k t3Field hlk3 with ⟨t2Field, hlk2, hsub_t2_t3 | ⟨selfTy2, ps2, r2, hmeth2, hvself2, harr2⟩⟩
          · rcases hrel12 k t2Field hlk2 with ⟨t1Field, hlk1, hsub_t1_t2 | ⟨selfTy1, ps1, r1, hmeth1, hvself1, harr1⟩⟩
            · exact ⟨t1Field, hlk1, Or.inl (.sub_trans hsub_t1_t2 hsub_t2_t3)⟩
            · exact ⟨t1Field, hlk1, Or.inr ⟨selfTy1, ps1, r1, hmeth1, hvself1, .sub_trans harr1 hsub_t2_t3⟩⟩
          · rcases hrel12 k t2Field hlk2 with ⟨t1Field, hlk1, hsub_t1_t2 | ⟨_, _, _, _, _, harr1⟩⟩
            · exact ⟨t1Field, hlk1, Or.inr ⟨selfTy2, ps2, r2, .sub_trans hsub_t1_t2 hmeth2,
                validSelf_contra_cov hsub12 .sub_refl hvself2, harr2⟩⟩
            · exact False.elim (not_sub_arrow_meth (.sub_trans harr1 hmeth2))
        | _ => simp [isNonBotNonUnion] at hnb1

theorem subHead_trans {t1 t2 t3 : Ty} (h12 : SubHead t1 t2) (h23 : SubHead t2 t3) : SubHead t1 t3 :=
  subHead_trans_aux (1 + unionSize t1 + unionSize t2 + unionSize t3) t1 t2 t3 (Nat.le_refl _) h12 h23

theorem sub_to_subHead {t u : Ty} (h : Sub t u) : SubHead t u := by
  refine Sub.rec
    (motive_1 := fun t u _ => SubHead t u)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (fun {t} => subHead_refl t)
    .sh_bot
    .sh_top
    (fun hps hr _ _ => .sh_arrow (subContraList_to_forall2 hps) hr)
    (fun hs hps hr _ _ _ => .sh_meth hs (subContraList_to_forall2 hps) hr)
    (fun hb _ => .sh_forall hb)
    (fun hts _ => .sh_tuple (subCovList_to_forall2 hts))
    (fun has _ => .sh_data (subDataArgs_to_forall2 has))
    (fun hfs _ => .sh_record (.sub_record hfs) (subRecFields_to_forall hfs))
    (fun hcf _ => .sh_record (.sub_record_cov hcf) (subCovFields_to_forall hcf))
    (fun _ ih => .sh_union_l ih)
    (fun _ ih => .sh_union_r ih)
    (fun _ _ ih1 ih2 => .sh_union_elim ih1 ih2)
    (fun _ _ ih1 ih2 => subHead_trans ih1 ih2)
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial)
    trivial
    (fun _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    h

theorem sub_arrow_inv {ps1 ps2 : List Ty} {r1 r2 : Ty}
    (h : Sub (.arrow ps1 r1) (.arrow ps2 r2)) :
    List.Forall₂ (fun a b => Sub b a) ps1 ps2 ∧ Sub r1 r2 ∧ ps1.length = ps2.length := by
  cases sub_to_subHead h with
  | sh_arrow hps hr => exact ⟨hps, hr, hps.length_eq⟩

theorem sub_meth_inv {s1 s2 : Ty} {ps1 ps2 : List Ty} {r1 r2 : Ty}
    (h : Sub (.meth s1 ps1 r1) (.meth s2 ps2 r2)) :
    Sub s2 s1 ∧ List.Forall₂ (fun a b => Sub b a) ps1 ps2 ∧ Sub r1 r2 ∧ ps1.length = ps2.length := by
  cases sub_to_subHead h with
  | sh_meth hs hps hr => exact ⟨hs, hps, hr, hps.length_eq⟩

theorem sub_forall_inv {b1 b2 : Ty} (h : Sub (.forall_ b1) (.forall_ b2)) : Sub b1 b2 := by
  cases sub_to_subHead h with
  | sh_forall hb => exact hb

theorem sub_mu_inv {b1 b2 : Ty} (h : Sub (.mu b1) (.mu b2)) : b1 = b2 := by
  cases sub_to_subHead h with
  | sh_mu => rfl

theorem sub_tuple_inv {ts1 ts2 : List Ty} (h : Sub (.tuple ts1) (.tuple ts2)) :
    List.Forall₂ Sub ts1 ts2 ∧ ts1.length = ts2.length := by
  cases sub_to_subHead h with
  | sh_tuple hts => exact ⟨hts, hts.length_eq⟩

theorem sub_data_inv {id1 id2 : Nat} {args1 args2 : List (Variance × Ty)}
    (h : Sub (.data id1 args1) (.data id2 args2)) :
    id1 = id2 ∧ List.Forall₂ DataArgSub args1 args2 := by
  cases sub_to_subHead h with
  | sh_data has => exact ⟨rfl, has⟩

theorem sub_record_inv {fs1 fs2 : List (String × Ty)} (h : Sub (.record fs1) (.record fs2)) :
    ∀ k t2, lookupField fs2 k = some t2 → RecFieldRel fs1 k t2 := by
  cases sub_to_subHead h with
  | sh_record _ hrel => exact hrel

private theorem subHead_meth_to_sub {s : Ty} {ps : List Ty} {r : Ty} :
    ∀ {u : Ty}, SubHead (.meth s ps r) u → Sub (.meth s ps r) u
  | .top, _ => .sub_top
  | .meth _ _ _, .sh_meth hs hps hr => .sub_meth hs (forall2_to_subContraList hps) hr
  | .union _ _, .sh_union_l hl => .sub_union_l (subHead_meth_to_sub hl)
  | .union _ _, .sh_union_r hr => .sub_union_r (subHead_meth_to_sub hr)
  | .num, h | .str, h | .bool, h | .nothing, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .forall_ _, h | .mu _, h
  | .tuple _, h | .record _, h | .data _ _, h => by cases h

theorem sub_meth_noSurfaceMeth {s : Ty} {ps : List Ty} {r : Ty} :
    ∀ {T : Ty}, Sub (.meth s ps r) T → noSurfaceMeth T = true → Sub .top T
  | .top, _, _ => .sub_refl
  | .meth _ _ _, _, hnm => by simp [noSurfaceMeth] at hnm
  | .union _ _, h, hnm => by
    simp [noSurfaceMeth] at hnm
    cases sub_to_subHead h with
    | sh_union_l h1 =>
      exact .sub_union_l (sub_meth_noSurfaceMeth (subHead_meth_to_sub h1) hnm.1)
    | sh_union_r h2 =>
      exact .sub_union_r (sub_meth_noSurfaceMeth (subHead_meth_to_sub h2) hnm.2)
  | .num, h, _ | .str, h, _ | .bool, h, _ | .nothing, h, _ | .bot, h, _
  | .tvar _, h, _ | .arrow _ _, h, _ | .forall_ _, h, _ | .mu _, h, _
  | .tuple _, h, _ | .record _, h, _ | .data _ _, h, _ => by
    cases sub_to_subHead h

theorem sub_renameTy {t u : Ty} (h : Sub t u) (ρ : Nat → Nat) :
    Sub (renameTy ρ t) (renameTy ρ u) := by
  revert ρ
  refine Sub.rec
    (motive_1 := fun t u _ => ∀ ρ, Sub (renameTy ρ t) (renameTy ρ u))
    (motive_2 := fun xs ys _ => ∀ ρ, SubCovList (renameTyList ρ xs) (renameTyList ρ ys))
    (motive_3 := fun xs ys _ => ∀ ρ, SubContraList (renameTyList ρ xs) (renameTyList ρ ys))
    (motive_4 := fun xs ys _ => ∀ ρ, SubDataArgs (renameTyVarList ρ xs) (renameTyVarList ρ ys))
    (motive_5 := fun fs1 fs2 _ => ∀ ρ, SubCovFields (renameTyFields ρ fs1) (renameTyFields ρ fs2))
    (motive_6 := fun fs1 fs2 _ => ∀ ρ, SubRecFields (renameTyFields ρ fs1) (renameTyFields ρ fs2))
    (fun _ => .sub_refl)
    (fun _ => .sub_bot)
    (fun _ => .sub_top)
    (fun _ _ ihps ihr ρ => .sub_arrow (ihps ρ) (ihr ρ))
    (fun _ _ _ ihs ihps ihr ρ => .sub_meth (ihs ρ) (ihps ρ) (ihr ρ))
    (fun _ ihb ρ => .sub_forall (ihb (liftTyRen 1 ρ)))
    (fun _ ihts ρ => .sub_tuple (ihts ρ))
    (fun _ ihas ρ => .sub_data (ihas ρ))
    (fun _ ihfs ρ => .sub_record (ihfs ρ))
    (fun _ ihcf ρ => .sub_record_cov (ihcf ρ))
    (fun _ ih ρ => .sub_union_l (ih ρ))
    (fun _ ih ρ => .sub_union_r (ih ρ))
    (fun _ _ ih1 ih2 ρ => .sub_union_elim (ih1 ρ) (ih2 ρ))
    (fun _ _ ih1 ih2 ρ => .sub_trans (ih1 ρ) (ih2 ρ))
    (fun _ => .nil)
    (fun _ _ ih ihs ρ => .cons (ih ρ) (ihs ρ))
    (fun _ => .nil)
    (fun _ _ ih ihs ρ => .cons (ih ρ) (ihs ρ))
    (fun _ => .nil)
    (fun _ _ ih ihs ρ => .cons_cov (ih ρ) (ihs ρ))
    (fun _ _ ih ihs ρ => .cons_contra (ih ρ) (ihs ρ))
    (fun _ _ _ ih1 ih2 ihs ρ => .cons_inv (ih1 ρ) (ih2 ρ) (ihs ρ))
    (fun _ ihs ρ => .cons_bivar (ihs ρ))
    (fun _ => .nil)
    (fun _ _ ih ihs ρ => .cons (ih ρ) (ihs ρ))
    (fun _ => .nil)
    (fun {fs1 k t1 _ _} hlk _ _ ih ihrest ρ => by
      have hlk' : lookupField (renameTyFields ρ fs1) k = some (renameTy ρ t1) := by
        rw [lookupField_renameTyFields, hlk]; rfl
      exact .cons_keep hlk' (ih ρ) (ihrest ρ))
    (fun {fs1 k t1 _ _ _ _ _} hlk _ _ _ _ ihm ihself iharr ihrest ρ => by
      have hlk' : lookupField (renameTyFields ρ fs1) k = some (renameTy ρ t1) := by
        rw [lookupField_renameTyFields, hlk]; rfl
      exact .cons_erase_direct hlk' (ihm ρ) (ihself ρ) (iharr ρ) (ihrest ρ))
    (fun {fs1 k t1 _ _ _ _ _ _} hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest ρ => by
      have hlk' : lookupField (renameTyFields ρ fs1) k = some (renameTy ρ t1) := by
        rw [lookupField_renameTyFields, hlk]; rfl
      have hunf' := ihunf ρ
      rw [renameTy_substTy0] at hunf'
      exact .cons_erase_mu hlk' (ihm ρ) (ihmu ρ) hunf' (iharr ρ) (ihrest ρ))
    h

theorem sub_substTy {t u : Ty} (h : Sub t u) (σ : Nat → Ty) :
    Sub (substTy σ t) (substTy σ u) := by
  revert σ
  refine Sub.rec
    (motive_1 := fun t u _ => ∀ σ, Sub (substTy σ t) (substTy σ u))
    (motive_2 := fun xs ys _ => ∀ σ, SubCovList (substTyListMap σ xs) (substTyListMap σ ys))
    (motive_3 := fun xs ys _ => ∀ σ, SubContraList (substTyListMap σ xs) (substTyListMap σ ys))
    (motive_4 := fun xs ys _ => ∀ σ, SubDataArgs (substTyVarList σ xs) (substTyVarList σ ys))
    (motive_5 := fun fs1 fs2 _ => ∀ σ, SubCovFields (substTyFields σ fs1) (substTyFields σ fs2))
    (motive_6 := fun fs1 fs2 _ => ∀ σ, SubRecFields (substTyFields σ fs1) (substTyFields σ fs2))
    (fun _ => .sub_refl)
    (fun _ => .sub_bot)
    (fun _ => .sub_top)
    (fun _ _ ihps ihr σ => .sub_arrow (ihps σ) (ihr σ))
    (fun _ _ _ ihs ihps ihr σ => .sub_meth (ihs σ) (ihps σ) (ihr σ))
    (fun _ ihb σ => .sub_forall (ihb (liftTySubst 1 σ)))
    (fun _ ihts σ => .sub_tuple (ihts σ))
    (fun _ ihas σ => .sub_data (ihas σ))
    (fun _ ihfs σ => .sub_record (ihfs σ))
    (fun _ ihcf σ => .sub_record_cov (ihcf σ))
    (fun _ ih σ => .sub_union_l (ih σ))
    (fun _ ih σ => .sub_union_r (ih σ))
    (fun _ _ ih1 ih2 σ => .sub_union_elim (ih1 σ) (ih2 σ))
    (fun _ _ ih1 ih2 σ => .sub_trans (ih1 σ) (ih2 σ))
    (fun _ => .nil)
    (fun _ _ ih ihs σ => .cons (ih σ) (ihs σ))
    (fun _ => .nil)
    (fun _ _ ih ihs σ => .cons (ih σ) (ihs σ))
    (fun _ => .nil)
    (fun _ _ ih ihs σ => .cons_cov (ih σ) (ihs σ))
    (fun _ _ ih ihs σ => .cons_contra (ih σ) (ihs σ))
    (fun _ _ _ ih1 ih2 ihs σ => .cons_inv (ih1 σ) (ih2 σ) (ihs σ))
    (fun _ ihs σ => .cons_bivar (ihs σ))
    (fun _ => .nil)
    (fun _ _ ih ihs σ => .cons (ih σ) (ihs σ))
    (fun _ => .nil)
    (fun {fs1 k t1 _ _} hlk _ _ ih ihrest σ => by
      have hlk' : lookupField (substTyFields σ fs1) k = some (substTy σ t1) := by
        rw [lookupField_substTyFields, hlk]; rfl
      exact .cons_keep hlk' (ih σ) (ihrest σ))
    (fun {fs1 k t1 _ _ _ _ _} hlk _ _ _ _ ihm ihself iharr ihrest σ => by
      have hlk' : lookupField (substTyFields σ fs1) k = some (substTy σ t1) := by
        rw [lookupField_substTyFields, hlk]; rfl
      exact .cons_erase_direct hlk' (ihm σ) (ihself σ) (iharr σ) (ihrest σ))
    (fun {fs1 k t1 _ _ _ _ _ _} hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest σ => by
      have hlk' : lookupField (substTyFields σ fs1) k = some (substTy σ t1) := by
        rw [lookupField_substTyFields, hlk]; rfl
      have hunf' := ihunf σ
      rw [substTy_substTy0] at hunf'
      exact .cons_erase_mu hlk' (ihm σ) (ihmu σ) hunf' (iharr σ) (ihrest σ))
    h

theorem sub_substTy0 {b1 b2 : Ty} (u : Ty) (h : Sub b1 b2) :
    Sub (substTy0 u b1) (substTy0 u b2) :=
  sub_substTy h _

mutual
def tvarFreeFrom (lo : Nat) : Ty → Bool
  | .num | .str | .bool | .nothing | .top | .bot => true
  | .tvar i => i < lo
  | .arrow ps r => tvarFreeFromList lo ps && tvarFreeFrom lo r
  | .meth s ps r => tvarFreeFrom lo s && tvarFreeFromList lo ps && tvarFreeFrom lo r
  | .forall_ b => tvarFreeFrom (lo + 1) b
  | .mu b => tvarFreeFrom (lo + 1) b
  | .tuple ts => tvarFreeFromList lo ts
  | .record fs => tvarFreeFromFields lo fs
  | .data _ as_ => tvarFreeFromVars lo as_
  | .union a b => tvarFreeFrom lo a && tvarFreeFrom lo b

def tvarFreeFromList (lo : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => tvarFreeFrom lo t && tvarFreeFromList lo ts

def tvarFreeFromFields (lo : Nat) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => tvarFreeFrom lo t && tvarFreeFromFields lo fs

def tvarFreeFromVars (lo : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: vs => tvarFreeFrom lo t && tvarFreeFromVars lo vs
end

private theorem lift_eq_of_freeFrom {lo : Nat} {σ1 σ2 : Nat → Ty}
    (heq : ∀ i < lo, σ1 i = σ2 i) :
    ∀ i < lo + 1, liftTySubst 1 σ1 i = liftTySubst 1 σ2 i := by
  intro i hlt
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < lo := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftTySubst, hnl, heq j hj]

mutual
theorem substTy_eq_of_freeFrom :
    ∀ {t : Ty} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarFreeFrom lo t = true → (∀ i < lo, σ1 i = σ2 i) → substTy σ1 t = substTy σ2 t
  | .num, _, _, _, _, _ | .str, _, _, _, _, _ | .bool, _, _, _, _, _
  | .nothing, _, _, _, _, _ | .top, _, _, _, _, _ | .bot, _, _, _, _, _ => rfl
  | .tvar i, _, _, _, hfree, heq => by simp [tvarFreeFrom] at hfree; exact heq i hfree
  | .arrow ps r, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTyListMap_eq_of_freeFrom hfree.1 heq, substTy_eq_of_freeFrom hfree.2 heq]
  | .meth s ps r, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTy_eq_of_freeFrom hfree.1.1 heq, substTyListMap_eq_of_freeFrom hfree.1.2 heq, substTy_eq_of_freeFrom hfree.2 heq]
  | .forall_ b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTy_eq_of_freeFrom hfree (lift_eq_of_freeFrom heq)]
  | .mu b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTy_eq_of_freeFrom hfree (lift_eq_of_freeFrom heq)]
  | .tuple ts, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTyListMap_eq_of_freeFrom hfree heq]
  | .record fs, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTyFields_eq_of_freeFrom hfree heq]
  | .data _ as_, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTyVarList_eq_of_freeFrom hfree heq]
  | .union a b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [substTy, substTy_eq_of_freeFrom hfree.1 heq, substTy_eq_of_freeFrom hfree.2 heq]

theorem substTyListMap_eq_of_freeFrom :
    ∀ {l : List Ty} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarFreeFromList lo l = true → (∀ i < lo, σ1 i = σ2 i) → substTyListMap σ1 l = substTyListMap σ2 l
  | [], _, _, _, _, _ => rfl
  | x :: xs, _, _, _, hfree, heq => by
    simp [tvarFreeFromList] at hfree
    simp [substTyListMap, substTy_eq_of_freeFrom hfree.1 heq, substTyListMap_eq_of_freeFrom hfree.2 heq]

theorem substTyFields_eq_of_freeFrom :
    ∀ {f : List (String × Ty)} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarFreeFromFields lo f = true → (∀ i < lo, σ1 i = σ2 i) → substTyFields σ1 f = substTyFields σ2 f
  | [], _, _, _, _, _ => rfl
  | (_, t) :: fs, _, _, _, hfree, heq => by
    simp [tvarFreeFromFields] at hfree
    simp [substTyFields, substTy_eq_of_freeFrom hfree.1 heq, substTyFields_eq_of_freeFrom hfree.2 heq]

theorem substTyVarList_eq_of_freeFrom :
    ∀ {v : List (Variance × Ty)} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarFreeFromVars lo v = true → (∀ i < lo, σ1 i = σ2 i) → substTyVarList σ1 v = substTyVarList σ2 v
  | [], _, _, _, _, _ => rfl
  | (_, t) :: vs, _, _, _, hfree, heq => by
    simp [tvarFreeFromVars] at hfree
    simp [substTyVarList, substTy_eq_of_freeFrom hfree.1 heq, substTyVarList_eq_of_freeFrom hfree.2 heq]
end

mutual
def checkVariance (pol : Bool) (vr : Variance) (vIdx : Nat) : Ty → Bool
  | .num | .str | .bool | .nothing | .top | .bot => true
  | .tvar i =>
    if i == vIdx then
      match vr with
      | .cov => pol
      | .contra => !pol
      | .inv => true
      | .bivar => false
    else true
  | .arrow ps r => checkVarianceList (!pol) vr vIdx ps && checkVariance pol vr vIdx r
  | .meth s ps r => checkVariance (!pol) vr vIdx s && checkVarianceList (!pol) vr vIdx ps && checkVariance pol vr vIdx r
  | .forall_ b => checkVariance pol vr (vIdx + 1) b
  | .mu b => tvarFreeFrom 1 b
  | .tuple ts => checkVarianceList pol vr vIdx ts
  | .record fs => checkVarianceFields pol vr vIdx fs
  | .data _ as_ => checkVarianceDataArgs pol vr vIdx as_
  | .union a b => checkVariance pol vr vIdx a && checkVariance pol vr vIdx b

def checkVarianceList (pol : Bool) (vr : Variance) (vIdx : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => checkVariance pol vr vIdx t && checkVarianceList pol vr vIdx ts

def checkVarianceFields (pol : Bool) (vr : Variance) (vIdx : Nat) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => checkVariance pol vr vIdx t && checkVarianceFields pol vr vIdx fs

def checkVarianceDataArgs (pol : Bool) (vr : Variance) (vIdx : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (.cov, t) :: rest => checkVariance pol vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.contra, t) :: rest => checkVariance (!pol) vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.inv, t) :: rest =>
    checkVariance true vr vIdx t && checkVariance false vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.bivar, _) :: rest => checkVarianceDataArgs pol vr vIdx rest
end

def VarEnvRel (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty) : Prop :=
  (∀ j < depth, σ1 j = .tvar j ∧ σ2 j = .tvar j) ∧
  (∀ k, ∀ _ : k < vars.length, DataArgSub (vars[k], σ1 (depth + k)) (vars[k], σ2 (depth + k))) ∧
  (∀ i, depth + vars.length ≤ i → σ1 i = σ2 i)

private theorem varEnvRel_lift {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : VarEnvRel depth vars σ1 σ2) :
    VarEnvRel (depth + 1) vars (liftTySubst 1 σ1) (liftTySubst 1 σ2) := by
  obtain ⟨hdep, hvars, hhi⟩ := hrel
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have hm : m < depth := Nat.lt_of_succ_lt_succ hj
      obtain ⟨h1, h2⟩ := hdep m hm
      have hnl : ¬ (m + 1 < 1) := by omega
      simp [liftTySubst, hnl, h1, h2, shiftTy, renameTy]
  · intro k hk
    have hnl : ¬ (depth + 1 + k < 1) := by omega
    have hidx : depth + 1 + k - 1 = depth + k := by omega
    simp only [liftTySubst, hnl, ↓reduceIte, hidx, shiftTy]
    have hd := hvars k hk
    cases hvk : vars[k] <;> rw [hvk] at hd
    · cases hd with | cov hs => exact .cov (sub_renameTy hs _)
    · cases hd with | contra hs => exact .contra (sub_renameTy hs _)
    · cases hd with | inv hsa hsb => exact .inv (sub_renameTy hsa _) (sub_renameTy hsb _)
    · exact .bivar
  · intro i hi
    have hnl : ¬ (i < 1) := by omega
    have hi' : depth + vars.length ≤ i - 1 := by omega
    simp [liftTySubst, hnl, hhi (i - 1) hi']

mutual
theorem variance_subst :
    ∀ (t : Ty) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVariance pol vars[k] (depth + k) t = true) →
      (if pol then Sub (substTy σ1 t) (substTy σ2 t) else Sub (substTy σ2 t) (substTy σ1 t))
  | .num, pol, _, _, _, _, _, _ | .str, pol, _, _, _, _, _, _ | .bool, pol, _, _, _, _, _, _
  | .nothing, pol, _, _, _, _, _, _ | .top, pol, _, _, _, _, _, _ | .bot, pol, _, _, _, _, _, _ => by
    cases pol <;> exact .sub_refl
  | .tvar i, pol, depth, vars, σ1, σ2, hrel, hchk => by
    obtain ⟨hdep, hvars, hhi⟩ := hrel
    by_cases hltD : i < depth
    · obtain ⟨e1, e2⟩ := hdep i hltD
      cases pol <;> simp [substTy, e1, e2] <;> exact .sub_refl
    · by_cases hltV : i < depth + vars.length
      · have hk : i - depth < vars.length := by omega
        have hiEq : depth + (i - depth) = i := by omega
        have hc := hchk (i - depth) hk
        have hd := hvars (i - depth) hk
        rw [hiEq] at hc hd
        simp [checkVariance] at hc
        cases hvk : vars[i - depth] <;> rw [hvk] at hc hd
        · cases hd with
          | cov hs =>
            cases pol <;> simp at hc ⊢
            exact hs
        · cases hd with
          | contra hs =>
            cases pol <;> simp at hc ⊢
            exact hs
        · cases hd with
          | inv hsa hsb =>
            cases pol
            · exact hsb
            · exact hsa
        · simp at hc
      · have hge : depth + vars.length ≤ i := by omega
        have heq := hhi i hge
        cases pol <;> simp [substTy, heq] <;> exact .sub_refl
  | .arrow ps r, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hps := variance_subst_list ps (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hr := variance_subst r pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy] at hps hr ⊢ <;> exact .sub_arrow (subCovList_to_contra hps) hr
  | .meth s ps r, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hs := variance_subst s (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1.1)
    have hps := variance_subst_list ps (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1.2)
    have hr := variance_subst r pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy] at hs hps hr ⊢ <;> exact .sub_meth hs (subCovList_to_contra hps) hr
  | .forall_ b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hb := variance_subst b pol (depth + 1) vars (liftTySubst 1 σ1) (liftTySubst 1 σ2)
      (varEnvRel_lift hrel)
      (fun k hk => by
        have h := hchk k hk
        simp [checkVariance] at h
        have hadd : depth + 1 + k = depth + k + 1 := by omega
        rwa [hadd])
    cases pol <;> simp [substTy] at hb ⊢ <;> exact .sub_forall hb
  | .mu b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    cases hvarsEmpty : vars with
    | nil =>
      obtain ⟨hdep, _, hhi⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp [hvarsEmpty]; omega)
      have heqMu : substTy σ1 (.mu b) = substTy σ2 (.mu b) := substTy_ext heqAll (.mu b)
      cases pol <;> simp [heqMu] <;> exact .sub_refl
    | cons _ _ =>
      have hc0 := hchk 0 (by simp [hvarsEmpty])
      simp [checkVariance] at hc0
      have heqBody : substTy (liftTySubst 1 σ1) b = substTy (liftTySubst 1 σ2) b :=
        substTy_eq_of_freeFrom hc0 (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rfl)
      cases pol <;> simp [substTy, heqBody] <;> exact .sub_refl
  | .tuple ts, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hts := variance_subst_list ts pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy] at hts ⊢ <;> exact .sub_tuple hts
  | .record fs, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hfs := variance_subst_fields fs pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy] at hfs ⊢ <;> exact .sub_record_cov hfs
  | .data _ as_, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have has := variance_subst_vars as_ pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy] at has ⊢ <;> exact .sub_data has
  | .union a b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ha := variance_subst a pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hb := variance_subst b pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy] at ha hb ⊢ <;> exact .sub_union_elim (.sub_union_l ha) (.sub_union_r hb)

theorem variance_subst_list :
    ∀ (l : List Ty) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceList pol vars[k] (depth + k) l = true) →
      (if pol then SubCovList (substTyListMap σ1 l) (substTyListMap σ2 l)
       else SubCovList (substTyListMap σ2 l) (substTyListMap σ1 l))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | x :: xs, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hx := variance_subst x pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.1)
    have hxs := variance_subst_list xs pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.2)
    cases pol <;> simp [substTyListMap] at hx hxs ⊢ <;> exact .cons hx hxs

theorem variance_subst_fields :
    ∀ (f : List (String × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceFields pol vars[k] (depth + k) f = true) →
      (if pol then SubCovFields (substTyFields σ1 f) (substTyFields σ2 f)
       else SubCovFields (substTyFields σ2 f) (substTyFields σ1 f))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (_, ft) :: rest, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ht := variance_subst ft pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.1)
    have hrest := variance_subst_fields rest pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.2)
    cases pol <;> simp [substTyFields] at ht hrest ⊢ <;> exact .cons ht hrest

theorem variance_subst_vars :
    ∀ (v : List (Variance × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceDataArgs pol vars[k] (depth + k) v = true) →
      (if pol then SubDataArgs (substTyVarList σ1 v) (substTyVarList σ2 v)
       else SubDataArgs (substTyVarList σ2 v) (substTyVarList σ1 v))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (vr, vt) :: rest, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hrest := variance_subst_vars rest pol depth vars σ1 σ2 hrel
      (fun k hk => by
        have h := hchk k hk
        cases vr <;> simp [checkVarianceDataArgs] at h
        · exact h.2
        · exact h.2
        · exact h.2
        · exact h)
    cases vr with
    | cov =>
      have ht := variance_subst vt pol depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substTyVarList] at ht hrest ⊢ <;> exact .cons_cov ht hrest
    | contra =>
      have ht := variance_subst vt (!pol) depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substTyVarList] at ht hrest ⊢ <;> exact .cons_contra ht hrest
    | inv =>
      have htPos := variance_subst vt true depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.1)
      have htNeg := variance_subst vt false depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.2)
      simp at htPos htNeg
      cases pol <;> simp [substTyVarList] at hrest ⊢
      · exact .cons_inv htNeg htPos hrest
      · exact .cons_inv htPos htNeg hrest
    | bivar =>
      cases pol <;> simp [substTyVarList] at hrest ⊢ <;> exact .cons_bivar hrest
end

private theorem zip_dataArgSub_get :
    ∀ {vars : List Variance} {as1 as2 : List Ty},
      (hl1 : vars.length = as1.length) →
      (hl2 : vars.length = as2.length) →
      List.Forall₂ DataArgSub (vars.zip as1) (vars.zip as2) →
      ∀ k (hk : k < vars.length),
        DataArgSub (vars[k], as1[k]'(by omega))
                   (vars[k], as2[k]'(by omega))
  | [], [], [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _ :: _, _, _, .cons hd _, 0, _ => hd
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons _ hds, k + 1, hk =>
    zip_dataArgSub_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)

theorem variance_substTyList_sub {vars : List Variance} {as1 as2 : List Ty} {ft : Ty}
    (hl1 : vars.length = as1.length)
    (hl2 : vars.length = as2.length)
    (hargs : List.Forall₂ DataArgSub (vars.zip as1) (vars.zip as2))
    (hchk : ∀ k (hk : k < vars.length), checkVariance true vars[k] k ft = true) :
    Sub (substTyList as1 ft) (substTyList as2 ft) := by
  unfold substTyList
  have hrel : VarEnvRel 0 vars
      (fun i => match as1[i]? with | some u => u | none => .tvar (i - as1.length))
      (fun i => match as2[i]? with | some u => u | none => .tvar (i - as2.length)) := by
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩
    · intro k hk
      have hk1 : k < as1.length := hl1 ▸ hk
      have hk2 : k < as2.length := hl2 ▸ hk
      simp only [Nat.zero_add, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      exact zip_dataArgSub_get hl1 hl2 hargs k hk
    · intro i hi
      have hge1 : ¬ (i < as1.length) := by omega
      have hge2 : ¬ (i < as2.length) := by omega
      have hn1 : as1[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge1)
      have hn2 : as2[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge2)
      dsimp only
      rw [hn1, hn2, ← hl1, ← hl2]
  have hchk' : ∀ k (hk : k < vars.length), checkVariance true vars[k] (0 + k) ft = true := by
    intro k hk; simpa using hchk k hk
  exact variance_subst ft true 0 vars _ _ hrel hchk'

def extractMethCandidates : Ty → List (Ty × List Ty × Ty)
  | .meth s ps r => [(s, ps, r)]
  | .union a b => extractMethCandidates a ++ extractMethCandidates b
  | _ => []

def extractMuBodies : Ty → List Ty
  | .mu b => [b]
  | .union a b => extractMuBodies a ++ extractMuBodies b
  | _ => []

def scCov (sc : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => sc a b && scCov sc as_ bs
  | _, _ => false

def scContra (sc : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => sc b a && scContra sc as_ bs
  | _, _ => false

def scData (sc : Ty → Ty → Bool) : List (Variance × Ty) → List (Variance × Ty) → Bool
  | [], [] => true
  | (.cov, t1) :: as1, (.cov, t2) :: as2 => sc t1 t2 && scData sc as1 as2
  | (.contra, t1) :: as1, (.contra, t2) :: as2 => sc t2 t1 && scData sc as1 as2
  | (.inv, t1) :: as1, (.inv, t2) :: as2 => sc t1 t2 && sc t2 t1 && scData sc as1 as2
  | (.bivar, _) :: as1, (.bivar, _) :: as2 => scData sc as1 as2
  | _, _ => false

def scMuSelf (sc : Ty → Ty → Bool) (recTy selfTy : Ty) : List Ty → Bool
  | [] => false
  | muBody :: rest =>
    (sc (.mu muBody) selfTy && sc recTy (substTy0 (.mu muBody) muBody)) ||
    scMuSelf sc recTy selfTy rest

def scMethErase (sc : Ty → Ty → Bool) (fs1 : List (String × Ty)) (t1 t2 : Ty) :
    List (Ty × List Ty × Ty) → Bool
  | [] => false
  | (selfTy, ps, r) :: rest =>
    (sc t1 (.meth selfTy ps r) &&
     sc (.arrow ps r) t2 &&
     (sc (.record fs1) selfTy || scMuSelf sc (.record fs1) selfTy (extractMuBodies selfTy))) ||
    scMethErase sc fs1 t1 t2 rest

def scRecFields (sc : Ty → Ty → Bool) (fs1 : List (String × Ty)) : List (String × Ty) → Bool
  | [] => true
  | (k, t2) :: rest =>
    (match lookupField fs1 k with
     | none => false
     | some t1 => sc t1 t2 || scMethErase sc fs1 t1 t2 (extractMethCandidates t1)) &&
    scRecFields sc fs1 rest

def scStruct (sc : Ty → Ty → Bool) : Ty → Ty → Bool
  | .arrow ps1 r1, .arrow ps2 r2 => scContra sc ps1 ps2 && sc r1 r2
  | .meth s1 ps1 r1, .meth s2 ps2 r2 => sc s2 s1 && scContra sc ps1 ps2 && sc r1 r2
  | .forall_ b1, .forall_ b2 => sc b1 b2
  | .tuple ts1, .tuple ts2 => scCov sc ts1 ts2
  | .data id1 as1, .data id2 as2 => id1 == id2 && scData sc as1 as2
  | .record fs1, .record fs2 => scRecFields sc fs1 fs2
  | _, _ => false

def subCheck : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | fuel + 1, t, u =>
    let sc := subCheck fuel
    match t with
    | .bot => true
    | .union t1 t2 => sc t1 u && sc t2 u
    | _ =>
      if tyEq t u then true
      else
        match u with
        | .top => true
        | .union u1 u2 => sc t u1 || sc t u2
        | _ => scStruct sc t u

def validSelfCheck (fuel : Nat) (recTy selfTy : Ty) : Bool :=
  let sc := subCheck fuel
  sc recTy selfTy || scMuSelf sc recTy selfTy (extractMuBodies selfTy)

private theorem scCov_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scCov sc xs ys = true → SubCovList xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scCov] at h
  | [], _ :: _, h => by simp [scCov] at h
  | a :: as_, b :: bs, h => by
    simp [scCov] at h
    exact .cons (hsc a b h.1) (scCov_sound hsc h.2)

private theorem scContra_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scContra sc xs ys = true → SubContraList xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scContra] at h
  | [], _ :: _, h => by simp [scContra] at h
  | a :: as_, b :: bs, h => by
    simp [scContra] at h
    exact .cons (hsc b a h.1) (scContra_sound hsc h.2)

private theorem scData_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scData sc xs ys = true → SubDataArgs xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scData] at h
  | [], _ :: _, h => by simp [scData] at h
  | (v1, t1) :: as1, (v2, t2) :: as2, h => by
    cases v1 <;> cases v2 <;> simp [scData] at h
    · exact .cons_cov (hsc t1 t2 h.1) (scData_sound hsc h.2)
    · exact .cons_contra (hsc t2 t1 h.1) (scData_sound hsc h.2)
    · exact .cons_inv (hsc t1 t2 h.1.1) (hsc t2 t1 h.1.2) (scData_sound hsc h.2)
    · exact .cons_bivar (scData_sound hsc h)

private theorem scMuSelf_sound {sc : Ty → Ty → Bool} {recTy selfTy : Ty}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {mus}, scMuSelf sc recTy selfTy mus = true →
      ∃ muBody, Sub (.mu muBody) selfTy ∧ Sub recTy (substTy0 (.mu muBody) muBody)
  | [], h => by simp [scMuSelf] at h
  | muBody :: rest, h => by
    simp [scMuSelf] at h
    rcases h with ⟨h1, h2⟩ | hrest
    · exact ⟨muBody, hsc _ _ h1, hsc _ _ h2⟩
    · exact scMuSelf_sound hsc hrest

private theorem scMethErase_sound {sc : Ty → Ty → Bool} {fs1 : List (String × Ty)} {k : String}
    {t1 t2 : Ty} {rest : List (String × Ty)}
    (hlk : lookupField fs1 k = some t1)
    (hrest : SubRecFields fs1 rest)
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {cands}, scMethErase sc fs1 t1 t2 cands = true → SubRecFields fs1 ((k, t2) :: rest)
  | [], h => by simp [scMethErase] at h
  | (selfTy, ps, r) :: cs, h => by
    simp [scMethErase] at h
    rcases h with ⟨⟨hm, harr⟩, hself | hmu⟩ | hcs
    · exact .cons_erase_direct hlk (hsc _ _ hm) (hsc _ _ hself) (hsc _ _ harr) hrest
    · obtain ⟨muBody, h1, h2⟩ := scMuSelf_sound hsc hmu
      exact .cons_erase_mu hlk (hsc _ _ hm) h1 h2 (hsc _ _ harr) hrest
    · exact scMethErase_sound hlk hrest hsc hcs

private theorem scRecFields_sound {sc : Ty → Ty → Bool} {fs1 : List (String × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {fs2}, scRecFields sc fs1 fs2 = true → SubRecFields fs1 fs2
  | [], _ => .nil
  | (k, t2) :: rest, h => by
    simp [scRecFields] at h
    obtain ⟨hhead, htail⟩ := h
    have hrest := scRecFields_sound hsc htail
    cases hlk : lookupField fs1 k with
    | none => simp [hlk] at hhead
    | some t1 =>
      simp [hlk] at hhead
      rcases hhead with hkeep | herase
      · exact .cons_keep hlk (hsc _ _ hkeep) hrest
      · exact scMethErase_sound hlk hrest hsc herase

private theorem scStruct_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {t u}, scStruct sc t u = true → Sub t u
  | .arrow ps1 r1, .arrow ps2 r2, h => by
    simp [scStruct] at h
    exact .sub_arrow (scContra_sound hsc h.1) (hsc r1 r2 h.2)
  | .meth s1 ps1 r1, .meth s2 ps2 r2, h => by
    simp [scStruct] at h
    exact .sub_meth (hsc s2 s1 h.1.1) (scContra_sound hsc h.1.2) (hsc r1 r2 h.2)
  | .forall_ b1, .forall_ b2, h => by
    simp [scStruct] at h
    exact .sub_forall (hsc b1 b2 h)
  | .tuple ts1, .tuple ts2, h => by
    simp [scStruct] at h
    exact .sub_tuple (scCov_sound hsc h)
  | .data id1 as1, .data id2 as2, h => by
    simp [scStruct] at h
    obtain ⟨hid, has⟩ := h
    subst hid
    exact .sub_data (scData_sound hsc has)
  | .record fs1, .record fs2, h => by
    simp [scStruct] at h
    exact .sub_record (scRecFields_sound hsc h)
  | t, u, h => by
    cases t <;> cases u <;> simp [scStruct] at h
    · exact .sub_arrow (scContra_sound hsc h.1) (hsc _ _ h.2)
    · exact .sub_meth (hsc _ _ h.1.1) (scContra_sound hsc h.1.2) (hsc _ _ h.2)
    · exact .sub_forall (hsc _ _ h)
    · exact .sub_tuple (scCov_sound hsc h)
    · exact .sub_record (scRecFields_sound hsc h)
    · obtain ⟨hid, has⟩ := h; subst hid; exact .sub_data (scData_sound hsc has)

theorem subCheck_sound : ∀ {fuel : Nat} {t u : Ty}, subCheck fuel t u = true → Sub t u
  | 0, _, _, h => by simp [subCheck] at h
  | fuel + 1, t, u, h => by
    have ih : ∀ a b, subCheck fuel a b = true → Sub a b := fun _ _ hab => subCheck_sound hab
    cases t with
    | bot => exact .sub_bot
    | union t1 t2 =>
      simp [subCheck] at h
      exact .sub_union_elim (ih t1 u h.1) (ih t2 u h.2)
    | _ =>
      unfold subCheck at h
      simp only at h
      split at h
      · rename_i heq
        rw [tyEq_sound heq]
        exact .sub_refl
      · cases u with
        | top => exact .sub_top
        | union u1 u2 =>
          simp at h
          rcases h with h1 | h2
          · exact .sub_union_l (ih _ u1 h1)
          · exact .sub_union_r (ih _ u2 h2)
        | _ => exact scStruct_sound ih h

theorem validSelfCheck_sound {fuel : Nat} {recTy selfTy : Ty}
    (h : validSelfCheck fuel recTy selfTy = true) : ValidSelf recTy selfTy := by
  simp [validSelfCheck] at h
  rcases h with hdir | hmu
  · exact Or.inl (subCheck_sound hdir)
  · exact Or.inr (scMuSelf_sound (fun _ _ hab => subCheck_sound hab) hmu)

end StaticPyret
