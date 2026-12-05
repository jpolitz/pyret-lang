import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker
import StaticPyret.Semantics
import StaticPyret.Eval

namespace StaticPyret

theorem noSurfaceMeth_renameTy (ρ : Nat → Nat) : ∀ (t : Ty), noSurfaceMeth (renameTy ρ t) = noSurfaceMeth t
  | .meth _ _ _ => rfl
  | .union a b => by simp [renameTy, noSurfaceMeth, noSurfaceMeth_renameTy ρ a, noSurfaceMeth_renameTy ρ b]
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _
  | .arrow _ _ | .forall_ _ | .mu _ | .tuple _ | .record _ | .data _ _ => rfl

theorem noSurfaceMethList_renameTyList (ρ : Nat → Nat) :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMethList (renameTyList ρ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp [noSurfaceMethList] at h
    simp [renameTyList, noSurfaceMethList, noSurfaceMeth_renameTy, h.1, noSurfaceMethList_renameTyList ρ h.2]

theorem noSurfaceMeth_substTy {σ : Nat → Ty} (hσ : ∀ i, noSurfaceMeth (σ i) = true) :
    ∀ {t : Ty}, noSurfaceMeth t = true → noSurfaceMeth (substTy σ t) = true
  | .meth _ _ _, h => by simp [noSurfaceMeth] at h
  | .tvar i, _ => hσ i
  | .union a b, h => by
    simp [noSurfaceMeth] at h
    simp [substTy, noSurfaceMeth, noSurfaceMeth_substTy hσ h.1, noSurfaceMeth_substTy hσ h.2]
  | .num, _ | .str, _ | .bool, _ | .nothing, _ | .top, _ | .bot, _
  | .arrow _ _, _ | .forall_ _, _ | .mu _, _ | .tuple _, _ | .record _, _ | .data _ _, _ => rfl

theorem noSurfaceMethList_substTyListMap {σ : Nat → Ty} (hσ : ∀ i, noSurfaceMeth (σ i) = true) :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMethList (substTyListMap σ ts) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [noSurfaceMethList] at h
    simp [substTyListMap, noSurfaceMethList, noSurfaceMeth_substTy hσ h.1, noSurfaceMethList_substTyListMap hσ h.2]

private theorem lift_ren_eq_of_freeFrom {lo : Nat} {ρ1 ρ2 : Nat → Nat}
    (heq : ∀ i < lo, ρ1 i = ρ2 i) :
    ∀ i < lo + 1, liftTyRen 1 ρ1 i = liftTyRen 1 ρ2 i := by
  intro i hlt
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < lo := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftTyRen, hnl, heq j hj]

mutual
theorem renameTy_eq_of_freeFrom :
    ∀ {t : Ty} {lo : Nat} {ρ1 ρ2 : Nat → Nat},
      tvarFreeFrom lo t = true → (∀ i < lo, ρ1 i = ρ2 i) → renameTy ρ1 t = renameTy ρ2 t
  | .num, _, _, _, _, _ | .str, _, _, _, _, _ | .bool, _, _, _, _, _
  | .nothing, _, _, _, _, _ | .top, _, _, _, _, _ | .bot, _, _, _, _, _ => rfl
  | .tvar i, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    exact congrArg Ty.tvar (heq i hfree)
  | .arrow ps r, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTyList_eq_of_freeFrom hfree.1 heq, renameTy_eq_of_freeFrom hfree.2 heq]
  | .meth s ps r, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTy_eq_of_freeFrom hfree.1.1 heq, renameTyList_eq_of_freeFrom hfree.1.2 heq, renameTy_eq_of_freeFrom hfree.2 heq]
  | .forall_ b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTy_eq_of_freeFrom hfree (lift_ren_eq_of_freeFrom heq)]
  | .mu b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTy_eq_of_freeFrom hfree (lift_ren_eq_of_freeFrom heq)]
  | .tuple ts, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTyList_eq_of_freeFrom hfree heq]
  | .record fs, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTyFields_eq_of_freeFrom hfree heq]
  | .data _ as_, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTyVarList_eq_of_freeFrom hfree heq]
  | .union a b, _, _, _, hfree, heq => by
    simp [tvarFreeFrom] at hfree
    simp [renameTy, renameTy_eq_of_freeFrom hfree.1 heq, renameTy_eq_of_freeFrom hfree.2 heq]

theorem renameTyList_eq_of_freeFrom :
    ∀ {l : List Ty} {lo : Nat} {ρ1 ρ2 : Nat → Nat},
      tvarFreeFromList lo l = true → (∀ i < lo, ρ1 i = ρ2 i) → renameTyList ρ1 l = renameTyList ρ2 l
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, hfree, heq => by
    simp [tvarFreeFromList] at hfree
    simp [renameTyList, renameTy_eq_of_freeFrom hfree.1 heq, renameTyList_eq_of_freeFrom hfree.2 heq]

theorem renameTyFields_eq_of_freeFrom :
    ∀ {f : List (String × Ty)} {lo : Nat} {ρ1 ρ2 : Nat → Nat},
      tvarFreeFromFields lo f = true → (∀ i < lo, ρ1 i = ρ2 i) → renameTyFields ρ1 f = renameTyFields ρ2 f
  | [], _, _, _, _, _ => rfl
  | (_, _) :: _, _, _, _, hfree, heq => by
    simp [tvarFreeFromFields] at hfree
    simp [renameTyFields, renameTy_eq_of_freeFrom hfree.1 heq, renameTyFields_eq_of_freeFrom hfree.2 heq]

theorem renameTyVarList_eq_of_freeFrom :
    ∀ {v : List (Variance × Ty)} {lo : Nat} {ρ1 ρ2 : Nat → Nat},
      tvarFreeFromVars lo v = true → (∀ i < lo, ρ1 i = ρ2 i) → renameTyVarList ρ1 v = renameTyVarList ρ2 v
  | [], _, _, _, _, _ => rfl
  | (_, _) :: _, _, _, _, hfree, heq => by
    simp [tvarFreeFromVars] at hfree
    simp [renameTyVarList, renameTy_eq_of_freeFrom hfree.1 heq, renameTyVarList_eq_of_freeFrom hfree.2 heq]
end

theorem renameTy_closed {t : Ty} (hfree : tvarFreeFrom 0 t = true) (ρ : Nat → Nat) :
    renameTy ρ t = t := by
  calc renameTy ρ t
    _ = renameTy (fun i => i) t := renameTy_eq_of_freeFrom hfree (fun _ h => absurd h (Nat.not_lt_zero _))
    _ = t := renameTy_id t

theorem substTy_closed {t : Ty} (hfree : tvarFreeFrom 0 t = true) (σ : Nat → Ty) :
    substTy σ t = t := by
  calc substTy σ t
    _ = substTy Ty.tvar t := substTy_eq_of_freeFrom hfree (fun _ h => absurd h (Nat.not_lt_zero _))
    _ = t := substTy_id t

mutual
theorem wfTy_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {t : Ty}, WfTy Δ tvars t = true → tvarFreeFrom tvars t = true
  | _, .num, _ | _, .str, _ | _, .bool, _ | _, .nothing, _ | _, .top, _ | _, .bot, _ => rfl
  | _, .tvar _, h => h
  | _, .arrow ps r, h => by
    simp [WfTy] at h
    simp [tvarFreeFrom, wfTyList_to_freeFrom (l := ps) h.1, wfTy_to_freeFrom (t := r) h.2]
  | _, .meth s ps r, h => by
    simp [WfTy] at h
    simp [tvarFreeFrom, wfTy_to_freeFrom (t := s) h.1.1, wfTyList_to_freeFrom (l := ps) h.1.2, wfTy_to_freeFrom (t := r) h.2]
  | _, .forall_ b, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := b) h
  | _, .mu b, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := b) h
  | _, .tuple ts, h => by simp [WfTy] at h; exact wfTyList_to_freeFrom (l := ts) h
  | _, .record fs, h => by simp [WfTy] at h; exact wfTyFields_to_freeFrom (f := fs) h.2
  | _, .data _ vs, h => by simp [WfTy] at h; exact wfTyVars_to_freeFrom (v := vs) h.2
  | _, .union a b, h => by
    simp [WfTy] at h
    simp [tvarFreeFrom, wfTy_to_freeFrom (t := a) h.1, wfTy_to_freeFrom (t := b) h.2]

theorem wfTyList_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {l : List Ty}, WfTyList Δ tvars l = true → tvarFreeFromList tvars l = true
  | _, [], _ => rfl
  | _, t :: ts, h => by
    simp [WfTyList] at h
    simp [tvarFreeFromList, wfTy_to_freeFrom (t := t) h.1, wfTyList_to_freeFrom (l := ts) h.2]

theorem wfTyFields_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {f : List (String × Ty)}, WfTyFields Δ tvars f = true → tvarFreeFromFields tvars f = true
  | _, [], _ => rfl
  | _, (_, t) :: fs, h => by
    simp [WfTyFields] at h
    simp [tvarFreeFromFields, wfTy_to_freeFrom (t := t) h.1, wfTyFields_to_freeFrom (f := fs) h.2]

theorem wfTyVars_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {v : List (Variance × Ty)}, WfTyVars Δ tvars v = true → tvarFreeFromVars tvars v = true
  | _, [], _ => rfl
  | _, (_, t) :: vs, h => by
    simp [WfTyVars] at h
    simp [tvarFreeFromVars, wfTy_to_freeFrom (t := t) h.1, wfTyVars_to_freeFrom (v := vs) h.2]
end

theorem renameTyList_eq_map (ρ : Nat → Nat) : ∀ (ts : List Ty), renameTyList ρ ts = ts.map (renameTy ρ)
  | [] => rfl
  | t :: ts => congrArg (renameTy ρ t :: ·) (renameTyList_eq_map ρ ts)

theorem substTyListMap_eq_map (σ : Nat → Ty) : ∀ (ts : List Ty), substTyListMap σ ts = ts.map (substTy σ)
  | [] => rfl
  | t :: ts => congrArg (substTy σ t :: ·) (substTyListMap_eq_map σ ts)

theorem renameTyFields_fst (ρ : Nat → Nat) :
    ∀ (fs : List (String × Ty)), (renameTyFields ρ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameTyFields_fst ρ fs)

theorem substTyFields_fst (σ : Nat → Ty) :
    ∀ (fs : List (String × Ty)), (substTyFields σ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substTyFields_fst σ fs)

theorem renameTyVarList_fst (ρ : Nat → Nat) :
    ∀ (vs : List (Variance × Ty)), (renameTyVarList ρ vs).map Prod.fst = vs.map Prod.fst
  | [] => rfl
  | (v, _) :: vs => congrArg (v :: ·) (renameTyVarList_fst ρ vs)

theorem substTyVarList_fst (σ : Nat → Ty) :
    ∀ (vs : List (Variance × Ty)), (substTyVarList σ vs).map Prod.fst = vs.map Prod.fst
  | [] => rfl
  | (v, _) :: vs => congrArg (v :: ·) (substTyVarList_fst σ vs)

theorem zip_renameTyList (ρ : Nat → Nat) :
    ∀ (vs : List Variance) (ts : List Ty),
      vs.zip (renameTyList ρ ts) = renameTyVarList ρ (vs.zip ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts => congrArg ((v, renameTy ρ t) :: ·) (zip_renameTyList ρ vs ts)

theorem zip_substTyListMap (σ : Nat → Ty) :
    ∀ (vs : List Variance) (ts : List Ty),
      vs.zip (substTyListMap σ ts) = substTyVarList σ (vs.zip ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts => congrArg ((v, substTy σ t) :: ·) (zip_substTyListMap σ vs ts)

theorem renameTyList_length (ρ : Nat → Nat) (ts : List Ty) : (renameTyList ρ ts).length = ts.length := by
  rw [renameTyList_eq_map, List.length_map]

theorem substTyListMap_length (σ : Nat → Ty) (ts : List Ty) : (substTyListMap σ ts).length = ts.length := by
  rw [substTyListMap_eq_map, List.length_map]

def TyRenValid (tvars tvars' : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ i < tvars, ρ i < tvars'

theorem tyRenValid_lift {tvars tvars' : Nat} {ρ : Nat → Nat} (k : Nat)
    (hρ : TyRenValid tvars tvars' ρ) :
    TyRenValid (tvars + k) (tvars' + k) (liftTyRen k ρ) := by
  intro i hi
  unfold liftTyRen
  split
  · omega
  · rename_i hge
    have hik : i - k < tvars := by omega
    have hlt := hρ (i - k) hik
    omega

mutual
theorem wfTy_renameTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {ρ : Nat → Nat} {t : Ty},
      TyRenValid tvars tvars' ρ → WfTy Δ tvars t = true → WfTy Δ tvars' (renameTy ρ t) = true
  | _, _, _, .num, _, _ | _, _, _, .str, _, _ | _, _, _, .bool, _, _
  | _, _, _, .nothing, _, _ | _, _, _, .top, _, _ | _, _, _, .bot, _, _ => rfl
  | _, _, _, .tvar i, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, hρ i h]
  | _, _, _, .arrow _ _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTyList_renameTy hρ h.1, wfTy_renameTy hρ h.2]
  | _, _, _, .meth _ _ _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTy_renameTy hρ h.1.1, wfTyList_renameTy hρ h.1.2, wfTy_renameTy hρ h.2]
  | _, _, _, .forall_ _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTy_renameTy (tyRenValid_lift 1 hρ) h]
  | _, _, _, .mu _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTy_renameTy (tyRenValid_lift 1 hρ) h]
  | _, _, _, .tuple _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTyList_renameTy hρ h]
  | _, _, _, .record _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, renameTyFields_fst, h.1, wfTyFields_renameTy hρ h.2]
  | _, _, _, .data _ _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, renameTyVarList_fst, h.1, wfTyVars_renameTy hρ h.2]
  | _, _, _, .union _ _, hρ, h => by
    simp [WfTy] at h
    simp [renameTy, WfTy, wfTy_renameTy hρ h.1, wfTy_renameTy hρ h.2]

theorem wfTyList_renameTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {ρ : Nat → Nat} {l : List Ty},
      TyRenValid tvars tvars' ρ → WfTyList Δ tvars l = true → WfTyList Δ tvars' (renameTyList ρ l) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, _ :: _, hρ, h => by
    simp [WfTyList] at h
    simp [renameTyList, WfTyList, wfTy_renameTy hρ h.1, wfTyList_renameTy hρ h.2]

theorem wfTyFields_renameTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {ρ : Nat → Nat} {f : List (String × Ty)},
      TyRenValid tvars tvars' ρ → WfTyFields Δ tvars f = true → WfTyFields Δ tvars' (renameTyFields ρ f) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, (_, _) :: _, hρ, h => by
    simp [WfTyFields] at h
    simp [renameTyFields, WfTyFields, wfTy_renameTy hρ h.1, wfTyFields_renameTy hρ h.2]

theorem wfTyVars_renameTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {ρ : Nat → Nat} {v : List (Variance × Ty)},
      TyRenValid tvars tvars' ρ → WfTyVars Δ tvars v = true → WfTyVars Δ tvars' (renameTyVarList ρ v) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, (_, _) :: _, hρ, h => by
    simp [WfTyVars] at h
    simp [renameTyVarList, WfTyVars, wfTy_renameTy hρ h.1, wfTyVars_renameTy hρ h.2]
end

theorem wfTy_shiftTy {Δ : Adts} {tvars : Nat} {t : Ty} (n : Nat) (h : WfTy Δ tvars t = true) :
    WfTy Δ (tvars + n) (shiftTy n t) = true :=
  wfTy_renameTy (fun _ hi => by omega) h

def TySubstValid (Δ : Adts) (tvars tvars' : Nat) (σ : Nat → Ty) : Prop :=
  (∀ i < tvars, WfTy Δ tvars' (σ i) = true) ∧
  (∀ i, noSurfaceMeth (σ i) = true)

theorem tySubstValid_lift {Δ : Adts} {tvars tvars' : Nat} {σ : Nat → Ty} (k : Nat)
    (hσ : TySubstValid Δ tvars tvars' σ) :
    TySubstValid Δ (tvars + k) (tvars' + k) (liftTySubst k σ) := by
  obtain ⟨hwf, hnm⟩ := hσ
  refine ⟨?_, ?_⟩
  · intro i hi
    unfold liftTySubst
    split
    · simp [WfTy]; omega
    · rename_i hge
      have hik : i - k < tvars := by omega
      exact wfTy_shiftTy k (hwf (i - k) hik)
  · intro i
    unfold liftTySubst
    split
    · rfl
    · unfold shiftTy
      rw [noSurfaceMeth_renameTy]
      exact hnm (i - k)

mutual
theorem wfTy_substTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {σ : Nat → Ty} {t : Ty},
      TySubstValid Δ tvars tvars' σ → WfTy Δ tvars t = true → WfTy Δ tvars' (substTy σ t) = true
  | _, _, _, .num, _, _ | _, _, _, .str, _, _ | _, _, _, .bool, _, _
  | _, _, _, .nothing, _, _ | _, _, _, .top, _, _ | _, _, _, .bot, _, _ => rfl
  | _, _, _, .tvar i, hσ, h => by
    simp [WfTy] at h
    exact hσ.1 i h
  | _, _, _, .arrow _ _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTyList_substTy hσ h.1, wfTy_substTy hσ h.2]
  | _, _, _, .meth _ _ _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTy_substTy hσ h.1.1, wfTyList_substTy hσ h.1.2, wfTy_substTy hσ h.2]
  | _, _, _, .forall_ _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTy_substTy (tySubstValid_lift 1 hσ) h]
  | _, _, _, .mu _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTy_substTy (tySubstValid_lift 1 hσ) h]
  | _, _, _, .tuple _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTyList_substTy hσ h]
  | _, _, _, .record _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, substTyFields_fst, h.1, wfTyFields_substTy hσ h.2]
  | _, _, _, .data _ _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, substTyVarList_fst, h.1, wfTyVars_substTy hσ h.2]
  | _, _, _, .union _ _, hσ, h => by
    simp [WfTy] at h
    simp [substTy, WfTy, wfTy_substTy hσ h.1, wfTy_substTy hσ h.2]

theorem wfTyList_substTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {σ : Nat → Ty} {l : List Ty},
      TySubstValid Δ tvars tvars' σ → WfTyList Δ tvars l = true → WfTyList Δ tvars' (substTyListMap σ l) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, _ :: _, hσ, h => by
    simp [WfTyList] at h
    simp [substTyListMap, WfTyList, wfTy_substTy hσ h.1, wfTyList_substTy hσ h.2]

theorem wfTyFields_substTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {σ : Nat → Ty} {f : List (String × Ty)},
      TySubstValid Δ tvars tvars' σ → WfTyFields Δ tvars f = true → WfTyFields Δ tvars' (substTyFields σ f) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, (_, _) :: _, hσ, h => by
    simp [WfTyFields] at h
    simp [substTyFields, WfTyFields, wfTy_substTy hσ h.1, wfTyFields_substTy hσ h.2]

theorem wfTyVars_substTy {Δ : Adts} :
    ∀ {tvars tvars' : Nat} {σ : Nat → Ty} {v : List (Variance × Ty)},
      TySubstValid Δ tvars tvars' σ → WfTyVars Δ tvars v = true → WfTyVars Δ tvars' (substTyVarList σ v) = true
  | _, _, _, [], _, _ => rfl
  | _, _, _, (_, _) :: _, hσ, h => by
    simp [WfTyVars] at h
    simp [substTyVarList, WfTyVars, wfTy_substTy hσ h.1, wfTyVars_substTy hσ h.2]
end

theorem liftTyRen_zero (ρ : Nat → Nat) : liftTyRen 0 ρ = ρ := by
  funext i; simp [liftTyRen]

theorem liftTyRen_add (a b : Nat) (ρ : Nat → Nat) :
    liftTyRen a (liftTyRen b ρ) = liftTyRen (a + b) ρ := by
  funext i
  dsimp only [liftTyRen]
  split
  · split <;> omega
  · split
    · split <;> omega
    · split
      · omega
      · have hsub : i - a - b = i - (a + b) := by omega
        rw [hsub]
        omega

theorem renameTy_wrapForall :
    ∀ (ar : Nat) (ρ : Nat → Nat) (t : Ty),
      renameTy ρ (wrapForall ar t) = wrapForall ar (renameTy (liftTyRen ar ρ) t)
  | 0, ρ, t => by simp [wrapForall, liftTyRen_zero]
  | ar + 1, ρ, t => by
    simp only [wrapForall, renameTy, renameTy_wrapForall ar (liftTyRen 1 ρ) t, liftTyRen_add]

theorem liftTySubst_zero (σ : Nat → Ty) : liftTySubst 0 σ = σ := by
  funext i
  simp [liftTySubst, shiftTy_zero]

theorem liftTySubst_add (a b : Nat) (σ : Nat → Ty) :
    liftTySubst a (liftTySubst b σ) = liftTySubst (a + b) σ := by
  funext i
  dsimp only [liftTySubst]
  split
  · rename_i hltA
    have hltAB : i < a + b := by omega
    simp [hltAB]
  · rename_i hgeA
    split
    · rename_i hltB
      have hltAB : i < a + b := by omega
      have heq : i - a + a = i := by omega
      simp [hltAB, shiftTy, renameTy, heq]
    · rename_i hgeB
      have hgeAB : ¬ (i < a + b) := by omega
      simp only [hgeAB, ↓reduceIte, shiftTy, renameTy_comp]
      have hsub : i - a - b = i - (a + b) := by omega
      rw [hsub]
      apply renameTy_ext
      intro k; omega

theorem substTy_wrapForall :
    ∀ (ar : Nat) (σ : Nat → Ty) (t : Ty),
      substTy σ (wrapForall ar t) = wrapForall ar (substTy (liftTySubst ar σ) t)
  | 0, σ, t => by simp [wrapForall, liftTySubst_zero]
  | ar + 1, σ, t => by
    simp only [wrapForall, substTy, substTy_wrapForall ar (liftTySubst 1 σ) t, liftTySubst_add]

theorem sigRecTys_renameTySig (ρ : Nat → Nat) :
    ∀ (sig : List RecSig), sigRecTys (renameTySig ρ sig) = (sigRecTys sig).map (renameTy ρ)
  | [] => rfl
  | (ar, ps, rt) :: ss => by
    simp only [renameTySig, sigRecTys, List.map_cons, renameTy_wrapForall, renameTy]
    exact congrArg _ (sigRecTys_renameTySig ρ ss)

theorem sigRecTys_substTySig (σ : Nat → Ty) :
    ∀ (sig : List RecSig), sigRecTys (substTySig σ sig) = (sigRecTys sig).map (substTy σ)
  | [] => rfl
  | (ar, ps, rt) :: ss => by
    simp only [substTySig, sigRecTys, List.map_cons, substTy_wrapForall, substTy]
    exact congrArg _ (sigRecTys_substTySig σ ss)

theorem applyForallArgs_renameTy (ρ : Nat → Nat) :
    ∀ {ts : List Ty} {u res : Ty},
      applyForallArgs ts u = some res →
      applyForallArgs (renameTyList ρ ts) (renameTy ρ u) = some (renameTy ρ res)
  | [], _, _, h => by simp [applyForallArgs] at h; subst h; rfl
  | _ :: _, .forall_ _, _, h => by
    simp only [applyForallArgs] at h
    simp only [renameTyList, renameTy, applyForallArgs, ← renameTy_substTy0]
    exact applyForallArgs_renameTy ρ h
  | _ :: _, .num, _, h | _ :: _, .str, _, h | _ :: _, .bool, _, h
  | _ :: _, .nothing, _, h | _ :: _, .top, _, h | _ :: _, .bot, _, h
  | _ :: _, .tvar _, _, h | _ :: _, .arrow _ _, _, h | _ :: _, .meth _ _ _, _, h
  | _ :: _, .mu _, _, h | _ :: _, .tuple _, _, h | _ :: _, .record _, _, h
  | _ :: _, .data _ _, _, h | _ :: _, .union _ _, _, h => by
    simp [applyForallArgs] at h

theorem applyForallArgs_substTy (σ : Nat → Ty) :
    ∀ {ts : List Ty} {u res : Ty},
      applyForallArgs ts u = some res →
      applyForallArgs (substTyListMap σ ts) (substTy σ u) = some (substTy σ res)
  | [], _, _, h => by simp [applyForallArgs] at h; subst h; rfl
  | _ :: _, .forall_ _, _, h => by
    simp only [applyForallArgs] at h
    simp only [substTyListMap, substTy, applyForallArgs, ← substTy_substTy0]
    exact applyForallArgs_substTy σ h
  | _ :: _, .num, _, h | _ :: _, .str, _, h | _ :: _, .bool, _, h
  | _ :: _, .nothing, _, h | _ :: _, .top, _, h | _ :: _, .bot, _, h
  | _ :: _, .tvar _, _, h | _ :: _, .arrow _ _, _, h | _ :: _, .meth _ _ _, _, h
  | _ :: _, .mu _, _, h | _ :: _, .tuple _, _, h | _ :: _, .record _, _, h
  | _ :: _, .data _ _, _, h | _ :: _, .union _ _, _, h => by
    simp [applyForallArgs] at h

theorem shiftTy_renameTy_lift (ar : Nat) (ρ : Nat → Nat) (t : Ty) :
    shiftTy ar (renameTy ρ t) = renameTy (liftTyRen ar ρ) (shiftTy ar t) := by
  unfold shiftTy
  rw [renameTy_comp, renameTy_comp]
  apply renameTy_ext
  intro i
  have hge : ¬ (i + ar < ar) := by omega
  simp [liftTyRen, hge]
  omega

theorem shiftTy_substTy_lift (ar : Nat) (σ : Nat → Ty) (t : Ty) :
    shiftTy ar (substTy σ t) = substTy (liftTySubst ar σ) (shiftTy ar t) := by
  unfold shiftTy
  rw [renameTy_substTy, substTy_renameTy]
  apply substTy_ext
  intro i
  have hge : ¬ (i + ar < ar) := by omega
  simp [liftTySubst, hge, shiftTy]

theorem map_shiftTy_renameTy (ar : Nat) (ρ : Nat → Nat) (Γ : List Ty) :
    (Γ.map (renameTy ρ)).map (shiftTy ar) = (Γ.map (shiftTy ar)).map (renameTy (liftTyRen ar ρ)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro t _; exact shiftTy_renameTy_lift ar ρ t

theorem map_shiftTy_substTy (ar : Nat) (σ : Nat → Ty) (Γ : List Ty) :
    (Γ.map (substTy σ)).map (shiftTy ar) = (Γ.map (shiftTy ar)).map (substTy (liftTySubst ar σ)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro t _; exact shiftTy_substTy_lift ar σ t

theorem wfAdts_variant_field_props {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl} {fnm : String} {ft : Ty}
    (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants) (hf : (fnm, ft) ∈ vdecl.fields) :
    WfTy Δ adt.variances.length ft = true ∧
    noSurfaceMeth ft = true ∧
    (∀ k (hk : k < adt.variances.length), checkVariance true adt.variances[k] k ft = true) := by
  have h1 : checkAdtWf Δ adt = true := List.all_eq_true.mp hwf adt hadt
  simp only [checkAdtWf, Bool.and_eq_true] at h1
  have h2 : checkVariantWf Δ adt.variances vdecl = true := List.all_eq_true.mp h1.2 vdecl hvar
  simp only [checkVariantWf, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.mp h2.2 (fnm, ft) hf
  simp only [Bool.and_eq_true] at h3
  refine ⟨h3.1.1, h3.1.2, ?_⟩
  intro k hk
  have hmem : k ∈ List.range adt.variances.length := List.mem_range.mpr hk
  have h4 := List.all_eq_true.mp h3.2 k hmem
  simp [List.getElem?_eq_getElem hk] at h4
  exact h4

theorem renameTy_substTyList_of_freeFrom (ρ : Nat → Nat) {tyArgs : List Ty} {ft : Ty}
    (hfree : tvarFreeFrom tyArgs.length ft = true) :
    renameTy ρ (substTyList tyArgs ft) = substTyList (renameTyList ρ tyArgs) ft := by
  unfold substTyList
  rw [renameTy_substTy]
  apply substTy_eq_of_freeFrom hfree
  intro i hi
  have hi' : i < (renameTyList ρ tyArgs).length := by rw [renameTyList_length]; exact hi
  rw [renameTyList_eq_map] at hi' ⊢
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']

theorem substTy_substTyList_of_freeFrom (σ : Nat → Ty) {tyArgs : List Ty} {ft : Ty}
    (hfree : tvarFreeFrom tyArgs.length ft = true) :
    substTy σ (substTyList tyArgs ft) = substTyList (substTyListMap σ tyArgs) ft := by
  unfold substTyList
  rw [substTy_substTy]
  apply substTy_eq_of_freeFrom hfree
  intro i hi
  have hi' : i < (substTyListMap σ tyArgs).length := by rw [substTyListMap_length]; exact hi
  rw [substTyListMap_eq_map] at hi' ⊢
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']

theorem instantiateVariantFields_renameTy {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty} (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants)
    (hlen : tyArgs.length = adt.variances.length) (ρ : Nat → Nat) :
    (instantiateVariantFields vdecl tyArgs).map (renameTy ρ) =
      instantiateVariantFields vdecl (renameTyList ρ tyArgs) := by
  unfold instantiateVariantFields
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨fnm, ft⟩
  have hprop := wfAdts_variant_field_props hwf hadt hvar hp
  have hfree : tvarFreeFrom tyArgs.length ft = true := hlen ▸ wfTy_to_freeFrom hprop.1
  exact renameTy_substTyList_of_freeFrom ρ hfree

theorem instantiateVariantFields_substTy {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty} (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants)
    (hlen : tyArgs.length = adt.variances.length) (σ : Nat → Ty) :
    (instantiateVariantFields vdecl tyArgs).map (substTy σ) =
      instantiateVariantFields vdecl (substTyListMap σ tyArgs) := by
  unfold instantiateVariantFields
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨fnm, ft⟩
  have hprop := wfAdts_variant_field_props hwf hadt hvar hp
  have hfree : tvarFreeFrom tyArgs.length ft = true := hlen ▸ wfTy_to_freeFrom hprop.1
  exact substTy_substTyList_of_freeFrom σ hfree

theorem isPolySafe_renameTyExpr : ∀ (ρ : Nat → Nat) (e : Expr), isPolySafe (renameTyExpr ρ e) = isPolySafe e
  | _, .lit _ | _, .lam _ _ | _, .recLam _ _ _ _ | _, .methVal _ _ _ => rfl
  | ρ, .tyLam e => isPolySafe_renameTyExpr (liftTyRen 1 ρ) e
  | ρ, .fold _ e => isPolySafe_renameTyExpr ρ e
  | ρ, .sub e _ => isPolySafe_renameTyExpr ρ e
  | _, .adtCtor _ _ _ _ [] => rfl
  | _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, .bvar _ | _, .gvar _ | _, .letrec _ _ _ | _, .tyApp _ _ | _, .unfold _
  | _, .tuple _ _ | _, .tupleGet _ _ | _, .record _ _ | _, .getField _ _
  | _, .cases_ _ _ _ _ _ _ | _, .isAdt _ _ | _, .isVariant _ _ _
  | _, .app _ _ | _, .primApp _ _ | _, .let_ _ _ _ | _, .if_ _ _ _ | _, .seq _ _ | _, .raise _ => rfl

theorem isPolySafe_substTyExpr : ∀ (σ : Nat → Ty) (e : Expr), isPolySafe (substTyExpr σ e) = isPolySafe e
  | _, .lit _ | _, .lam _ _ | _, .recLam _ _ _ _ | _, .methVal _ _ _ => rfl
  | σ, .tyLam e => isPolySafe_substTyExpr (liftTySubst 1 σ) e
  | σ, .fold _ e => isPolySafe_substTyExpr σ e
  | σ, .sub e _ => isPolySafe_substTyExpr σ e
  | _, .adtCtor _ _ _ _ [] => rfl
  | _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, .bvar _ | _, .gvar _ | _, .letrec _ _ _ | _, .tyApp _ _ | _, .unfold _
  | _, .tuple _ _ | _, .tupleGet _ _ | _, .record _ _ | _, .getField _ _
  | _, .cases_ _ _ _ _ _ _ | _, .isAdt _ _ | _, .isVariant _ _ _
  | _, .app _ _ | _, .primApp _ _ | _, .let_ _ _ _ | _, .if_ _ _ _ | _, .seq _ _ | _, .raise _ => rfl

theorem renameTyExprFields_fst (ρ : Nat → Nat) :
    ∀ (fs : List (String × Expr)), (renameTyExprFields ρ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameTyExprFields_fst ρ fs)

theorem substTyExprFields_fst (σ : Nat → Ty) :
    ∀ (fs : List (String × Expr)), (substTyExprFields σ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substTyExprFields_fst σ fs)

theorem branchesCoverAll_renameTyExpr (numVars : Nat) (ρ : Nat → Nat) (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (renameTyExprBranches ρ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (renameTyExprBranches ρ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨vIdx, body⟩
      simp [renameTyExprBranches, ih]
  unfold branchesCoverAll
  congr 1
  funext vIdx
  exact hfst branches vIdx

theorem branchesCoverAll_substTyExpr (numVars : Nat) (σ : Nat → Ty) (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (substTyExprBranches σ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (substTyExprBranches σ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨vIdx, body⟩
      simp [substTyExprBranches, ih]
  unfold branchesCoverAll
  congr 1
  funext vIdx
  exact hfst branches vIdx

theorem renameTySig_length (ρ : Nat → Nat) : ∀ (sig : List RecSig), (renameTySig ρ sig).length = sig.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (renameTySig_length ρ ss)

theorem substTySig_length (σ : Nat → Ty) : ∀ (sig : List RecSig), (substTySig σ sig).length = sig.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (substTySig_length σ ss)

theorem renameTyBodies_length (ρ : Nat → Nat) :
    ∀ (sig : List RecSig) (bs : List Expr), (renameTyBodies sig ρ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (renameTyBodies_length ρ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (renameTyBodies_length ρ ss bs)

theorem substTyBodies_length (σ : Nat → Ty) :
    ∀ (sig : List RecSig) (bs : List Expr), (substTyBodies sig σ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (substTyBodies_length σ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (substTyBodies_length σ ss bs)

theorem renameTySig_get (ρ : Nat → Nat) :
    ∀ {sig : List RecSig} {idx ar : Nat} {ps : List Ty} {rt : Ty},
      sig[idx]? = some (ar, ps, rt) →
      (renameTySig ρ sig)[idx]? = some (ar, renameTyList (liftTyRen ar ρ) ps, renameTy (liftTyRen ar ρ) rt)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _, h => by cases h; rfl
  | _ :: ss, _ + 1, _, _, _, h => renameTySig_get (sig := ss) ρ h

theorem substTySig_get (σ : Nat → Ty) :
    ∀ {sig : List RecSig} {idx ar : Nat} {ps : List Ty} {rt : Ty},
      sig[idx]? = some (ar, ps, rt) →
      (substTySig σ sig)[idx]? = some (ar, substTyListMap (liftTySubst ar σ) ps, substTy (liftTySubst ar σ) rt)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _, h => by cases h; rfl
  | _ :: ss, _ + 1, _, _, _, h => substTySig_get (sig := ss) σ h

private theorem δ_ty_closed (p : Prim) :
    (∀ t ∈ (δ_ty p).1, tvarFreeFrom 0 t = true) ∧ tvarFreeFrom 0 (δ_ty p).2 = true := by
  cases p <;> simp [δ_ty, tvarFreeFrom, tvarFreeFromFields]

theorem typing_renameTy {Δ : Adts} {D : Defs} {tvars tvars' : Nat} {Γ : List Ty}
    {e : Expr} {T : Ty} {ρ : Nat → Nat}
    (hwfAdts : WfAdts Δ)
    (ht : HasType Δ D tvars Γ e T)
    (hρ : TyRenValid tvars tvars' ρ) :
    HasType Δ D tvars' (Γ.map (renameTy ρ)) (renameTyExpr ρ e) (renameTy ρ T) := by
  revert tvars' ρ
  refine HasType.rec
    (motive_1 := fun tvars Γ e T _ =>
      ∀ {tvars' : Nat} {ρ : Nat → Nat},
        TyRenValid tvars tvars' ρ →
        HasType Δ D tvars' (Γ.map (renameTy ρ)) (renameTyExpr ρ e) (renameTy ρ T))
    (motive_2 := fun tvars Γ es ts _ =>
      ∀ {tvars' : Nat} {ρ : Nat → Nat},
        TyRenValid tvars tvars' ρ →
        HasTypeArgs Δ D tvars' (Γ.map (renameTy ρ)) (renameTyExprList ρ es) (ts.map (renameTy ρ)))
    (motive_3 := fun tvars Γ fs fts _ =>
      ∀ {tvars' : Nat} {ρ : Nat → Nat},
        TyRenValid tvars tvars' ρ →
        HasTypeFields Δ D tvars' (Γ.map (renameTy ρ)) (renameTyExprFields ρ fs) (renameTyFields ρ fts))
    (motive_4 := fun tvars Γ_rec ss bs _ =>
      ∀ {tvars' : Nat} {ρ : Nat → Nat},
        TyRenValid tvars tvars' ρ →
        HasTypeBodies Δ D tvars' (Γ_rec.map (renameTy ρ)) (renameTySig ρ ss) (renameTyBodies ss ρ bs))
    (motive_5 := fun tvars Γ adt tyArgs retTy branches _ =>
      tyArgs.length = adt.variances.length →
      adt ∈ Δ →
      ∀ {tvars' : Nat} {ρ : Nat → Nat},
        TyRenValid tvars tvars' ρ →
        HasTypeBranches Δ D tvars' (Γ.map (renameTy ρ)) adt (renameTyList ρ tyArgs) (renameTy ρ retTy)
          (renameTyExprBranches ρ branches))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro tvars Γ i t hi tvars' ρ _
    exact .t_bvar (by simp [hi])
  · intro tvars Γ i d hd hfree tvars' ρ _
    rw [renameTy_closed hfree ρ]
    exact .t_gvar hd hfree
  · intro _ _ _ _ _ _; exact .t_lit_num
  · intro _ _ _ _ _ _; exact .t_lit_str
  · intro _ _ _ _ _ _; exact .t_lit_bool
  · intro _ _ _ _ _; exact .t_lit_nothing
  · intro tvars Γ paramTys body retTy _ ih tvars' ρ hρ
    have hb := ih hρ
    rw [List.map_append, ← renameTyList_eq_map] at hb
    exact .t_lam hb
  · intro tvars Γ sig bodies idx tyArgs ar ps rt resTy hlen hidx hwfA hnmA happ _ ihBodies tvars' ρ hρ
    have hlen' : (renameTySig ρ sig).length = (renameTyBodies sig ρ bodies).length := by
      rw [renameTySig_length, renameTyBodies_length]; exact hlen
    have hidx' := renameTySig_get ρ hidx
    have happ' : applyForallArgs (renameTyList ρ tyArgs)
        (wrapForall ar (.arrow (renameTyList (liftTyRen ar ρ) ps) (renameTy (liftTyRen ar ρ) rt))) =
        some (renameTy ρ resTy) := by
      have hw : wrapForall ar (.arrow (renameTyList (liftTyRen ar ρ) ps) (renameTy (liftTyRen ar ρ) rt)) =
          renameTy ρ (wrapForall ar (.arrow ps rt)) := by
        rw [renameTy_wrapForall, renameTy]
      rw [hw]
      exact applyForallArgs_renameTy ρ happ
    have hb := ihBodies hρ
    rw [List.map_append, ← sigRecTys_renameTySig] at hb
    exact .t_recLam hlen' hidx' (wfTyList_renameTy hρ hwfA) (noSurfaceMethList_renameTyList ρ hnmA) happ' hb
  · intro tvars Γ sig bodies body T hlen _ _ ihBodies ihBody tvars' ρ hρ
    have hlen' : (renameTySig ρ sig).length = (renameTyBodies sig ρ bodies).length := by
      rw [renameTySig_length, renameTyBodies_length]; exact hlen
    have hb := ihBodies hρ
    have hbody := ihBody hρ
    rw [List.map_append, ← sigRecTys_renameTySig] at hb hbody
    exact .t_letrec hlen' hb hbody
  · intro tvars Γ selfTy ps body retTy hwfS hwfP _ ih tvars' ρ hρ
    have hb := ih hρ
    rw [List.map_append, List.map_append, List.map_singleton, ← renameTyList_eq_map] at hb
    exact .t_methVal (wfTy_renameTy hρ hwfS) (wfTyList_renameTy hρ hwfP) hb
  · intro tvars Γ body bodyTy hps _ ih tvars' ρ hρ
    have hb := ih (tyRenValid_lift 1 hρ)
    rw [← map_shiftTy_renameTy 1 ρ Γ] at hb
    have hps' : isPolySafe (renameTyExpr (liftTyRen 1 ρ) body) = true := by
      rw [isPolySafe_renameTyExpr]; exact hps
    exact .t_tyLam hps' hb
  · intro tvars Γ e bodyTy argTy _ hwfA hnmA ihe tvars' ρ hρ
    rw [renameTy_substTy0]
    exact .t_tyApp (ihe hρ) (wfTy_renameTy hρ hwfA) (by rw [noSurfaceMeth_renameTy]; exact hnmA)
  · intro tvars Γ body e hwfM _ ihe tvars' ρ hρ
    have he' := ihe hρ
    rw [renameTy_substTy0] at he'
    exact .t_fold (wfTy_renameTy (t := .mu body) hρ hwfM) he'
  · intro tvars Γ body e _ ihe tvars' ρ hρ
    rw [renameTy_substTy0]
    exact .t_unfold (ihe hρ)
  · intro tvars Γ alloc es ts _ ihArgs tvars' ρ hρ
    have ha := ihArgs hρ
    rw [← renameTyList_eq_map ρ ts] at ha
    exact .t_tuple ha
  · intro tvars Γ e idx ts t _ hget ihe tvars' ρ hρ
    have he' := ihe hρ
    have hget' : (renameTyList ρ ts)[idx]? = some (renameTy ρ t) := by
      rw [renameTyList_eq_map]; simp [hget]
    exact .t_tupleGet he' hget'
  · intro tvars Γ alloc fs fts hdist _ ihFs tvars' ρ hρ
    have hdist' : distinctStrings ((renameTyExprFields ρ fs).map Prod.fst) = true := by
      rw [renameTyExprFields_fst]; exact hdist
    exact .t_record hdist' (ihFs hρ)
  · intro tvars Γ e k fts t _ hlk hnm ihe tvars' ρ hρ
    have hlk' : lookupField (renameTyFields ρ fts) k = some (renameTy ρ t) := by
      rw [lookupField_renameTyFields, hlk]; rfl
    exact .t_getField (ihe hρ) hlk' (by rw [noSurfaceMeth_renameTy]; exact hnm)
  · intro tvars Γ adtId varIdx tyArgs alloc args adt vdecl hadt hvar hlen hwfA hnmA _ ihArgs tvars' ρ hρ
    have ha := ihArgs hρ
    rw [instantiateVariantFields_renameTy hwfAdts (List.mem_of_getElem? hadt) (List.mem_of_getElem? hvar) hlen ρ] at ha
    simp only [renameTy, renameTyExpr, ← zip_renameTyList]
    exact .t_adtCtor hadt hvar (by rw [renameTyList_length]; exact hlen)
      (wfTyList_renameTy hρ hwfA) (noSurfaceMethList_renameTyList ρ hnmA) ha
  · intro tvars Γ adtId tyArgs retTy scrut branches adt hadt hlen hwfA hnmA hwfR _ _ hcov ihScrut ihBrs tvars' ρ hρ
    have hs := ihScrut hρ
    simp only [renameTy, ← zip_renameTyList] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hρ
    have hcov' : branchesCoverAll adt.variants.length (renameTyExprBranches ρ branches) = true := by
      rw [branchesCoverAll_renameTyExpr]; exact hcov
    exact .t_cases_exhaustive hadt (by rw [renameTyList_length]; exact hlen)
      (wfTyList_renameTy hρ hwfA) (noSurfaceMethList_renameTyList ρ hnmA) (wfTy_renameTy hρ hwfR)
      hs hbrs hcov'
  · intro tvars Γ adtId tyArgs retTy scrut branches elseE adt hadt hlen hwfA hnmA hwfR _ _ _ ihScrut ihBrs ihElse tvars' ρ hρ
    have hs := ihScrut hρ
    simp only [renameTy, ← zip_renameTyList] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hρ
    exact .t_cases_else hadt (by rw [renameTyList_length]; exact hlen)
      (wfTyList_renameTy hρ hwfA) (noSurfaceMethList_renameTyList ρ hnmA) (wfTy_renameTy hρ hwfR)
      hs hbrs (ihElse hρ)
  · intro tvars Γ adtId e hlt _ ihe tvars' ρ hρ
    exact .t_isAdt hlt (ihe hρ)
  · intro tvars Γ adtId varIdx e adt hadt hlt _ ihe tvars' ρ hρ
    exact .t_isVariant hadt hlt (ihe hρ)
  · intro tvars Γ fn args paramTys retTy _ _ ihFn ihArgs tvars' ρ hρ
    have ha := ihArgs hρ
    rw [← renameTyList_eq_map ρ paramTys] at ha
    exact .t_app (ihFn hρ) ha
  · intro tvars Γ p args paramTys retTy hδ _ ihArgs tvars' ρ hρ
    have hp := δ_ty_closed p
    have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
    have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
    have ha := ihArgs hρ
    have hmapP : paramTys.map (renameTy ρ) = paramTys := by
      calc paramTys.map (renameTy ρ)
        _ = paramTys.map id := List.map_congr_left (fun t ht => renameTy_closed (hp.1 t (hp1 ▸ ht)) ρ)
        _ = paramTys := List.map_id _
    rw [hmapP] at ha
    rw [renameTy_closed (hp2 ▸ hp.2) ρ]
    exact .t_primApp hδ ha
  · intro tvars Γ ty val body resTy _ _ ihVal ihBody tvars' ρ hρ
    exact .t_let (ihVal hρ) (ihBody hρ)
  · intro tvars Γ cond tBr eBr T _ _ _ ihc iht ihe tvars' ρ hρ
    exact .t_if (ihc hρ) (iht hρ) (ihe hρ)
  · intro tvars Γ e1 e2 T1 T2 _ _ ih1 ih2 tvars' ρ hρ
    exact .t_seq (ih1 hρ) (ih2 hρ)
  · intro tvars Γ e S T _ hsub ih tvars' ρ hρ
    exact .t_sub (ih hρ) (sub_renameTy hsub ρ)
  · intro tvars Γ e _ ih tvars' ρ hρ
    exact .t_raise (ih hρ)
  · intro tvars Γ e S T _ hsub ih tvars' ρ hρ
    exact .t_subsumption (ih hρ) (sub_renameTy hsub ρ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ ihe ihes _ _ hρ
    exact .cons (ihe hρ) (ihes hρ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ _ ihe ihfs _ _ hρ
    exact .cons (ihe hρ) (ihfs hρ)
  · intro _ _ _ _ _; exact .nil
  · intro tvars Γ_rec ar ps rt ss b bs _ _ ihb ihbs tvars' ρ hρ
    have hb := ihb (tyRenValid_lift ar hρ)
    rw [List.map_append, ← renameTyList_eq_map, ← map_shiftTy_renameTy ar ρ Γ_rec] at hb
    exact .cons hb (ihbs hρ)
  · intro _ _ _ _ _ _ _ _ _ _; exact .nil
  · intro tvars Γ adt tyArgs retTy vIdx body rest vdecl hvar _ _ ihb ihr hlen hadtMem tvars' ρ hρ
    have hb := ihb hρ
    rw [List.map_append, instantiateVariantFields_renameTy hwfAdts hadtMem (List.mem_of_getElem? hvar) hlen ρ] at hb
    exact .cons hvar hb (ihr hlen hadtMem hρ)

theorem typing_substTy {Δ : Adts} {D : Defs} {tvars tvars' : Nat} {Γ : List Ty}
    {e : Expr} {T : Ty} {σ : Nat → Ty}
    (hwfAdts : WfAdts Δ)
    (ht : HasType Δ D tvars Γ e T)
    (hσ : TySubstValid Δ tvars tvars' σ) :
    HasType Δ D tvars' (Γ.map (substTy σ)) (substTyExpr σ e) (substTy σ T) := by
  revert tvars' σ
  refine HasType.rec
    (motive_1 := fun tvars Γ e T _ =>
      ∀ {tvars' : Nat} {σ : Nat → Ty},
        TySubstValid Δ tvars tvars' σ →
        HasType Δ D tvars' (Γ.map (substTy σ)) (substTyExpr σ e) (substTy σ T))
    (motive_2 := fun tvars Γ es ts _ =>
      ∀ {tvars' : Nat} {σ : Nat → Ty},
        TySubstValid Δ tvars tvars' σ →
        HasTypeArgs Δ D tvars' (Γ.map (substTy σ)) (substTyExprList σ es) (ts.map (substTy σ)))
    (motive_3 := fun tvars Γ fs fts _ =>
      ∀ {tvars' : Nat} {σ : Nat → Ty},
        TySubstValid Δ tvars tvars' σ →
        HasTypeFields Δ D tvars' (Γ.map (substTy σ)) (substTyExprFields σ fs) (substTyFields σ fts))
    (motive_4 := fun tvars Γ_rec ss bs _ =>
      ∀ {tvars' : Nat} {σ : Nat → Ty},
        TySubstValid Δ tvars tvars' σ →
        HasTypeBodies Δ D tvars' (Γ_rec.map (substTy σ)) (substTySig σ ss) (substTyBodies ss σ bs))
    (motive_5 := fun tvars Γ adt tyArgs retTy branches _ =>
      tyArgs.length = adt.variances.length →
      adt ∈ Δ →
      ∀ {tvars' : Nat} {σ : Nat → Ty},
        TySubstValid Δ tvars tvars' σ →
        HasTypeBranches Δ D tvars' (Γ.map (substTy σ)) adt (substTyListMap σ tyArgs) (substTy σ retTy)
          (substTyExprBranches σ branches))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro tvars Γ i t hi tvars' σ _
    exact .t_bvar (by simp [hi])
  · intro tvars Γ i d hd hfree tvars' σ _
    rw [substTy_closed hfree σ]
    exact .t_gvar hd hfree
  · intro _ _ _ _ _ _; exact .t_lit_num
  · intro _ _ _ _ _ _; exact .t_lit_str
  · intro _ _ _ _ _ _; exact .t_lit_bool
  · intro _ _ _ _ _; exact .t_lit_nothing
  · intro tvars Γ paramTys body retTy _ ih tvars' σ hσ
    have hb := ih hσ
    rw [List.map_append, ← substTyListMap_eq_map] at hb
    exact .t_lam hb
  · intro tvars Γ sig bodies idx tyArgs ar ps rt resTy hlen hidx hwfA hnmA happ _ ihBodies tvars' σ hσ
    have hlen' : (substTySig σ sig).length = (substTyBodies sig σ bodies).length := by
      rw [substTySig_length, substTyBodies_length]; exact hlen
    have hidx' := substTySig_get σ hidx
    have happ' : applyForallArgs (substTyListMap σ tyArgs)
        (wrapForall ar (.arrow (substTyListMap (liftTySubst ar σ) ps) (substTy (liftTySubst ar σ) rt))) =
        some (substTy σ resTy) := by
      have hw : wrapForall ar (.arrow (substTyListMap (liftTySubst ar σ) ps) (substTy (liftTySubst ar σ) rt)) =
          substTy σ (wrapForall ar (.arrow ps rt)) := by
        rw [substTy_wrapForall, substTy]
      rw [hw]
      exact applyForallArgs_substTy σ happ
    have hb := ihBodies hσ
    rw [List.map_append, ← sigRecTys_substTySig] at hb
    exact .t_recLam hlen' hidx' (wfTyList_substTy hσ hwfA) (noSurfaceMethList_substTyListMap hσ.2 hnmA) happ' hb
  · intro tvars Γ sig bodies body T hlen _ _ ihBodies ihBody tvars' σ hσ
    have hlen' : (substTySig σ sig).length = (substTyBodies sig σ bodies).length := by
      rw [substTySig_length, substTyBodies_length]; exact hlen
    have hb := ihBodies hσ
    have hbody := ihBody hσ
    rw [List.map_append, ← sigRecTys_substTySig] at hb hbody
    exact .t_letrec hlen' hb hbody
  · intro tvars Γ selfTy ps body retTy hwfS hwfP _ ih tvars' σ hσ
    have hb := ih hσ
    rw [List.map_append, List.map_append, List.map_singleton, ← substTyListMap_eq_map] at hb
    exact .t_methVal (wfTy_substTy hσ hwfS) (wfTyList_substTy hσ hwfP) hb
  · intro tvars Γ body bodyTy hps _ ih tvars' σ hσ
    have hb := ih (tySubstValid_lift 1 hσ)
    rw [← map_shiftTy_substTy 1 σ Γ] at hb
    have hps' : isPolySafe (substTyExpr (liftTySubst 1 σ) body) = true := by
      rw [isPolySafe_substTyExpr]; exact hps
    exact .t_tyLam hps' hb
  · intro tvars Γ e bodyTy argTy _ hwfA hnmA ihe tvars' σ hσ
    rw [substTy_substTy0]
    exact .t_tyApp (ihe hσ) (wfTy_substTy hσ hwfA) (noSurfaceMeth_substTy hσ.2 hnmA)
  · intro tvars Γ body e hwfM _ ihe tvars' σ hσ
    have he' := ihe hσ
    rw [substTy_substTy0] at he'
    exact .t_fold (wfTy_substTy (t := .mu body) hσ hwfM) he'
  · intro tvars Γ body e _ ihe tvars' σ hσ
    rw [substTy_substTy0]
    exact .t_unfold (ihe hσ)
  · intro tvars Γ alloc es ts _ ihArgs tvars' σ hσ
    have ha := ihArgs hσ
    rw [← substTyListMap_eq_map σ ts] at ha
    exact .t_tuple ha
  · intro tvars Γ e idx ts t _ hget ihe tvars' σ hσ
    have he' := ihe hσ
    have hget' : (substTyListMap σ ts)[idx]? = some (substTy σ t) := by
      rw [substTyListMap_eq_map]; simp [hget]
    exact .t_tupleGet he' hget'
  · intro tvars Γ alloc fs fts hdist _ ihFs tvars' σ hσ
    have hdist' : distinctStrings ((substTyExprFields σ fs).map Prod.fst) = true := by
      rw [substTyExprFields_fst]; exact hdist
    exact .t_record hdist' (ihFs hσ)
  · intro tvars Γ e k fts t _ hlk hnm ihe tvars' σ hσ
    have hlk' : lookupField (substTyFields σ fts) k = some (substTy σ t) := by
      rw [lookupField_substTyFields, hlk]; rfl
    exact .t_getField (ihe hσ) hlk' (noSurfaceMeth_substTy hσ.2 hnm)
  · intro tvars Γ adtId varIdx tyArgs alloc args adt vdecl hadt hvar hlen hwfA hnmA _ ihArgs tvars' σ hσ
    have ha := ihArgs hσ
    rw [instantiateVariantFields_substTy hwfAdts (List.mem_of_getElem? hadt) (List.mem_of_getElem? hvar) hlen σ] at ha
    simp only [substTy, substTyExpr, ← zip_substTyListMap]
    exact .t_adtCtor hadt hvar (by rw [substTyListMap_length]; exact hlen)
      (wfTyList_substTy hσ hwfA) (noSurfaceMethList_substTyListMap hσ.2 hnmA) ha
  · intro tvars Γ adtId tyArgs retTy scrut branches adt hadt hlen hwfA hnmA hwfR _ _ hcov ihScrut ihBrs tvars' σ hσ
    have hs := ihScrut hσ
    simp only [substTy, ← zip_substTyListMap] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hσ
    have hcov' : branchesCoverAll adt.variants.length (substTyExprBranches σ branches) = true := by
      rw [branchesCoverAll_substTyExpr]; exact hcov
    exact .t_cases_exhaustive hadt (by rw [substTyListMap_length]; exact hlen)
      (wfTyList_substTy hσ hwfA) (noSurfaceMethList_substTyListMap hσ.2 hnmA) (wfTy_substTy hσ hwfR)
      hs hbrs hcov'
  · intro tvars Γ adtId tyArgs retTy scrut branches elseE adt hadt hlen hwfA hnmA hwfR _ _ _ ihScrut ihBrs ihElse tvars' σ hσ
    have hs := ihScrut hσ
    simp only [substTy, ← zip_substTyListMap] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hσ
    exact .t_cases_else hadt (by rw [substTyListMap_length]; exact hlen)
      (wfTyList_substTy hσ hwfA) (noSurfaceMethList_substTyListMap hσ.2 hnmA) (wfTy_substTy hσ hwfR)
      hs hbrs (ihElse hσ)
  · intro tvars Γ adtId e hlt _ ihe tvars' σ hσ
    exact .t_isAdt hlt (ihe hσ)
  · intro tvars Γ adtId varIdx e adt hadt hlt _ ihe tvars' σ hσ
    exact .t_isVariant hadt hlt (ihe hσ)
  · intro tvars Γ fn args paramTys retTy _ _ ihFn ihArgs tvars' σ hσ
    have ha := ihArgs hσ
    rw [← substTyListMap_eq_map σ paramTys] at ha
    exact .t_app (ihFn hσ) ha
  · intro tvars Γ p args paramTys retTy hδ _ ihArgs tvars' σ hσ
    have hp := δ_ty_closed p
    have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
    have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
    have ha := ihArgs hσ
    have hmapP : paramTys.map (substTy σ) = paramTys := by
      calc paramTys.map (substTy σ)
        _ = paramTys.map id := List.map_congr_left (fun t ht => substTy_closed (hp.1 t (hp1 ▸ ht)) σ)
        _ = paramTys := List.map_id _
    rw [hmapP] at ha
    rw [substTy_closed (hp2 ▸ hp.2) σ]
    exact .t_primApp hδ ha
  · intro tvars Γ ty val body resTy _ _ ihVal ihBody tvars' σ hσ
    exact .t_let (ihVal hσ) (ihBody hσ)
  · intro tvars Γ cond tBr eBr T _ _ _ ihc iht ihe tvars' σ hσ
    exact .t_if (ihc hσ) (iht hσ) (ihe hσ)
  · intro tvars Γ e1 e2 T1 T2 _ _ ih1 ih2 tvars' σ hσ
    exact .t_seq (ih1 hσ) (ih2 hσ)
  · intro tvars Γ e S T _ hsub ih tvars' σ hσ
    exact .t_sub (ih hσ) (sub_substTy hsub σ)
  · intro tvars Γ e _ ih tvars' σ hσ
    exact .t_raise (ih hσ)
  · intro tvars Γ e S T _ hsub ih tvars' σ hσ
    exact .t_subsumption (ih hσ) (sub_substTy hsub σ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ ihe ihes _ _ hσ
    exact .cons (ihe hσ) (ihes hσ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ _ ihe ihfs _ _ hσ
    exact .cons (ihe hσ) (ihfs hσ)
  · intro _ _ _ _ _; exact .nil
  · intro tvars Γ_rec ar ps rt ss b bs _ _ ihb ihbs tvars' σ hσ
    have hb := ihb (tySubstValid_lift ar hσ)
    rw [List.map_append, ← substTyListMap_eq_map, ← map_shiftTy_substTy ar σ Γ_rec] at hb
    exact .cons hb (ihbs hσ)
  · intro _ _ _ _ _ _ _ _ _ _; exact .nil
  · intro tvars Γ adt tyArgs retTy vIdx body rest vdecl hvar _ _ ihb ihr hlen hadtMem tvars' σ hσ
    have hb := ihb hσ
    rw [List.map_append, instantiateVariantFields_substTy hwfAdts hadtMem (List.mem_of_getElem? hvar) hlen σ] at hb
    exact .cons hvar hb (ihr hlen hadtMem hσ)

theorem tySubstValid_env0 {Δ : Adts} {tvars : Nat} {a : Ty}
    (hwf : WfTy Δ tvars a = true) (hnm : noSurfaceMeth a = true) :
    TySubstValid Δ 1 tvars (substTyEnv0 a) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hwf
  · intro i
    cases i with
    | zero => exact hnm
    | succ _ => rfl

theorem typing_substTy0 {Δ : Adts} {D : Defs} {body : Expr} {bodyTy argTy : Ty}
    (hwfAdts : WfAdts Δ)
    (hbody : HasType Δ D 1 [] body bodyTy)
    (hwfArg : WfTy Δ 0 argTy = true)
    (hnmArg : noSurfaceMeth argTy = true) :
    HasType Δ D 0 [] (substTyExpr0 argTy body) (substTy0 argTy bodyTy) := by
  have h := typing_substTy hwfAdts hbody (tySubstValid_env0 hwfArg hnmArg)
  exact h

private theorem substTy_lift_shiftTy_succ (k : Nat) (a u : Ty) :
    substTy (liftTySubst k (substTyEnv0 a)) (shiftTy (k + 1) u) = shiftTy k u := by
  unfold shiftTy
  rw [substTy_renameTy]
  have hfn : (fun i => liftTySubst k (substTyEnv0 a) (i + (k + 1))) =
      (fun i => Ty.tvar (i + k)) := by
    funext i
    have hnl : ¬ (i + (k + 1) < k) := by omega
    have hsub : i + (k + 1) - k = i + 1 := by omega
    simp [liftTySubst, hnl, hsub, substTyEnv0, shiftTy, renameTy]
  rw [hfn]
  have hrev := substTy_renameTy Ty.tvar (fun i => i + k) u
  rw [substTy_id] at hrev
  exact hrev.symm

theorem applyTyArgsExpr_typed {Δ : Adts} {D : Defs} {R : List Ty}
    (hwfAdts : WfAdts Δ) :
    ∀ {ar : Nat} {tyArgs ps : List Ty} {rt resTy : Ty} {fbody : Expr},
      tyArgs.length = ar →
      WfTyList Δ 0 tyArgs = true →
      noSurfaceMethList tyArgs = true →
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some resTy →
      HasType Δ D ar (ps ++ R.map (shiftTy ar)) fbody rt →
      ∃ ps' rt',
        resTy = .arrow ps' rt' ∧
        HasType Δ D 0 (ps' ++ R) (applyTyArgsExpr ar tyArgs fbody) rt'
  | 0, [], ps, rt, _, fbody, _, _, _, happ, hfbody => by
    simp [wrapForall, applyForallArgs] at happ
    subst happ
    have hmap0 : R.map (shiftTy 0) = R := by
      apply List.map_id''; intro t; exact shiftTy_zero t
    rw [hmap0] at hfbody
    exact ⟨ps, rt, rfl, hfbody⟩
  | k + 1, a :: as_, ps, rt, resTy, fbody, hlen, hwfA, hnmA, happ, hfbody => by
    simp [WfTyList] at hwfA
    simp [noSurfaceMethList] at hnmA
    simp only [wrapForall, applyForallArgs] at happ
    have hwrap : substTy0 a (wrapForall k (.arrow ps rt)) =
        wrapForall k (.arrow
          (ps.map (substTy (liftTySubst k (substTyEnv0 a))))
          (substTy (liftTySubst k (substTyEnv0 a)) rt)) := by
      change substTy (substTyEnv0 a) (wrapForall k (.arrow ps rt)) = _
      rw [substTy_wrapForall]
      simp [substTy, substTyListMap_eq_map]
    rw [hwrap] at happ
    have hvalid : TySubstValid Δ (1 + k) (0 + k) (liftTySubst k (substTyEnv0 a)) :=
      tySubstValid_lift k (tySubstValid_env0 hwfA.1 hnmA.1)
    have hvalid' : TySubstValid Δ (k + 1) k (liftTySubst k (substTyEnv0 a)) := by
      simpa [Nat.add_comm 1 k, Nat.zero_add] using hvalid
    have hstep := typing_substTy hwfAdts hfbody hvalid'
    rw [List.map_append] at hstep
    have hmapR : (R.map (shiftTy (k + 1))).map (substTy (liftTySubst k (substTyEnv0 a))) =
        R.map (shiftTy k) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro u _
      exact substTy_lift_shiftTy_succ k a u
    rw [hmapR] at hstep
    have hlen' : as_.length = k := by simp at hlen; exact hlen
    simp only [applyTyArgsExpr]
    exact applyTyArgsExpr_typed hwfAdts hlen' hwfA.2 hnmA.2 happ hstep

def RenValid (Γ Γ' : List Ty) (ρ : Nat → Nat) : Prop :=
  ∀ i t, Γ[i]? = some t → Γ'[ρ i]? = some t

theorem renValid_liftRen {Γ Γ' : List Ty} {ρ : Nat → Nat} (P : List Ty)
    (hρ : RenValid Γ Γ' ρ) :
    RenValid (P ++ Γ) (P ++ Γ') (liftRen P.length ρ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftRen
  split at hi
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left hlt]
    exact hi
  · rename_i hge
    simp [hge]
    have hle2 : P.length ≤ P.length + ρ (i - P.length) := Nat.le_add_right _ _
    rw [List.getElem?_append_right hle2]
    have hsub : P.length + ρ (i - P.length) - P.length = ρ (i - P.length) := Nat.add_sub_cancel_left _ _
    rw [hsub]
    exact hρ (i - P.length) t hi

theorem renValid_map {Γ Γ' : List Ty} {ρ : Nat → Nat} (f : Ty → Ty) (hρ : RenValid Γ Γ' ρ) :
    RenValid (Γ.map f) (Γ'.map f) ρ := by
  intro i t hi
  simp only [List.getElem?_map] at hi ⊢
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u =>
    simp [hg] at hi
    subst hi
    rw [hρ i u hg]
    rfl

theorem renameBodies_length (Δ : Adts) (nRec : Nat) (ρ : Nat → Nat) :
    ∀ (ss : List RecSig) (bs : List Expr), (renameBodies Δ ss nRec ρ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (renameBodies_length Δ nRec ρ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (renameBodies_length Δ nRec ρ ss bs)

theorem substBodies_length (Δ : Adts) (nRec : Nat) (σ : Nat → Expr) :
    ∀ (ss : List RecSig) (bs : List Expr), (substBodies Δ ss nRec σ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (substBodies_length Δ nRec σ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (substBodies_length Δ nRec σ ss bs)

theorem sigRecTys_length (sig : List RecSig) : (sigRecTys sig).length = sig.length := by
  simp [sigRecTys]

theorem isPolySafe_rename (Δ : Adts) : ∀ (ρ : Nat → Nat) (e : Expr), isPolySafe (rename Δ ρ e) = isPolySafe e
  | _, .lit _ | _, .lam _ _ | _, .recLam _ _ _ _ | _, .methVal _ _ _ => rfl
  | ρ, .tyLam e => isPolySafe_rename Δ ρ e
  | ρ, .fold _ e => isPolySafe_rename Δ ρ e
  | ρ, .sub e _ => isPolySafe_rename Δ ρ e
  | _, .adtCtor _ _ _ _ [] => rfl
  | _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, .bvar _ | _, .gvar _ | _, .letrec _ _ _ | _, .tyApp _ _ | _, .unfold _
  | _, .tuple _ _ | _, .tupleGet _ _ | _, .record _ _ | _, .getField _ _
  | _, .cases_ _ _ _ _ _ _ | _, .isAdt _ _ | _, .isVariant _ _ _
  | _, .app _ _ | _, .primApp _ _ | _, .let_ _ _ _ | _, .if_ _ _ _ | _, .seq _ _ | _, .raise _ => rfl

theorem isPolySafe_subst (Δ : Adts) :
    ∀ (σ : Nat → Expr) {e : Expr}, isPolySafe e = true → isPolySafe (subst Δ σ e) = true
  | _, .lit _, _ | _, .lam _ _, _ | _, .recLam _ _ _ _, _ | _, .methVal _ _ _, _ => rfl
  | σ, .tyLam e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ (shiftTySubstEnv 1 σ) (e := e) h
  | σ, .fold _ e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ σ (e := e) h
  | σ, .sub e _, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ σ (e := e) h
  | _, .adtCtor _ _ _ _ [], _ => rfl
  | _, .adtCtor _ _ _ _ (_ :: _), h => by simp [isPolySafe] at h
  | _, .bvar _, h | _, .gvar _, h | _, .letrec _ _ _, h | _, .tyApp _ _, h | _, .unfold _, h
  | _, .tuple _ _, h | _, .tupleGet _ _, h | _, .record _ _, h | _, .getField _ _, h
  | _, .cases_ _ _ _ _ _ _, h | _, .isAdt _ _, h | _, .isVariant _ _ _, h
  | _, .app _ _, h | _, .primApp _ _, h | _, .let_ _ _ _, h | _, .if_ _ _ _, h | _, .seq _ _, h | _, .raise _, h => by
    simp [isPolySafe] at h

theorem renameFields_fst (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (String × Expr)), (renameFields Δ ρ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameFields_fst Δ ρ fs)

theorem substFields_fst (Δ : Adts) (σ : Nat → Expr) :
    ∀ (fs : List (String × Expr)), (substFields Δ σ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substFields_fst Δ σ fs)

theorem branchesCoverAll_rename (Δ : Adts) (adtId numVars : Nat) (ρ : Nat → Nat)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (renameBranches Δ adtId ρ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (renameBranches Δ adtId ρ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [renameBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

theorem branchesCoverAll_subst (Δ : Adts) (adtId numVars : Nat) (σ : Nat → Expr)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (substBranches Δ adtId σ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (substBranches Δ adtId σ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [substBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

theorem typing_rename {Δ : Adts} {D : Defs} {tvars : Nat} {Γ Γ' : List Ty}
    {e : Expr} {T : Ty} {ρ : Nat → Nat}
    (ht : HasType Δ D tvars Γ e T) (hρ : RenValid Γ Γ' ρ) :
    HasType Δ D tvars Γ' (rename Δ ρ e) T := by
  revert Γ' ρ
  refine HasType.rec
    (motive_1 := fun tvars Γ e T _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasType Δ D tvars Γ' (rename Δ ρ e) T)
    (motive_2 := fun tvars Γ es ts _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeArgs Δ D tvars Γ' (renameExprs Δ ρ es) ts)
    (motive_3 := fun tvars Γ fs fts _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeFields Δ D tvars Γ' (renameFields Δ ρ fs) fts)
    (motive_4 := fun tvars Γ_rec ss bs _ =>
      ∀ (R Γ0 Γ' : List Ty) (ρ : Nat → Nat),
        Γ_rec = R ++ Γ0 → RenValid Γ0 Γ' ρ →
        HasTypeBodies Δ D tvars (R ++ Γ') ss (renameBodies Δ ss R.length ρ bs))
    (motive_5 := fun tvars Γ adt tyArgs retTy branches _ =>
      ∀ (adtId : Nat), Δ[adtId]? = some adt →
        ∀ {Γ' : List Ty} {ρ : Nat → Nat},
          RenValid Γ Γ' ρ →
          HasTypeBranches Δ D tvars Γ' adt tyArgs retTy (renameBranches Δ adtId ρ branches))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro _ _ i t hi _ _ hρ; exact .t_bvar (hρ i t hi)
  · intro _ _ _ _ hd hfree _ _ _; exact .t_gvar hd hfree
  · intro _ _ _ _ _ _; exact .t_lit_num
  · intro _ _ _ _ _ _; exact .t_lit_str
  · intro _ _ _ _ _ _; exact .t_lit_bool
  · intro _ _ _ _ _; exact .t_lit_nothing
  · intro _ _ paramTys _ _ _ ih _ _ hρ
    exact .t_lam (ih (renValid_liftRen paramTys hρ))
  · intro _ Γ sig bodies _ _ _ _ _ _ hlen hidx hwfA hnmA happ _ ihBodies Γ' ρ hρ
    have hb := ihBodies (sigRecTys sig) Γ Γ' ρ rfl hρ
    rw [sigRecTys_length] at hb
    have hlen' : sig.length = (renameBodies Δ sig sig.length ρ bodies).length := by
      rw [renameBodies_length]; exact hlen
    exact .t_recLam hlen' hidx hwfA hnmA happ hb
  · intro _ Γ sig bodies _ _ hlen _ _ ihBodies ihBody Γ' ρ hρ
    have hb := ihBodies (sigRecTys sig) Γ Γ' ρ rfl hρ
    rw [sigRecTys_length] at hb
    have hlen' : sig.length = (renameBodies Δ sig sig.length ρ bodies).length := by
      rw [renameBodies_length]; exact hlen
    have hbody := ihBody (renValid_liftRen (sigRecTys sig) hρ)
    rw [sigRecTys_length] at hbody
    exact .t_letrec hlen' hb hbody
  · intro _ Γ selfTy ps _ _ hwfS hwfP _ ih Γ' ρ hρ
    have hlift : RenValid ((ps ++ [selfTy]) ++ Γ) ((ps ++ [selfTy]) ++ Γ') (liftRen (ps.length + 1) ρ) := by
      have hlenP : (ps ++ [selfTy]).length = ps.length + 1 := by simp
      rw [← hlenP]
      exact renValid_liftRen (ps ++ [selfTy]) hρ
    exact .t_methVal hwfS hwfP (ih hlift)
  · intro _ _ body _ hps _ ih _ ρ hρ
    have hps' : isPolySafe (rename Δ ρ body) = true := by
      rw [isPolySafe_rename]; exact hps
    exact .t_tyLam hps' (ih (renValid_map (shiftTy 1) hρ))
  · intro _ _ _ _ _ _ hwfA hnmA ihe _ _ hρ
    exact .t_tyApp (ihe hρ) hwfA hnmA
  · intro _ _ _ _ hwfM _ ihe _ _ hρ
    exact .t_fold hwfM (ihe hρ)
  · intro _ _ _ _ _ ihe _ _ hρ
    exact .t_unfold (ihe hρ)
  · intro _ _ _ _ _ _ ihArgs _ _ hρ
    exact .t_tuple (ihArgs hρ)
  · intro _ _ _ _ _ _ _ hget ihe _ _ hρ
    exact .t_tupleGet (ihe hρ) hget
  · intro _ _ _ fs _ hdist _ ihFs _ ρ hρ
    have hdist' : distinctStrings ((renameFields Δ ρ fs).map Prod.fst) = true := by
      rw [renameFields_fst]; exact hdist
    exact .t_record hdist' (ihFs hρ)
  · intro _ _ _ _ _ _ _ hlk hnm ihe _ _ hρ
    exact .t_getField (ihe hρ) hlk hnm
  · intro _ _ _ _ _ _ _ _ _ hadt hvar hlen hwfA hnmA _ ihArgs _ _ hρ
    exact .t_adtCtor hadt hvar hlen hwfA hnmA (ihArgs hρ)
  · intro _ _ adtId _ _ _ branches adt hadt hlen hwfA hnmA hwfR _ _ hcov ihScrut ihBrs _ ρ hρ
    have hcov' : branchesCoverAll adt.variants.length (renameBranches Δ adtId ρ branches) = true := by
      rw [branchesCoverAll_rename]; exact hcov
    exact .t_cases_exhaustive hadt hlen hwfA hnmA hwfR (ihScrut hρ) (ihBrs adtId hadt hρ) hcov'
  · intro _ _ adtId _ _ _ _ _ _ hadt hlen hwfA hnmA hwfR _ _ _ ihScrut ihBrs ihElse _ _ hρ
    exact .t_cases_else hadt hlen hwfA hnmA hwfR (ihScrut hρ) (ihBrs adtId hadt hρ) (ihElse hρ)
  · intro _ _ _ _ hlt _ ihe _ _ hρ
    exact .t_isAdt hlt (ihe hρ)
  · intro _ _ _ _ _ _ hadt hlt _ ihe _ _ hρ
    exact .t_isVariant hadt hlt (ihe hρ)
  · intro _ _ _ _ _ _ _ _ ihFn ihArgs _ _ hρ
    exact .t_app (ihFn hρ) (ihArgs hρ)
  · intro _ _ _ _ _ _ hδ _ ihArgs _ _ hρ
    exact .t_primApp hδ (ihArgs hρ)
  · intro _ _ ty _ _ _ _ _ ihVal ihBody _ _ hρ
    exact .t_let (ihVal hρ) (ihBody (renValid_liftRen [ty] hρ))
  · intro _ _ _ _ _ _ _ _ _ ihc iht ihe _ _ hρ
    exact .t_if (ihc hρ) (iht hρ) (ihe hρ)
  · intro _ _ _ _ _ _ _ _ ih1 ih2 _ _ hρ
    exact .t_seq (ih1 hρ) (ih2 hρ)
  · intro _ _ _ _ _ _ hsub ih _ _ hρ
    exact .t_sub (ih hρ) hsub
  · intro _ _ _ _ ih _ _ hρ
    exact .t_raise (ih hρ)
  · intro _ _ _ _ _ _ hsub ih _ _ hρ
    exact .t_subsumption (ih hρ) hsub
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ ihe ihes _ _ hρ
    exact .cons (ihe hρ) (ihes hρ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ _ ihe ihfs _ _ hρ
    exact .cons (ihe hρ) (ihfs hρ)
  · intro _ _ _ _ _ _ _ _; exact .nil
  · intro _ _ ar ps rt ss b bs _ _ ihb ihbs R Γ0 Γ' ρ hEq hρ
    subst hEq
    have hmap := renValid_map (shiftTy ar) hρ
    have hlift := renValid_liftRen (ps ++ R.map (shiftTy ar)) hmap
    have hlenPR : (ps ++ R.map (shiftTy ar)).length = ps.length + R.length := by simp
    rw [hlenPR, List.append_assoc, ← List.map_append] at hlift
    have hb' := ihb hlift
    rw [List.append_assoc, ← List.map_append] at hb'
    exact .cons hb' (ihbs R Γ0 Γ' ρ rfl hρ)
  · intro _ _ _ _ _ _ _ _ _ _; exact .nil
  · intro _ _ adt tyArgs _ vIdx _ _ vdecl hvar _ _ ihb ihr adtId hadt _ ρ hρ
    have har : branchArity Δ adtId vIdx = (instantiateVariantFields vdecl tyArgs).length := by
      simp [branchArity, hadt, hvar, instantiateVariantFields]
    simp only [renameBranches, har]
    exact .cons hvar (ihb (renValid_liftRen (instantiateVariantFields vdecl tyArgs) hρ)) (ihr adtId hadt hρ)

def SubstValid (Δ : Adts) (D : Defs) (tvars : Nat) (Γ Γ' : List Ty) (σ : Nat → Expr) : Prop :=
  ∀ i t, Γ[i]? = some t → HasType Δ D tvars Γ' (σ i) t

theorem substValid_liftN {Δ : Adts} {D : Defs} {tvars : Nat} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (P : List Ty) (hσ : SubstValid Δ D tvars Γ Γ' σ) :
    SubstValid Δ D tvars (P ++ Γ) (P ++ Γ') (liftN Δ P.length σ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftN
  split at hi
  · rename_i hlt
    simp [hlt]
    exact .t_bvar (by rw [List.getElem?_append_left hlt]; exact hi)
  · rename_i hge
    simp [hge]
    have hsub := hσ (i - P.length) t hi
    apply typing_rename hsub
    intro j u hj
    have hle : P.length ≤ j + P.length := Nat.le_add_left _ _
    rw [List.getElem?_append_right hle]
    have hc : j + P.length - P.length = j := Nat.add_sub_cancel _ _
    rw [hc]
    exact hj

theorem substValid_shiftTy {Δ : Adts} {D : Defs} {tvars : Nat} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ) (ar : Nat) (hσ : SubstValid Δ D tvars Γ Γ' σ) :
    SubstValid Δ D (tvars + ar) (Γ.map (shiftTy ar)) (Γ'.map (shiftTy ar)) (shiftTySubstEnv ar σ) := by
  intro i t hi
  simp only [List.getElem?_map] at hi
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u =>
    simp [hg] at hi
    subst hi
    exact typing_renameTy hwfAdts (hσ i u hg) (fun _ hj => by omega)

theorem typing_subst {Δ : Adts} {D : Defs} {tvars : Nat} {Γ Γ' : List Ty}
    {e : Expr} {T : Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ)
    (ht : HasType Δ D tvars Γ e T)
    (hσ : SubstValid Δ D tvars Γ Γ' σ) :
    HasType Δ D tvars Γ' (subst Δ σ e) T := by
  revert Γ' σ
  refine HasType.rec
    (motive_1 := fun tvars Γ e T _ =>
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D tvars Γ Γ' σ → HasType Δ D tvars Γ' (subst Δ σ e) T)
    (motive_2 := fun tvars Γ es ts _ =>
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D tvars Γ Γ' σ → HasTypeArgs Δ D tvars Γ' (substExprs Δ σ es) ts)
    (motive_3 := fun tvars Γ fs fts _ =>
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D tvars Γ Γ' σ → HasTypeFields Δ D tvars Γ' (substFields Δ σ fs) fts)
    (motive_4 := fun tvars Γ_rec ss bs _ =>
      ∀ (R Γ0 Γ' : List Ty) (σ : Nat → Expr),
        Γ_rec = R ++ Γ0 → SubstValid Δ D tvars Γ0 Γ' σ →
        HasTypeBodies Δ D tvars (R ++ Γ') ss (substBodies Δ ss R.length σ bs))
    (motive_5 := fun tvars Γ adt tyArgs retTy branches _ =>
      ∀ (adtId : Nat), Δ[adtId]? = some adt →
        ∀ {Γ' : List Ty} {σ : Nat → Expr},
          SubstValid Δ D tvars Γ Γ' σ →
          HasTypeBranches Δ D tvars Γ' adt tyArgs retTy (substBranches Δ adtId σ branches))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro _ _ i t hi _ _ hσ; exact hσ i t hi
  · intro _ _ _ _ hd hfree _ _ _; exact .t_gvar hd hfree
  · intro _ _ _ _ _ _; exact .t_lit_num
  · intro _ _ _ _ _ _; exact .t_lit_str
  · intro _ _ _ _ _ _; exact .t_lit_bool
  · intro _ _ _ _ _; exact .t_lit_nothing
  · intro _ _ paramTys _ _ _ ih _ _ hσ
    exact .t_lam (ih (substValid_liftN paramTys hσ))
  · intro _ Γ sig bodies _ _ _ _ _ _ hlen hidx hwfA hnmA happ _ ihBodies Γ' σ hσ
    have hb := ihBodies (sigRecTys sig) Γ Γ' σ rfl hσ
    rw [sigRecTys_length] at hb
    have hlen' : sig.length = (substBodies Δ sig sig.length σ bodies).length := by
      rw [substBodies_length]; exact hlen
    exact .t_recLam hlen' hidx hwfA hnmA happ hb
  · intro _ Γ sig bodies _ _ hlen _ _ ihBodies ihBody Γ' σ hσ
    have hb := ihBodies (sigRecTys sig) Γ Γ' σ rfl hσ
    rw [sigRecTys_length] at hb
    have hlen' : sig.length = (substBodies Δ sig sig.length σ bodies).length := by
      rw [substBodies_length]; exact hlen
    have hbody := ihBody (substValid_liftN (sigRecTys sig) hσ)
    rw [sigRecTys_length] at hbody
    exact .t_letrec hlen' hb hbody
  · intro tvars Γ selfTy ps _ _ hwfS hwfP _ ih Γ' σ hσ
    have hlift : SubstValid Δ D tvars ((ps ++ [selfTy]) ++ Γ) ((ps ++ [selfTy]) ++ Γ') (liftN Δ (ps.length + 1) σ) := by
      have hlenP : (ps ++ [selfTy]).length = ps.length + 1 := by simp
      rw [← hlenP]
      exact substValid_liftN (ps ++ [selfTy]) hσ
    exact .t_methVal hwfS hwfP (ih hlift)
  · intro _ _ _ _ hps _ ih _ σ hσ
    exact .t_tyLam (isPolySafe_subst Δ (shiftTySubstEnv 1 σ) hps) (ih (substValid_shiftTy hwfAdts 1 hσ))
  · intro _ _ _ _ _ _ hwfA hnmA ihe _ _ hσ
    exact .t_tyApp (ihe hσ) hwfA hnmA
  · intro _ _ _ _ hwfM _ ihe _ _ hσ
    exact .t_fold hwfM (ihe hσ)
  · intro _ _ _ _ _ ihe _ _ hσ
    exact .t_unfold (ihe hσ)
  · intro _ _ _ _ _ _ ihArgs _ _ hσ
    exact .t_tuple (ihArgs hσ)
  · intro _ _ _ _ _ _ _ hget ihe _ _ hσ
    exact .t_tupleGet (ihe hσ) hget
  · intro _ _ _ fs _ hdist _ ihFs _ σ hσ
    have hdist' : distinctStrings ((substFields Δ σ fs).map Prod.fst) = true := by
      rw [substFields_fst]; exact hdist
    exact .t_record hdist' (ihFs hσ)
  · intro _ _ _ _ _ _ _ hlk hnm ihe _ _ hσ
    exact .t_getField (ihe hσ) hlk hnm
  · intro _ _ _ _ _ _ _ _ _ hadt hvar hlen hwfA hnmA _ ihArgs _ _ hσ
    exact .t_adtCtor hadt hvar hlen hwfA hnmA (ihArgs hσ)
  · intro _ _ adtId _ _ _ branches adt hadt hlen hwfA hnmA hwfR _ _ hcov ihScrut ihBrs _ σ hσ
    have hcov' : branchesCoverAll adt.variants.length (substBranches Δ adtId σ branches) = true := by
      rw [branchesCoverAll_subst]; exact hcov
    exact .t_cases_exhaustive hadt hlen hwfA hnmA hwfR (ihScrut hσ) (ihBrs adtId hadt hσ) hcov'
  · intro _ _ adtId _ _ _ _ _ _ hadt hlen hwfA hnmA hwfR _ _ _ ihScrut ihBrs ihElse _ _ hσ
    exact .t_cases_else hadt hlen hwfA hnmA hwfR (ihScrut hσ) (ihBrs adtId hadt hσ) (ihElse hσ)
  · intro _ _ _ _ hlt _ ihe _ _ hσ
    exact .t_isAdt hlt (ihe hσ)
  · intro _ _ _ _ _ _ hadt hlt _ ihe _ _ hσ
    exact .t_isVariant hadt hlt (ihe hσ)
  · intro _ _ _ _ _ _ _ _ ihFn ihArgs _ _ hσ
    exact .t_app (ihFn hσ) (ihArgs hσ)
  · intro _ _ _ _ _ _ hδ _ ihArgs _ _ hσ
    exact .t_primApp hδ (ihArgs hσ)
  · intro _ _ ty _ _ _ _ _ ihVal ihBody _ _ hσ
    exact .t_let (ihVal hσ) (ihBody (substValid_liftN [ty] hσ))
  · intro _ _ _ _ _ _ _ _ _ ihc iht ihe _ _ hσ
    exact .t_if (ihc hσ) (iht hσ) (ihe hσ)
  · intro _ _ _ _ _ _ _ _ ih1 ih2 _ _ hσ
    exact .t_seq (ih1 hσ) (ih2 hσ)
  · intro _ _ _ _ _ _ hsub ih _ _ hσ
    exact .t_sub (ih hσ) hsub
  · intro _ _ _ _ ih _ _ hσ
    exact .t_raise (ih hσ)
  · intro _ _ _ _ _ _ hsub ih _ _ hσ
    exact .t_subsumption (ih hσ) hsub
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ ihe ihes _ _ hσ
    exact .cons (ihe hσ) (ihes hσ)
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ _ ihe ihfs _ _ hσ
    exact .cons (ihe hσ) (ihfs hσ)
  · intro _ _ _ _ _ _ _ _; exact .nil
  · intro _ _ ar ps rt ss b bs _ _ ihb ihbs R Γ0 Γ' σ hEq hσ
    subst hEq
    have hsh := substValid_shiftTy hwfAdts ar hσ
    have hlift := substValid_liftN (ps ++ R.map (shiftTy ar)) hsh
    have hlenPR : (ps ++ R.map (shiftTy ar)).length = ps.length + R.length := by simp
    rw [hlenPR, List.append_assoc, ← List.map_append] at hlift
    have hb' := ihb hlift
    rw [List.append_assoc, ← List.map_append] at hb'
    exact .cons hb' (ihbs R Γ0 Γ' σ rfl hσ)
  · intro _ _ _ _ _ _ _ _ _ _; exact .nil
  · intro _ _ adt tyArgs _ vIdx _ _ vdecl hvar _ _ ihb ihr adtId hadt _ σ hσ
    have har : branchArity Δ adtId vIdx = (instantiateVariantFields vdecl tyArgs).length := by
      simp [branchArity, hadt, hvar, instantiateVariantFields]
    simp only [substBranches, har]
    exact .cons hvar (ihb (substValid_liftN (instantiateVariantFields vdecl tyArgs) hσ)) (ihr adtId hadt hσ)

theorem hasTypeArgs_length {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty}, HasTypeArgs Δ D tvars Γ es ts → es.length = ts.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hs => congrArg (· + 1) (hasTypeArgs_length hs)

theorem hasTypeArgs_get {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {t : Ty},
      HasTypeArgs Δ D tvars Γ es ts → (hlt : i < es.length) → ts[i]? = some t → HasType Δ D tvars Γ es[i] t
  | [], _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, .cons he _, _, ht => by cases ht; exact he
  | _ :: _, _ :: _, _ + 1, _, .cons _ hs, hlt, ht =>
    hasTypeArgs_get hs (Nat.lt_of_succ_lt_succ hlt) ht

theorem hasTypeArgs_get? {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {e : Expr} {t : Ty},
      HasTypeArgs Δ D tvars Γ es ts → es[i]? = some e → ts[i]? = some t → HasType Δ D tvars Γ e t
  | [], _, _, _, _, .nil, he, _ => by simp at he
  | _ :: _, _ :: _, 0, _, _, .cons hhead _, he, ht => by cases he; cases ht; exact hhead
  | _ :: _, _ :: _, _ + 1, _, _, .cons _ hs, he, ht => hasTypeArgs_get? hs he ht

theorem substValid_env {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} {vs : List Expr} {V : List Ty}
    (hvs : HasTypeArgs Δ D tvars Γ vs V) :
    SubstValid Δ D tvars (V ++ Γ) Γ (substEnv vs) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  have hlen : vs.length = V.length := hasTypeArgs_length hvs
  unfold substEnv
  split
  · rename_i hlt
    have hltV : i < V.length := hlen ▸ hlt
    simp only [hltV, ↓reduceIte] at hi
    exact hasTypeArgs_get hvs hlt hi
  · rename_i hge
    have hgeV : ¬ (i < V.length) := hlen ▸ hge
    simp [hgeV] at hi
    rw [hlen]
    exact .t_bvar hi

theorem typing_substList {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty}
    {vs : List Expr} {V : List Ty} {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ)
    (hvs : HasTypeArgs Δ D tvars Γ vs V)
    (he : HasType Δ D tvars (V ++ Γ) e T) :
    HasType Δ D tvars Γ (substList Δ vs e) T :=
  typing_subst hwfAdts he (substValid_env hvs)

theorem hasTypeArgs_append {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es1 es2 : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ D tvars Γ es1 ts1 → HasTypeArgs Δ D tvars Γ es2 ts2 →
      HasTypeArgs Δ D tvars Γ (es1 ++ es2) (ts1 ++ ts2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 hs1, h2 => .cons h1 (hasTypeArgs_append hs1 h2)

theorem hasTypeArgs_sub_contra {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ D tvars Γ es ts1 →
      List.Forall₂ (fun a b => Sub b a) ts2 ts1 →
      HasTypeArgs Δ D tvars Γ es ts2
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons he hes, .cons hsub hsubs =>
    .cons (.t_subsumption he hsub) (hasTypeArgs_sub_contra hes hsubs)

theorem hasTypeArgs_sub_cov {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {es : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ D tvars Γ es ts1 →
      List.Forall₂ Sub ts1 ts2 →
      HasTypeArgs Δ D tvars Γ es ts2
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons he hes, .cons hsub hsubs =>
    .cons (.t_subsumption he hsub) (hasTypeArgs_sub_cov hes hsubs)

theorem hasTypeFields_fst_eq {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {fs : List (String × Expr)} {fts : List (String × Ty)},
      HasTypeFields Δ D tvars Γ fs fts → fs.map Prod.fst = fts.map Prod.fst
  | [], [], .nil => rfl
  | (k, _) :: _, (_, _) :: _, .cons _ hs => congrArg (k :: ·) (hasTypeFields_fst_eq hs)

theorem hasTypeFields_lookup {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty} :
    ∀ {fs : List (String × Expr)} {fts : List (String × Ty)} {k : String} {t : Ty},
      HasTypeFields Δ D tvars Γ fs fts →
      lookupField fts k = some t →
      ∃ fv, lookupFieldExpr fs k = some fv ∧ HasType Δ D tvars Γ fv t
  | [], [], _, _, .nil, hlk => by simp [lookupField] at hlk
  | (k', fv) :: _, (_, _) :: _, k, t, .cons hhead hrest, hlk => by
    simp only [lookupField] at hlk
    simp only [lookupFieldExpr]
    split at hlk
    · rename_i heq
      cases hlk
      simp [heq]
      exact hhead
    · rename_i hne
      simp [hne]
      exact hasTypeFields_lookup hrest hlk

theorem hasTypeBodies_get {Δ : Adts} {D : Defs} {tvars : Nat} {Γ_rec : List Ty} :
    ∀ {ss : List RecSig} {bs : List Expr} {idx ar : Nat} {ps : List Ty} {rt : Ty} {fbody : Expr},
      HasTypeBodies Δ D tvars Γ_rec ss bs →
      ss[idx]? = some (ar, ps, rt) →
      bs[idx]? = some fbody →
      HasType Δ D (tvars + ar) (ps ++ Γ_rec.map (shiftTy ar)) fbody rt
  | [], _, _, _, _, _, _, .nil, hs, _ => by simp at hs
  | _ :: _, _ :: _, 0, _, _, _, _, .cons hb _, hs, hb_idx => by
    cases hs; cases hb_idx; exact hb
  | _ :: _, _ :: _, _ + 1, _, _, _, _, .cons _ hbs, hs, hb_idx =>
    hasTypeBodies_get hbs hs hb_idx

theorem hasTypeBranches_find {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty}
    {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} :
    ∀ {branches : List (Nat × Expr)} {varIdx : Nat} {body : Expr},
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy branches →
      findCasesBranch branches varIdx = some body →
      ∃ vdecl,
        adt.variants[varIdx]? = some vdecl ∧
        HasType Δ D tvars (instantiateVariantFields vdecl tyArgs ++ Γ) body retTy
  | [], _, _, .nil, hf => by simp [findCasesBranch] at hf
  | (bIdx, _) :: _, varIdx, _, .cons hvar hb hrest, hf => by
    simp only [findCasesBranch] at hf
    split at hf
    · rename_i heq
      have hvv : bIdx = varIdx := LawfulBEq.eq_of_beq heq
      subst hvv
      cases hf
      exact ⟨_, hvar, hb⟩
    · exact hasTypeBranches_find hrest hf

private theorem mkRecLams_typed_aux {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty}
    {sig : List RecSig} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hbodies : HasTypeBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies) :
    ∀ (k : Nat) (ss : List RecSig),
      k + ss.length = sig.length →
      (∀ j s, ss[j]? = some s → sig[k + j]? = some s) →
      HasTypeArgs Δ D tvars Γ
        ((List.range ss.length).map (fun j => Expr.recLam sig bodies (k + j) []))
        (sigRecTys ss)
  | _, [], _, _ => .nil
  | k, (ar, ps, rt) :: ss, hsum, hget => by
    have hk : sig[k]? = some (ar, ps, rt) := by
      have h0 := hget 0 (ar, ps, rt) rfl
      simpa using h0
    have hhead : HasType Δ D tvars Γ (.recLam sig bodies k []) (wrapForall ar (.arrow ps rt)) :=
      .t_recLam hlen hk rfl rfl rfl hbodies
    have htail := mkRecLams_typed_aux hlen hbodies (k + 1) ss
      (by simp at hsum; omega)
      (fun j s hj => by
        have hj' := hget (j + 1) s hj
        have hadd : k + (j + 1) = k + 1 + j := by omega
        rwa [← hadd])
    have hrng : List.range ((ar, ps, rt) :: ss).length = 0 :: (List.range ss.length).map (· + 1) :=
      List.range_succ_eq_map
    simp only [hrng, List.map_cons, List.map_map, Nat.add_zero, sigRecTys]
    have hfn : ((fun j => Expr.recLam sig bodies (k + j) []) ∘ (· + 1)) =
        (fun j => Expr.recLam sig bodies (k + 1 + j) []) := by
      funext j
      simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]
    rw [hfn]
    exact .cons hhead htail

theorem mkRecLams_typed {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty}
    {sig : List RecSig} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hbodies : HasTypeBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies) :
    HasTypeArgs Δ D tvars Γ (mkRecLams sig bodies) (sigRecTys sig) := by
  have h := mkRecLams_typed_aux hlen hbodies 0 sig (Nat.zero_add _) (fun _ _ hj => by simpa using hj)
  simpa [mkRecLams] using h

inductive ClosedValInv (Δ : Adts) (D : Defs) (v : Expr) (T : Ty) : Prop where
  | num (nv : NumVal) :
      v = .lit (.num nv) → Sub .num T → ClosedValInv Δ D v T
  | str (s : String) :
      v = .lit (.str s) → Sub .str T → ClosedValInv Δ D v T
  | bool (b : Bool) :
      v = .lit (.bool b) → Sub .bool T → ClosedValInv Δ D v T
  | nothing :
      v = .lit .nothing → Sub .nothing T → ClosedValInv Δ D v T
  | lam (ps : List Ty) (rt : Ty) (body : Expr) :
      v = .lam ps body →
      HasType Δ D 0 (ps ++ []) body rt →
      Sub (.arrow ps rt) T →
      ClosedValInv Δ D v T
  | recLam (sig : List RecSig) (bodies : List Expr) (idx : Nat) (tyArgs : List Ty)
      (ar : Nat) (ps : List Ty) (rt resTy : Ty) :
      v = .recLam sig bodies idx tyArgs →
      sig.length = bodies.length →
      sig[idx]? = some (ar, ps, rt) →
      WfTyList Δ 0 tyArgs = true →
      noSurfaceMethList tyArgs = true →
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some resTy →
      HasTypeBodies Δ D 0 (sigRecTys sig ++ []) sig bodies →
      Sub resTy T →
      ClosedValInv Δ D v T
  | methVal (selfTy : Ty) (ps : List Ty) (retTy : Ty) (body : Expr) :
      v = .methVal selfTy ps body →
      WfTy Δ 0 selfTy = true →
      WfTyList Δ 0 ps = true →
      HasType Δ D 0 (ps ++ [selfTy] ++ []) body retTy →
      Sub (.meth selfTy ps retTy) T →
      ClosedValInv Δ D v T
  | tyLam (body : Expr) (bodyTy : Ty) :
      v = .tyLam body →
      isPolySafe body = true →
      HasType Δ D 1 [] body bodyTy →
      Sub (.forall_ bodyTy) T →
      ClosedValInv Δ D v T
  | fold (body : Ty) (e0 : Expr) :
      v = .fold (.mu body) e0 →
      isVal e0 = true →
      WfTy Δ 0 (.mu body) = true →
      HasType Δ D 0 [] e0 (substTy0 (.mu body) body) →
      Sub (.mu body) T →
      ClosedValInv Δ D v T
  | tuple (id : Nat) (vs : List Expr) (ts : List Ty) :
      v = .tuple (some id) vs →
      isValList vs = true →
      HasTypeArgs Δ D 0 [] vs ts →
      Sub (.tuple ts) T →
      ClosedValInv Δ D v T
  | record (id : Nat) (vfs : List (String × Expr)) (fts : List (String × Ty)) :
      v = .record (some id) vfs →
      isValFields vfs = true →
      distinctStrings (vfs.map Prod.fst) = true →
      HasTypeFields Δ D 0 [] vfs fts →
      Sub (.record fts) T →
      ClosedValInv Δ D v T
  | adtCtor (adtId varIdx : Nat) (tyArgs : List Ty) (id : Nat) (vs : List Expr)
      (adt : AdtDecl) (vdecl : VariantDecl) :
      v = .adtCtor adtId varIdx tyArgs (some id) vs →
      isValList vs = true →
      Δ[adtId]? = some adt →
      adt.variants[varIdx]? = some vdecl →
      tyArgs.length = adt.variances.length →
      WfTyList Δ 0 tyArgs = true →
      noSurfaceMethList tyArgs = true →
      HasTypeArgs Δ D 0 [] vs (instantiateVariantFields vdecl tyArgs) →
      Sub (.data adtId (adt.variances.zip tyArgs)) T →
      ClosedValInv Δ D v T

theorem ClosedValInv.sub {Δ : Adts} {D : Defs} {v : Expr} {S T : Ty}
    (h : ClosedValInv Δ D v S) (hsub : Sub S T) : ClosedValInv Δ D v T := by
  cases h with
  | num nv heq hs => exact .num nv heq (sub_trans hs hsub)
  | str s heq hs => exact .str s heq (sub_trans hs hsub)
  | bool b heq hs => exact .bool b heq (sub_trans hs hsub)
  | nothing heq hs => exact .nothing heq (sub_trans hs hsub)
  | lam ps rt body heq hb hs => exact .lam ps rt body heq hb (sub_trans hs hsub)
  | recLam sig bodies idx tyArgs ar ps rt resTy heq hl hi hw hn ha hbs hs =>
    exact .recLam sig bodies idx tyArgs ar ps rt resTy heq hl hi hw hn ha hbs (sub_trans hs hsub)
  | methVal selfTy ps retTy body heq hwS hwP hb hs =>
    exact .methVal selfTy ps retTy body heq hwS hwP hb (sub_trans hs hsub)
  | tyLam body bodyTy heq hp hb hs => exact .tyLam body bodyTy heq hp hb (sub_trans hs hsub)
  | fold body e0 heq hv hw he hs => exact .fold body e0 heq hv hw he (sub_trans hs hsub)
  | tuple id vs ts heq hv ha hs => exact .tuple id vs ts heq hv ha (sub_trans hs hsub)
  | record id vfs fts heq hv hd hf hs => exact .record id vfs fts heq hv hd hf (sub_trans hs hsub)
  | adtCtor a c ts id vs adt vd heq hv hadt hvar hl hw hn ha hs =>
    exact .adtCtor a c ts id vs adt vd heq hv hadt hvar hl hw hn ha (sub_trans hs hsub)

theorem val_typing_inv {Δ : Adts} {D : Defs} {v : Expr} {T : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v T) :
    ClosedValInv Δ D v T := by
  have hmain := HasType.rec
    (motive_1 := fun tvars Γ v T _ =>
      tvars = 0 → Γ = [] → isVal v = true → ClosedValInv Δ D v T)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact hmain rfl rfl hv
  · intro _ _ _ _ _ _ _ hv; cases hv
  · intro _ _ _ _ _ _ _ _ hv; cases hv
  · intro _ _ nv _ _ _; exact .num nv rfl .sub_refl
  · intro _ _ s _ _ _; exact .str s rfl .sub_refl
  · intro _ _ b _ _ _; exact .bool b rfl .sub_refl
  · intro _ _ _ _ _; exact .nothing rfl .sub_refl
  · intro _ _ ps body rt hbody _ htv hΓ _
    subst htv; subst hΓ
    exact .lam ps rt body rfl hbody .sub_refl
  · intro _ _ sig bodies idx tyArgs ar ps rt resTy hl hi hw hn ha hbs _ htv hΓ _
    subst htv; subst hΓ
    exact .recLam sig bodies idx tyArgs ar ps rt resTy rfl hl hi hw hn ha hbs .sub_refl
  · intros; contradiction
  · intro _ _ selfTy ps body retTy hwS hwP hb _ htv hΓ _
    subst htv; subst hΓ
    exact .methVal selfTy ps retTy body rfl hwS hwP hb .sub_refl
  · intro _ _ body bodyTy hp hb _ htv hΓ _
    subst htv; subst hΓ
    exact .tyLam body bodyTy rfl hp hb .sub_refl
  · intros; contradiction
  · intro _ _ body e hwf he _ htv hΓ hv
    subst htv; subst hΓ
    simp [isVal] at hv
    exact .fold body e rfl hv hwf he .sub_refl
  · intros; contradiction
  · intro _ _ alloc es ts hargs _ htv hΓ hv
    subst htv; subst hΓ
    cases alloc with
    | none => simp [isVal] at hv
    | some id =>
      simp [isVal] at hv
      exact .tuple id es ts rfl hv hargs .sub_refl
  · intros; contradiction
  · intro _ _ alloc fs fts hd hfs _ htv hΓ hv
    subst htv; subst hΓ
    cases alloc with
    | none => simp [isVal] at hv
    | some id =>
      simp [isVal] at hv
      exact .record id fs fts rfl hv hd hfs .sub_refl
  · intros; contradiction
  · intro _ _ adtId varIdx tyArgs alloc args adt vdecl hadt hvar hl hw hn ha _ htv hΓ hv
    subst htv; subst hΓ
    cases alloc with
    | none => simp [isVal] at hv
    | some id =>
      simp [isVal] at hv
      exact .adtCtor adtId varIdx tyArgs id args adt vdecl rfl hv hadt hvar hl hw hn ha .sub_refl
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intro _ _ _ _ _ _ hsub ih htv hΓ hv
    exact (ih htv hΓ hv).sub hsub
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

theorem applyForallArgs_wrapForall_shape :
    ∀ {tyArgs : List Ty} {ar : Nat} {ps : List Ty} {rt resTy : Ty},
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some resTy →
      (tyArgs.length = ar ∧ ∃ ps' rt', resTy = .arrow ps' rt') ∨
      (tyArgs.length < ar ∧ ∃ b', resTy = .forall_ b')
  | [], 0, ps, rt, _, h => by
    simp [wrapForall, applyForallArgs] at h
    subst h
    exact Or.inl ⟨rfl, ps, rt, rfl⟩
  | [], k + 1, ps, rt, _, h => by
    simp [wrapForall, applyForallArgs] at h
    subst h
    exact Or.inr ⟨Nat.zero_lt_succ _, _, rfl⟩
  | _ :: _, 0, _, _, _, h => by
    simp [wrapForall, applyForallArgs] at h
  | a :: as_, k + 1, ps, rt, _, h => by
    simp only [wrapForall, applyForallArgs] at h
    have hwrap : substTy0 a (wrapForall k (.arrow ps rt)) =
        wrapForall k (.arrow
          (substTyListMap (liftTySubst k (substTyEnv0 a)) ps)
          (substTy (liftTySubst k (substTyEnv0 a)) rt)) := by
      change substTy (substTyEnv0 a) (wrapForall k (.arrow ps rt)) = _
      rw [substTy_wrapForall]
      rfl
    rw [hwrap] at h
    rcases applyForallArgs_wrapForall_shape h with ⟨hl, hex⟩ | ⟨hlt, hex⟩
    · exact Or.inl ⟨congrArg (· + 1) hl, hex⟩
    · exact Or.inr ⟨Nat.succ_lt_succ hlt, hex⟩

theorem applyForallArgs_append_singleton :
    ∀ {ts : List Ty} {u b' : Ty} (argTy : Ty),
      applyForallArgs ts u = some (.forall_ b') →
      applyForallArgs (ts ++ [argTy]) u = some (substTy0 argTy b')
  | [], .forall_ _, _, _, h => by
    simp [applyForallArgs] at h
    subst h
    rfl
  | _ :: _, .forall_ _, _, argTy, h => by
    simp only [applyForallArgs, List.cons_append] at h ⊢
    exact applyForallArgs_append_singleton argTy h
  | _ :: _, .num, _, _, h | _ :: _, .str, _, _, h | _ :: _, .bool, _, _, h
  | _ :: _, .nothing, _, _, h | _ :: _, .top, _, _, h | _ :: _, .bot, _, _, h
  | _ :: _, .tvar _, _, _, h | _ :: _, .arrow _ _, _, _, h | _ :: _, .meth _ _ _, _, _, h
  | _ :: _, .mu _, _, _, h | _ :: _, .tuple _, _, _, h | _ :: _, .record _, _, _, h
  | _ :: _, .data _ _, _, _, h | _ :: _, .union _ _, _, _, h => by
    simp [applyForallArgs] at h

theorem canonical_num {Δ : Adts} {D : Defs} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v .num) :
    ∃ nv, v = .lit (.num nv) := by
  cases val_typing_inv hv ht with
  | num nv heq _ => exact ⟨nv, heq⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_str {Δ : Adts} {D : Defs} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v .str) :
    ∃ s, v = .lit (.str s) := by
  cases val_typing_inv hv ht with
  | str s heq _ => exact ⟨s, heq⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_bool {Δ : Adts} {D : Defs} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v .bool) :
    ∃ b, v = .lit (.bool b) := by
  cases val_typing_inv hv ht with
  | bool b heq _ => exact ⟨b, heq⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_nothing {Δ : Adts} {D : Defs} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v .nothing) :
    v = .lit .nothing := by
  cases val_typing_inv hv ht with
  | nothing heq _ => exact heq
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_arrow {Δ : Adts} {D : Defs} {v : Expr} {paramTys : List Ty} {retTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.arrow paramTys retTy)) :
    (∃ ps rt body,
      v = .lam ps body ∧
      HasType Δ D 0 (ps ++ []) body rt ∧
      List.Forall₂ (fun a b => Sub b a) ps paramTys ∧
      Sub rt retTy ∧
      ps.length = paramTys.length) ∨
    (∃ sig bodies idx tyArgs ar ps rt ps' rt',
      v = .recLam sig bodies idx tyArgs ∧
      sig.length = bodies.length ∧
      sig[idx]? = some (ar, ps, rt) ∧
      tyArgs.length = ar ∧
      WfTyList Δ 0 tyArgs = true ∧
      noSurfaceMethList tyArgs = true ∧
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some (.arrow ps' rt') ∧
      HasTypeBodies Δ D 0 (sigRecTys sig ++ []) sig bodies ∧
      List.Forall₂ (fun a b => Sub b a) ps' paramTys ∧
      Sub rt' retTy ∧
      ps'.length = paramTys.length) := by
  cases val_typing_inv hv ht with
  | lam ps rt body heq hb hs =>
    obtain ⟨hps, hrt, hlen⟩ := sub_arrow_inv hs
    exact Or.inl ⟨ps, rt, body, heq, hb, hps, hrt, hlen⟩
  | recLam sig bodies idx tyArgs ar ps rt resTy heq hl hi hw hn ha hbs hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨har, ps', rt', rfl⟩ | ⟨_, _, rfl⟩
    · obtain ⟨hps, hrt, hlen⟩ := sub_arrow_inv hs
      exact Or.inr ⟨sig, bodies, idx, tyArgs, ar, ps, rt, ps', rt', heq, hl, hi, har, hw, hn, ha, hbs, hps, hrt, hlen⟩
    · cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_meth {Δ : Adts} {D : Defs} {v : Expr} {s2 : Ty} {ps2 : List Ty} {r2 : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.meth s2 ps2 r2)) :
    ∃ selfTy ps retTy body,
      v = .methVal selfTy ps body ∧
      HasType Δ D 0 (ps ++ [selfTy] ++ []) body retTy ∧
      Sub s2 selfTy ∧
      List.Forall₂ (fun a b => Sub b a) ps ps2 ∧
      Sub retTy r2 ∧
      ps.length = ps2.length := by
  cases val_typing_inv hv ht with
  | methVal selfTy ps retTy body heq _ _ hb hs =>
    obtain ⟨hsSelf, hps, hrt, hlen⟩ := sub_meth_inv hs
    exact ⟨selfTy, ps, retTy, body, heq, hb, hsSelf, hps, hrt, hlen⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_forall {Δ : Adts} {D : Defs} {v : Expr} {targetBody : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.forall_ targetBody)) :
    (∃ body bodyTy,
      v = .tyLam body ∧
      isPolySafe body = true ∧
      HasType Δ D 1 [] body bodyTy ∧
      Sub bodyTy targetBody) ∨
    (∃ sig bodies idx tyArgs ar ps rt b',
      v = .recLam sig bodies idx tyArgs ∧
      sig.length = bodies.length ∧
      sig[idx]? = some (ar, ps, rt) ∧
      tyArgs.length < ar ∧
      WfTyList Δ 0 tyArgs = true ∧
      noSurfaceMethList tyArgs = true ∧
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some (.forall_ b') ∧
      HasTypeBodies Δ D 0 (sigRecTys sig ++ []) sig bodies ∧
      Sub b' targetBody) := by
  cases val_typing_inv hv ht with
  | tyLam body bodyTy heq hp hb hs =>
    exact Or.inl ⟨body, bodyTy, heq, hp, hb, sub_forall_inv hs⟩
  | recLam sig bodies idx tyArgs ar ps rt resTy heq hl hi hw hn ha hbs hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨hlt, b', rfl⟩
    · cases sub_to_subHead hs
    · exact Or.inr ⟨sig, bodies, idx, tyArgs, ar, ps, rt, b', heq, hl, hi, hlt, hw, hn, ha, hbs, sub_forall_inv hs⟩
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_mu {Δ : Adts} {D : Defs} {v : Expr} {muBody : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.mu muBody)) :
    ∃ e0,
      v = .fold (.mu muBody) e0 ∧
      isVal e0 = true ∧
      HasType Δ D 0 [] e0 (substTy0 (.mu muBody) muBody) := by
  cases val_typing_inv hv ht with
  | fold body e0 heq hv0 _ he0 hs =>
    have hbeq := sub_mu_inv hs
    subst hbeq
    exact ⟨e0, heq, hv0, he0⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_tuple {Δ : Adts} {D : Defs} {v : Expr} {targetTs : List Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.tuple targetTs)) :
    ∃ id vs ts,
      v = .tuple (some id) vs ∧
      isValList vs = true ∧
      HasTypeArgs Δ D 0 [] vs ts ∧
      List.Forall₂ Sub ts targetTs ∧
      ts.length = targetTs.length := by
  cases val_typing_inv hv ht with
  | tuple id vs ts heq hvl ha hs =>
    obtain ⟨hts, hlen⟩ := sub_tuple_inv hs
    exact ⟨id, vs, ts, heq, hvl, ha, hts, hlen⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | record _ _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_record {Δ : Adts} {D : Defs} {v : Expr} {targetFts : List (String × Ty)}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.record targetFts)) :
    ∃ id vfs fts,
      v = .record (some id) vfs ∧
      isValFields vfs = true ∧
      distinctStrings (vfs.map Prod.fst) = true ∧
      HasTypeFields Δ D 0 [] vfs fts ∧
      Sub (.record fts) (.record targetFts) := by
  cases val_typing_inv hv ht with
  | record id vfs fts heq hvf hd hf hs =>
    exact ⟨id, vfs, fts, heq, hvf, hd, hf, hs⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | adtCtor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

theorem canonical_data {Δ : Adts} {D : Defs} {v : Expr} {targetId : Nat} {targetArgs : List (Variance × Ty)}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v (.data targetId targetArgs)) :
    ∃ varIdx cTyArgs id vs adt vdecl,
      v = .adtCtor targetId varIdx cTyArgs (some id) vs ∧
      isValList vs = true ∧
      Δ[targetId]? = some adt ∧
      adt.variants[varIdx]? = some vdecl ∧
      cTyArgs.length = adt.variances.length ∧
      HasTypeArgs Δ D 0 [] vs (instantiateVariantFields vdecl cTyArgs) ∧
      List.Forall₂ DataArgSub (adt.variances.zip cTyArgs) targetArgs := by
  cases val_typing_inv hv ht with
  | adtCtor adtId varIdx cTyArgs id vs adt vdecl heq hvl hadt hvar hl _ _ ha hs =>
    obtain ⟨hid, hdas⟩ := sub_data_inv hs
    subst hid
    exact ⟨varIdx, cTyArgs, id, vs, adt, vdecl, heq, hvl, hadt, hvar, hl, ha, hdas⟩
  | recLam _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ hs =>
    rcases applyForallArgs_wrapForall_shape ha with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sub_to_subHead hs
  | num _ _ hs | str _ _ hs | bool _ _ hs | nothing _ hs | lam _ _ _ _ _ hs
  | methVal _ _ _ _ _ _ _ _ hs | tyLam _ _ _ _ _ hs | fold _ _ _ _ _ _ hs
  | tuple _ _ _ _ _ _ hs | record _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead hs

private def PrimParamAllowed : Ty → Prop
  | .num | .str | .bool | .top | .record [] => True
  | _ => False

private theorem δ_ty_params_allowed (p : Prim) :
    ∀ t ∈ (δ_ty p).1, PrimParamAllowed t := by
  cases p <;> intro t ht <;> simp [δ_ty] at ht <;> rcases ht with rfl | rfl | rfl <;> trivial

private theorem val_to_primArgMatch {Δ : Adts} {D : Defs} {v : Expr} {t : Ty}
    (hv : isVal v = true) (ht : HasType Δ D 0 [] v t) (hall : PrimParamAllowed t) :
    PrimArgMatch v t := by
  cases t with
  | num =>
    obtain ⟨nv, rfl⟩ := canonical_num hv ht
    exact .num nv
  | str =>
    obtain ⟨s, rfl⟩ := canonical_str hv ht
    exact .str s
  | bool =>
    obtain ⟨b, rfl⟩ := canonical_bool hv ht
    exact .bool b
  | top =>
    exact .top hv
  | record fs =>
    cases fs with
    | nil =>
      obtain ⟨id, vfs, _, rfl, hvf, _, _, _⟩ := canonical_record hv ht
      exact .recEmpty hvf
    | cons _ _ => cases hall
  | _ => cases hall

private theorem vals_to_primArgMatches {Δ : Adts} {D : Defs} :
    ∀ {vs : List Expr} {ts : List Ty},
      (∀ v ∈ vs, isVal v = true) →
      HasTypeArgs Δ D 0 [] vs ts →
      (∀ t ∈ ts, PrimParamAllowed t) →
      List.Forall₂ PrimArgMatch vs ts
  | [], [], _, .nil, _ => .nil
  | v :: _, t :: _, hvs, .cons ht hts, hall =>
    .cons
      (val_to_primArgMatch (hvs v List.mem_cons_self) ht (hall t List.mem_cons_self))
      (vals_to_primArgMatches
        (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
        hts
        (fun u hu => hall u (List.mem_cons_of_mem _ hu)))

private theorem primRetMatch_hasType {Δ : Adts} {D : Defs} {v : Expr} {t : Ty}
    (h : PrimRetMatch v t) : HasType Δ D 0 [] v t := by
  cases h with
  | num _ => exact .t_lit_num
  | str _ => exact .t_lit_str
  | bool _ => exact .t_lit_bool
  | nothing => exact .t_lit_nothing

theorem δ_sound {Δ : Adts} {D : Defs} (p : Prim) {vs : List Expr} {paramTys : List Ty} {retTy : Ty}
    (hδ : δ_ty p = (paramTys, retTy))
    (hvs : ∀ v ∈ vs, isVal v = true)
    (hargs : HasTypeArgs Δ D 0 [] vs paramTys) :
    ∃ res, δ_step Δ p vs = some res ∧
      (∀ v', res = .ok v' → isVal v' = true ∧ HasType Δ D 0 [] v' retTy) := by
  have hall0 := δ_ty_params_allowed p
  have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
  have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
  rw [hp1] at hall0
  have hpm : List.Forall₂ PrimArgMatch vs (δ_ty p).1 := by
    rw [hp1]
    exact vals_to_primArgMatches hvs hargs hall0
  obtain ⟨res, hstep, hok⟩ := δ_step_typed Δ p hpm
  refine ⟨res, hstep, ?_⟩
  intro v' hv'
  obtain ⟨hval, hret⟩ := hok v' hv'
  rw [hp2] at hret
  exact ⟨hval, primRetMatch_hasType hret⟩

private theorem isVal_of_isValList_append {e : Expr} {rest : List Expr} :
    ∀ {vs : List Expr}, isValList (vs ++ e :: rest) = true → isVal e = true
  | [], h => by simp [isValList] at h; exact h.1
  | _ :: _, h => by simp [isValList] at h; exact isVal_of_isValList_append h.2

private theorem isVal_of_isValFields_append {k : String} {e : Expr} {rest : List (String × Expr)} :
    ∀ {vfs : List (String × Expr)}, isValFields (vfs ++ (k, e) :: rest) = true → isVal e = true
  | [], h => by simp [isValFields] at h; exact h.1
  | (_, _) :: _, h => by simp [isValFields] at h; exact isVal_of_isValFields_append h.2

private theorem isVal_tuple_imp {optId : Option Nat} {es : List Expr}
    (h : isVal (.tuple optId es) = true) : isValList es = true := by
  cases optId <;> simp [isVal] at h; exact h

private theorem isVal_record_imp {optId : Option Nat} {fs : List (String × Expr)}
    (h : isVal (.record optId fs) = true) : isValFields fs = true := by
  cases optId <;> simp [isVal] at h; exact h

private theorem isVal_adtCtor_imp {a c : Nat} {ts : List Ty} {optId : Option Nat} {es : List Expr}
    (h : isVal (.adtCtor a c ts optId es) = true) : isValList es = true := by
  cases optId <;> simp [isVal] at h; exact h

theorem val_no_step {Δ : Adts} {D : Defs} {alloc alloc' : Nat} {v : Expr} {out : StepOutcome}
    (hv : isVal v = true) (hs : Step Δ D alloc v alloc' out) : False := by
  induction hs with
  | s_fold_step _ ih | s_fold_err _ ih =>
    simp [isVal] at hv
    exact ih hv
  | s_tuple_elem_step _ _ ih | s_tuple_elem_err _ _ ih =>
    exact ih (isVal_of_isValList_append (isVal_tuple_imp hv))
  | s_adtCtor_arg_step _ _ ih | s_adtCtor_arg_err _ _ ih =>
    exact ih (isVal_of_isValList_append (isVal_adtCtor_imp hv))
  | s_record_field_step _ _ ih | s_record_field_err _ _ ih =>
    exact ih (isVal_of_isValFields_append (isVal_record_imp hv))
  | _ => simp [isVal] at hv

private theorem findMuBody_sound {Δ : Adts} {recTy selfTy muTy : Ty} :
    ∀ {mus : List Ty},
      findMuBody Δ recTy selfTy mus = some muTy →
      ∃ b, muTy = .mu b ∧ WfTy Δ 0 (.mu b) = true ∧ Sub (.mu b) selfTy ∧ Sub recTy (substTy0 (.mu b) b)
  | [], h => by simp [findMuBody] at h
  | b :: rest, h => by
    unfold findMuBody at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases h
      exact ⟨b, rfl, hc.1.1, subCheck_sound hc.1.2, subCheck_sound hc.2⟩
    · exact findMuBody_sound h

private theorem bindMethodSelf_typed {Δ : Adts} {D : Defs}
    {recVal : Expr} {selfTy : Ty} {ps : List Ty} {body : Expr} {retTy : Ty}
    (hwfAdts : WfAdts Δ)
    (hbody : HasType Δ D 0 (ps ++ [selfTy] ++ []) body retTy) :
    HasType Δ D 0 [] (bindMethodSelf Δ D recVal selfTy ps body) (.arrow ps retTy) := by
  have substSelf_typed : ∀ {sv : Expr},
      HasType Δ D 0 [] sv selfTy →
      HasType Δ D 0 (ps ++ []) (substSelf Δ sv ps.length body) retTy := by
    intro sv hsv
    have henv : SubstValid Δ D 0 ([selfTy] ++ []) [] (substEnv [sv]) :=
      substValid_env (.cons hsv .nil)
    have hlift := substValid_liftN ps henv
    rw [← List.append_assoc] at hlift
    exact typing_subst hwfAdts hbody hlift
  have fallback_typed : HasType Δ D 0 [] (.lam ps (.raise (.lit (.str "incompatible-self")))) (.arrow ps retTy) :=
    .t_lam (.t_subsumption (.t_raise (.t_subsumption .t_lit_str .sub_top)) .sub_bot)
  unfold bindMethodSelf
  cases hsyn : synthExpr Δ D 0 [] recVal with
  | error _ => exact fallback_typed
  | ok recTy =>
    simp only
    split
    · rename_i hsub
      exact .t_lam (substSelf_typed (.t_subsumption (synthExpr_sound hsyn) (subCheck_sound hsub)))
    · cases hmu : findMuBody Δ recTy selfTy (extractMuBodies selfTy) with
      | none => exact fallback_typed
      | some muTy =>
        obtain ⟨b, rfl, hwfMu, hmuSub, hrecSub⟩ := findMuBody_sound hmu
        have hfold : HasType Δ D 0 [] (.fold (.mu b) recVal) selfTy :=
          .t_subsumption
            (.t_fold hwfMu (.t_subsumption (synthExpr_sound hsyn) hrecSub))
            hmuSub
        exact .t_lam (substSelf_typed hfold)

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α} {y : β},
      List.Forall₂ R xs ys → xs[i]? = some x → ys[i]? = some y → R x y
  | [], [], _, _, _, .nil, hx, _ => by simp at hx
  | _ :: _, _ :: _, 0, _, _, .cons hrel _, hx, hy => by cases hx; cases hy; exact hrel
  | _ :: _, _ :: _, _ + 1, _, _, .cons _ hrest, hx, hy => forall2_getElem? hrest hx hy

private theorem lt_of_getElem?_some :
    ∀ {α : Type} {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → i < xs.length
  | _, [], _, _, h => by simp at h
  | _, _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _, _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (lt_of_getElem?_some (xs := xs) h)

private theorem instantiateVariantFields_sub {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {as1 as2 : List Ty}
    (hwfAdts : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants)
    (hl1 : as1.length = adt.variances.length)
    (hl2 : as2.length = adt.variances.length)
    (hargs : List.Forall₂ DataArgSub (adt.variances.zip as1) (adt.variances.zip as2)) :
    List.Forall₂ Sub (instantiateVariantFields vdecl as1) (instantiateVariantFields vdecl as2) := by
  have hall : ∀ p ∈ vdecl.fields, Sub (substTyList as1 p.2) (substTyList as2 p.2) := by
    intro p hp
    rcases p with ⟨fnm, ft⟩
    have hprop := wfAdts_variant_field_props hwfAdts hadt hvar hp
    exact variance_substTyList_sub hl1.symm hl2.symm hargs hprop.2.2
  unfold instantiateVariantFields
  suffices ∀ fs : List (String × Ty),
      (∀ p ∈ fs, Sub (substTyList as1 p.2) (substTyList as2 p.2)) →
      List.Forall₂ Sub (fs.map (fun (_, ft) => substTyList as1 ft)) (fs.map (fun (_, ft) => substTyList as2 ft)) from
    this vdecl.fields hall
  intro fs hfs
  induction fs with
  | nil => exact .nil
  | cons p rest ih =>
    exact .cons (hfs p List.mem_cons_self) (ih (fun q hq => hfs q (List.mem_cons_of_mem _ hq)))

private theorem wfTyList_append_singleton {Δ : Adts} {tvars : Nat} {a : Ty} (ha : WfTy Δ tvars a = true) :
    ∀ {ts : List Ty}, WfTyList Δ tvars ts = true → WfTyList Δ tvars (ts ++ [a]) = true
  | [], _ => by simp [WfTyList, ha]
  | _ :: _, h => by simp [WfTyList] at h ⊢; exact ⟨h.1, wfTyList_append_singleton ha h.2⟩

private theorem noSurfaceMethList_append_singleton {a : Ty} (ha : noSurfaceMeth a = true) :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMethList (ts ++ [a]) = true
  | [], _ => by simp [noSurfaceMethList, ha]
  | _ :: _, h => by simp [noSurfaceMethList] at h ⊢; exact ⟨h.1, noSurfaceMethList_append_singleton ha h.2⟩

private theorem isVal_fold {muTy : Ty} {e : Expr} (h : isVal e = true) :
    isVal (.fold muTy e) = true := h

private theorem isVal_tuple_some {id : Nat} {vs : List Expr} (h : ∀ x ∈ vs, isVal x = true) :
    isVal (.tuple (some id) vs) = true := forall_to_isValList h

private theorem isVal_record_some {id : Nat} {vfs : List (String × Expr)}
    (h : ∀ p ∈ vfs, isVal p.2 = true) :
    isVal (.record (some id) vfs) = true := forall_to_isValFields h

private theorem isVal_adtCtor_some {a c : Nat} {ts : List Ty} {id : Nat} {vs : List Expr}
    (h : ∀ v ∈ vs, isVal v = true) :
    isVal (.adtCtor a c ts (some id) vs) = true := forall_to_isValList h

private theorem isVal_of_lookupFieldExpr {k : String} {fv : Expr} :
    ∀ {vfs : List (String × Expr)},
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      isVal fv = true
  | [], _, hlk => by simp [lookupFieldExpr] at hlk
  | (fk, fval) :: rest, hvfs, hlk => by
    simp only [lookupFieldExpr] at hlk
    split at hlk
    · cases hlk; exact hvfs (fk, fv) List.mem_cons_self
    · exact isVal_of_lookupFieldExpr (fun q hq => hvfs q (List.mem_cons_of_mem _ hq)) hlk

theorem preservation {Δ : Adts} {D : Defs} {alloc alloc' : Nat} {e e' : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfDefs : WfDefs Δ D)
    (ht : HasType Δ D 0 [] e T)
    (hstep : Step Δ D alloc e alloc' (.step e')) :
    HasType Δ D 0 [] e' T := by
  have hmain := HasType.rec
    (motive_1 := fun tvars Γ e T _ =>
      tvars = 0 → Γ = [] → ∀ alloc alloc' e', Step Δ D alloc e alloc' (.step e') → HasType Δ D 0 [] e' T)
    (motive_2 := fun tvars Γ args paramTys _ =>
      tvars = 0 → Γ = [] → ∀ alloc alloc' vs e e' rest,
        args = vs ++ e :: rest →
        (∀ v ∈ vs, isVal v = true) →
        Step Δ D alloc e alloc' (.step e') →
        HasTypeArgs Δ D 0 [] (vs ++ e' :: rest) paramTys)
    (motive_3 := fun tvars Γ fs fts _ =>
      tvars = 0 → Γ = [] → ∀ alloc alloc' vfs k e e' rest,
        fs = vfs ++ (k, e) :: rest →
        (∀ p ∈ vfs, isVal p.2 = true) →
        Step Δ D alloc e alloc' (.step e') →
        HasTypeFields Δ D 0 [] (vfs ++ (k, e') :: rest) fts)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact hmain rfl rfl alloc alloc' e' hstep
  · intro _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ d hd _ _ _ _ _ _ hs
    cases hs with
    | s_gvar hd' =>
      rw [hd] at hd'; cases hd'
      exact (hwfDefs d (List.mem_of_getElem? hd)).2.2.2
  · intro _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ sig bodies body _ hlen hbodies hbody _ _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_letrec =>
      exact typing_substList hwfAdts (mkRecLams_typed hlen hbodies) hbody
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ e bodyTy argTy he hwfA hnmA ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_tyApp_step hse =>
      exact .t_tyApp (ihe rfl rfl _ _ _ hse) hwfA hnmA
    | s_tyApp_tyLam =>
      rcases canonical_forall rfl he with
        ⟨body, bodyTy0, heq, _, hb0, hsubB⟩ | ⟨_, _, _, _, _, _, _, _, heq, _⟩
      · cases heq
        exact .t_subsumption
          (typing_substTy0 hwfAdts hb0 hwfA hnmA)
          (sub_substTy0 argTy hsubB)
      · cases heq
    | s_tyApp_recLam hsig _ =>
      rcases canonical_forall rfl he with
        ⟨_, _, heq, _⟩ |
        ⟨sig', bodies', idx', tyArgs', ar', ps', rt', b', heq, hlen', hsig', _, hwfTs, hnmTs, happ', hbs', hsubB⟩
      · cases heq
      · cases heq
        rw [hsig] at hsig'; cases hsig'
        have happNext := applyForallArgs_append_singleton argTy happ'
        exact .t_subsumption
          (.t_recLam hlen' hsig (wfTyList_append_singleton hwfA hwfTs) (noSurfaceMethList_append_singleton hnmA hnmTs) happNext hbs')
          (sub_substTy0 argTy hsubB)
  · intro _ _ body e hwf _ ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_fold_step hse => exact .t_fold hwf (ihe rfl rfl _ _ _ hse)
  · intro _ _ body e he ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_unfold_step hse => exact .t_unfold (ihe rfl rfl _ _ _ hse)
    | s_unfold_val hv =>
      obtain ⟨e0, heq, _, he0⟩ := canonical_mu (isVal_fold hv) he
      cases heq
      exact he0
  · intro _ _ _ es _ hargs ihArgs htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_tuple_elem_step hvs hse =>
      exact .t_tuple (ihArgs rfl rfl _ _ _ _ _ _ rfl hvs hse)
    | s_tuple_alloc _ =>
      exact .t_tuple hargs
  · intro _ _ e idx ts t he hget ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_tupleGet_step hse =>
      exact .t_tupleGet (ihe rfl rfl _ _ _ hse) hget
    | s_tupleGet_val hvs hvget =>
      obtain ⟨_, vs0, ts0, heq, _, ha0, hsubTs, hlenTs⟩ := canonical_tuple (isVal_tuple_some hvs) he
      cases heq
      have hidxLt0 : idx < ts0.length := hlenTs ▸ lt_of_getElem?_some hget
      have ht0 : ts0[idx]? = some ts0[idx] := List.getElem?_eq_getElem hidxLt0
      have hvt0 := hasTypeArgs_get? ha0 hvget ht0
      have hsubElem := forall2_getElem? hsubTs ht0 hget
      exact .t_subsumption hvt0 hsubElem
  · intro _ _ _ fs _ hdist hfs ihFs htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_record_field_step hvfs hse =>
      have hfs' := ihFs rfl rfl _ _ _ _ _ _ _ rfl hvfs hse
      exact .t_record (by simpa using hdist) hfs'
    | s_record_alloc _ =>
      exact .t_record hdist hfs
  · intro _ _ e k fts t he hlk hnm ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_getField_step hse =>
      exact .t_getField (ihe rfl rfl _ _ _ hse) hlk hnm
    | s_getField_meth hvfs hlkExpr =>
      obtain ⟨_, vfs0, fts0, heq, _, _, hfs0, hsubRec⟩ := canonical_record (isVal_record_some hvfs) he
      cases heq
      rcases sub_record_inv hsubRec k t hlk with ⟨t0, hlk0, hkeep | ⟨selfTy2, ps2, r2, hmeth2, _, harr2⟩⟩
      · obtain ⟨fv0, hlkE0, hfv0⟩ := hasTypeFields_lookup hfs0 hlk0
        rw [hlkExpr] at hlkE0; cases hlkE0
        cases val_typing_inv rfl hfv0 with
        | methVal s1 ps1 r1 body1 heqM _ _ hb1 hsM =>
          cases heqM
          have htop : Sub .top t := sub_meth_noSurfaceMeth (sub_trans hsM hkeep) hnm
          exact .t_subsumption (bindMethodSelf_typed hwfAdts hb1) (sub_trans .sub_top htop)
        | num _ hc _ | str _ hc _ | bool _ hc _ | nothing hc _ | lam _ _ _ hc _ _
        | recLam _ _ _ _ _ _ _ _ hc _ _ _ _ _ _ _ | tyLam _ _ hc _ _ _ | fold _ _ hc _ _ _ _
        | tuple _ _ _ hc _ _ _ | record _ _ _ hc _ _ _ _ | adtCtor _ _ _ _ _ _ _ hc _ _ _ _ _ _ _ _ =>
          cases hc
      · obtain ⟨fv0, hlkE0, hfv0⟩ := hasTypeFields_lookup hfs0 hlk0
        rw [hlkExpr] at hlkE0; cases hlkE0
        obtain ⟨selfTy1, ps1, retTy1, body1, heqM, hb1, _, hpsSub, hrtSub, _⟩ :=
          canonical_meth rfl (.t_subsumption hfv0 hmeth2)
        cases heqM
        exact .t_subsumption (bindMethodSelf_typed hwfAdts hb1)
          (sub_trans (.sub_arrow (forall2_to_subContraList hpsSub) hrtSub) harr2)
    | s_getField_val hvfs hlkExpr hnotMeth =>
      obtain ⟨_, vfs0, fts0, heq, _, _, hfs0, hsubRec⟩ := canonical_record (isVal_record_some hvfs) he
      cases heq
      rcases sub_record_inv hsubRec k t hlk with ⟨t0, hlk0, hkeep | ⟨selfTy2, ps2, r2, hmeth2, _, _⟩⟩
      · obtain ⟨fv0, hlkE0, hfv0⟩ := hasTypeFields_lookup hfs0 hlk0
        rw [hlkExpr] at hlkE0; cases hlkE0
        exact .t_subsumption hfv0 hkeep
      · obtain ⟨fv0, hlkE0, hfv0⟩ := hasTypeFields_lookup hfs0 hlk0
        rw [hlkExpr] at hlkE0; cases hlkE0
        obtain ⟨s1, ps1, _, b1, heqM, _⟩ :=
          canonical_meth (isVal_of_lookupFieldExpr hvfs hlkExpr) (.t_subsumption hfv0 hmeth2)
        exact False.elim (hnotMeth s1 ps1 b1 heqM)
  · intro _ _ _ _ _ _ _ _ _ hadt hvar hlen hwfA hnmA hargs ihArgs htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_adtCtor_arg_step hvs hse =>
      exact .t_adtCtor hadt hvar hlen hwfA hnmA (ihArgs rfl rfl _ _ _ _ _ _ rfl hvs hse)
    | s_adtCtor_alloc _ =>
      exact .t_adtCtor hadt hvar hlen hwfA hnmA hargs
  · intro _ _ adtId tyArgs retTy scrut branches adt hadt hlen hwfA hnmA hwfR hscrut hbrs hcov ihScrut _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_cases_step hss =>
      exact .t_cases_exhaustive hadt hlen hwfA hnmA hwfR (ihScrut rfl rfl _ _ _ hss) hbrs hcov
    | s_cases_match hvs hfind =>
      obtain ⟨varIdx0, cTyArgs, _, vs0, adt0, vdecl0, heq, _, hadt0, hvar0, hlenC, ha0, hdas⟩ :=
        canonical_data (isVal_adtCtor_some hvs) hscrut
      cases heq
      rw [hadt] at hadt0; cases hadt0
      obtain ⟨vdecl1, hvar1, hbody⟩ := hasTypeBranches_find hbrs hfind
      rw [hvar0] at hvar1; cases hvar1
      have hfSub := instantiateVariantFields_sub hwfAdts (List.mem_of_getElem? hadt)
        (List.mem_of_getElem? hvar0) hlenC hlen hdas
      exact typing_substList hwfAdts (hasTypeArgs_sub_cov ha0 hfSub) hbody
  · intro _ _ adtId tyArgs retTy scrut branches elseE adt hadt hlen hwfA hnmA hwfR hscrut hbrs helse ihScrut _ _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_cases_step hss =>
      exact .t_cases_else hadt hlen hwfA hnmA hwfR (ihScrut rfl rfl _ _ _ hss) hbrs helse
    | s_cases_match hvs hfind =>
      obtain ⟨varIdx0, cTyArgs, _, vs0, adt0, vdecl0, heq, _, hadt0, hvar0, hlenC, ha0, hdas⟩ :=
        canonical_data (isVal_adtCtor_some hvs) hscrut
      cases heq
      rw [hadt] at hadt0; cases hadt0
      obtain ⟨vdecl1, hvar1, hbody⟩ := hasTypeBranches_find hbrs hfind
      rw [hvar0] at hvar1; cases hvar1
      have hfSub := instantiateVariantFields_sub hwfAdts (List.mem_of_getElem? hadt)
        (List.mem_of_getElem? hvar0) hlenC hlen hdas
      exact typing_substList hwfAdts (hasTypeArgs_sub_cov ha0 hfSub) hbody
    | s_cases_else _ _ =>
      exact helse
  · intro _ _ adtId _ hlt _ ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_isAdt_step hse => exact .t_isAdt hlt (ihe rfl rfl _ _ _ hse)
    | s_isAdt_val _ => exact .t_lit_bool
  · intro _ _ _ _ _ _ hadt hlt _ ihe htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_isVariant_step hse => exact .t_isVariant hadt hlt (ihe rfl rfl _ _ _ hse)
    | s_isVariant_val _ => exact .t_lit_bool
  · intro _ _ fn args paramTys retTy hfn hargs ihFn ihArgs htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_app_fn_step hfs =>
      exact .t_app (ihFn rfl rfl _ _ _ hfs) hargs
    | s_app_arg_step hvfn hvs hes =>
      exact .t_app hfn (ihArgs rfl rfl _ _ _ _ _ _ rfl hvs hes)
    | s_app_lam _ _ =>
      rcases canonical_arrow rfl hfn with
        ⟨ps, rt, body, heq, hbody, hpsSub, hrtSub, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, heq, _⟩
      · cases heq
        exact .t_subsumption (typing_substList hwfAdts (hasTypeArgs_sub_contra hargs hpsSub) hbody) hrtSub
      · cases heq
    | s_app_recLam _ _ hsig hbodyIdx _ _ =>
      rcases canonical_arrow rfl hfn with
        ⟨_, _, _, heq, _⟩ |
        ⟨sig', bodies', idx', tyArgs', ar', ps', rt', psI, rtI, heq, hlen', hsig', hlenTA, hwfTA, hnmTA, happI, hbs', hpsSub, hrtSub, _⟩
      · cases heq
      · cases heq
        rw [hsig] at hsig'; cases hsig'
        have hfbody := hasTypeBodies_get hbs' hsig hbodyIdx
        simp only [Nat.zero_add, List.append_nil] at hfbody
        obtain ⟨psA, rtA, heqArr, hinst⟩ := applyTyArgsExpr_typed hwfAdts hlenTA hwfTA hnmTA happI hfbody
        cases heqArr
        have hvsTyped := hasTypeArgs_sub_contra hargs hpsSub
        have hrecTyped := mkRecLams_typed hlen' hbs'
        have hallArgs := hasTypeArgs_append hvsTyped hrecTyped
        rw [← List.append_nil (psI ++ sigRecTys _)] at hinst
        exact .t_subsumption (typing_substList hwfAdts hallArgs hinst) hrtSub
  · intro _ _ p args paramTys retTy hδ hargs ihArgs htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_prim_arg_step hvs hes =>
      exact .t_primApp hδ (ihArgs rfl rfl _ _ _ _ _ _ rfl hvs hes)
    | s_prim_ok hvs hok =>
      obtain ⟨res, hres, hvalid⟩ := δ_sound p hδ hvs hargs
      rw [hok] at hres; cases hres
      exact (hvalid _ rfl).2
  · intro _ _ ty val body _ hval hbody ihVal _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_let_step hvs => exact .t_let (ihVal rfl rfl _ _ _ hvs) hbody
    | s_let_val _ =>
      exact typing_substList hwfAdts (.cons hval .nil) hbody
  · intro _ _ cond tBr eBr _ _ htBr heBr ihCond _ _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_if_step hcs => exact .t_if (ihCond rfl rfl _ _ _ hcs) htBr heBr
    | s_if_true => exact htBr
    | s_if_false => exact heBr
  · intro _ _ _ e2 _ _ _ he2 ih1 _ htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_seq_step hs1 => exact .t_seq (ih1 rfl rfl _ _ _ hs1) he2
    | s_seq_val _ => exact he2
  · intro _ _ _ _ _ he hsub ih htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_sub_step hse => exact .t_sub (ih rfl rfl _ _ _ hse) hsub
    | s_sub_val _ => exact .t_subsumption he hsub
  · intro _ _ _ _ ih htv hΓ _ _ _ hs
    subst htv; subst hΓ
    cases hs with
    | s_raise_step hse => exact .t_raise (ih rfl rfl _ _ _ hse)
  · intro _ _ _ _ _ _ hsub ih htv hΓ a1 a2 e' hs
    exact .t_subsumption (ih htv hΓ a1 a2 e' hs) hsub
  · intro _ _ _ _ _ _ vs _ _ _ heq _ _
    cases vs <;> simp at heq
  · intro _ _ _ _ _ _ he0 hes ihe0 ihes htv hΓ _ _ vs e e' rest heq hvs hes_step
    subst htv; subst hΓ
    cases vs with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      exact .cons (ihe0 rfl rfl _ _ _ hes_step) hes
    | cons _ vs' =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      exact .cons he0 (ihes rfl rfl _ _ vs' e e' rest heq' (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hes_step)
  · intro _ _ _ _ _ _ vfs _ _ _ _ heq _ _
    cases vfs <;> simp at heq
  · intro _ _ _ _ _ _ _ he0 hfs ihe0 ihfs htv hΓ _ _ vfs fk e e' rest heq hvfs hes_step
    subst htv; subst hΓ
    cases vfs with
    | nil =>
      simp at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact .cons (ihe0 rfl rfl _ _ _ hes_step) hfs
    | cons _ vfs' =>
      simp at heq
      obtain ⟨rfl, heq'⟩ := heq
      exact .cons he0 (ihfs rfl rfl _ _ vfs' fk e e' rest heq' (fun p hp => hvfs p (List.mem_cons_of_mem _ hp)) hes_step)
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

private theorem branchesCoverAll_find {numVars : Nat} {branches : List (Nat × Expr)} {varIdx : Nat}
    (hcov : branchesCoverAll numVars branches = true)
    (hlt : varIdx < numVars) :
    ∃ body, findCasesBranch branches varIdx = some body := by
  have hmem : varIdx ∈ List.range numVars := List.mem_range.mpr hlt
  have hany : branches.any (fun b => b.1 == varIdx) = true :=
    List.all_eq_true.mp hcov varIdx hmem
  clear hcov hlt hmem
  induction branches with
  | nil => simp at hany
  | cons p rest ih =>
    rcases p with ⟨bIdx, bBody⟩
    simp only [findCasesBranch]
    by_cases heq : (bIdx == varIdx) = true
    · simp [heq]
    · simp only [List.any_cons, heq, Bool.false_or] at hany
      simp only [heq]
      exact ih hany

theorem progress {Δ : Adts} {D : Defs} {e : Expr} {T : Ty} (alloc : Nat)
    (hwfAdts : WfAdts Δ) (hwfDefs : WfDefs Δ D)
    (ht : HasType Δ D 0 [] e T) :
    isVal e = true ∨ ∃ alloc' out, Step Δ D alloc e alloc' out := by
  have _ := hwfAdts
  have _ := hwfDefs
  have hmain := HasType.rec
    (motive_1 := fun tvars Γ e _ _ =>
      tvars = 0 → Γ = [] → isVal e = true ∨ ∃ alloc' out, Step Δ D alloc e alloc' out)
    (motive_2 := fun tvars Γ args _ _ =>
      tvars = 0 → Γ = [] →
        (∀ v ∈ args, isVal v = true) ∨
        ∃ alloc' vs e rest out, args = vs ++ e :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D alloc e alloc' out)
    (motive_3 := fun tvars Γ fs _ _ =>
      tvars = 0 → Γ = [] →
        (∀ p ∈ fs, isVal p.2 = true) ∨
        ∃ alloc' vfs k e rest out, fs = vfs ++ (k, e) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D alloc e alloc' out)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact hmain rfl rfl
  · intro _ _ _ _ hi _ hΓ; subst hΓ; simp at hi
  · intro _ _ _ d hd _ _ _; exact Or.inr ⟨alloc, .step d.body, .s_gvar hd⟩
  · intro _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ _ sig bodies body _ _ _ _ _ _ _ _
    exact Or.inr ⟨alloc, .step (substList Δ (mkRecLams sig bodies) body), .s_letrec⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ _ e _ argTy he _ _ ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · rcases canonical_forall hve he with
        ⟨body, _, rfl, _⟩ | ⟨sig, bodies, idx, tyArgs, ar, ps, rt, _, rfl, _, hsig, hlt, _⟩
      · exact Or.inr ⟨alloc, .step (substTyExpr0 argTy body), .s_tyApp_tyLam⟩
      · exact Or.inr ⟨alloc, .step (.recLam sig bodies idx (tyArgs ++ [argTy])), .s_tyApp_recLam hsig hlt⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.tyApp e' argTy), .s_tyApp_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_tyApp_err hsE⟩
  · intro _ _ body e _ _ ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · exact Or.inl hve
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.fold (.mu body) e'), .s_fold_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_fold_err hsE⟩
  · intro _ _ _ e he ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · obtain ⟨e0, rfl, hv0, _⟩ := canonical_mu hve he
      exact Or.inr ⟨alloc, .step e0, .s_unfold_val hv0⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.unfold e'), .s_unfold_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_unfold_err hsE⟩
  · intro _ _ optId es _ _ ihArgs htv hΓ
    subst htv; subst hΓ
    rcases ihArgs rfl rfl with hvEs | ⟨alloc', vs, e0, rest, outE, rfl, hvs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨alloc + 1, .step (.tuple (some alloc) es), .s_tuple_alloc hvEs⟩
      | some _ => exact Or.inl (forall_to_isValList hvEs)
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.tuple optId (vs ++ e' :: rest)), .s_tuple_elem_step hvs hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_tuple_elem_err hvs hsE⟩
  · intro _ _ e idx _ _ he hget ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · obtain ⟨id, vs0, ts0, rfl, hvl, ha0, _, hlenTs⟩ := canonical_tuple hve he
      have hlenV : vs0.length = ts0.length := hasTypeArgs_length ha0
      have hidxV : idx < vs0.length := hlenV ▸ hlenTs ▸ lt_of_getElem?_some hget
      exact Or.inr ⟨alloc, .step vs0[idx], .s_tupleGet_val (isValList_to_forall hvl) (List.getElem?_eq_getElem hidxV)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.tupleGet e' idx), .s_tupleGet_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_tupleGet_err hsE⟩
  · intro _ _ optId fs _ _ _ ihFs htv hΓ
    subst htv; subst hΓ
    rcases ihFs rfl rfl with hvFs | ⟨alloc', vfs, fk, e0, rest, outE, rfl, hvfs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨alloc + 1, .step (.record (some alloc) fs), .s_record_alloc hvFs⟩
      | some _ => exact Or.inl (forall_to_isValFields hvFs)
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.record optId (vfs ++ (fk, e') :: rest)), .s_record_field_step hvfs hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_record_field_err hvfs hsE⟩
  · intro _ _ e k _ _ he hlk _ ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · obtain ⟨id, vfs0, fts0, rfl, hvf, _, hfs0, hsubRec⟩ := canonical_record hve he
      have hvfs := isValFields_to_forall hvf
      obtain ⟨t0, hlk0, _⟩ := sub_record_inv hsubRec k _ hlk
      obtain ⟨fv0, hlkE0, _⟩ := hasTypeFields_lookup hfs0 hlk0
      cases fv0 with
      | methVal selfTy ps body =>
        exact Or.inr ⟨alloc, .step (bindMethodSelf Δ D (.record (some id) vfs0) selfTy ps body), .s_getField_meth hvfs hlkE0⟩
      | _ =>
        exact Or.inr ⟨alloc, .step _, .s_getField_val hvfs hlkE0 (fun _ _ _ hc => by cases hc)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.getField e' k), .s_getField_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_getField_err hsE⟩
  · intro _ _ adtId varIdx tyArgs optId args _ _ _ _ _ _ _ _ ihArgs htv hΓ
    subst htv; subst hΓ
    rcases ihArgs rfl rfl with hvArgs | ⟨alloc', vs, e0, rest, outE, rfl, hvs, hsE⟩
    · cases optId with
      | none =>
        exact Or.inr ⟨alloc + 1, .step (.adtCtor adtId varIdx tyArgs (some alloc) args), .s_adtCtor_alloc hvArgs⟩
      | some _ => exact Or.inl (forall_to_isValList hvArgs)
    · cases outE with
      | step e' =>
        exact Or.inr ⟨alloc', .step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)), .s_adtCtor_arg_step hvs hsE⟩
      | err err =>
        exact Or.inr ⟨alloc', .err err, .s_adtCtor_arg_err hvs hsE⟩
  · intro _ _ adtId tyArgs retTy scrut branches adt hadt _ _ _ _ hscrut _ hcov ihScrut _ htv hΓ
    subst htv; subst hΓ
    rcases ihScrut rfl rfl with hvS | ⟨alloc', outS, hsS⟩
    · obtain ⟨varIdx, cTyArgs, id, vs0, adt0, _, rfl, hvl, hadt0, hvar0, _⟩ := canonical_data hvS hscrut
      rw [hadt] at hadt0; cases hadt0
      obtain ⟨body, hfind⟩ := branchesCoverAll_find hcov (lt_of_getElem?_some hvar0)
      exact Or.inr ⟨alloc, .step (substList Δ vs0 body), .s_cases_match (isValList_to_forall hvl) hfind⟩
    · cases outS with
      | step scrut' =>
        exact Or.inr ⟨alloc', .step (.cases_ adtId tyArgs retTy scrut' branches none), .s_cases_step hsS⟩
      | err err =>
        exact Or.inr ⟨alloc', .err err, .s_cases_err hsS⟩
  · intro _ _ adtId tyArgs retTy scrut branches elseE _ _ _ _ _ _ hscrut _ _ ihScrut _ _ htv hΓ
    subst htv; subst hΓ
    rcases ihScrut rfl rfl with hvS | ⟨alloc', outS, hsS⟩
    · obtain ⟨varIdx, cTyArgs, id, vs0, _, _, rfl, hvl, _⟩ := canonical_data hvS hscrut
      have hvs := isValList_to_forall hvl
      cases hfind : findCasesBranch branches varIdx with
      | some body =>
        exact Or.inr ⟨alloc, .step (substList Δ vs0 body), .s_cases_match hvs hfind⟩
      | none =>
        exact Or.inr ⟨alloc, .step elseE, .s_cases_else hvs hfind⟩
    · cases outS with
      | step scrut' =>
        exact Or.inr ⟨alloc', .step (.cases_ adtId tyArgs retTy scrut' branches (some elseE)), .s_cases_step hsS⟩
      | err err =>
        exact Or.inr ⟨alloc', .err err, .s_cases_err hsS⟩
  · intro _ _ adtId e _ _ ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · exact Or.inr ⟨alloc, .step (.lit (.bool (isAdtMatch adtId e))), .s_isAdt_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.isAdt adtId e'), .s_isAdt_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_isAdt_err hsE⟩
  · intro _ _ adtId varIdx e _ _ _ _ ihe htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', outE, hsE⟩
    · exact Or.inr ⟨alloc, .step (.lit (.bool (isVariantMatch adtId varIdx e))), .s_isVariant_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨alloc', .step (.isVariant adtId varIdx e'), .s_isVariant_step hsE⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_isVariant_err hsE⟩
  · intro _ _ fn args paramTys _ hfn hargs ihFn ihArgs htv hΓ
    subst htv; subst hΓ
    rcases ihFn rfl rfl with hvFn | ⟨alloc', outFn, hsFn⟩
    · rcases ihArgs rfl rfl with hvArgs | ⟨alloc', vs, argE, rest, outArg, rfl, hvs, hsArg⟩
      · have hlenArgs : args.length = paramTys.length := hasTypeArgs_length hargs
        rcases canonical_arrow hvFn hfn with
          ⟨ps, _, body, rfl, _, _, _, hpsLen⟩ |
          ⟨sig, bodies, idx, tyArgs, ar, ps, rt, psI, rtI, rfl, hlenSB, hsigIdx, hlenTA, _, _, happI, _, _, _, hpsILen⟩
        · exact Or.inr ⟨alloc, .step (substList Δ args body), .s_app_lam hvArgs (hlenArgs.trans hpsLen.symm)⟩
        · have hidxLt : idx < bodies.length := hlenSB ▸ lt_of_getElem?_some hsigIdx
          have hpsLenEq : ps.length = psI.length := by
            clear hargs ihFn ihArgs hvArgs hlenArgs hpsILen hlenSB hsigIdx hidxLt
            have hstep : ∀ {k : Nat} {ts ps0 : List Ty} {rt0 : Ty},
                ts.length = k →
                applyForallArgs ts (wrapForall k (.arrow ps0 rt0)) = some (.arrow psI rtI) →
                ps0.length = psI.length := by
              intro k
              induction k with
              | zero =>
                intro ts ps0 rt0 hl ha
                cases ts <;> simp at hl
                simp [wrapForall, applyForallArgs] at ha
                rw [ha.1]
              | succ m ih =>
                intro ts ps0 rt0 hl ha
                cases ts with
                | nil => simp at hl
                | cons a as_ =>
                  simp only [wrapForall, applyForallArgs] at ha
                  have hwrap : substTy0 a (wrapForall m (.arrow ps0 rt0)) =
                      wrapForall m (.arrow
                        (ps0.map (substTy (liftTySubst m (substTyEnv0 a))))
                        (substTy (liftTySubst m (substTyEnv0 a)) rt0)) := by
                    change substTy (substTyEnv0 a) (wrapForall m (.arrow ps0 rt0)) = _
                    rw [substTy_wrapForall]
                    simp [substTy, substTyListMap_eq_map]
                  rw [hwrap] at ha
                  have hl' : as_.length = m := by simp at hl; exact hl
                  have hm := ih hl' ha
                  simpa using hm
            exact hstep hlenTA happI
          exact Or.inr ⟨alloc,
            .step (substList Δ (args ++ mkRecLams sig bodies) (applyTyArgsExpr ar tyArgs bodies[idx])),
            .s_app_recLam hvArgs hlenSB hsigIdx (List.getElem?_eq_getElem hidxLt) hlenTA
              (hlenArgs.trans (hpsILen.symm.trans hpsLenEq.symm))⟩
      · cases outArg with
        | step argE' => exact Or.inr ⟨alloc', .step (.app fn (vs ++ argE' :: rest)), .s_app_arg_step hvFn hvs hsArg⟩
        | err err => exact Or.inr ⟨alloc', .err err, .s_app_arg_err hvFn hvs hsArg⟩
    · cases outFn with
      | step fn' => exact Or.inr ⟨alloc', .step (.app fn' args), .s_app_fn_step hsFn⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_app_fn_err hsFn⟩
  · intro _ _ p args _ _ hδ hargs ihArgs htv hΓ
    subst htv; subst hΓ
    rcases ihArgs rfl rfl with hvArgs | ⟨alloc', vs, argE, rest, outArg, rfl, hvs, hsArg⟩
    · obtain ⟨res, hres, _⟩ := δ_sound p hδ hvArgs hargs
      cases res with
      | ok v' => exact Or.inr ⟨alloc, .step v', .s_prim_ok hvArgs hres⟩
      | error err => exact Or.inr ⟨alloc, .err err, .s_prim_err hvArgs hres⟩
    · cases outArg with
      | step argE' => exact Or.inr ⟨alloc', .step (.primApp p (vs ++ argE' :: rest)), .s_prim_arg_step hvs hsArg⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_prim_arg_err hvs hsArg⟩
  · intro _ _ ty val body _ _ _ ihVal _ htv hΓ
    subst htv; subst hΓ
    rcases ihVal rfl rfl with hvVal | ⟨alloc', outVal, hsVal⟩
    · exact Or.inr ⟨alloc, .step (substList Δ [val] body), .s_let_val hvVal⟩
    · cases outVal with
      | step val' => exact Or.inr ⟨alloc', .step (.let_ ty val' body), .s_let_step hsVal⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_let_err hsVal⟩
  · intro _ _ cond tBr eBr _ hcond _ _ ihCond _ _ htv hΓ
    subst htv; subst hΓ
    rcases ihCond rfl rfl with hvCond | ⟨alloc', outCond, hsCond⟩
    · obtain ⟨b, rfl⟩ := canonical_bool hvCond hcond
      cases b with
      | true => exact Or.inr ⟨alloc, .step tBr, .s_if_true⟩
      | false => exact Or.inr ⟨alloc, .step eBr, .s_if_false⟩
    · cases outCond with
      | step cond' => exact Or.inr ⟨alloc', .step (.if_ cond' tBr eBr), .s_if_step hsCond⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_if_err hsCond⟩
  · intro _ _ _ e2 _ _ _ _ ih1 _ htv hΓ
    subst htv; subst hΓ
    rcases ih1 rfl rfl with hv1 | ⟨alloc', out1, hs1⟩
    · exact Or.inr ⟨alloc, .step e2, .s_seq_val hv1⟩
    · cases out1 with
      | step e1' => exact Or.inr ⟨alloc', .step (.seq e1' e2), .s_seq_step hs1⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_seq_err hs1⟩
  · intro _ _ e _ T _ _ ih htv hΓ
    subst htv; subst hΓ
    rcases ih rfl rfl with hve | ⟨alloc', oute, hse⟩
    · exact Or.inr ⟨alloc, .step e, .s_sub_val hve⟩
    · cases oute with
      | step e' => exact Or.inr ⟨alloc', .step (.sub e' T), .s_sub_step hse⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_sub_err hse⟩
  · intro _ _ e _ ih htv hΓ
    subst htv; subst hΓ
    rcases ih rfl rfl with hve | ⟨alloc', oute, hse⟩
    · exact Or.inr ⟨alloc, .err .userRaise, .s_raise_val hve⟩
    · cases oute with
      | step e' => exact Or.inr ⟨alloc', .step (.raise e'), .s_raise_step hse⟩
      | err err => exact Or.inr ⟨alloc', .err err, .s_raise_err hse⟩
  · intro _ _ _ _ _ _ _ ih htv hΓ
    exact ih htv hΓ
  · intro _ _ _ _
    exact Or.inl (fun _ h => by cases h)
  · intro _ _ e es _ _ _ _ ihe ihes htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', oute, hse⟩
    · rcases ihes rfl rfl with hves | ⟨alloc', vs, argE, rest, outArg, rfl, hvs, hsArg⟩
      · refine Or.inl (fun v hv => ?_)
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hves v h
      · refine Or.inr ⟨alloc', e :: vs, argE, rest, outArg, rfl, ?_, hsArg⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hvs v h
    · exact Or.inr ⟨alloc', [], e, es, oute, rfl, (fun _ h => by cases h), hse⟩
  · intro _ _ _ _
    exact Or.inl (fun _ h => by cases h)
  · intro _ _ k e fs _ _ _ _ ihe ihfs htv hΓ
    subst htv; subst hΓ
    rcases ihe rfl rfl with hve | ⟨alloc', oute, hse⟩
    · rcases ihfs rfl rfl with hvfs | ⟨alloc', vfs, fk, fE, rest, outF, rfl, hvs, hsF⟩
      · refine Or.inl (fun p hp => ?_)
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hve
        | inr h => exact hvfs p h
      · refine Or.inr ⟨alloc', (k, e) :: vfs, fk, fE, rest, outF, rfl, ?_, hsF⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hve
        | inr h => exact hvs p h
    · exact Or.inr ⟨alloc', [], k, e, fs, oute, rfl, (fun _ h => by cases h), hse⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

end StaticPyret
