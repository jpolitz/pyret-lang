import StaticPyretVerify.ElisionSound
import StaticPyretVerify.KripkeWorld

namespace StaticPyretVerify

open StaticPyret

theorem dynSubstList_append_dynLiftN_dynSubstEnv (Δ : Adts) (ws vs : List DynExpr) (e : DynExpr) :
    dynSubstList Δ ws (dynSubst Δ (dynLiftN Δ ws.length (dynSubstEnv vs)) e) =
      dynSubstList Δ (ws ++ vs) e := by
  unfold dynSubstList
  rw [dynSubst_comp]
  refine dynSubst_congr Δ (fun i => ?_) e
  by_cases hi : i < ws.length
  · have hlt : i < ws.length + vs.length := by omega
    simp [dynSubst, dynLiftN, dynSubstEnv, hi, hlt, List.getElem_append_left hi]
  · have hge : ws.length ≤ i := Nat.le_of_not_lt hi
    simp only [dynLiftN, hi, ↓reduceIte]
    rw [dynSubst_dynRename]
    have hShift : (fun k => dynSubstEnv ws (k + ws.length)) = DynExpr.bvar := by
      funext k
      have hk : ¬ (k + ws.length < ws.length) := by omega
      simp [dynSubstEnv, hk]
    rw [hShift, dynSubst_bvar_id]
    by_cases hj : i - ws.length < vs.length
    · have hlt : i < (ws ++ vs).length := by simp; omega
      simp only [dynSubstEnv, hj, hlt, ↓reduceDIte]
      exact (List.getElem_append_right hge).symm
    · have hnl : ¬ (i < (ws ++ vs).length) := by simp; omega
      simp only [dynSubstEnv, hj, hnl, ↓reduceDIte]
      exact congrArg DynExpr.bvar (by simp; omega)

theorem mkDynRecLams_dynSubst (Δ : Adts) (σ : Nat → DynExpr) (arities : List Nat) (bodies : List DynExpr) :
    (mkDynRecLams arities bodies).map (dynSubst Δ σ) =
      mkDynRecLams arities (dynSubstBodies Δ arities arities.length σ bodies) := by
  unfold mkDynRecLams
  rw [List.map_map]
  rfl

theorem mkDynRecLams_dynSubstList (Δ : Adts) (vs : List DynExpr) (arities : List Nat) (bodies : List DynExpr) :
    (mkDynRecLams arities bodies).map (dynSubstList Δ vs) =
      mkDynRecLams arities (dynSubstBodies Δ arities arities.length (dynSubstEnv vs) bodies) :=
  mkDynRecLams_dynSubst Δ (dynSubstEnv vs) arities bodies

inductive DynStepFnPlus (Δ : Adts) (D : DynDefs) :
    DynStore → Nat → DynExpr → DynStore → Nat → DynExpr → Prop where
  | head {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr} :
      isDynVal e0 = false →
      dynStepFn Δ D σ0 a0 e0 = some (σ1, a1, .step e1) →
      DynStepFnStar Δ D σ1 a1 e1 σ2 a2 e2 →
      DynStepFnPlus Δ D σ0 a0 e0 σ2 a2 e2

theorem DynStepFnPlus.toStar {Δ : Adts} {D : DynDefs}
    {σ0 σ2 : DynStore} {a0 a2 : Nat} {e0 e2 : DynExpr}
    (h : DynStepFnPlus Δ D σ0 a0 e0 σ2 a2 e2) :
    DynStepFnStar Δ D σ0 a0 e0 σ2 a2 e2 := by
  cases h with
  | head hnv hstep hrest => exact .head hnv hstep hrest

theorem DynStepFnPlus.single {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (hnv : isDynVal e0 = false)
    (hstep : dynStepFn Δ D σ0 a0 e0 = some (σ1, a1, .step e1)) :
    DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1 :=
  .head hnv hstep (.refl σ1 a1 e1)

theorem DynStepFnStar.single {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (hnv : isDynVal e0 = false)
    (hstep : dynStepFn Δ D σ0 a0 e0 = some (σ1, a1, .step e1)) :
    DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1 :=
  .head hnv hstep (.refl σ1 a1 e1)

theorem DynStepFnPlus.trans_star {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1)
    (h2 : DynStepFnStar Δ D σ1 a1 e1 σ2 a2 e2) :
    DynStepFnPlus Δ D σ0 a0 e0 σ2 a2 e2 := by
  cases h1 with
  | head hnv hstep hrest => exact .head hnv hstep (hrest.trans h2)

theorem DynStepFnStar.trans_plus {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1)
    (h2 : DynStepFnPlus Δ D σ1 a1 e1 σ2 a2 e2) :
    DynStepFnPlus Δ D σ0 a0 e0 σ2 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2).toStar

theorem DynStepFnPlus.trans {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1)
    (h2 : DynStepFnPlus Δ D σ1 a1 e1 σ2 a2 e2) :
    DynStepFnPlus Δ D σ0 a0 e0 σ2 a2 e2 :=
  h1.trans_star h2.toStar

theorem evalDynEqStepCore_mono {Δ : Adts} {D : DynDefs} {σ σ' : DynStore}
    {alloc alloc' sId rId mId : Nat} {vs : List DynExpr} {v' : DynExpr}
    (heq0 : evalDynEqStepCore Δ D σ alloc sId rId mId vs = some (.ok (σ', alloc', v'))) :
    alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
  have closeGoal : ∀ {s1 : DynStore} {a1 : Nat} {u1 : DynExpr},
      alloc ≤ a1 → σ.length ≤ s1.length →
      some (Except.ok (s1, a1, u1) : Except DynErr (DynStore × Nat × DynExpr)) =
        some (.ok (σ', alloc', v')) →
      alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
    intro s1 a1 u1 ha hs heq
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    exact ⟨ha, hs⟩
  have closeIte : ∀ (c : Bool) {s1 s2 : DynStore} {a1 a2 : Nat} {u1 u2 : DynExpr},
      alloc ≤ a1 → σ.length ≤ s1.length →
      alloc ≤ a2 → σ.length ≤ s2.length →
      some (if c then Except.ok (s1, a1, u1) else Except.ok (s2, a2, u2) :
        Except DynErr (DynStore × Nat × DynExpr)) =
        some (.ok (σ', alloc', v')) →
      alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
    intro c s1 s2 a1 a2 u1 u2 ha1 hs1 ha2 hs2 heq
    cases c
    · exact closeGoal ha2 hs2 heq
    · exact closeGoal ha1 hs1 heq
  have closeErr : ∀ {err : DynErr},
      some (Except.error err : Except DynErr (DynStore × Nat × DynExpr)) =
        some (.ok (σ', alloc', v')) →
      alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
    intro err heq
    cases Option.some.inj heq
  unfold evalDynEqStepCore at heq0
  split at heq0
  case h_2 => cases heq0
  case h_1 v1 v2 isNow nkVal tolVal =>
              by_cases hval : (!(isDynVal v1 && isDynVal v2)) = true
              · simp [hval] at heq0
              · simp only [hval, Bool.false_eq_true, ↓reduceIte] at heq0
                cases hnk : exactInt? nkVal with
                | none => simp [hnk] at heq0
                | some nk =>
                  simp only [hnk] at heq0
                  by_cases hdom : (nk < 0 || nk > 3) = true
                  · simp [hdom] at heq0
                  · simp only [hdom, Bool.false_eq_true, ↓reduceIte] at heq0
                    by_cases htol : (nk != 0 && numIsNeg tolVal) = true
                    · simp [htol] at heq0
                    · simp only [htol, Bool.false_eq_true, ↓reduceIte] at heq0
                      by_cases hfn : (isDynFuncVal v1 && isDynFuncVal v2) = true
                      · simp only [hfn, ↓reduceIte] at heq0
                        exact closeGoal (by omega) (by simp) heq0
                      · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at heq0
                        by_cases hmv : (isDynMethVal v1 && isDynMethVal v2) = true
                        · simp only [hmv, ↓reduceIte] at heq0
                          exact closeGoal (by omega) (by simp) heq0
                        · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at heq0
                          split at heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · exact closeErr heq0
                          · exact closeIte _ (by omega) (by simp) (by omega) (by simp) heq0
                          · exact closeIte _ (by omega) (by simp) (by omega) (by simp) heq0
                          · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · split at heq0
                                · exact closeErr heq0
                                · exact closeErr heq0
                                · exact closeGoal (by omega) (by simp) heq0
                                · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · split at heq0
                                · split at heq0
                                  · exact closeGoal (by omega) (by simp) heq0
                                  · exact closeGoal (by omega) (by simp) heq0
                                · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · split at heq0
                                · exact closeGoal (by omega) (by simp) heq0
                                · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · split at heq0
                                · exact closeGoal (by omega) (by simp) heq0
                                · exact closeGoal (by omega) (by simp) heq0
                          · split at heq0
                            · exact closeGoal (by omega) (by simp) heq0
                            · split at heq0
                              · exact closeGoal (by omega) (by simp) heq0
                              · split at heq0
                                · split at heq0
                                  · split at heq0
                                    · exact closeGoal (by omega) (by simp) heq0
                                    · split at heq0
                                      · exact closeGoal (by omega) (by simp) heq0
                                      · exact closeGoal (by omega) (by simp) heq0
                                  · split at heq0
                                    · exact closeGoal (by omega) (by simp) heq0
                                    · exact closeGoal (by omega) (by simp) heq0
                                · split at heq0
                                  · exact closeGoal (by omega) (by simp) heq0
                                  · exact closeGoal (by omega) (by simp) heq0
                          · exact closeGoal (by omega) (by simp) heq0

theorem evalDynEqStep_mono {Δ : Adts} {D : DynDefs} {σ σ' : DynStore}
    {alloc alloc' sId rId mId : Nat} {vs : List DynExpr} {res : Except DynErr DynExpr}
    (h : evalDynEqStep Δ D σ alloc sId rId mId vs = some (σ', alloc', res)) :
    alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
  unfold evalDynEqStep at h
  cases hc : evalDynEqStepCore Δ D σ alloc sId rId mId vs with
  | none => simp [hc] at h
  | some r =>
    rw [hc] at h
    cases r with
    | error _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | ok sav =>
      rcases sav with ⟨σ1, a1, v1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      exact evalDynEqStepCore_mono hc

set_option maxHeartbeats 800000 in
theorem dynStep_mono {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat}
    {e : DynExpr} {out : DynStepOutcome}
    (hs : DynStep Δ D σ alloc e σ' alloc' out) :
    alloc ≤ alloc' ∧ σ.length ≤ σ'.length := by
  induction hs with
  | s_eqStep_ok _ hev | s_eqStep_err _ hev => exact evalDynEqStep_mono hev
  | _ =>
    first
    | assumption
    | (simp; try omega)

theorem dynStepFn_mono {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat}
    {e : DynExpr} {out : DynStepOutcome}
    (h : dynStepFn Δ D σ alloc e = some (σ', alloc', out)) :
    alloc ≤ alloc' ∧ σ.length ≤ σ'.length :=
  dynStep_mono (dynStepFn_sound h)

theorem DynStepFnStar.mono {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1) :
    a0 ≤ a1 ∧ σ0.length ≤ σ1.length := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | head _ hstep _ ih =>
    have hm := dynStepFn_mono hstep
    exact ⟨Nat.le_trans hm.1 ih.1, Nat.le_trans hm.2 ih.2⟩

theorem DynStepFnPlus.mono {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1) :
    a0 ≤ a1 ∧ σ0.length ≤ σ1.length :=
  h.toStar.mono

inductive DynStepFnStarN (Δ : Adts) (D : DynDefs) :
    Nat → DynStore → Nat → DynExpr → DynStore → Nat → DynExpr → Prop where
  | refl (σ : DynStore) (alloc : Nat) (e : DynExpr) :
      DynStepFnStarN Δ D 0 σ alloc e σ alloc e
  | head {n : Nat} {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr} :
      isDynVal e0 = false →
      dynStepFn Δ D σ0 a0 e0 = some (σ1, a1, .step e1) →
      DynStepFnStarN Δ D n σ1 a1 e1 σ2 a2 e2 →
      DynStepFnStarN Δ D (n + 1) σ0 a0 e0 σ2 a2 e2

theorem DynStepFnStarN.toStar {Δ : Adts} {D : DynDefs} {n : Nat}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnStarN Δ D n σ0 a0 e0 σ1 a1 e1) :
    DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1 := by
  induction h with
  | refl σ a e => exact .refl σ a e
  | head hnv hstep _ ih => exact .head hnv hstep ih

theorem DynStepFnStarN.trans {Δ : Adts} {D : DynDefs} {m n : Nat}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : DynStepFnStarN Δ D m σ0 a0 e0 σ1 a1 e1)
    (h2 : DynStepFnStarN Δ D n σ1 a1 e1 σ2 a2 e2) :
    DynStepFnStarN Δ D (m + n) σ0 a0 e0 σ2 a2 e2 := by
  induction h1 with
  | refl => simpa using h2
  | @head m' _ _ _ _ _ _ _ _ _ hnv hstep _ ih =>
    have hEq : m' + 1 + n = (m' + n) + 1 := by omega
    rw [hEq]
    exact .head hnv hstep (ih h2)

theorem DynStepFnStar.toStarN {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1) :
    ∃ n : Nat, DynStepFnStarN Δ D n σ0 a0 e0 σ1 a1 e1 := by
  induction h with
  | refl σ a e => exact ⟨0, .refl σ a e⟩
  | head hnv hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .head hnv hstep hn⟩

theorem DynStepFnPlus.toStarN {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1) :
    ∃ n : Nat, 0 < n ∧ DynStepFnStarN Δ D n σ0 a0 e0 σ1 a1 e1 := by
  cases h with
  | head hnv hstep hrest =>
    obtain ⟨n, hn⟩ := hrest.toStarN
    exact ⟨n + 1, Nat.succ_pos n, .head hnv hstep hn⟩

theorem DynStepFnStarN.to_evalDynStepsRem_val {Δ : Adts} {D : DynDefs}
    {n fuel : Nat} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e v : DynExpr}
    (h : DynStepFnStarN Δ D n σ0 a0 e σ1 a1 v)
    (hv : isDynVal v = true)
    (hfuel : n ≤ fuel) :
    evalDynStepsRem fuel Δ D σ0 a0 e = (.val σ1 v, fuel - n, a1) := by
  induction h generalizing fuel with
  | refl σ a e0 =>
    cases fuel <;> simp [evalDynStepsRem, hv]
  | @head m σ_a σ_b σ_c a_a a_b a_c e_a e_b e_c hnv hstep _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hf : m ≤ f := by omega
      have hsub : f + 1 - (m + 1) = f - m := by omega
      rw [hsub]
      simp [evalDynStepsRem, hnv, hstep, ih hv hf]

theorem DynStepFnStarN.to_evalDynStepsRem_err {Δ : Adts} {D : DynDefs}
    {n fuel : Nat} {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e e1 : DynExpr}
    {err : DynErr} {optV : Option DynExpr}
    (h : DynStepFnStarN Δ D n σ0 a0 e σ1 a1 e1)
    (hnv1 : isDynVal e1 = false)
    (herr : dynStepFn Δ D σ1 a1 e1 = some (σ2, a2, .err err optV))
    (hfuel : n + 1 ≤ fuel) :
    evalDynStepsRem fuel Δ D σ0 a0 e = (.dynErr err, fuel - (n + 1), a2) := by
  induction h generalizing fuel with
  | refl σ a e0 =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hsub : f + 1 - 1 = f := by omega
      rw [hsub]
      simp [evalDynStepsRem, hnv1, herr]
  | @head m _ _ _ _ _ _ _ _ _ hnv hstep _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hf : m + 1 ≤ f := by omega
      have hsub : f + 1 - (m + 1 + 1) = f - (m + 1) := by omega
      rw [hsub]
      simp [evalDynStepsRem, hnv, hstep, ih hnv1 herr hf]

theorem DynStepFnStarN.to_evalDynStepsRem_outOfFuel {Δ : Adts} {D : DynDefs}
    {fuel : Nat} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e e1 : DynExpr}
    (h : DynStepFnStarN Δ D fuel σ0 a0 e σ1 a1 e1)
    (hnv1 : isDynVal e1 = false) :
    evalDynStepsRem fuel Δ D σ0 a0 e = (.outOfFuel, 0, a1) := by
  induction h with
  | refl σ a e0 =>
    simp [evalDynStepsRem, hnv1]
  | head hnv hstep _ ih =>
    simp [evalDynStepsRem, hnv, hstep, ih hnv1]

theorem evalDynStepsRem_val_inv {Δ : Adts} {D : DynDefs} :
    ∀ {fuel rem : Nat} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e v : DynExpr},
      evalDynStepsRem fuel Δ D σ0 a0 e = (.val σ1 v, rem, a1) →
      isDynVal v = true ∧ rem ≤ fuel ∧ DynStepFnStarN Δ D (fuel - rem) σ0 a0 e σ1 a1 v
  | 0, rem, σ0, σ1, a0, a1, e, v, h => by
    unfold evalDynStepsRem at h
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte, Prod.mk.injEq, DynEvalResult.val.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨hv, Nat.le_refl _, .refl _ _ _⟩
    · simp [hv] at h
  | fuel + 1, rem, σ0, σ1, a0, a1, e, v, h => by
    unfold evalDynStepsRem at h
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte, Prod.mk.injEq, DynEvalResult.val.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      simp only [Nat.sub_self]
      exact ⟨hv, Nat.le_refl _, .refl _ _ _⟩
    · have hnv : isDynVal e = false := Bool.eq_false_iff.mpr hv
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : dynStepFn Δ D σ0 a0 e with
      | none => simp [hs] at h
      | some res =>
        rcases res with ⟨σ', a', out⟩
        rw [hs] at h
        cases out with
        | err _ _ => simp at h
        | step e' =>
          obtain ⟨hv', hle, hrest⟩ := evalDynStepsRem_val_inv h
          have hsub : fuel + 1 - rem = (fuel - rem) + 1 := by omega
          rw [hsub]
          exact ⟨hv', Nat.le_succ_of_le hle, .head hnv hs hrest⟩

theorem evalDynStepsRem_err_inv {Δ : Adts} {D : DynDefs} :
    ∀ {fuel rem : Nat} {σ0 : DynStore} {a0 a2 : Nat} {e : DynExpr} {err : DynErr},
      evalDynStepsRem fuel Δ D σ0 a0 e = (.dynErr err, rem, a2) →
      rem + 1 ≤ fuel ∧
      ∃ σ1 a1 e1 σ2 optV,
        DynStepFnStarN Δ D (fuel - (rem + 1)) σ0 a0 e σ1 a1 e1 ∧
        isDynVal e1 = false ∧
        dynStepFn Δ D σ1 a1 e1 = some (σ2, a2, .err err optV)
  | 0, _, _, _, _, e, _, h => by
    unfold evalDynStepsRem at h
    by_cases hv : isDynVal e = true <;> simp [hv] at h
  | fuel + 1, rem, σ0, a0, a2, e, err, h => by
    unfold evalDynStepsRem at h
    by_cases hv : isDynVal e = true
    · simp [hv] at h
    · have hnv : isDynVal e = false := Bool.eq_false_iff.mpr hv
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : dynStepFn Δ D σ0 a0 e with
      | none => simp [hs] at h
      | some res =>
        rcases res with ⟨σ', a', out⟩
        rw [hs] at h
        cases out with
        | err err' optV =>
          simp only [Prod.mk.injEq, DynEvalResult.dynErr.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [Nat.sub_self]
          exact ⟨Nat.le_refl _, σ0, a0, e, σ', optV, .refl _ _ _, hnv, hs⟩
        | step e' =>
          obtain ⟨hle, σ1, a1, e1, σ2, optV, hrest, hnv1, herr⟩ := evalDynStepsRem_err_inv h
          have hsub : fuel + 1 - (rem + 1) = (fuel - (rem + 1)) + 1 := by omega
          rw [hsub]
          exact ⟨Nat.le_succ_of_le hle, σ1, a1, e1, σ2, optV, .head hnv hs hrest, hnv1, herr⟩

def scrubOptAlloc : Option Nat → Option Nat
  | none => none
  | some _ => some 0

mutual
def scrubAllocIds : DynExpr → DynExpr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ar b => .lam ar (scrubAllocIds b)
  | .recLam ars bs idx => .recLam ars (scrubAllocIdsList bs) idx
  | .letrec ars bs b => .letrec ars (scrubAllocIdsList bs) (scrubAllocIds b)
  | .methVal b => .methVal (scrubAllocIds b)
  | .tuple opt es => .tuple (scrubOptAlloc opt) (scrubAllocIdsList es)
  | .tupleGet e idx => .tupleGet (scrubAllocIds e) idx
  | .record opt fs => .record (scrubOptAlloc opt) (scrubAllocIdsFields fs)
  | .recExtend b u => .recExtend (scrubAllocIds b) (scrubAllocIdsFields u)
  | .getField e k => .getField (scrubAllocIds e) k
  | .getFieldDirect e k => .getFieldDirect (scrubAllocIds e) k
  | .rowLit opt fs => .rowLit (scrubOptAlloc opt) (scrubAllocIdsFields fs)
  | .rowLit1 c v => .rowLit1 (scrubAllocIds c) (scrubAllocIds v)
  | .rowGet r c => .rowGet (scrubAllocIds r) (scrubAllocIds c)
  | .rowHas r c => .rowHas (scrubAllocIds r) (scrubAllocIds c)
  | .rowColCount r => .rowColCount (scrubAllocIds r)
  | .rowColNameN r i => .rowColNameN (scrubAllocIds r) (scrubAllocIds i)
  | .tableLit opt cols rows => .tableLit (scrubOptAlloc opt) cols (scrubAllocIdsRows rows)
  | .tableEmpty1 c => .tableEmpty1 (scrubAllocIds c)
  | .tableEmptyFromRow r => .tableEmptyFromRow (scrubAllocIds r)
  | .tableLen t => .tableLen (scrubAllocIds t)
  | .tableColCount t => .tableColCount (scrubAllocIds t)
  | .tableColNameN t i => .tableColNameN (scrubAllocIds t) (scrubAllocIds i)
  | .tableRowN t i => .tableRowN (scrubAllocIds t) (scrubAllocIds i)
  | .tableCell t r c => .tableCell (scrubAllocIds t) (scrubAllocIds r) (scrubAllocIds c)
  | .tableCellIndex t r c => .tableCellIndex (scrubAllocIds t) (scrubAllocIds r) (scrubAllocIds c)
  | .tableRow t as_ => .tableRow (scrubAllocIds t) (scrubAllocIdsList as_)
  | .tableEmpty t => .tableEmpty (scrubAllocIds t)
  | .tableAddRow t r => .tableAddRow (scrubAllocIds t) (scrubAllocIds r)
  | .tableStack t1 t2 => .tableStack (scrubAllocIds t1) (scrubAllocIds t2)
  | .tableHConcat t1 t2 => .tableHConcat (scrubAllocIds t1) (scrubAllocIds t2)
  | .tableReplaceCol t c vt => .tableReplaceCol (scrubAllocIds t) (scrubAllocIds c) (scrubAllocIds vt)
  | .tableDrop t c => .tableDrop (scrubAllocIds t) (scrubAllocIds c)
  | .tableRename t o n => .tableRename (scrubAllocIds t) (scrubAllocIds o) (scrubAllocIds n)
  | .tableSelect t cs => .tableSelect (scrubAllocIds t) (scrubAllocIdsList cs)
  | .refVal l => .refVal l
  | .allocRef x => .allocRef (scrubAllocIds x)
  | .allocUninit => .allocUninit
  | .deref x => .deref (scrubAllocIds x)
  | .setRef r v => .setRef (scrubAllocIds r) (scrubAllocIds v)
  | .arrVal l => .arrVal l
  | .rawArrayLit es => .rawArrayLit (scrubAllocIdsList es)
  | .rawArrayOf i c => .rawArrayOf (scrubAllocIds i) (scrubAllocIds c)
  | .rawArrayGet a i => .rawArrayGet (scrubAllocIds a) (scrubAllocIds i)
  | .rawArraySet a i v => .rawArraySet (scrubAllocIds a) (scrubAllocIds i) (scrubAllocIds v)
  | .rawArrayLen a => .rawArrayLen (scrubAllocIds a)
  | .adtCtor a v opt as_ => .adtCtor a v (scrubOptAlloc opt) (scrubAllocIdsList as_)
  | .cases_ a s bs eb => .cases_ a (scrubAllocIds s) (scrubAllocIdsBranches bs) (scrubAllocIdsOpt eb)
  | .isAdt a x => .isAdt a (scrubAllocIds x)
  | .isVariant a v x => .isVariant a v (scrubAllocIds x)
  | .asTag g s eb => .asTag g (scrubAllocIds s) (scrubAllocIds eb)
  | .app f as_ => .app (scrubAllocIds f) (scrubAllocIdsList as_)
  | .primApp p as_ => .primApp p (scrubAllocIdsList as_)
  | .eqStep s r m as_ => .eqStep s r m (scrubAllocIdsList as_)
  | .let_ v b => .let_ (scrubAllocIds v) (scrubAllocIds b)
  | .if_ c t eb => .if_ (scrubAllocIds c) (scrubAllocIds t) (scrubAllocIds eb)
  | .seq a b => .seq (scrubAllocIds a) (scrubAllocIds b)
  | .tryCatch b h => .tryCatch (scrubAllocIds b) (scrubAllocIds h)
  | .raise x => .raise (scrubAllocIds x)
  | .refineCast l v c => .refineCast l (scrubAllocIds v) (scrubAllocIds c)
  | .refineCheck l v c => .refineCheck l (scrubAllocIds v) (scrubAllocIds c)

def scrubAllocIdsList : List DynExpr → List DynExpr
  | [] => []
  | e :: es => scrubAllocIds e :: scrubAllocIdsList es

def scrubAllocIdsFields : List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, e) :: fs => (k, scrubAllocIds e) :: scrubAllocIdsFields fs

def scrubAllocIdsRows : List (List DynExpr) → List (List DynExpr)
  | [] => []
  | r :: rs => scrubAllocIdsList r :: scrubAllocIdsRows rs

def scrubAllocIdsBranches : List (Nat × DynExpr) → List (Nat × DynExpr)
  | [] => []
  | (vi, b) :: bs => (vi, scrubAllocIds b) :: scrubAllocIdsBranches bs

def scrubAllocIdsOpt : Option DynExpr → Option DynExpr
  | none => none
  | some e => some (scrubAllocIds e)
end

def ScrubSim (e1 e2 : DynExpr) : Prop :=
  scrubAllocIds e1 = scrubAllocIds e2

theorem ScrubSim.refl (e : DynExpr) : ScrubSim e e := rfl
theorem ScrubSim.symm {e1 e2 : DynExpr} (h : ScrubSim e1 e2) : ScrubSim e2 e1 := Eq.symm h
theorem ScrubSim.trans {e1 e2 e3 : DynExpr} (h1 : ScrubSim e1 e2) (h2 : ScrubSim e2 e3) :
    ScrubSim e1 e3 := Eq.trans h1 h2

@[simp] theorem isSome_scrubOptAlloc (o : Option Nat) :
    (scrubOptAlloc o).isSome = o.isSome := by
  cases o <;> rfl

@[simp] theorem scrubOptAlloc_idem (o : Option Nat) :
    scrubOptAlloc (scrubOptAlloc o) = scrubOptAlloc o := by
  cases o <;> rfl

private theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

mutual
theorem scrubAllocIds_idem : ∀ (e : DynExpr), scrubAllocIds (scrubAllocIds e) = scrubAllocIds e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam ar b => congrArg (DynExpr.lam ar) (scrubAllocIds_idem b)
  | .recLam ars bs idx => congrArg (fun x => DynExpr.recLam ars x idx) (scrubAllocIdsList_idem bs)
  | .letrec ars bs b => congrArg₂ (DynExpr.letrec ars) (scrubAllocIdsList_idem bs) (scrubAllocIds_idem b)
  | .methVal b => congrArg DynExpr.methVal (scrubAllocIds_idem b)
  | .tuple opt es => by simp [scrubAllocIds, scrubAllocIdsList_idem es]
  | .tupleGet e idx => congrArg (fun x => DynExpr.tupleGet x idx) (scrubAllocIds_idem e)
  | .record opt fs => by simp [scrubAllocIds, scrubAllocIdsFields_idem fs]
  | .recExtend b u => congrArg₂ DynExpr.recExtend (scrubAllocIds_idem b) (scrubAllocIdsFields_idem u)
  | .getField e k => congrArg (fun x => DynExpr.getField x k) (scrubAllocIds_idem e)
  | .getFieldDirect e k => congrArg (fun x => DynExpr.getFieldDirect x k) (scrubAllocIds_idem e)
  | .rowLit opt fs => by simp [scrubAllocIds, scrubAllocIdsFields_idem fs]
  | .rowLit1 a b => congrArg₂ DynExpr.rowLit1 (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rowGet a b => congrArg₂ DynExpr.rowGet (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rowHas a b => congrArg₂ DynExpr.rowHas (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rowColCount a => congrArg DynExpr.rowColCount (scrubAllocIds_idem a)
  | .rowColNameN a b => congrArg₂ DynExpr.rowColNameN (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableLit opt cs rs => by simp [scrubAllocIds, scrubAllocIdsRows_idem rs]
  | .tableEmpty1 a => congrArg DynExpr.tableEmpty1 (scrubAllocIds_idem a)
  | .tableEmptyFromRow a => congrArg DynExpr.tableEmptyFromRow (scrubAllocIds_idem a)
  | .tableLen a => congrArg DynExpr.tableLen (scrubAllocIds_idem a)
  | .tableColCount a => congrArg DynExpr.tableColCount (scrubAllocIds_idem a)
  | .tableColNameN a b => congrArg₂ DynExpr.tableColNameN (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableRowN a b => congrArg₂ DynExpr.tableRowN (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableCell a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .tableCellIndex a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .tableRow a bs => congrArg₂ DynExpr.tableRow (scrubAllocIds_idem a) (scrubAllocIdsList_idem bs)
  | .tableEmpty a => congrArg DynExpr.tableEmpty (scrubAllocIds_idem a)
  | .tableAddRow a b => congrArg₂ DynExpr.tableAddRow (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableStack a b => congrArg₂ DynExpr.tableStack (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableHConcat a b => congrArg₂ DynExpr.tableHConcat (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableReplaceCol a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .tableDrop a b => congrArg₂ DynExpr.tableDrop (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tableRename a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .tableSelect a bs => congrArg₂ DynExpr.tableSelect (scrubAllocIds_idem a) (scrubAllocIdsList_idem bs)
  | .allocRef a => congrArg DynExpr.allocRef (scrubAllocIds_idem a)
  | .deref a => congrArg DynExpr.deref (scrubAllocIds_idem a)
  | .setRef a b => congrArg₂ DynExpr.setRef (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rawArrayLit es => congrArg DynExpr.rawArrayLit (scrubAllocIdsList_idem es)
  | .rawArrayOf a b => congrArg₂ DynExpr.rawArrayOf (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rawArrayGet a b => congrArg₂ DynExpr.rawArrayGet (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .rawArraySet a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .rawArrayLen a => congrArg DynExpr.rawArrayLen (scrubAllocIds_idem a)
  | .adtCtor a v opt es => by simp [scrubAllocIds, scrubAllocIdsList_idem es]
  | .cases_ a s bs eb => by simp [scrubAllocIds, scrubAllocIds_idem s, scrubAllocIdsBranches_idem bs, scrubAllocIdsOpt_idem eb]
  | .isAdt a x => congrArg (DynExpr.isAdt a) (scrubAllocIds_idem x)
  | .isVariant a v x => congrArg (DynExpr.isVariant a v) (scrubAllocIds_idem x)
  | .asTag g a b => congrArg₂ (DynExpr.asTag g) (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .app a bs => congrArg₂ DynExpr.app (scrubAllocIds_idem a) (scrubAllocIdsList_idem bs)
  | .primApp p bs => congrArg (DynExpr.primApp p) (scrubAllocIdsList_idem bs)
  | .eqStep s r m bs => congrArg (DynExpr.eqStep s r m) (scrubAllocIdsList_idem bs)
  | .let_ a b => congrArg₂ DynExpr.let_ (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .if_ a b c => by simp [scrubAllocIds, scrubAllocIds_idem a, scrubAllocIds_idem b, scrubAllocIds_idem c]
  | .seq a b => congrArg₂ DynExpr.seq (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .tryCatch a b => congrArg₂ DynExpr.tryCatch (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .raise a => congrArg DynExpr.raise (scrubAllocIds_idem a)
  | .refineCast l a b => congrArg₂ (DynExpr.refineCast l) (scrubAllocIds_idem a) (scrubAllocIds_idem b)
  | .refineCheck l a b => congrArg₂ (DynExpr.refineCheck l) (scrubAllocIds_idem a) (scrubAllocIds_idem b)

theorem scrubAllocIdsList_idem : ∀ (es : List DynExpr), scrubAllocIdsList (scrubAllocIdsList es) = scrubAllocIdsList es
  | [] => rfl
  | e :: es => congrArg₂ List.cons (scrubAllocIds_idem e) (scrubAllocIdsList_idem es)

theorem scrubAllocIdsFields_idem : ∀ (fs : List (PString × DynExpr)),
    scrubAllocIdsFields (scrubAllocIdsFields fs) = scrubAllocIdsFields fs
  | [] => rfl
  | (k, e) :: fs => by
    simp [scrubAllocIdsFields, scrubAllocIds_idem e, scrubAllocIdsFields_idem fs]

theorem scrubAllocIdsRows_idem : ∀ (rs : List (List DynExpr)),
    scrubAllocIdsRows (scrubAllocIdsRows rs) = scrubAllocIdsRows rs
  | [] => rfl
  | r :: rs => congrArg₂ List.cons (scrubAllocIdsList_idem r) (scrubAllocIdsRows_idem rs)

theorem scrubAllocIdsBranches_idem : ∀ (bs : List (Nat × DynExpr)),
    scrubAllocIdsBranches (scrubAllocIdsBranches bs) = scrubAllocIdsBranches bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [scrubAllocIdsBranches, scrubAllocIds_idem b, scrubAllocIdsBranches_idem bs]

theorem scrubAllocIdsOpt_idem : ∀ (o : Option DynExpr),
    scrubAllocIdsOpt (scrubAllocIdsOpt o) = scrubAllocIdsOpt o
  | none => rfl
  | some e => congrArg some (scrubAllocIds_idem e)
end

mutual
theorem isDynVal_scrubAllocIds : ∀ (e : DynExpr), isDynVal (scrubAllocIds e) = isDynVal e
  | .lit _ | .lam _ _ | .recLam _ _ _ | .methVal _ | .refVal _ | .arrVal _ => rfl
  | .tuple opt es => by cases opt <;> simp [scrubAllocIds, scrubOptAlloc, isDynVal, isDynValList_scrubAllocIds es]
  | .record opt fs => by cases opt <;> simp [scrubAllocIds, scrubOptAlloc, isDynVal, isDynValFields_scrubAllocIds fs]
  | .rowLit opt fs => by cases opt <;> simp [scrubAllocIds, scrubOptAlloc, isDynVal, isDynValFields_scrubAllocIds fs]
  | .tableLit opt _ rs => by cases opt <;> simp [scrubAllocIds, scrubOptAlloc, isDynVal, isDynValRows_scrubAllocIds rs]
  | .adtCtor _ _ opt es => by cases opt <;> simp [scrubAllocIds, scrubOptAlloc, isDynVal, isDynValList_scrubAllocIds es]
  | .bvar _ | .gvar _ | .letrec _ _ _ | .tupleGet _ _ | .recExtend _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _ | .tableColNameN _ _
  | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _ | .tableRow _ _ | .tableEmpty _
  | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _ | .tableReplaceCol _ _ _
  | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _ | .allocRef _ | .allocUninit
  | .deref _ | .setRef _ _ | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _
  | .rawArraySet _ _ _ | .rawArrayLen _ | .cases_ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _
  | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ | .if_ _ _ _
  | .seq _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ | .refineCheck _ _ _ => rfl

theorem isDynValList_scrubAllocIds : ∀ (es : List DynExpr),
    isDynValList (scrubAllocIdsList es) = isDynValList es
  | [] => rfl
  | e :: es => by simp [scrubAllocIdsList, isDynValList, isDynVal_scrubAllocIds e, isDynValList_scrubAllocIds es]

theorem isDynValFields_scrubAllocIds : ∀ (fs : List (PString × DynExpr)),
    isDynValFields (scrubAllocIdsFields fs) = isDynValFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [scrubAllocIdsFields, isDynValFields, isDynVal_scrubAllocIds e, isDynValFields_scrubAllocIds fs]

theorem isDynValRows_scrubAllocIds : ∀ (rs : List (List DynExpr)),
    isDynValRows (scrubAllocIdsRows rs) = isDynValRows rs
  | [] => rfl
  | r :: rs => by simp [scrubAllocIdsRows, isDynValRows, isDynValList_scrubAllocIds r, isDynValRows_scrubAllocIds rs]
end

theorem isDynFuncVal_scrubAllocIds (e : DynExpr) :
    isDynFuncVal (scrubAllocIds e) = isDynFuncVal e := by
  cases e <;> rfl

theorem isDynMethVal_scrubAllocIds (e : DynExpr) :
    isDynMethVal (scrubAllocIds e) = isDynMethVal e := by
  cases e <;> rfl

theorem isDynEqStructCtor_scrubAllocIds (e : DynExpr) :
    isDynEqStructCtor (scrubAllocIds e) = isDynEqStructCtor e := by
  cases e <;> rfl

mutual
theorem valDepth_scrubAllocIds : ∀ (e : DynExpr), valDepth (scrubAllocIds e) = valDepth e
  | .tuple _ es | .adtCtor _ _ _ es => congrArg (· + 1) (valDepthList_scrubAllocIds es)
  | .record _ fs | .rowLit _ fs => congrArg (· + 1) (valDepthFields_scrubAllocIds fs)
  | .tableLit _ _ rs => congrArg (· + 1) (valDepthRows_scrubAllocIds rs)
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ | .letrec _ _ _ | .methVal _
  | .tupleGet _ _ | .recExtend _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _ | .tableColNameN _ _
  | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _ | .tableRow _ _ | .tableEmpty _
  | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _ | .tableReplaceCol _ _ _
  | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _ | .refVal _ | .allocRef _ | .allocUninit
  | .deref _ | .setRef _ _ | .arrVal _ | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _
  | .rawArraySet _ _ _ | .rawArrayLen _ | .cases_ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _
  | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ | .if_ _ _ _
  | .seq _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ | .refineCheck _ _ _ => rfl

theorem valDepthList_scrubAllocIds : ∀ (es : List DynExpr),
    valDepthList (scrubAllocIdsList es) = valDepthList es
  | [] => rfl
  | e :: es => by simp [scrubAllocIdsList, valDepthList, valDepth_scrubAllocIds e, valDepthList_scrubAllocIds es]

theorem valDepthFields_scrubAllocIds : ∀ (fs : List (PString × DynExpr)),
    valDepthFields (scrubAllocIdsFields fs) = valDepthFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [scrubAllocIdsFields, valDepthFields, valDepth_scrubAllocIds e, valDepthFields_scrubAllocIds fs]

theorem valDepthRows_scrubAllocIds : ∀ (rs : List (List DynExpr)),
    valDepthRows (scrubAllocIdsRows rs) = valDepthRows rs
  | [] => rfl
  | r :: rs => by simp [scrubAllocIdsRows, valDepthRows, valDepthList_scrubAllocIds r, valDepthRows_scrubAllocIds rs]
end

theorem scrubAllocIdsList_iff_forall2 :
    ∀ {es1 es2 : List DynExpr},
      scrubAllocIdsList es1 = scrubAllocIdsList es2 ↔ List.Forall₂ ScrubSim es1 es2
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, _ :: _ =>
    ⟨fun h => by
       simp only [scrubAllocIdsList, List.cons.injEq] at h
       exact .cons h.1 (scrubAllocIdsList_iff_forall2.mp h.2),
     fun h => by
       cases h with
       | cons hx hxs =>
         simp [scrubAllocIdsList, ScrubSim] at hx ⊢
         exact ⟨hx, scrubAllocIdsList_iff_forall2.mpr hxs⟩⟩

theorem scrubAllocIdsFields_iff_forall2 :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      scrubAllocIdsFields fs1 = scrubAllocIdsFields fs2 ↔
        List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ ScrubSim p1.2 p2.2) fs1 fs2
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | (_, _) :: _, (_, _) :: _ =>
    ⟨fun h => by
       simp only [scrubAllocIdsFields, List.cons.injEq, Prod.mk.injEq] at h
       exact .cons ⟨h.1.1, h.1.2⟩ (scrubAllocIdsFields_iff_forall2.mp h.2),
     fun h => by
       cases h with
       | cons hp hfs =>
         rcases hp with ⟨hk, hv⟩
         simp only [scrubAllocIdsFields, List.cons.injEq, Prod.mk.injEq]
         exact ⟨⟨hk, hv⟩, scrubAllocIdsFields_iff_forall2.mpr hfs⟩⟩

theorem scrubAllocIdsRows_iff_forall2 :
    ∀ {rs1 rs2 : List (List DynExpr)},
      scrubAllocIdsRows rs1 = scrubAllocIdsRows rs2 ↔
        List.Forall₂ (List.Forall₂ ScrubSim) rs1 rs2
  | [], [] => ⟨fun _ => .nil, fun _ => rfl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, _ :: _ =>
    ⟨fun h => by
       simp only [scrubAllocIdsRows, List.cons.injEq] at h
       exact .cons (scrubAllocIdsList_iff_forall2.mp h.1) (scrubAllocIdsRows_iff_forall2.mp h.2),
     fun h => by
       cases h with
       | cons hr hrs =>
         simp only [scrubAllocIdsRows, List.cons.injEq]
         exact ⟨scrubAllocIdsList_iff_forall2.mpr hr, scrubAllocIdsRows_iff_forall2.mpr hrs⟩⟩

theorem ScrubSim.purePrimRel : PurePrimRel id ScrubSim where
  fAdt_inj _ _ h := h
  isDynVal_eq {e1 e2} h := by
    rw [← isDynVal_scrubAllocIds e1, ← isDynVal_scrubAllocIds e2, h]
  isDynFuncVal_eq {e1 e2} h := by
    rw [← isDynFuncVal_scrubAllocIds e1, ← isDynFuncVal_scrubAllocIds e2, h]
  isDynMethVal_eq {e1 e2} h := by
    rw [← isDynMethVal_scrubAllocIds e1, ← isDynMethVal_scrubAllocIds e2, h]
  valDepth_eq {e1 e2} h := by
    rw [← valDepth_scrubAllocIds e1, ← valDepth_scrubAllocIds e2, h]
  eqStruct_eq {e1 e2} h := by
    rw [← isDynEqStructCtor_scrubAllocIds e1, ← isDynEqStructCtor_scrubAllocIds e2, h]
  lit_inv {e1 _} h := by cases e1 <;> simp [ScrubSim, scrubAllocIds] at h; rw [h]
  refVal_inv {e1 _} h := by cases e1 <;> simp [ScrubSim, scrubAllocIds] at h; exact ⟨_, rfl⟩
  arrVal_inv {e1 _} h := by cases e1 <;> simp [ScrubSim, scrubAllocIds] at h; exact ⟨_, rfl⟩
  tuple_inv {e1 id2 es2} h := by
    cases e1 <;> simp [ScrubSim, scrubAllocIds] at h
    rename_i id1 es1
    have his : id1.isSome = id2.isSome := by
      rw [← isSome_scrubOptAlloc id1, ← isSome_scrubOptAlloc id2, h.1]
    exact ⟨id1, es1, rfl, his, scrubAllocIdsList_iff_forall2.mp h.2⟩
  record_inv {e1 id2 fs2} h := by
    cases e1 <;> simp [ScrubSim, scrubAllocIds] at h
    rename_i id1 fs1
    have his : id1.isSome = id2.isSome := by
      rw [← isSome_scrubOptAlloc id1, ← isSome_scrubOptAlloc id2, h.1]
    exact ⟨id1, fs1, rfl, his, scrubAllocIdsFields_iff_forall2.mp h.2⟩
  rowLit_inv {e1 id2 fs2} h := by
    cases e1 <;> simp [ScrubSim, scrubAllocIds] at h
    rename_i id1 fs1
    have his : id1.isSome = id2.isSome := by
      rw [← isSome_scrubOptAlloc id1, ← isSome_scrubOptAlloc id2, h.1]
    exact ⟨id1, fs1, rfl, his, scrubAllocIdsFields_iff_forall2.mp h.2⟩
  tableLit_inv {e1 id2 cols rows2} h := by
    cases e1 <;> simp [ScrubSim, scrubAllocIds] at h
    rename_i id1 cols1 rows1
    rcases h with ⟨hid, rfl, hrows⟩
    have his : id1.isSome = id2.isSome := by
      rw [← isSome_scrubOptAlloc id1, ← isSome_scrubOptAlloc id2, hid]
    exact ⟨id1, rows1, rfl, his, scrubAllocIdsRows_iff_forall2.mp hrows⟩
  adtCtor_inv {e1 a2 c id2 args2} h := by
    cases e1 <;> simp [ScrubSim, scrubAllocIds] at h
    rename_i a1 c1 id1 args1
    rcases h with ⟨rfl, rfl, hid, hargs⟩
    have his : id1.isSome = id2.isSome := by
      rw [← isSome_scrubOptAlloc id1, ← isSome_scrubOptAlloc id2, hid]
    exact ⟨id1, args1, rfl, his, scrubAllocIdsList_iff_forall2.mp hargs⟩

noncomputable def maxDynStoreFreePred (D : DynDefs) (idx : Nat) : Bool :=
  open Classical in decide (AnyDynStoreFreeDef D idx)

theorem maxDynStoreFreePred_iff (D : DynDefs) (idx : Nat) :
    maxDynStoreFreePred D idx = true ↔ AnyDynStoreFreeDef D idx := by
  unfold maxDynStoreFreePred
  exact open Classical in decide_eq_true_iff

theorem maxDynStoreFreePred_on (D : DynDefs) :
    DynDefsStoreFreeOn D (maxDynStoreFreePred D) := by
  intro idx h
  obtain ⟨defPure, hOn, hIdx⟩ := (maxDynStoreFreePred_iff D idx).mp h
  obtain ⟨body, hBody, hSf⟩ := hOn idx hIdx
  refine ⟨body, hBody, dynExprStoreFreeGiven_mono (fun j hj => ?_) hSf⟩
  exact (maxDynStoreFreePred_iff D j).mpr ⟨defPure, hOn, hj⟩

mutual
theorem dynExprStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (e : DynExpr),
      dynExprStoreFreeParam allowLocVals defPure (scrubAllocIds e) =
        dynExprStoreFreeParam allowLocVals defPure e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .allocRef _ | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp p args => by
    simp [scrubAllocIds, dynExprStoreFreeParam, dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure args]
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .isAdt _ b | .isVariant _ _ b | .raise b =>
    dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure b
  | .recLam _ bs _ | .tuple _ bs | .adtCtor _ _ _ bs =>
    dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure bs
  | .letrec _ bs b => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure bs,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure b]
  | .record _ fs | .rowLit _ fs =>
    dynExprFieldsStoreFreeParam_scrubAllocIds allowLocVals defPure fs
  | .recExtend base updates => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure base,
      dynExprFieldsStoreFreeParam_scrubAllocIds allowLocVals defPure updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ a b | .seq a b | .refineCast _ a b | .refineCheck _ a b => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure a,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure a,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure b,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure c]
  | .tableLit _ _ rows =>
    dynExprRowsStoreFreeParam_scrubAllocIds allowLocVals defPure rows
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure t,
      dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure as_]
  | .cases_ _ s bs eb => by
    simp [scrubAllocIds, dynExprStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure s,
      dynExprBranchesStoreFreeParam_scrubAllocIds allowLocVals defPure bs,
      dynExprOptStoreFreeParam_scrubAllocIds allowLocVals defPure eb]

theorem dynExprListStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure (scrubAllocIdsList es) =
        dynExprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | e :: es => by
    simp [scrubAllocIdsList, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure e,
      dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure es]

theorem dynExprFieldsStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals defPure (scrubAllocIdsFields fs) =
        dynExprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [scrubAllocIdsFields, dynExprFieldsStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure e,
      dynExprFieldsStoreFreeParam_scrubAllocIds allowLocVals defPure fs]

theorem dynExprRowsStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure (scrubAllocIdsRows rs) =
        dynExprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [scrubAllocIdsRows, dynExprRowsStoreFreeParam,
      dynExprListStoreFreeParam_scrubAllocIds allowLocVals defPure r,
      dynExprRowsStoreFreeParam_scrubAllocIds allowLocVals defPure rs]

theorem dynExprBranchesStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam allowLocVals defPure (scrubAllocIdsBranches bs) =
        dynExprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [scrubAllocIdsBranches, dynExprBranchesStoreFreeParam,
      dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure b,
      dynExprBranchesStoreFreeParam_scrubAllocIds allowLocVals defPure bs]

theorem dynExprOptStoreFreeParam_scrubAllocIds (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (o : Option DynExpr),
      dynExprOptStoreFreeParam allowLocVals defPure (scrubAllocIdsOpt o) =
        dynExprOptStoreFreeParam allowLocVals defPure o
  | none => rfl
  | some e => dynExprStoreFreeParam_scrubAllocIds allowLocVals defPure e
end

theorem rtDynStoreFree_scrubAllocIds (defPure : Nat → Bool) (e : DynExpr) :
    rtDynStoreFree defPure (scrubAllocIds e) = rtDynStoreFree defPure e :=
  dynExprStoreFreeParam_scrubAllocIds true defPure e

theorem ScrubSim.rtDynStoreFree_eq {e1 e2 : DynExpr} (h : ScrubSim e1 e2) (defPure : Nat → Bool) :
    rtDynStoreFree defPure e1 = rtDynStoreFree defPure e2 := by
  rw [← rtDynStoreFree_scrubAllocIds defPure e1, ← rtDynStoreFree_scrubAllocIds defPure e2, h]

mutual
theorem noDynCodeRefs_scrubAllocIds : ∀ (e : DynExpr), noDynCodeRefs (scrubAllocIds e) = noDynCodeRefs e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit | .cases_ _ _ _ _ => rfl
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .raise b => noDynCodeRefs_scrubAllocIds b
  | .recLam _ bs _ | .tuple _ bs | .rawArrayLit bs | .adtCtor _ _ _ bs | .primApp _ bs | .eqStep _ _ _ bs =>
    noDynCodeRefsList_scrubAllocIds bs
  | .letrec _ bs b => by
    simp [scrubAllocIds, noDynCodeRefs, noDynCodeRefsList_scrubAllocIds bs, noDynCodeRefs_scrubAllocIds b]
  | .record _ fs | .rowLit _ fs => noDynCodeRefsFields_scrubAllocIds fs
  | .recExtend b u => by
    simp [scrubAllocIds, noDynCodeRefs, noDynCodeRefs_scrubAllocIds b, noDynCodeRefsFields_scrubAllocIds u]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => by
    simp [scrubAllocIds, noDynCodeRefs, noDynCodeRefs_scrubAllocIds a, noDynCodeRefs_scrubAllocIds b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .rawArraySet a b c | .if_ a b c => by
    simp [scrubAllocIds, noDynCodeRefs, noDynCodeRefs_scrubAllocIds a, noDynCodeRefs_scrubAllocIds b, noDynCodeRefs_scrubAllocIds c]
  | .tableLit _ _ rs => noDynCodeRefsRows_scrubAllocIds rs
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => by
    simp [scrubAllocIds, noDynCodeRefs, noDynCodeRefs_scrubAllocIds t, noDynCodeRefsList_scrubAllocIds as_]

theorem noDynCodeRefsList_scrubAllocIds : ∀ (es : List DynExpr),
    noDynCodeRefsList (scrubAllocIdsList es) = noDynCodeRefsList es
  | [] => rfl
  | e :: es => by simp [scrubAllocIdsList, noDynCodeRefsList, noDynCodeRefs_scrubAllocIds e, noDynCodeRefsList_scrubAllocIds es]

theorem noDynCodeRefsFields_scrubAllocIds : ∀ (fs : List (PString × DynExpr)),
    noDynCodeRefsFields (scrubAllocIdsFields fs) = noDynCodeRefsFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [scrubAllocIdsFields, noDynCodeRefsFields, noDynCodeRefs_scrubAllocIds e, noDynCodeRefsFields_scrubAllocIds fs]

theorem noDynCodeRefsRows_scrubAllocIds : ∀ (rs : List (List DynExpr)),
    noDynCodeRefsRows (scrubAllocIdsRows rs) = noDynCodeRefsRows rs
  | [] => rfl
  | r :: rs => by simp [scrubAllocIdsRows, noDynCodeRefsRows, noDynCodeRefsList_scrubAllocIds r, noDynCodeRefsRows_scrubAllocIds rs]
end

theorem ScrubSim.noDynCodeRefs_eq {e1 e2 : DynExpr} (h : ScrubSim e1 e2) :
    noDynCodeRefs e1 = noDynCodeRefs e2 := by
  rw [← noDynCodeRefs_scrubAllocIds e1, ← noDynCodeRefs_scrubAllocIds e2, h]

mutual
theorem scrubAllocIds_dynRename (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : DynExpr),
      scrubAllocIds (dynRename Δ ρ e) = dynRename Δ ρ (scrubAllocIds e)
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit => rfl
  | ρ, .lam ar b => congrArg (DynExpr.lam ar) (scrubAllocIds_dynRename Δ (liftRen ar ρ) b)
  | ρ, .recLam ars bs idx => by
    simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameBodies Δ ars ars.length ρ bs]
  | ρ, .letrec ars bs b => by
    simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameBodies Δ ars ars.length ρ bs,
      scrubAllocIds_dynRename Δ (liftRen ars.length ρ) b]
  | ρ, .methVal b => congrArg DynExpr.methVal (scrubAllocIds_dynRename Δ (liftRen 1 ρ) b)
  | ρ, .tuple opt es => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameExprs Δ ρ es]
  | ρ, .tupleGet e idx => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ e]
  | ρ, .record opt fs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameFields Δ ρ fs]
  | ρ, .recExtend b u => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRenameFields Δ ρ u]
  | ρ, .getField e k => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ e]
  | ρ, .getFieldDirect e k => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ e]
  | ρ, .rowLit opt fs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameFields Δ ρ fs]
  | ρ, .rowLit1 a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rowGet a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rowHas a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rowColCount a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .rowColNameN a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableLit opt cs rs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameRows Δ ρ rs]
  | ρ, .tableEmpty1 a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .tableEmptyFromRow a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .tableLen a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .tableColCount a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .tableColNameN a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableRowN a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableCell a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .tableCellIndex a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .tableRow a bs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRenameExprs Δ ρ bs]
  | ρ, .tableEmpty a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .tableAddRow a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableStack a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableHConcat a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableReplaceCol a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .tableDrop a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tableRename a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .tableSelect a bs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRenameExprs Δ ρ bs]
  | ρ, .allocRef a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .deref a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .setRef a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rawArrayLit es => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameExprs Δ ρ es]
  | ρ, .rawArrayOf a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rawArrayGet a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .rawArraySet a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .rawArrayLen a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .adtCtor a v opt es => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameExprs Δ ρ es]
  | ρ, .cases_ a s bs eb => by
    simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ s,
      scrubAllocIds_dynRenameBranches Δ a ρ bs, scrubAllocIds_dynRenameOpt Δ ρ eb]
  | ρ, .isAdt _ a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .isVariant _ _ a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .asTag _ a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .app a bs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRenameExprs Δ ρ bs]
  | ρ, .primApp _ bs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameExprs Δ ρ bs]
  | ρ, .eqStep _ _ _ bs => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRenameExprs Δ ρ bs]
  | ρ, .let_ a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ (liftRen 1 ρ) b]
  | ρ, .if_ a b c => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b, scrubAllocIds_dynRename Δ ρ c]
  | ρ, .seq a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .tryCatch a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]
  | ρ, .raise a => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a]
  | ρ, .refineCast _ a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ (liftRen 1 ρ) b]
  | ρ, .refineCheck _ a b => by simp [dynRename, scrubAllocIds, scrubAllocIds_dynRename Δ ρ a, scrubAllocIds_dynRename Δ ρ b]

theorem scrubAllocIds_dynRenameExprs (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr), scrubAllocIdsList (dynRenameExprs Δ ρ es) = dynRenameExprs Δ ρ (scrubAllocIdsList es)
  | [] => rfl
  | e :: es => by simp [dynRenameExprs, scrubAllocIdsList, scrubAllocIds_dynRename Δ ρ e, scrubAllocIds_dynRenameExprs Δ ρ es]

theorem scrubAllocIds_dynRenameFields (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)), scrubAllocIdsFields (dynRenameFields Δ ρ fs) = dynRenameFields Δ ρ (scrubAllocIdsFields fs)
  | [] => rfl
  | (_, e) :: fs => by simp [dynRenameFields, scrubAllocIdsFields, scrubAllocIds_dynRename Δ ρ e, scrubAllocIds_dynRenameFields Δ ρ fs]

theorem scrubAllocIds_dynRenameRows (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)), scrubAllocIdsRows (dynRenameRows Δ ρ rs) = dynRenameRows Δ ρ (scrubAllocIdsRows rs)
  | [] => rfl
  | r :: rs => by simp [dynRenameRows, scrubAllocIdsRows, scrubAllocIds_dynRenameExprs Δ ρ r, scrubAllocIds_dynRenameRows Δ ρ rs]

theorem scrubAllocIds_dynRenameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × DynExpr)), scrubAllocIdsBranches (dynRenameBranches Δ adtId ρ bs) = dynRenameBranches Δ adtId ρ (scrubAllocIdsBranches bs)
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynRenameBranches, scrubAllocIdsBranches,
      scrubAllocIds_dynRename Δ (liftRen (branchArity Δ adtId vi) ρ) b,
      scrubAllocIds_dynRenameBranches Δ adtId ρ bs]

theorem scrubAllocIds_dynRenameOpt (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (o : Option DynExpr), scrubAllocIdsOpt (dynRenameOpt Δ ρ o) = dynRenameOpt Δ ρ (scrubAllocIdsOpt o)
  | none => rfl
  | some e => by simp [dynRenameOpt, scrubAllocIdsOpt, scrubAllocIds_dynRename Δ ρ e]

theorem scrubAllocIds_dynRenameBodies (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (ρ : Nat → Nat) (bs : List DynExpr),
      scrubAllocIdsList (dynRenameBodies Δ ars nRec ρ bs) = dynRenameBodies Δ ars nRec ρ (scrubAllocIdsList bs)
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [dynRenameBodies, scrubAllocIdsList,
      scrubAllocIds_dynRename Δ (liftRen nRec ρ) b,
      scrubAllocIds_dynRenameBodies Δ [] nRec ρ bs]
  | ar :: ars, nRec, ρ, b :: bs => by
    simp [dynRenameBodies, scrubAllocIdsList,
      scrubAllocIds_dynRename Δ (liftRen (ar + nRec) ρ) b,
      scrubAllocIds_dynRenameBodies Δ ars nRec ρ bs]
end

theorem scrubAllocIds_dynLiftN (Δ : Adts) (k : Nat) (σ : Nat → DynExpr) (i : Nat) :
    scrubAllocIds (dynLiftN Δ k σ i) = dynLiftN Δ k (fun j => scrubAllocIds (σ j)) i := by
  unfold dynLiftN
  by_cases hi : i < k
  · simp [hi, scrubAllocIds]
  · simp [hi, scrubAllocIds_dynRename]

mutual
theorem scrubAllocIds_dynSubst (Δ : Adts) :
    ∀ (σ : Nat → DynExpr) (e : DynExpr),
      scrubAllocIds (dynSubst Δ σ e) = dynSubst Δ (fun i => scrubAllocIds (σ i)) (scrubAllocIds e)
  | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit => rfl
  | σ, .bvar i => rfl
  | σ, .lam ar b => by
    simp only [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ (dynLiftN Δ ar σ) b]
    exact congrArg (DynExpr.lam ar) (dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ ar σ) (scrubAllocIds b))
  | σ, .recLam ars bs idx => by
    simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstBodies Δ ars ars.length σ bs]
  | σ, .letrec ars bs b => by
    simp only [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstBodies Δ ars ars.length σ bs,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ ars.length σ) b, DynExpr.letrec.injEq, true_and]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ ars.length σ) (scrubAllocIds b)
  | σ, .methVal b => by
    simp only [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ (dynLiftN Δ 1 σ) b]
    exact congrArg DynExpr.methVal (dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ 1 σ) (scrubAllocIds b))
  | σ, .tuple opt es => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstExprs Δ σ es]
  | σ, .tupleGet e idx => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ e]
  | σ, .record opt fs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstFields Δ σ fs]
  | σ, .recExtend b u => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubstFields Δ σ u]
  | σ, .getField e k => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ e]
  | σ, .getFieldDirect e k => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ e]
  | σ, .rowLit opt fs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstFields Δ σ fs]
  | σ, .rowLit1 a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rowGet a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rowHas a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rowColCount a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .rowColNameN a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableLit opt cs rs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstRows Δ σ rs]
  | σ, .tableEmpty1 a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .tableEmptyFromRow a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .tableLen a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .tableColCount a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .tableColNameN a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableRowN a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableCell a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .tableCellIndex a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .tableRow a bs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubstExprs Δ σ bs]
  | σ, .tableEmpty a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .tableAddRow a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableStack a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableHConcat a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableReplaceCol a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .tableDrop a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tableRename a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .tableSelect a bs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubstExprs Δ σ bs]
  | σ, .allocRef a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .deref a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .setRef a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rawArrayLit es => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstExprs Δ σ es]
  | σ, .rawArrayOf a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rawArrayGet a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .rawArraySet a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .rawArrayLen a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .adtCtor a v opt es => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstExprs Δ σ es]
  | σ, .cases_ a s bs eb => by
    simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ s,
      scrubAllocIds_dynSubstBranches Δ a σ bs, scrubAllocIds_dynSubstOpt Δ σ eb]
  | σ, .isAdt _ a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .isVariant _ _ a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .asTag _ a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .app a bs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubstExprs Δ σ bs]
  | σ, .primApp _ bs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstExprs Δ σ bs]
  | σ, .eqStep _ _ _ bs => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubstExprs Δ σ bs]
  | σ, .let_ a b => by
    simp only [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ 1 σ) b, DynExpr.let_.injEq, true_and]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ 1 σ) (scrubAllocIds b)
  | σ, .if_ a b c => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b, scrubAllocIds_dynSubst Δ σ c]
  | σ, .seq a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .tryCatch a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]
  | σ, .raise a => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a]
  | σ, .refineCast _ a b => by
    simp only [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ 1 σ) b, DynExpr.refineCast.injEq, true_and]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ 1 σ) (scrubAllocIds b)
  | σ, .refineCheck _ a b => by simp [dynSubst, scrubAllocIds, scrubAllocIds_dynSubst Δ σ a, scrubAllocIds_dynSubst Δ σ b]

theorem scrubAllocIds_dynSubstExprs (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ (es : List DynExpr),
      scrubAllocIdsList (dynSubstExprs Δ σ es) = dynSubstExprs Δ (fun i => scrubAllocIds (σ i)) (scrubAllocIdsList es)
  | [] => rfl
  | e :: es => by simp [dynSubstExprs, scrubAllocIdsList, scrubAllocIds_dynSubst Δ σ e, scrubAllocIds_dynSubstExprs Δ σ es]

theorem scrubAllocIds_dynSubstFields (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ (fs : List (PString × DynExpr)),
      scrubAllocIdsFields (dynSubstFields Δ σ fs) = dynSubstFields Δ (fun i => scrubAllocIds (σ i)) (scrubAllocIdsFields fs)
  | [] => rfl
  | (_, e) :: fs => by simp [dynSubstFields, scrubAllocIdsFields, scrubAllocIds_dynSubst Δ σ e, scrubAllocIds_dynSubstFields Δ σ fs]

theorem scrubAllocIds_dynSubstRows (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ (rs : List (List DynExpr)),
      scrubAllocIdsRows (dynSubstRows Δ σ rs) = dynSubstRows Δ (fun i => scrubAllocIds (σ i)) (scrubAllocIdsRows rs)
  | [] => rfl
  | r :: rs => by simp [dynSubstRows, scrubAllocIdsRows, scrubAllocIds_dynSubstExprs Δ σ r, scrubAllocIds_dynSubstRows Δ σ rs]

theorem scrubAllocIds_dynSubstBranches (Δ : Adts) (adtId : Nat) (σ : Nat → DynExpr) :
    ∀ (bs : List (Nat × DynExpr)),
      scrubAllocIdsBranches (dynSubstBranches Δ adtId σ bs) =
        dynSubstBranches Δ adtId (fun i => scrubAllocIds (σ i)) (scrubAllocIdsBranches bs)
  | [] => rfl
  | (vi, b) :: bs => by
    simp only [dynSubstBranches, scrubAllocIdsBranches,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ (branchArity Δ adtId vi) σ) b,
      scrubAllocIds_dynSubstBranches Δ adtId σ bs, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ (branchArity Δ adtId vi) σ) (scrubAllocIds b)

theorem scrubAllocIds_dynSubstOpt (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ (o : Option DynExpr),
      scrubAllocIdsOpt (dynSubstOpt Δ σ o) = dynSubstOpt Δ (fun i => scrubAllocIds (σ i)) (scrubAllocIdsOpt o)
  | none => rfl
  | some e => by simp [dynSubstOpt, scrubAllocIdsOpt, scrubAllocIds_dynSubst Δ σ e]

theorem scrubAllocIds_dynSubstBodies (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (σ : Nat → DynExpr) (bs : List DynExpr),
      scrubAllocIdsList (dynSubstBodies Δ ars nRec σ bs) =
        dynSubstBodies Δ ars nRec (fun i => scrubAllocIds (σ i)) (scrubAllocIdsList bs)
  | _, _, _, [] => rfl
  | [], nRec, σ, b :: bs => by
    simp only [dynSubstBodies, scrubAllocIdsList,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ nRec σ) b,
      scrubAllocIds_dynSubstBodies Δ [] nRec σ bs, List.cons.injEq, and_true]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ nRec σ) (scrubAllocIds b)
  | ar :: ars, nRec, σ, b :: bs => by
    simp only [dynSubstBodies, scrubAllocIdsList,
      scrubAllocIds_dynSubst Δ (dynLiftN Δ (ar + nRec) σ) b,
      scrubAllocIds_dynSubstBodies Δ ars nRec σ bs, List.cons.injEq, and_true]
    exact dynSubst_congr Δ (scrubAllocIds_dynLiftN Δ (ar + nRec) σ) (scrubAllocIds b)
end

theorem scrubAllocIdsList_eq_map : ∀ (vs : List DynExpr),
    scrubAllocIdsList vs = vs.map scrubAllocIds
  | [] => rfl
  | v :: vs => congrArg (scrubAllocIds v :: ·) (scrubAllocIdsList_eq_map vs)

@[simp] theorem length_scrubAllocIdsList (vs : List DynExpr) :
    (scrubAllocIdsList vs).length = vs.length := by
  rw [scrubAllocIdsList_eq_map, List.length_map]

theorem scrubAllocIds_dynSubstEnv (vs : List DynExpr) (i : Nat) :
    scrubAllocIds (dynSubstEnv vs i) = dynSubstEnv (scrubAllocIdsList vs) i := by
  unfold dynSubstEnv
  rw [scrubAllocIdsList_eq_map]
  by_cases hi : i < vs.length
  · simp [hi]
  · simp [hi, scrubAllocIds]

theorem scrubAllocIds_dynSubstList (Δ : Adts) (vs : List DynExpr) (e : DynExpr) :
    scrubAllocIds (dynSubstList Δ vs e) = dynSubstList Δ (scrubAllocIdsList vs) (scrubAllocIds e) := by
  unfold dynSubstList
  rw [scrubAllocIds_dynSubst]
  exact dynSubst_congr Δ (scrubAllocIds_dynSubstEnv vs) (scrubAllocIds e)

theorem ScrubSim.dynSubstList_congr (Δ : Adts) {vs1 vs2 : List DynExpr} {e1 e2 : DynExpr}
    (hvs : List.Forall₂ ScrubSim vs1 vs2) (he : ScrubSim e1 e2) :
    ScrubSim (dynSubstList Δ vs1 e1) (dynSubstList Δ vs2 e2) := by
  unfold ScrubSim at he ⊢
  rw [scrubAllocIds_dynSubstList, scrubAllocIds_dynSubstList,
      scrubAllocIdsList_iff_forall2.mpr hvs, he]

theorem scrubAllocIdsList_mkDynRecLams (arities : List Nat) (bodies : List DynExpr) :
    scrubAllocIdsList (mkDynRecLams arities bodies) =
      mkDynRecLams arities (scrubAllocIdsList bodies) := by
  rw [scrubAllocIdsList_eq_map]
  unfold mkDynRecLams
  rw [List.map_map]
  rfl

mutual
def dynGvarsBelow (L : Nat) : DynExpr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => true
  | .gvar i => decide (i < L)
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .raise b => dynGvarsBelow L b
  | .recLam _ bs _ | .tuple _ bs | .rawArrayLit bs | .adtCtor _ _ _ bs | .primApp _ bs | .eqStep _ _ _ bs =>
    dynGvarsBelowList L bs
  | .letrec _ bs b => dynGvarsBelowList L bs && dynGvarsBelow L b
  | .record _ fs | .rowLit _ fs => dynGvarsBelowFields L fs
  | .recExtend b u => dynGvarsBelow L b && dynGvarsBelowFields L u
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => dynGvarsBelow L a && dynGvarsBelow L b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => dynGvarsBelow L a && dynGvarsBelow L b && dynGvarsBelow L c
  | .tableLit _ _ rs => dynGvarsBelowRows L rs
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => dynGvarsBelow L t && dynGvarsBelowList L as_
  | .cases_ _ s bs eb => dynGvarsBelow L s && dynGvarsBelowBranches L bs && dynGvarsBelowOpt L eb

def dynGvarsBelowList (L : Nat) : List DynExpr → Bool
  | [] => true
  | e :: es => dynGvarsBelow L e && dynGvarsBelowList L es

def dynGvarsBelowFields (L : Nat) : List (PString × DynExpr) → Bool
  | [] => true
  | (_, e) :: fs => dynGvarsBelow L e && dynGvarsBelowFields L fs

def dynGvarsBelowRows (L : Nat) : List (List DynExpr) → Bool
  | [] => true
  | r :: rs => dynGvarsBelowList L r && dynGvarsBelowRows L rs

def dynGvarsBelowBranches (L : Nat) : List (Nat × DynExpr) → Bool
  | [] => true
  | (_, b) :: bs => dynGvarsBelow L b && dynGvarsBelowBranches L bs

def dynGvarsBelowOpt (L : Nat) : Option DynExpr → Bool
  | none => true
  | some e => dynGvarsBelow L e
end

mutual
theorem noDynCodeRefs_implies_dynGvarsBelow (L : Nat) :
    ∀ (e : DynExpr), noDynCodeRefs e = true → dynGvarsBelow L e = true
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => fun _ => rfl
  | .gvar _ | .cases_ _ _ _ _ => fun h => by cases h
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .raise b => fun h => noDynCodeRefs_implies_dynGvarsBelow L b h
  | .recLam _ bs _ | .tuple _ bs | .rawArrayLit bs | .adtCtor _ _ _ bs | .primApp _ bs | .eqStep _ _ _ bs =>
    noDynCodeRefsList_implies_dynGvarsBelowList L bs
  | .letrec _ bs b => fun h => by
    simp only [noDynCodeRefs, dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefsList_implies_dynGvarsBelowList L bs h.1, noDynCodeRefs_implies_dynGvarsBelow L b h.2⟩
  | .record _ fs | .rowLit _ fs =>
    noDynCodeRefsFields_implies_dynGvarsBelowFields L fs
  | .recExtend b u => fun h => by
    simp only [noDynCodeRefs, dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefs_implies_dynGvarsBelow L b h.1,
      noDynCodeRefsFields_implies_dynGvarsBelowFields L u h.2⟩
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => fun h => by
    simp only [noDynCodeRefs, dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefs_implies_dynGvarsBelow L a h.1, noDynCodeRefs_implies_dynGvarsBelow L b h.2⟩
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => fun h => by
    simp only [noDynCodeRefs, dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noDynCodeRefs_implies_dynGvarsBelow L a h.1.1, noDynCodeRefs_implies_dynGvarsBelow L b h.1.2⟩,
      noDynCodeRefs_implies_dynGvarsBelow L c h.2⟩
  | .tableLit _ _ rs => noDynCodeRefsRows_implies_dynGvarsBelowRows L rs
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => fun h => by
    simp only [noDynCodeRefs, dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefs_implies_dynGvarsBelow L t h.1,
      noDynCodeRefsList_implies_dynGvarsBelowList L as_ h.2⟩

theorem noDynCodeRefsList_implies_dynGvarsBelowList (L : Nat) :
    ∀ (xs : List DynExpr), noDynCodeRefsList xs = true → dynGvarsBelowList L xs = true
  | [] => fun _ => rfl
  | x :: xs => fun h => by
    simp only [noDynCodeRefsList, dynGvarsBelowList, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefs_implies_dynGvarsBelow L x h.1, noDynCodeRefsList_implies_dynGvarsBelowList L xs h.2⟩

theorem noDynCodeRefsFields_implies_dynGvarsBelowFields (L : Nat) :
    ∀ (fs : List (PString × DynExpr)), noDynCodeRefsFields fs = true → dynGvarsBelowFields L fs = true
  | [] => fun _ => rfl
  | (_, x) :: fs => fun h => by
    simp only [noDynCodeRefsFields, dynGvarsBelowFields, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefs_implies_dynGvarsBelow L x h.1, noDynCodeRefsFields_implies_dynGvarsBelowFields L fs h.2⟩

theorem noDynCodeRefsRows_implies_dynGvarsBelowRows (L : Nat) :
    ∀ (rs : List (List DynExpr)), noDynCodeRefsRows rs = true → dynGvarsBelowRows L rs = true
  | [] => fun _ => rfl
  | r :: rs => fun h => by
    simp only [noDynCodeRefsRows, dynGvarsBelowRows, Bool.and_eq_true] at h ⊢
    exact ⟨noDynCodeRefsList_implies_dynGvarsBelowList L r h.1, noDynCodeRefsRows_implies_dynGvarsBelowRows L rs h.2⟩
end

mutual
theorem dynGvarsBelow_scrubAllocIds (L : Nat) :
    ∀ (e : DynExpr), dynGvarsBelow L (scrubAllocIds e) = dynGvarsBelow L e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .raise b => dynGvarsBelow_scrubAllocIds L b
  | .recLam _ bs _ | .tuple _ bs | .rawArrayLit bs | .adtCtor _ _ _ bs | .primApp _ bs | .eqStep _ _ _ bs =>
    dynGvarsBelowList_scrubAllocIds L bs
  | .letrec _ bs b => by simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelowList_scrubAllocIds L bs, dynGvarsBelow_scrubAllocIds L b]
  | .record _ fs | .rowLit _ fs => dynGvarsBelowFields_scrubAllocIds L fs
  | .recExtend b u => by simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelow_scrubAllocIds L b, dynGvarsBelowFields_scrubAllocIds L u]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => by
    simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelow_scrubAllocIds L a, dynGvarsBelow_scrubAllocIds L b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => by
    simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelow_scrubAllocIds L a, dynGvarsBelow_scrubAllocIds L b, dynGvarsBelow_scrubAllocIds L c]
  | .tableLit _ _ rs => dynGvarsBelowRows_scrubAllocIds L rs
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => by
    simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelow_scrubAllocIds L t, dynGvarsBelowList_scrubAllocIds L as_]
  | .cases_ _ s bs eb => by
    simp [scrubAllocIds, dynGvarsBelow, dynGvarsBelow_scrubAllocIds L s, dynGvarsBelowBranches_scrubAllocIds L bs, dynGvarsBelowOpt_scrubAllocIds L eb]

theorem dynGvarsBelowList_scrubAllocIds (L : Nat) :
    ∀ (es : List DynExpr), dynGvarsBelowList L (scrubAllocIdsList es) = dynGvarsBelowList L es
  | [] => rfl
  | e :: es => by simp [scrubAllocIdsList, dynGvarsBelowList, dynGvarsBelow_scrubAllocIds L e, dynGvarsBelowList_scrubAllocIds L es]

theorem dynGvarsBelowFields_scrubAllocIds (L : Nat) :
    ∀ (fs : List (PString × DynExpr)), dynGvarsBelowFields L (scrubAllocIdsFields fs) = dynGvarsBelowFields L fs
  | [] => rfl
  | (_, e) :: fs => by simp [scrubAllocIdsFields, dynGvarsBelowFields, dynGvarsBelow_scrubAllocIds L e, dynGvarsBelowFields_scrubAllocIds L fs]

theorem dynGvarsBelowRows_scrubAllocIds (L : Nat) :
    ∀ (rs : List (List DynExpr)), dynGvarsBelowRows L (scrubAllocIdsRows rs) = dynGvarsBelowRows L rs
  | [] => rfl
  | r :: rs => by simp [scrubAllocIdsRows, dynGvarsBelowRows, dynGvarsBelowList_scrubAllocIds L r, dynGvarsBelowRows_scrubAllocIds L rs]

theorem dynGvarsBelowBranches_scrubAllocIds (L : Nat) :
    ∀ (bs : List (Nat × DynExpr)), dynGvarsBelowBranches L (scrubAllocIdsBranches bs) = dynGvarsBelowBranches L bs
  | [] => rfl
  | (_, b) :: bs => by simp [scrubAllocIdsBranches, dynGvarsBelowBranches, dynGvarsBelow_scrubAllocIds L b, dynGvarsBelowBranches_scrubAllocIds L bs]

theorem dynGvarsBelowOpt_scrubAllocIds (L : Nat) :
    ∀ (o : Option DynExpr), dynGvarsBelowOpt L (scrubAllocIdsOpt o) = dynGvarsBelowOpt L o
  | none => rfl
  | some e => dynGvarsBelow_scrubAllocIds L e
end

theorem ScrubSim.dynGvarsBelow_eq {e1 e2 : DynExpr} (h : ScrubSim e1 e2) (L : Nat) :
    dynGvarsBelow L e1 = dynGvarsBelow L e2 := by
  rw [← dynGvarsBelow_scrubAllocIds L e1, ← dynGvarsBelow_scrubAllocIds L e2, h]

mutual
theorem dynGvarsBelow_dynRename (L : Nat) (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : DynExpr), dynGvarsBelow L (dynRename Δ ρ e) = dynGvarsBelow L e
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit => rfl
  | ρ, .lam ar b => dynGvarsBelow_dynRename L Δ (liftRen ar ρ) b
  | ρ, .recLam ars bs _ => dynGvarsBelow_dynRenameBodies L Δ ars ars.length ρ bs
  | ρ, .letrec ars bs b => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRenameBodies L Δ ars ars.length ρ bs,
      dynGvarsBelow_dynRename L Δ (liftRen ars.length ρ) b]
  | ρ, .methVal b => dynGvarsBelow_dynRename L Δ (liftRen 1 ρ) b
  | ρ, .tuple _ es | ρ, .rawArrayLit es | ρ, .adtCtor _ _ _ es | ρ, .primApp _ es | ρ, .eqStep _ _ _ es =>
    dynGvarsBelowList_dynRename L Δ ρ es
  | ρ, .tupleGet b _ | ρ, .getField b _ | ρ, .getFieldDirect b _
  | ρ, .rowColCount b | ρ, .tableEmpty1 b | ρ, .tableEmptyFromRow b | ρ, .tableLen b | ρ, .tableColCount b | ρ, .tableEmpty b
  | ρ, .allocRef b | ρ, .deref b | ρ, .rawArrayLen b
  | ρ, .isAdt _ b | ρ, .isVariant _ _ b | ρ, .raise b => dynGvarsBelow_dynRename L Δ ρ b
  | ρ, .record _ fs | ρ, .rowLit _ fs => dynGvarsBelowFields_dynRename L Δ ρ fs
  | ρ, .recExtend b u => by simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ b, dynGvarsBelowFields_dynRename L Δ ρ u]
  | ρ, .rowLit1 a b | ρ, .rowGet a b | ρ, .rowHas a b | ρ, .rowColNameN a b
  | ρ, .tableColNameN a b | ρ, .tableRowN a b | ρ, .tableAddRow a b | ρ, .tableStack a b | ρ, .tableHConcat a b
  | ρ, .tableDrop a b | ρ, .setRef a b | ρ, .rawArrayOf a b | ρ, .rawArrayGet a b
  | ρ, .asTag _ a b | ρ, .seq a b | ρ, .tryCatch a b | ρ, .refineCheck _ a b => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ a, dynGvarsBelow_dynRename L Δ ρ b]
  | ρ, .let_ a b | ρ, .refineCast _ a b => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ a, dynGvarsBelow_dynRename L Δ (liftRen 1 ρ) b]
  | ρ, .tableCell a b c | ρ, .tableCellIndex a b c | ρ, .tableReplaceCol a b c | ρ, .tableRename a b c
  | ρ, .rawArraySet a b c | ρ, .if_ a b c => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ a, dynGvarsBelow_dynRename L Δ ρ b, dynGvarsBelow_dynRename L Δ ρ c]
  | ρ, .tableLit _ _ rs => dynGvarsBelowRows_dynRename L Δ ρ rs
  | ρ, .tableRow t as_ | ρ, .tableSelect t as_ | ρ, .app t as_ => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ t, dynGvarsBelowList_dynRename L Δ ρ as_]
  | ρ, .cases_ a s bs eb => by
    simp [dynRename, dynGvarsBelow, dynGvarsBelow_dynRename L Δ ρ s,
      dynGvarsBelowBranches_dynRename L Δ a ρ bs, dynGvarsBelowOpt_dynRename L Δ ρ eb]

theorem dynGvarsBelowList_dynRename (L : Nat) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr), dynGvarsBelowList L (dynRenameExprs Δ ρ es) = dynGvarsBelowList L es
  | [] => rfl
  | e :: es => by simp [dynRenameExprs, dynGvarsBelowList, dynGvarsBelow_dynRename L Δ ρ e, dynGvarsBelowList_dynRename L Δ ρ es]

theorem dynGvarsBelowFields_dynRename (L : Nat) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)), dynGvarsBelowFields L (dynRenameFields Δ ρ fs) = dynGvarsBelowFields L fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynRenameFields, dynGvarsBelowFields, dynGvarsBelow_dynRename L Δ ρ e, dynGvarsBelowFields_dynRename L Δ ρ fs]

theorem dynGvarsBelowRows_dynRename (L : Nat) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)), dynGvarsBelowRows L (dynRenameRows Δ ρ rs) = dynGvarsBelowRows L rs
  | [] => rfl
  | r :: rs => by simp [dynRenameRows, dynGvarsBelowRows, dynGvarsBelowList_dynRename L Δ ρ r, dynGvarsBelowRows_dynRename L Δ ρ rs]

theorem dynGvarsBelowBranches_dynRename (L : Nat) (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × DynExpr)), dynGvarsBelowBranches L (dynRenameBranches Δ adtId ρ bs) = dynGvarsBelowBranches L bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynRenameBranches, dynGvarsBelowBranches,
      dynGvarsBelow_dynRename L Δ (liftRen (branchArity Δ adtId vi) ρ) b,
      dynGvarsBelowBranches_dynRename L Δ adtId ρ bs]

theorem dynGvarsBelowOpt_dynRename (L : Nat) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (o : Option DynExpr), dynGvarsBelowOpt L (dynRenameOpt Δ ρ o) = dynGvarsBelowOpt L o
  | none => rfl
  | some e => dynGvarsBelow_dynRename L Δ ρ e

theorem dynGvarsBelow_dynRenameBodies (L : Nat) (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (ρ : Nat → Nat) (bs : List DynExpr),
      dynGvarsBelowList L (dynRenameBodies Δ ars nRec ρ bs) = dynGvarsBelowList L bs
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [dynRenameBodies, dynGvarsBelowList, dynGvarsBelow_dynRename L Δ (liftRen nRec ρ) b,
      dynGvarsBelow_dynRenameBodies L Δ [] nRec ρ bs]
  | ar :: ars, nRec, ρ, b :: bs => by
    simp [dynRenameBodies, dynGvarsBelowList, dynGvarsBelow_dynRename L Δ (liftRen (ar + nRec) ρ) b,
      dynGvarsBelow_dynRenameBodies L Δ ars nRec ρ bs]
end

theorem dynGvarsBelow_dynLiftN {L : Nat} {Δ : Adts} {σ : Nat → DynExpr}
    (hσ : ∀ i, dynGvarsBelow L (σ i) = true) (k : Nat) (i : Nat) :
    dynGvarsBelow L (dynLiftN Δ k σ i) = true := by
  unfold dynLiftN
  by_cases hi : i < k
  · simp [hi, dynGvarsBelow]
  · simp [hi, dynGvarsBelow_dynRename, hσ]

mutual
theorem dynGvarsBelow_dynSubstAux {L : Nat} (Δ : Adts) :
    ∀ (e : DynExpr) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelow L e = true → dynGvarsBelow L (dynSubst Δ σ e) = true
  | .bvar i, _, hσ, _ => hσ i
  | .gvar _, _, _, h => h
  | .lit _, _, _, _ | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit, _, _, _ => rfl
  | .lam ar b, _, hσ, h => dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ ar) h
  | .recLam ars bs _, _, hσ, h => dynGvarsBelow_dynSubstBodiesAux Δ ars ars.length bs hσ h
  | .letrec ars bs b, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstBodiesAux Δ ars ars.length bs hσ h.1,
      dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ ars.length) h.2⟩
  | .methVal b, _, hσ, h => dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ 1) h
  | .tuple _ es, _, hσ, h | .rawArrayLit es, _, hσ, h | .adtCtor _ _ _ es, _, hσ, h
  | .primApp _ es, _, hσ, h | .eqStep _ _ _ es, _, hσ, h =>
    dynGvarsBelowList_dynSubstAux Δ es hσ h
  | .tupleGet b _, _, hσ, h | .getField b _, _, hσ, h | .getFieldDirect b _, _, hσ, h
  | .rowColCount b, _, hσ, h | .tableEmpty1 b, _, hσ, h | .tableEmptyFromRow b, _, hσ, h
  | .tableLen b, _, hσ, h | .tableColCount b, _, hσ, h | .tableEmpty b, _, hσ, h
  | .allocRef b, _, hσ, h | .deref b, _, hσ, h | .rawArrayLen b, _, hσ, h
  | .isAdt _ b, _, hσ, h | .isVariant _ _ b, _, hσ, h | .raise b, _, hσ, h =>
    dynGvarsBelow_dynSubstAux Δ b hσ h
  | .record _ fs, _, hσ, h | .rowLit _ fs, _, hσ, h => dynGvarsBelowFields_dynSubstAux Δ fs hσ h
  | .recExtend b u, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ b hσ h.1, dynGvarsBelowFields_dynSubstAux Δ u hσ h.2⟩
  | .rowLit1 a b, _, hσ, h | .rowGet a b, _, hσ, h | .rowHas a b, _, hσ, h | .rowColNameN a b, _, hσ, h
  | .tableColNameN a b, _, hσ, h | .tableRowN a b, _, hσ, h | .tableAddRow a b, _, hσ, h
  | .tableStack a b, _, hσ, h | .tableHConcat a b, _, hσ, h | .tableDrop a b, _, hσ, h
  | .setRef a b, _, hσ, h | .rawArrayOf a b, _, hσ, h | .rawArrayGet a b, _, hσ, h
  | .asTag _ a b, _, hσ, h | .seq a b, _, hσ, h | .tryCatch a b, _, hσ, h | .refineCheck _ a b, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ a hσ h.1, dynGvarsBelow_dynSubstAux Δ b hσ h.2⟩
  | .let_ a b, _, hσ, h | .refineCast _ a b, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ a hσ h.1, dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ 1) h.2⟩
  | .tableCell a b c, _, hσ, h | .tableCellIndex a b c, _, hσ, h | .tableReplaceCol a b c, _, hσ, h
  | .tableRename a b c, _, hσ, h | .rawArraySet a b c, _, hσ, h | .if_ a b c, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynGvarsBelow_dynSubstAux Δ a hσ h.1.1, dynGvarsBelow_dynSubstAux Δ b hσ h.1.2⟩,
      dynGvarsBelow_dynSubstAux Δ c hσ h.2⟩
  | .tableLit _ _ rs, _, hσ, h => dynGvarsBelowRows_dynSubstAux Δ rs hσ h
  | .tableRow t as_, _, hσ, h | .tableSelect t as_, _, hσ, h | .app t as_, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ t hσ h.1, dynGvarsBelowList_dynSubstAux Δ as_ hσ h.2⟩
  | .cases_ a s bs eb, _, hσ, h => by
    simp only [dynGvarsBelow, dynSubst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynGvarsBelow_dynSubstAux Δ s hσ h.1.1, dynGvarsBelowBranches_dynSubstAux Δ a bs hσ h.1.2⟩,
      dynGvarsBelowOpt_dynSubstAux Δ eb hσ h.2⟩

theorem dynGvarsBelowList_dynSubstAux {L : Nat} (Δ : Adts) :
    ∀ (es : List DynExpr) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowList L es = true → dynGvarsBelowList L (dynSubstExprs Δ σ es) = true
  | [], _, _, _ => rfl
  | e :: es, _, hσ, h => by
    simp only [dynGvarsBelowList, dynSubstExprs, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ e hσ h.1, dynGvarsBelowList_dynSubstAux Δ es hσ h.2⟩

theorem dynGvarsBelowFields_dynSubstAux {L : Nat} (Δ : Adts) :
    ∀ (fs : List (PString × DynExpr)) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowFields L fs = true → dynGvarsBelowFields L (dynSubstFields Δ σ fs) = true
  | [], _, _, _ => rfl
  | (_, e) :: fs, _, hσ, h => by
    simp only [dynGvarsBelowFields, dynSubstFields, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ e hσ h.1, dynGvarsBelowFields_dynSubstAux Δ fs hσ h.2⟩

theorem dynGvarsBelowRows_dynSubstAux {L : Nat} (Δ : Adts) :
    ∀ (rs : List (List DynExpr)) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowRows L rs = true → dynGvarsBelowRows L (dynSubstRows Δ σ rs) = true
  | [], _, _, _ => rfl
  | r :: rs, _, hσ, h => by
    simp only [dynGvarsBelowRows, dynSubstRows, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelowList_dynSubstAux Δ r hσ h.1, dynGvarsBelowRows_dynSubstAux Δ rs hσ h.2⟩

theorem dynGvarsBelowBranches_dynSubstAux {L : Nat} (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × DynExpr)) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowBranches L bs = true → dynGvarsBelowBranches L (dynSubstBranches Δ adtId σ bs) = true
  | [], _, _, _ => rfl
  | (vi, b) :: bs, _, hσ, h => by
    simp only [dynGvarsBelowBranches, dynSubstBranches, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ (branchArity Δ adtId vi)) h.1,
      dynGvarsBelowBranches_dynSubstAux Δ adtId bs hσ h.2⟩

theorem dynGvarsBelowOpt_dynSubstAux {L : Nat} (Δ : Adts) :
    ∀ (o : Option DynExpr) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowOpt L o = true → dynGvarsBelowOpt L (dynSubstOpt Δ σ o) = true
  | none, _, _, _ => rfl
  | some e, _, hσ, h => dynGvarsBelow_dynSubstAux Δ e hσ h

theorem dynGvarsBelow_dynSubstBodiesAux {L : Nat} (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (bs : List DynExpr) {σ : Nat → DynExpr},
      (∀ i, dynGvarsBelow L (σ i) = true) →
      dynGvarsBelowList L bs = true → dynGvarsBelowList L (dynSubstBodies Δ ars nRec σ bs) = true
  | _, _, [], _, _, _ => rfl
  | [], nRec, b :: bs, _, hσ, h => by
    simp only [dynGvarsBelowList, dynSubstBodies, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ nRec) h.1,
      dynGvarsBelow_dynSubstBodiesAux Δ [] nRec bs hσ h.2⟩
  | ar :: ars, nRec, b :: bs, _, hσ, h => by
    simp only [dynGvarsBelowList, dynSubstBodies, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_dynSubstAux Δ b (dynGvarsBelow_dynLiftN hσ (ar + nRec)) h.1,
      dynGvarsBelow_dynSubstBodiesAux Δ ars nRec bs hσ h.2⟩
end

theorem dynGvarsBelowList_iff_forall (L : Nat) :
    ∀ (es : List DynExpr), dynGvarsBelowList L es = true ↔ ∀ e ∈ es, dynGvarsBelow L e = true
  | [] => ⟨(fun _ _ hm => nomatch hm), fun _ => rfl⟩
  | x :: xs => by
    simp only [dynGvarsBelowList, Bool.and_eq_true, List.mem_cons, dynGvarsBelowList_iff_forall L xs]
    exact ⟨fun ⟨hx, hxs⟩ e hm => hm.elim (fun he => he ▸ hx) (hxs e),
           fun hall => ⟨hall x (Or.inl rfl), fun e hm => hall e (Or.inr hm)⟩⟩

theorem dynGvarsBelow_dynSubstList {L : Nat} (Δ : Adts) {vs : List DynExpr} {e : DynExpr}
    (hvs : dynGvarsBelowList L vs = true) (he : dynGvarsBelow L e = true) :
    dynGvarsBelow L (dynSubstList Δ vs e) = true := by
  refine dynGvarsBelow_dynSubstAux Δ e (fun i => ?_) he
  unfold dynSubstEnv
  by_cases hi : i < vs.length
  · simp only [hi, ↓reduceDIte]
    exact (dynGvarsBelowList_iff_forall L vs).mp hvs _ (List.getElem_mem hi)
  · simp [hi, dynGvarsBelow]

inductive PureRedPlus (Δ : Adts) (D : DynDefs) : Nat → DynExpr → Nat → DynExpr → Prop where
  | head {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr} :
      isDynVal e0 = false →
      (∀ σ : DynStore, dynStepFn Δ D σ a0 e0 = some (σ, a1, .step e1)) →
      PureRed Δ D a1 e1 a2 e2 →
      PureRedPlus Δ D a0 e0 a2 e2

theorem PureRedPlus.toPureRed {Δ : Adts} {D : DynDefs} {a0 a2 : Nat} {e0 e2 : DynExpr}
    (h : PureRedPlus Δ D a0 e0 a2 e2) : PureRed Δ D a0 e0 a2 e2 := by
  cases h with
  | head hnv hstep hrest => exact .head hnv hstep hrest

theorem PureRedPlus.single {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (hnv : isDynVal e0 = false)
    (hstep : ∀ σ : DynStore, dynStepFn Δ D σ a0 e0 = some (σ, a1, .step e1)) :
    PureRedPlus Δ D a0 e0 a1 e1 :=
  .head hnv hstep (.refl a1 e1)

theorem PureRedPlus.trans_pureRed {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : PureRedPlus Δ D a0 e0 a1 e1) (h2 : PureRed Δ D a1 e1 a2 e2) :
    PureRedPlus Δ D a0 e0 a2 e2 := by
  cases h1 with
  | head hnv hstep hrest => exact .head hnv hstep (hrest.trans h2)

theorem PureRed.trans_plus {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : PureRed Δ D a0 e0 a1 e1) (h2 : PureRedPlus Δ D a1 e1 a2 e2) :
    PureRedPlus Δ D a0 e0 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2).toPureRed

inductive PureRedN (Δ : Adts) (D : DynDefs) : Nat → Nat → DynExpr → Nat → DynExpr → Prop where
  | refl (alloc : Nat) (e : DynExpr) : PureRedN Δ D 0 alloc e alloc e
  | head {n a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr} :
      isDynVal e0 = false →
      (∀ σ : DynStore, dynStepFn Δ D σ a0 e0 = some (σ, a1, .step e1)) →
      PureRedN Δ D n a1 e1 a2 e2 →
      PureRedN Δ D (n + 1) a0 e0 a2 e2

theorem PureRed.toPureRedN {Δ : Adts} {D : DynDefs} {a0 a2 : Nat} {e0 e2 : DynExpr}
    (h : PureRed Δ D a0 e0 a2 e2) : ∃ n : Nat, PureRedN Δ D n a0 e0 a2 e2 := by
  induction h with
  | refl a e => exact ⟨0, .refl a e⟩
  | head hnv hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .head hnv hstep hn⟩

theorem PureRedN.toPureRed {Δ : Adts} {D : DynDefs} {n a0 a2 : Nat} {e0 e2 : DynExpr}
    (h : PureRedN Δ D n a0 e0 a2 e2) : PureRed Δ D a0 e0 a2 e2 := by
  induction h with
  | refl a e => exact .refl a e
  | head hnv hstep _ ih => exact .head hnv hstep ih

theorem PureRedN.strip_prefix {Δ : Adts} {D : DynDefs} {n a0 a1 a2 : Nat} {e0 e1 v : DynExpr}
    (hv : isDynVal v = true)
    (hfull : PureRedN Δ D n a0 e0 a2 v)
    (hpre : PureRed Δ D a0 e0 a1 e1) :
    ∃ m ≤ n, PureRedN Δ D m a1 e1 a2 v := by
  induction hpre generalizing n with
  | refl => exact ⟨n, Nat.le_refl n, hfull⟩
  | head hnv hstep _ ih =>
    cases hfull with
    | refl => rw [hv] at hnv; cases hnv
    | @head n' _ a1' _ _ e1' _ _ hstep' hrest' =>
      have hs1 := hstep []
      have hs2 := hstep' []
      rw [hs1] at hs2
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2
      rcases hs2 with ⟨_, rfl, rfl⟩
      obtain ⟨m, hle, hm⟩ := ih hrest'
      exact ⟨m, Nat.le_succ_of_le hle, hm⟩

def IsPureEvalCtx (Δ : Adts) (C : DynExpr → DynExpr) : Prop :=
  ∀ (D : DynDefs) {a0 a1 : Nat} {e e' : DynExpr},
    isDynVal e = false →
    (∀ σ : DynStore, dynStepFn Δ D σ a0 e = some (σ, a1, .step e')) →
    isDynVal (C e) = false ∧
    (∀ σ : DynStore, dynStepFn Δ D σ a0 (C e) = some (σ, a1, .step (C e')))

theorem IsPureEvalCtx.id (Δ : Adts) : IsPureEvalCtx Δ (fun x => x) :=
  fun _ {_ _ _ _} hnv hstep => ⟨hnv, hstep⟩

theorem IsPureEvalCtx.comp {Δ : Adts} {C1 C2 : DynExpr → DynExpr}
    (h1 : IsPureEvalCtx Δ C1) (h2 : IsPureEvalCtx Δ C2) :
    IsPureEvalCtx Δ (fun x => C1 (C2 x)) := by
  intro D a0 a1 e e' hnv hstep
  obtain ⟨hnv2, hstep2⟩ := h2 D hnv hstep
  exact h1 D hnv2 hstep2

theorem PureRed.congr_ctx {Δ : Adts} {D : DynDefs} {C : DynExpr → DynExpr}
    (hC : IsPureEvalCtx Δ C) {a0 a1 : Nat} {e e' : DynExpr}
    (h : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (C e) a1 (C e') := by
  induction h with
  | refl a x => exact .refl a (C x)
  | head hnv hstep _ ih =>
    obtain ⟨hnvC, hstepC⟩ := hC D hnv hstep
    exact .head hnvC hstepC ih

theorem PureRedPlus.congr_ctx {Δ : Adts} {D : DynDefs} {C : DynExpr → DynExpr}
    (hC : IsPureEvalCtx Δ C) {a0 a1 : Nat} {e e' : DynExpr}
    (h : PureRedPlus Δ D a0 e a1 e') :
    PureRedPlus Δ D a0 (C e) a1 (C e') := by
  cases h with
  | head hnv hstep hrest =>
    obtain ⟨hnvC, hstepC⟩ := hC D hnv hstep
    exact .head hnvC hstepC (hrest.congr_ctx hC)

theorem dynStepArgList_ctx_step {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {vs : List DynExpr} {e e' : DynExpr} {rest : List DynExpr}
    (hvs : isDynValList vs = true)
    (hnv : isDynVal e = false)
    (hstep : ∀ σ : DynStore, dynStepFn Δ D σ a0 e = some (σ, a1, .step e')) :
    ∀ σ : DynStore, dynStepArgList Δ D σ a0 (vs ++ e :: rest) = .stepped σ a1 vs e' rest := by
  intro σ
  induction vs with
  | nil => simp [dynStepArgList, hnv, hstep σ]
  | cons v vs' ih =>
    simp only [isDynValList, Bool.and_eq_true] at hvs
    simp [dynStepArgList, hvs.1, ih hvs.2]

theorem dynStepFieldList_ctx_step {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {vfs : List (PString × DynExpr)} {k : PString} {e e' : DynExpr} {rest : List (PString × DynExpr)}
    (hvfs : isDynValFields vfs = true)
    (hnv : isDynVal e = false)
    (hstep : ∀ σ : DynStore, dynStepFn Δ D σ a0 e = some (σ, a1, .step e')) :
    ∀ σ : DynStore, dynStepFieldList Δ D σ a0 (vfs ++ (k, e) :: rest) = .stepped σ a1 vfs k e' rest := by
  intro σ
  induction vfs with
  | nil => simp [dynStepFieldList, hnv, hstep σ]
  | cons kv vfs' ih =>
    rcases kv with ⟨fk, fv⟩
    simp only [isDynValFields, Bool.and_eq_true] at hvfs
    simp [dynStepFieldList, hvfs.1, ih hvfs.2]

theorem dynStepArgList_allVals_of_isDynValList (Δ : Adts) (D : DynDefs) (σ : DynStore) (a0 : Nat) :
    ∀ {vs : List DynExpr}, isDynValList vs = true → dynStepArgList Δ D σ a0 vs = .allVals
  | [], _ => rfl
  | _ :: _, h => by
    simp only [isDynValList, Bool.and_eq_true] at h
    simp [dynStepArgList, h.1, dynStepArgList_allVals_of_isDynValList Δ D σ a0 h.2]

theorem dynStepRowList_ctx_step {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {vrows : List (List DynExpr)} {vs : List DynExpr} {e e' : DynExpr}
    {restCells : List DynExpr} {restRows : List (List DynExpr)}
    (hvrows : isDynValRows vrows = true)
    (hvs : isDynValList vs = true)
    (hnv : isDynVal e = false)
    (hstep : ∀ σ : DynStore, dynStepFn Δ D σ a0 e = some (σ, a1, .step e')) :
    ∀ σ : DynStore,
      dynStepRowList Δ D σ a0 (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .stepped σ a1 vrows vs e' restCells restRows := by
  intro σ
  induction vrows with
  | nil =>
    simp [dynStepRowList, dynStepArgList_ctx_step hvs hnv hstep σ]
  | cons r rs ih =>
    simp only [isDynValRows, Bool.and_eq_true] at hvrows
    simp [dynStepRowList, dynStepArgList_allVals_of_isDynValList Δ D σ a0 hvrows.1, ih hvrows.2]

theorem scrubAllocIdsList_append : ∀ (xs ys : List DynExpr),
    scrubAllocIdsList (xs ++ ys) = scrubAllocIdsList xs ++ scrubAllocIdsList ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (scrubAllocIds x :: ·) (scrubAllocIdsList_append xs ys)

theorem scrubAllocIdsFields_append : ∀ (xs ys : List (PString × DynExpr)),
    scrubAllocIdsFields (xs ++ ys) = scrubAllocIdsFields xs ++ scrubAllocIdsFields ys
  | [], _ => rfl
  | (k, x) :: xs, ys => congrArg ((k, scrubAllocIds x) :: ·) (scrubAllocIdsFields_append xs ys)

theorem scrubAllocIdsRows_append : ∀ (xs ys : List (List DynExpr)),
    scrubAllocIdsRows (xs ++ ys) = scrubAllocIdsRows xs ++ scrubAllocIdsRows ys
  | [], _ => rfl
  | r :: xs, ys => congrArg (scrubAllocIdsList r :: ·) (scrubAllocIdsRows_append xs ys)

theorem getElem?_scrubAllocIdsList : ∀ (xs : List DynExpr) (i : Nat),
    (scrubAllocIdsList xs)[i]? = (xs[i]?).map scrubAllocIds
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getElem?_scrubAllocIdsList xs i

theorem getElem?_scrubAllocIdsFields : ∀ (fs : List (PString × DynExpr)) (i : Nat),
    (scrubAllocIdsFields fs)[i]? = (fs[i]?).map (fun (k, v) => (k, scrubAllocIds v))
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: fs, i + 1 => getElem?_scrubAllocIdsFields fs i

theorem getElem?_scrubAllocIdsRows : ∀ (rs : List (List DynExpr)) (i : Nat),
    (scrubAllocIdsRows rs)[i]? = (rs[i]?).map scrubAllocIdsList
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, i + 1 => getElem?_scrubAllocIdsRows rs i

theorem map_fst_scrubAllocIdsFields : ∀ (fs : List (PString × DynExpr)),
    (scrubAllocIdsFields fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (map_fst_scrubAllocIdsFields fs)

theorem map_snd_scrubAllocIdsFields : ∀ (fs : List (PString × DynExpr)),
    (scrubAllocIdsFields fs).map Prod.snd = scrubAllocIdsList (fs.map Prod.snd)
  | [] => rfl
  | (_, v) :: fs => congrArg (scrubAllocIds v :: ·) (map_snd_scrubAllocIdsFields fs)

@[simp] theorem length_scrubAllocIdsFields (fs : List (PString × DynExpr)) :
    (scrubAllocIdsFields fs).length = fs.length := by
  have h := congrArg List.length (map_fst_scrubAllocIdsFields fs)
  simpa using h

@[simp] theorem length_scrubAllocIdsRows : ∀ (rs : List (List DynExpr)),
    (scrubAllocIdsRows rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg (· + 1) (length_scrubAllocIdsRows rs)

theorem zip_scrubAllocIdsList : ∀ (cols : List PString) (vs : List DynExpr),
    cols.zip (scrubAllocIdsList vs) = scrubAllocIdsFields (cols.zip vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, v :: vs => congrArg ((c, scrubAllocIds v) :: ·) (zip_scrubAllocIdsList cs vs)

theorem lookupDynFieldExpr_scrubAllocIdsFields (k : PString) :
    ∀ (fs : List (PString × DynExpr)),
      lookupDynFieldExpr (scrubAllocIdsFields fs) k = (lookupDynFieldExpr fs k).map scrubAllocIds
  | [] => rfl
  | (fk, fv) :: fs => by
    dsimp only [scrubAllocIdsFields, lookupDynFieldExpr]
    cases (fk == k)
    · exact lookupDynFieldExpr_scrubAllocIdsFields k fs
    · rfl

theorem mergeDynRecExtend_scrubAllocIdsFields (vfs uvs : List (PString × DynExpr)) :
    mergeDynRecExtend (scrubAllocIdsFields vfs) (scrubAllocIdsFields uvs) =
      scrubAllocIdsFields (mergeDynRecExtend vfs uvs) := by
  have hrep : ∀ (xs : List (PString × DynExpr)),
      replaceDynRecExtendFields (scrubAllocIdsFields uvs) (scrubAllocIdsFields xs) =
        scrubAllocIdsFields (replaceDynRecExtendFields uvs xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, fv⟩
      dsimp only [scrubAllocIdsFields, replaceDynRecExtendFields]
      rw [lookupDynFieldExpr_scrubAllocIdsFields, ih]
      cases lookupDynFieldExpr uvs k <;> rfl
  have happ : ∀ (ys : List (PString × DynExpr)),
      appendDynRecExtendFields (scrubAllocIdsFields vfs) (scrubAllocIdsFields ys) =
        scrubAllocIdsFields (appendDynRecExtendFields vfs ys) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, uv⟩
      dsimp only [scrubAllocIdsFields, appendDynRecExtendFields]
      rw [lookupDynFieldExpr_scrubAllocIdsFields]
      cases lookupDynFieldExpr vfs k
      · exact congrArg ((k, scrubAllocIds uv) :: ·) ih
      · exact ih
  unfold mergeDynRecExtend
  rw [scrubAllocIdsFields_append, hrep vfs, happ uvs]

theorem evalDynRowColNameN_scrubAllocIdsFields (vfs : List (PString × DynExpr)) (nv : NumVal) :
    evalDynRowColNameN (scrubAllocIdsFields vfs) nv = evalDynRowColNameN vfs nv := by
  unfold evalDynRowColNameN
  rw [length_scrubAllocIdsFields]
  cases checkExactIndex nv vfs.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_scrubAllocIdsFields]
    cases vfs[i]? with
    | none => rfl
    | some kv => rcases kv with ⟨_, _⟩; rfl

theorem evalDynTableRowN_scrubAllocIdsRows (cols : List PString) (rows : List (List DynExpr)) (nv : NumVal) :
    evalDynTableRowN cols (scrubAllocIdsRows rows) nv =
      (evalDynTableRowN cols rows nv).map scrubAllocIdsFields := by
  unfold evalDynTableRowN
  rw [length_scrubAllocIdsRows]
  cases checkExactIndex nv rows.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_scrubAllocIdsRows]
    cases rows[i]? with
    | none => rfl
    | some r => dsimp only [Option.map, Except.map]; rw [zip_scrubAllocIdsList]

theorem evalDynTableCell_scrubAllocIdsRows (cols : List PString) (rows : List (List DynExpr))
    (nv : NumVal) (k : PString) :
    evalDynTableCell cols (scrubAllocIdsRows rows) nv k =
      (evalDynTableCell cols rows nv k).map scrubAllocIds := by
  unfold evalDynTableCell
  rw [length_scrubAllocIdsRows]
  cases checkExactIndex nv rows.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_scrubAllocIdsRows]
    cases rows[i]? with
    | none => cases findColIdx cols k <;> rfl
    | some r =>
      cases findColIdx cols k with
      | none => rfl
      | some j =>
        dsimp only [Option.map]
        rw [getElem?_scrubAllocIdsList]
        cases r[j]? <;> rfl

theorem evalDynTableCellIndex_scrubAllocIdsRows (cols : List PString) (rows : List (List DynExpr))
    (rnv cnv : NumVal) :
    evalDynTableCellIndex cols (scrubAllocIdsRows rows) rnv cnv =
      (evalDynTableCellIndex cols rows rnv cnv).map scrubAllocIds := by
  unfold evalDynTableCellIndex
  rw [length_scrubAllocIdsRows]
  cases checkExactIndex rnv rows.length with
  | error _ => rfl
  | ok i =>
    cases checkExactIndex cnv cols.length with
    | error _ => rfl
    | ok j =>
      dsimp only
      rw [getElem?_scrubAllocIdsRows]
      cases rows[i]? with
      | none => rfl
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_scrubAllocIdsList]
        cases r[j]? <;> rfl

theorem evalDynTableRow_scrubAllocIdsList (cols : List PString) (vs : List DynExpr) :
    evalDynTableRow cols (scrubAllocIdsList vs) =
      (evalDynTableRow cols vs).map scrubAllocIdsFields := by
  unfold evalDynTableRow
  rw [length_scrubAllocIdsList]
  by_cases h : (cols.length == vs.length) = true
  · simp [h, Except.map, zip_scrubAllocIdsList]
  · simp [h, Except.map]

theorem evalDynTableAddRow_scrubAllocIds (cols : List PString) (rows : List (List DynExpr))
    (vfs : List (PString × DynExpr)) :
    evalDynTableAddRow cols (scrubAllocIdsRows rows) (scrubAllocIdsFields vfs) =
      (evalDynTableAddRow cols rows vfs).map scrubAllocIdsRows := by
  unfold evalDynTableAddRow
  rw [map_fst_scrubAllocIdsFields, map_snd_scrubAllocIdsFields]
  by_cases h : (vfs.map Prod.fst == cols) = true
  · simp [h, Except.map, scrubAllocIdsRows_append, scrubAllocIdsRows]
  · simp [h, Except.map]

private theorem projectDynRow_scrubAllocIdsList (r : List DynExpr) :
    ∀ (js : List Nat),
      projectDynRow (scrubAllocIdsList r) js = (projectDynRow r js).map scrubAllocIdsList
  | [] => rfl
  | j :: js => by
    dsimp only [projectDynRow]
    rw [getElem?_scrubAllocIdsList, projectDynRow_scrubAllocIdsList r js]
    cases r[j]? <;> cases projectDynRow r js <;> rfl

private theorem projectDynRows_scrubAllocIdsRows (js : List Nat) :
    ∀ (rows : List (List DynExpr)),
      projectDynRows (scrubAllocIdsRows rows) js = (projectDynRows rows js).map scrubAllocIdsRows
  | [] => rfl
  | r :: rs => by
    dsimp only [scrubAllocIdsRows, projectDynRows]
    rw [projectDynRow_scrubAllocIdsList, projectDynRows_scrubAllocIdsRows js rs]
    cases projectDynRow r js <;> cases projectDynRows rs js <;> rfl

theorem evalDynTableStack_scrubAllocIdsRows (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) :
    evalDynTableStack cols1 (scrubAllocIdsRows rows1) cols2 (scrubAllocIdsRows rows2) =
      (evalDynTableStack cols1 rows1 cols2 rows2).map scrubAllocIdsRows := by
  unfold evalDynTableStack
  by_cases hlen : (cols1.length != cols2.length) = true
  · simp [hlen, Except.map]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases evalTableColIdxs cols2 cols1 with
    | none => rfl
    | some perm =>
      dsimp only
      rw [projectDynRows_scrubAllocIdsRows]
      cases projectDynRows rows2 perm with
      | none => rfl
      | some r2' => simp [Except.map, scrubAllocIdsRows_append]

private theorem hconcatDynRows_scrubAllocIdsRows :
    ∀ (r1 r2 : List (List DynExpr)),
      hconcatDynRows (scrubAllocIdsRows r1) (scrubAllocIdsRows r2) =
        (hconcatDynRows r1 r2).map scrubAllocIdsRows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as_, b :: bs => by
    dsimp only [scrubAllocIdsRows, hconcatDynRows]
    rw [hconcatDynRows_scrubAllocIdsRows as_ bs]
    cases hconcatDynRows as_ bs with
    | none => rfl
    | some rest => dsimp only [Option.map, scrubAllocIdsRows]; rw [scrubAllocIdsList_append]

theorem evalDynTableHConcat_scrubAllocIdsRows (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) :
    evalDynTableHConcat cols1 (scrubAllocIdsRows rows1) cols2 (scrubAllocIdsRows rows2) =
      (evalDynTableHConcat cols1 rows1 cols2 rows2).map scrubAllocIdsRows := by
  unfold evalDynTableHConcat
  by_cases hc : (!(cols2.all (fun c => !(cols1.contains c)))) = true
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [hconcatDynRows_scrubAllocIdsRows]
    cases hconcatDynRows rows1 rows2 <;> rfl

private theorem replaceColInDynRow_scrubAllocIds :
    ∀ (j : Nat) (v : DynExpr) (r : List DynExpr),
      replaceColInDynRow j (scrubAllocIds v) (scrubAllocIdsList r) =
        (replaceColInDynRow j v r).map scrubAllocIdsList
  | j, _, [] => by cases j <;> rfl
  | 0, _, _ :: _ => rfl
  | j + 1, v, c :: cs => by
    dsimp only [scrubAllocIdsList, replaceColInDynRow]
    rw [replaceColInDynRow_scrubAllocIds j v cs]
    cases replaceColInDynRow j v cs <;> rfl

private theorem replaceColInDynRows_scrubAllocIdsRows (j : Nat) :
    ∀ (rows vRows : List (List DynExpr)),
      replaceColInDynRows j (scrubAllocIdsRows rows) (scrubAllocIdsRows vRows) =
        (replaceColInDynRows j rows vRows).map scrubAllocIdsRows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, [] :: _ => rfl
  | _ :: _, (_ :: _ :: _) :: _ => rfl
  | r :: rs, [v] :: vrs => by
    dsimp only [scrubAllocIdsRows, scrubAllocIdsList, replaceColInDynRows]
    rw [replaceColInDynRow_scrubAllocIds, replaceColInDynRows_scrubAllocIdsRows j rs vrs]
    cases replaceColInDynRow j v r <;> cases replaceColInDynRows j rs vrs <;> rfl

theorem evalDynTableReplaceCol_scrubAllocIdsRows (cols : List PString) (rows : List (List DynExpr))
    (k : PString) (vCols : List PString) (vRows : List (List DynExpr)) :
    evalDynTableReplaceCol cols (scrubAllocIdsRows rows) k vCols (scrubAllocIdsRows vRows) =
      (evalDynTableReplaceCol cols rows k vCols vRows).map scrubAllocIdsRows := by
  unfold evalDynTableReplaceCol
  cases findColIdx cols k with
  | none => rfl
  | some j =>
    dsimp only
    by_cases hv : (vCols.length != 1) = true
    · simp [hv, Except.map]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      rw [replaceColInDynRows_scrubAllocIdsRows]
      cases replaceColInDynRows j rows vRows <;> rfl

private theorem dropIdxList_scrubAllocIdsList :
    ∀ (j : Nat) (r : List DynExpr),
      dropIdxList j (scrubAllocIdsList r) = scrubAllocIdsList (dropIdxList j r)
  | j, [] => by cases j <;> rfl
  | 0, _ :: _ => rfl
  | j + 1, c :: cs => congrArg (scrubAllocIds c :: ·) (dropIdxList_scrubAllocIdsList j cs)

private theorem map_dropIdxList_scrubAllocIdsRows (j : Nat) :
    ∀ (rows : List (List DynExpr)),
      (scrubAllocIdsRows rows).map (dropIdxList j) = scrubAllocIdsRows (rows.map (dropIdxList j))
  | [] => rfl
  | r :: rs =>
    congrArg₂ List.cons (dropIdxList_scrubAllocIdsList j r) (map_dropIdxList_scrubAllocIdsRows j rs)

theorem evalDynTableDrop_scrubAllocIdsRows (cols : List PString) (rows : List (List DynExpr)) (k : PString) :
    evalDynTableDrop cols (scrubAllocIdsRows rows) k =
      (evalDynTableDrop cols rows k).map (fun (cs, rs) => (cs, scrubAllocIdsRows rs)) := by
  unfold evalDynTableDrop
  cases findColIdx cols k with
  | none => rfl
  | some j => dsimp only [Except.map]; rw [map_dropIdxList_scrubAllocIdsRows]

private theorem extractDynStrList_scrubAllocIdsList :
    ∀ (vs : List DynExpr), extractDynStrList (scrubAllocIdsList vs) = extractDynStrList vs
  | [] => rfl
  | e :: es => by
    cases e <;> try rfl
    case lit l =>
      cases l <;> try rfl
      case str s =>
        dsimp only [scrubAllocIdsList, scrubAllocIds, extractDynStrList]
        rw [extractDynStrList_scrubAllocIdsList es]

theorem evalDynTableSelect_scrubAllocIds (cols : List PString) (rows : List (List DynExpr)) (vs : List DynExpr) :
    evalDynTableSelect cols (scrubAllocIdsRows rows) (scrubAllocIdsList vs) =
      (evalDynTableSelect cols rows vs).map (fun (cs, rs) => (cs, scrubAllocIdsRows rs)) := by
  unfold evalDynTableSelect
  rw [extractDynStrList_scrubAllocIdsList]
  cases extractDynStrList vs with
  | none => rfl
  | some cs =>
    dsimp only
    by_cases hc : (cs.isEmpty || !(distinctStrings cs)) = true
    · simp [hc, Except.map]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases evalTableColIdxs cols cs with
      | none => rfl
      | some idxs =>
        dsimp only
        rw [projectDynRows_scrubAllocIdsRows]
        cases projectDynRows rows idxs <;> rfl

theorem findDynCasesBranch_scrubAllocIdsBranches (vi : Nat) :
    ∀ (bs : List (Nat × DynExpr)),
      findDynCasesBranch (scrubAllocIdsBranches bs) vi = (findDynCasesBranch bs vi).map scrubAllocIds
  | [] => rfl
  | (vIdx, body) :: rest => by
    dsimp only [scrubAllocIdsBranches, findDynCasesBranch]
    cases (vIdx == vi)
    · exact findDynCasesBranch_scrubAllocIdsBranches vi rest
    · rfl

theorem isDynAdtMatch_scrubAllocIds (adtId : Nat) (v : DynExpr) :
    isDynAdtMatch adtId (scrubAllocIds v) = isDynAdtMatch adtId v := by
  cases v <;> try rfl
  case adtCtor a c opt vs => cases opt <;> rfl

theorem isDynVariantMatch_scrubAllocIds (adtId varIdx : Nat) (v : DynExpr) :
    isDynVariantMatch adtId varIdx (scrubAllocIds v) = isDynVariantMatch adtId varIdx v := by
  cases v <;> try rfl
  case adtCtor a c opt vs => cases opt <;> rfl

theorem extractDynGroundVal_scrubAllocIds (tag : GroundTag) (v : DynExpr) :
    extractDynGroundVal tag (scrubAllocIds v) = (extractDynGroundVal tag v).map scrubAllocIds := by
  cases tag <;> cases v <;> try rfl
  all_goals
    try (rename_i l; cases l <;> rfl)
  case adt0.adtCtor adtId a varIdx opt vs =>
    cases opt with
    | none => rfl
    | some _ =>
      dsimp only [scrubAllocIds, scrubOptAlloc, extractDynGroundVal]
      cases (a == adtId) <;> rfl

def scrubDynOutcome : DynStepOutcome → DynStepOutcome
  | .step e' => .step (scrubAllocIds e')
  | .err err optV => .err err (scrubAllocIdsOpt optV)

def mapScrubStepOut (a0 : Nat) : Option (DynStore × Nat × DynStepOutcome) → Option (DynStore × Nat × DynStepOutcome)
  | none => none
  | some (σ', a1, out) => some (σ', a1 - a0, scrubDynOutcome out)

@[simp] def mapScrubArgStep (a0 : Nat) : DynArgStepResult → DynArgStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vs e' rest =>
    .stepped σ' (a1 - a0) (scrubAllocIdsList vs) (scrubAllocIds e') (scrubAllocIdsList rest)
  | .errored σ' a1 err optV => .errored σ' (a1 - a0) err (scrubAllocIdsOpt optV)
  | .stuck => .stuck

@[simp] def mapScrubFieldStep (a0 : Nat) : DynFieldStepResult → DynFieldStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vfs k e' rest =>
    .stepped σ' (a1 - a0) (scrubAllocIdsFields vfs) k (scrubAllocIds e') (scrubAllocIdsFields rest)
  | .errored σ' a1 err optV => .errored σ' (a1 - a0) err (scrubAllocIdsOpt optV)
  | .stuck => .stuck

@[simp] def mapScrubRowStep (a0 : Nat) : DynRowStepResult → DynRowStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vrows vs e' restCells restRows =>
    .stepped σ' (a1 - a0) (scrubAllocIdsRows vrows) (scrubAllocIdsList vs) (scrubAllocIds e')
      (scrubAllocIdsList restCells) (scrubAllocIdsRows restRows)
  | .errored σ' a1 err optV => .errored σ' (a1 - a0) err (scrubAllocIdsOpt optV)
  | .stuck => .stuck

@[simp] def mapStepCtx (f : DynExpr → DynExpr) :
    Option (DynStore × Nat × DynStepOutcome) → Option (DynStore × Nat × DynStepOutcome)
  | some (σ', a1, .step u') => some (σ', a1, .step (f u'))
  | some (σ', a1, .err err optV) => some (σ', a1, .err err optV)
  | none => none

private theorem lift_scrubStep_ctx {a0 : Nat}
    (fScrub fOrig : DynExpr → DynExpr)
    (hcomm : ∀ u, scrubAllocIds (fOrig u) = fScrub (scrubAllocIds u))
    {resScrub resOrig : Option (DynStore × Nat × DynStepOutcome)} :
    resScrub = mapScrubStepOut a0 resOrig →
    (match resScrub with
     | some (σ', a1, .step u') => some (σ', a1, .step (fScrub u'))
     | some (σ', a1, .err err optV) => some (σ', a1, .err err optV)
     | none => none) =
    mapScrubStepOut a0
      (match resOrig with
       | some (σ', a1, .step u') => some (σ', a1, .step (fOrig u'))
       | some (σ', a1, .err err optV) => some (σ', a1, .err err optV)
       | none => none) := by
  intro ih
  change mapStepCtx fScrub resScrub = mapScrubStepOut a0 (mapStepCtx fOrig resOrig)
  rw [ih]
  cases resOrig with
  | none => rfl
  | some tr =>
    rcases tr with ⟨σ', a1, out⟩
    cases out with
    | step u' => dsimp only [mapScrubStepOut, scrubDynOutcome, mapStepCtx]; rw [hcomm]
    | err _ _ => rfl

set_option maxHeartbeats 1600000 in
mutual
theorem dynStepFn_scrubAllocIds (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool)
    (σ : DynStore) (a0 : Nat) :
    ∀ (e : DynExpr),
      rtDynStoreFree defPure e = true →
      dynStepFn Δ (D.map scrubAllocIds) σ 0 (scrubAllocIds e) =
        mapScrubStepOut a0 (dynStepFn Δ D σ a0 e)
  | .bvar _, _ | .lit _, _ | .lam _ _, _ | .recLam _ _ _, _
  | .methVal _, _ | .refVal _, _ | .arrVal _, _ => rfl
  | .allocRef _, hsf | .allocUninit, hsf | .deref _, hsf | .setRef _ _, hsf
  | .rawArrayLit _, hsf | .rawArrayOf _ _, hsf | .rawArrayGet _ _, hsf
  | .rawArraySet _ _ _, hsf | .rawArrayLen _, hsf
  | .eqStep _ _ _ _, hsf | .tryCatch _ _, hsf => by cases hsf
  | .gvar i, _ => by
    dsimp only [scrubAllocIds, dynStepFn]
    rw [List.getElem?_map]
    cases D[i]? <;> simp [mapScrubStepOut, scrubDynOutcome]
  | .letrec ars bs b, _ => by
    dsimp only [scrubAllocIds, dynStepFn, mapScrubStepOut, scrubDynOutcome]
    rw [Nat.sub_self, scrubAllocIds_dynSubstList, scrubAllocIdsList_mkDynRecLams]
  | .tuple opt es, hsf => by
    dsimp only [scrubAllocIds]
    unfold dynStepFn
    rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 es hsf]
    cases dynStepArgList Δ D σ a0 es with
    | allVals =>
      cases opt <;> simp [scrubOptAlloc, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vs e' rest =>
      simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsList_append, scrubAllocIdsList]
    | errored _ _ _ _ | stuck => rfl
  | .tupleGet x idx, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x <;> try rfl
      case tuple opt vs =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValList_scrubAllocIds, getElem?_scrubAllocIdsList]
          by_cases hvl : isDynValList vs = true
          · simp only [hvl, ↓reduceIte]
            cases vs[idx]? <;> simp [mapScrubStepOut, scrubDynOutcome]
          · simp [hvl, mapScrubStepOut]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tupleGet u idx) (fun u => .tupleGet u idx)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .record opt fs, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [dynStepFieldList_scrubAllocIds Δ D defPure σ a0 fs hsf]
    cases dynStepFieldList Δ D σ a0 fs with
    | allVals =>
      cases opt <;> simp [scrubOptAlloc, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vfs k e' rest =>
      simp [mapScrubFieldStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsFields_append, scrubAllocIdsFields]
    | errored _ _ _ _ | stuck => rfl
  | .recExtend base updates, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvb : isDynVal base = true
    · simp only [hvb, ↓reduceIte]
      rw [dynStepFieldList_scrubAllocIds Δ D defPure σ a0 updates hsf.2]
      cases dynStepFieldList Δ D σ a0 updates with
      | allVals =>
        dsimp only [mapScrubFieldStep]
        cases base <;> try rfl
        case record opt vfs =>
          cases opt with
          | none => rfl
          | some _ =>
            dsimp only [scrubAllocIds, scrubOptAlloc]
            rw [isDynValFields_scrubAllocIds, mergeDynRecExtend_scrubAllocIdsFields]
            by_cases hvf : isDynValFields vfs = true
            · simp [hvf, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc]
            · simp [hvf, mapScrubStepOut]
      | stepped σ' a1 uvs k e' rest =>
        simp [mapScrubFieldStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
          scrubAllocIdsFields_append, scrubAllocIdsFields]
      | errored _ _ _ _ | stuck => rfl
    · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .recExtend u (scrubAllocIdsFields updates))
        (fun u => .recExtend u updates) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 base hsf.1)
  | .getField x k, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x <;> try rfl
      case record opt vfs =>
        cases opt with
        | none => rfl
        | some id =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValFields_scrubAllocIds, lookupDynFieldExpr_scrubAllocIdsFields]
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte]
            cases hlk : lookupDynFieldExpr vfs k with
            | none => rfl
            | some fv =>
              cases fv <;>
                simp [bindDynMethodSelf, scrubAllocIds, scrubOptAlloc, scrubAllocIds_dynSubstList,
                  scrubAllocIdsList, mapScrubStepOut, scrubDynOutcome]
          · simp [hvf, mapScrubStepOut]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .getField u k) (fun u => .getField u k)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .getFieldDirect x k, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x <;> try rfl
      case record opt vfs =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValFields_scrubAllocIds, lookupDynFieldExpr_scrubAllocIdsFields]
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte]
            cases hlk : lookupDynFieldExpr vfs k with
            | none => rfl
            | some fv => cases fv <;> simp [scrubAllocIds, mapScrubStepOut, scrubDynOutcome]
          · simp [hvf, mapScrubStepOut]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .getFieldDirect u k) (fun u => .getFieldDirect u k)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .rowLit opt fs, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [dynStepFieldList_scrubAllocIds Δ D defPure σ a0 fs hsf]
    cases dynStepFieldList Δ D σ a0 fs with
    | allVals =>
      cases opt <;> simp [scrubOptAlloc, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vfs k e' rest =>
      simp [mapScrubFieldStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsFields_append, scrubAllocIdsFields]
    | errored _ _ _ _ | stuck => rfl
  | .rowLit1 col val, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isDynVal val = true
      · simp only [hvv, ↓reduceIte]
        cases col <;> try rfl
        case lit l =>
          cases l <;> simp [scrubAllocIds, scrubOptAlloc, scrubAllocIdsFields, mapScrubStepOut, scrubDynOutcome]
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.rowLit1 (scrubAllocIds col)) (DynExpr.rowLit1 col)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 val hsf.2)
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .rowLit1 u (scrubAllocIds val)) (fun u => .rowLit1 u val)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.1)
  | .rowGet row col, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        cases row <;> try rfl
        case rowLit opt vfs =>
          cases opt with
          | none => rfl
          | some _ =>
            cases col <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case str k =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValFields_scrubAllocIds, lookupDynFieldExpr_scrubAllocIdsFields]
                by_cases hvf : isDynValFields vfs = true
                · simp only [hvf, ↓reduceIte]
                  cases lookupDynFieldExpr vfs k <;> simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
                · simp [hvf, mapScrubStepOut]
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.rowGet (scrubAllocIds row)) (DynExpr.rowGet row)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .rowGet u (scrubAllocIds col)) (fun u => .rowGet u col)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf.1)
  | .rowHas row col, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        cases row <;> try rfl
        case rowLit opt vfs =>
          cases opt with
          | none => rfl
          | some _ =>
            cases col <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case str k =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValFields_scrubAllocIds, lookupDynFieldExpr_scrubAllocIdsFields]
                by_cases hvf : isDynValFields vfs = true
                · simp [hvf, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
                · simp [hvf, mapScrubStepOut]
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.rowHas (scrubAllocIds row)) (DynExpr.rowHas row)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .rowHas u (scrubAllocIds col)) (fun u => .rowHas u col)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf.1)
  | .rowColCount row, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row <;> try rfl
      case rowLit opt vfs =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValFields_scrubAllocIds, length_scrubAllocIdsFields]
          by_cases hvf : isDynValFields vfs = true <;> simp [hvf, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.rowColCount DynExpr.rowColCount
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf)
  | .rowColNameN row idx, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases row <;> try rfl
        case rowLit opt vfs =>
          cases opt with
          | none => rfl
          | some _ =>
            cases idx <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case num nv =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValFields_scrubAllocIds, evalDynRowColNameN_scrubAllocIdsFields]
                by_cases hvf : isDynValFields vfs = true
                · simp only [hvf, ↓reduceIte]
                  cases evalDynRowColNameN vfs nv <;>
                    simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubAllocIdsOpt]
                · simp [hvf, mapScrubStepOut]
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.rowColNameN (scrubAllocIds row)) (DynExpr.rowColNameN row)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 idx hsf.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .rowColNameN u (scrubAllocIds idx)) (fun u => .rowColNameN u idx)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf.1)
  | .tableLit opt cols rows, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [dynStepRowList_scrubAllocIds Δ D defPure σ a0 rows hsf]
    cases dynStepRowList Δ D σ a0 rows with
    | allVals =>
      cases opt <;> simp [scrubOptAlloc, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vrows vs e' restCells restRows =>
      simp [mapScrubRowStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsRows_append, scrubAllocIdsRows, scrubAllocIdsList_append, scrubAllocIdsList]
    | errored _ _ _ _ | stuck => rfl
  | .tableEmpty1 col, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      cases col <;> try rfl
      case lit l =>
        cases l <;> simp [scrubAllocIds, scrubOptAlloc, scrubAllocIdsRows, mapScrubStepOut, scrubDynOutcome]
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.tableEmpty1 DynExpr.tableEmpty1
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf)
  | .tableEmptyFromRow row, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row <;> try rfl
      case rowLit opt vfs =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValFields_scrubAllocIds, map_fst_scrubAllocIdsFields]
          by_cases hvf : isDynValFields vfs = true <;>
            simp [hvf, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsRows]
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.tableEmptyFromRow DynExpr.tableEmptyFromRow
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf)
  | .tableLen tbl, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl <;> try rfl
      case tableLit opt cols rows =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValRows_scrubAllocIds, length_scrubAllocIdsRows]
          by_cases hvr : isDynValRows rows = true <;> simp [hvr, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.tableLen DynExpr.tableLen
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf)
  | .tableColCount tbl, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl <;> try rfl
      case tableLit opt cols rows =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValRows_scrubAllocIds]
          by_cases hvr : isDynValRows rows = true <;> simp [hvr, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.tableColCount DynExpr.tableColCount
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf)
  | .tableColNameN tbl idx, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl <;> try rfl
        case tableLit opt cols rows =>
          cases opt with
          | none => rfl
          | some _ =>
            cases idx <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case num nv =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds]
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte]
                  cases evalTableColNameN cols nv <;>
                    simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubAllocIdsOpt]
                · simp [hvr, mapScrubStepOut]
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableColNameN (scrubAllocIds tbl)) (DynExpr.tableColNameN tbl)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 idx hsf.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableColNameN u (scrubAllocIds idx)) (fun u => .tableColNameN u idx)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .tableRowN tbl idx, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl <;> try rfl
        case tableLit opt cols rows =>
          cases opt with
          | none => rfl
          | some _ =>
            cases idx <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case num nv =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds, evalDynTableRowN_scrubAllocIdsRows]
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte]
                  cases evalDynTableRowN cols rows nv <;>
                    simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                · simp [hvr, mapScrubStepOut]
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableRowN (scrubAllocIds tbl)) (DynExpr.tableRowN tbl)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 idx hsf.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableRowN u (scrubAllocIds idx)) (fun u => .tableRowN u idx)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .tableCell tbl rowIdx col, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isDynVal col = true
        · simp only [hvc, ↓reduceIte]
          cases tbl <;> try rfl
          case tableLit opt cols rows =>
            cases opt with
            | none => rfl
            | some _ =>
              cases rowIdx <;> try rfl
              case lit lr =>
                cases lr <;> try rfl
                case num nv =>
                  cases col <;> try rfl
                  case lit lc =>
                    cases lc <;> try rfl
                    case str k =>
                      dsimp only [scrubAllocIds, scrubOptAlloc]
                      rw [isDynValRows_scrubAllocIds, evalDynTableCell_scrubAllocIdsRows]
                      by_cases hvrs : isDynValRows rows = true
                      · simp only [hvrs, ↓reduceIte]
                        cases evalDynTableCell cols rows nv k <;>
                          simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
                      · simp [hvrs, mapScrubStepOut]
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          exact lift_scrubStep_ctx (DynExpr.tableCell (scrubAllocIds tbl) (scrubAllocIds rowIdx))
            (DynExpr.tableCell tbl rowIdx) (fun _ => rfl)
            (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.2)
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (fun u => .tableCell (scrubAllocIds tbl) u (scrubAllocIds col))
          (fun u => .tableCell tbl u col) (fun _ => rfl)
          (dynStepFn_scrubAllocIds Δ D defPure σ a0 rowIdx hsf.1.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableCell u (scrubAllocIds rowIdx) (scrubAllocIds col))
        (fun u => .tableCell u rowIdx col) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1.1)
  | .tableCellIndex tbl rowIdx colIdx, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isDynVal colIdx = true
        · simp only [hvc, ↓reduceIte]
          cases tbl <;> try rfl
          case tableLit opt cols rows =>
            cases opt with
            | none => rfl
            | some _ =>
              cases rowIdx <;> try rfl
              case lit lr =>
                cases lr <;> try rfl
                case num rnv =>
                  cases colIdx <;> try rfl
                  case lit lc =>
                    cases lc <;> try rfl
                    case num cnv =>
                      dsimp only [scrubAllocIds, scrubOptAlloc]
                      rw [isDynValRows_scrubAllocIds, evalDynTableCellIndex_scrubAllocIdsRows]
                      by_cases hvrs : isDynValRows rows = true
                      · simp only [hvrs, ↓reduceIte]
                        cases evalDynTableCellIndex cols rows rnv cnv <;>
                          simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
                      · simp [hvrs, mapScrubStepOut]
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          exact lift_scrubStep_ctx (DynExpr.tableCellIndex (scrubAllocIds tbl) (scrubAllocIds rowIdx))
            (DynExpr.tableCellIndex tbl rowIdx) (fun _ => rfl)
            (dynStepFn_scrubAllocIds Δ D defPure σ a0 colIdx hsf.2)
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (fun u => .tableCellIndex (scrubAllocIds tbl) u (scrubAllocIds colIdx))
          (fun u => .tableCellIndex tbl u colIdx) (fun _ => rfl)
          (dynStepFn_scrubAllocIds Δ D defPure σ a0 rowIdx hsf.1.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableCellIndex u (scrubAllocIds rowIdx) (scrubAllocIds colIdx))
        (fun u => .tableCellIndex u rowIdx colIdx) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1.1)
  | .tableRow tbl args, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 args hsf.2]
      cases dynStepArgList Δ D σ a0 args with
      | allVals =>
        dsimp only [mapScrubArgStep]
        cases tbl <;> try rfl
        case tableLit opt cols rows =>
          cases opt with
          | none => rfl
          | some _ =>
            dsimp only [scrubAllocIds, scrubOptAlloc]
            rw [isDynValRows_scrubAllocIds, evalDynTableRow_scrubAllocIdsList]
            by_cases hvr : isDynValRows rows = true
            · simp only [hvr, ↓reduceIte]
              cases evalDynTableRow cols args <;>
                simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
            · simp [hvr, mapScrubStepOut]
      | stepped σ' a1 vs e' rest =>
        simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
          scrubAllocIdsList_append, scrubAllocIdsList]
      | errored _ _ _ _ | stuck => rfl
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableRow u (scrubAllocIdsList args)) (fun u => .tableRow u args)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .tableEmpty tbl, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl <;> try rfl
      case tableLit opt cols rows =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValRows_scrubAllocIds]
          by_cases hvr : isDynValRows rows = true <;>
            simp [hvr, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsRows]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.tableEmpty DynExpr.tableEmpty
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf)
  | .tableAddRow tbl row, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal row = true
      · simp only [hvr, ↓reduceIte]
        cases tbl <;> try rfl
        case tableLit opt1 cols rows =>
          cases opt1 with
          | none => rfl
          | some _ =>
            cases row <;> try rfl
            case rowLit opt2 vfs =>
              cases opt2 with
              | none => rfl
              | some _ =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds, isDynValFields_scrubAllocIds, evalDynTableAddRow_scrubAllocIds]
                by_cases hcond : (isDynValRows rows && isDynValFields vfs) = true
                · simp only [hcond, ↓reduceIte]
                  cases evalDynTableAddRow cols rows vfs <;>
                    simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                · simp [hcond, mapScrubStepOut]
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableAddRow (scrubAllocIds tbl)) (DynExpr.tableAddRow tbl)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 row hsf.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableAddRow u (scrubAllocIds row)) (fun u => .tableAddRow u row)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .tableStack t1 t2, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isDynVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 <;> try rfl
        case tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => rfl
          | some _ =>
            cases t2 <;> try rfl
            case tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => rfl
              | some _ =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds, isDynValRows_scrubAllocIds, evalDynTableStack_scrubAllocIdsRows]
                by_cases hcond : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases evalDynTableStack cols1 rows1 cols2 rows2 <;>
                    simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                · simp [hcond, mapScrubStepOut]
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableStack (scrubAllocIds t1)) (DynExpr.tableStack t1)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 t2 hsf.2)
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableStack u (scrubAllocIds t2)) (fun u => .tableStack u t2)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 t1 hsf.1)
  | .tableHConcat t1 t2, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isDynVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 <;> try rfl
        case tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => rfl
          | some _ =>
            cases t2 <;> try rfl
            case tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => rfl
              | some _ =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds, isDynValRows_scrubAllocIds, evalDynTableHConcat_scrubAllocIdsRows]
                by_cases hcond : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases evalDynTableHConcat cols1 rows1 cols2 rows2 <;>
                    simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                · simp [hcond, mapScrubStepOut]
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableHConcat (scrubAllocIds t1)) (DynExpr.tableHConcat t1)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 t2 hsf.2)
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableHConcat u (scrubAllocIds t2)) (fun u => .tableHConcat u t2)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 t1 hsf.1)
  | .tableReplaceCol tbl col valsTbl, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        by_cases hvv : isDynVal valsTbl = true
        · simp only [hvv, ↓reduceIte]
          cases tbl <;> try rfl
          case tableLit opt1 cols rows =>
            cases opt1 with
            | none => rfl
            | some _ =>
              cases col <;> try rfl
              case lit lc =>
                cases lc <;> try rfl
                case str k =>
                  cases valsTbl <;> try rfl
                  case tableLit opt2 vCols vRows =>
                    cases opt2 with
                    | none => rfl
                    | some _ =>
                      dsimp only [scrubAllocIds, scrubOptAlloc]
                      rw [isDynValRows_scrubAllocIds, isDynValRows_scrubAllocIds, evalDynTableReplaceCol_scrubAllocIdsRows]
                      by_cases hcond : (isDynValRows rows && isDynValRows vRows) = true
                      · simp only [hcond, ↓reduceIte]
                        cases evalDynTableReplaceCol cols rows k vCols vRows <;>
                          simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                      · simp [hcond, mapScrubStepOut]
        · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
          exact lift_scrubStep_ctx (DynExpr.tableReplaceCol (scrubAllocIds tbl) (scrubAllocIds col))
            (DynExpr.tableReplaceCol tbl col) (fun _ => rfl)
            (dynStepFn_scrubAllocIds Δ D defPure σ a0 valsTbl hsf.2)
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (fun u => .tableReplaceCol (scrubAllocIds tbl) u (scrubAllocIds valsTbl))
          (fun u => .tableReplaceCol tbl u valsTbl) (fun _ => rfl)
          (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.1.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableReplaceCol u (scrubAllocIds col) (scrubAllocIds valsTbl))
        (fun u => .tableReplaceCol u col valsTbl) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1.1)
  | .tableDrop tbl col, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl <;> try rfl
        case tableLit opt cols rows =>
          cases opt with
          | none => rfl
          | some _ =>
            cases col <;> try rfl
            case lit l =>
              cases l <;> try rfl
              case str k =>
                dsimp only [scrubAllocIds, scrubOptAlloc]
                rw [isDynValRows_scrubAllocIds, evalDynTableDrop_scrubAllocIdsRows]
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte]
                  cases hev : evalDynTableDrop cols rows k with
                  | error _ => simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
                  | ok pair =>
                    rcases pair with ⟨outC, outR⟩
                    simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc]
                · simp [hvr, mapScrubStepOut]
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.tableDrop (scrubAllocIds tbl)) (DynExpr.tableDrop tbl)
          (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 col hsf.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableDrop u (scrubAllocIds col)) (fun u => .tableDrop u col)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .tableRename tbl oldCol newCol, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvo : isDynVal oldCol = true
      · simp only [hvo, ↓reduceIte]
        by_cases hvn : isDynVal newCol = true
        · simp only [hvn, ↓reduceIte]
          cases tbl <;> try rfl
          case tableLit opt cols rows =>
            cases opt with
            | none => rfl
            | some _ =>
              cases oldCol <;> try rfl
              case lit lo =>
                cases lo <;> try rfl
                case str kOld =>
                  cases newCol <;> try rfl
                  case lit ln =>
                    cases ln <;> try rfl
                    case str kNew =>
                      dsimp only [scrubAllocIds, scrubOptAlloc]
                      rw [isDynValRows_scrubAllocIds]
                      by_cases hvr : isDynValRows rows = true
                      · simp only [hvr, ↓reduceIte]
                        cases evalTableRename cols kOld kNew <;>
                          simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc, scrubAllocIdsOpt]
                      · simp [hvr, mapScrubStepOut]
        · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
          exact lift_scrubStep_ctx (DynExpr.tableRename (scrubAllocIds tbl) (scrubAllocIds oldCol))
            (DynExpr.tableRename tbl oldCol) (fun _ => rfl)
            (dynStepFn_scrubAllocIds Δ D defPure σ a0 newCol hsf.2)
      · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (fun u => .tableRename (scrubAllocIds tbl) u (scrubAllocIds newCol))
          (fun u => .tableRename tbl u newCol) (fun _ => rfl)
          (dynStepFn_scrubAllocIds Δ D defPure σ a0 oldCol hsf.1.2)
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableRename u (scrubAllocIds oldCol) (scrubAllocIds newCol))
        (fun u => .tableRename u oldCol newCol) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1.1)
  | .tableSelect tbl colsExprs, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 colsExprs hsf.2]
      cases dynStepArgList Δ D σ a0 colsExprs with
      | allVals =>
        dsimp only [mapScrubArgStep]
        cases tbl <;> try rfl
        case tableLit opt cols rows =>
          cases opt with
          | none => rfl
          | some _ =>
            dsimp only [scrubAllocIds, scrubOptAlloc]
            rw [isDynValRows_scrubAllocIds, evalDynTableSelect_scrubAllocIds]
            by_cases hvr : isDynValRows rows = true
            · simp only [hvr, ↓reduceIte]
              cases hev : evalDynTableSelect cols rows colsExprs with
              | error _ => simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
              | ok pair =>
                rcases pair with ⟨outC, outR⟩
                simp [Except.map, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubOptAlloc]
            · simp [hvr, mapScrubStepOut]
      | stepped σ' a1 vs e' rest =>
        simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
          scrubAllocIdsList_append, scrubAllocIdsList]
      | errored _ _ _ _ | stuck => rfl
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .tableSelect u (scrubAllocIdsList colsExprs))
        (fun u => .tableSelect u colsExprs) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 tbl hsf.1)
  | .adtCtor adtId varIdx opt args, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 args hsf]
    cases dynStepArgList Δ D σ a0 args with
    | allVals =>
      cases opt <;> simp [scrubOptAlloc, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vs e' rest =>
      simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsList_append, scrubAllocIdsList]
    | errored _ _ _ _ | stuck => rfl
  | .cases_ adtId scrut branches elseBr, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvs : isDynVal scrut = true
    · simp only [hvs, ↓reduceIte]
      cases scrut <;> try rfl
      case adtCtor _ varIdx opt vs =>
        cases opt with
        | none => rfl
        | some _ =>
          dsimp only [scrubAllocIds, scrubOptAlloc]
          rw [isDynValList_scrubAllocIds, findDynCasesBranch_scrubAllocIdsBranches]
          by_cases hvl : isDynValList vs = true
          · simp only [hvl, ↓reduceIte]
            cases findDynCasesBranch branches varIdx with
            | some body =>
              simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIds_dynSubstList]
            | none =>
              cases elseBr <;> simp [scrubAllocIdsOpt, mapScrubStepOut, scrubDynOutcome]
          · simp [hvl, mapScrubStepOut]
    · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx
        (fun u => .cases_ adtId u (scrubAllocIdsBranches branches) (scrubAllocIdsOpt elseBr))
        (fun u => .cases_ adtId u branches elseBr) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 scrut hsf.1.1)
  | .isAdt adtId x, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp [hv, isDynAdtMatch_scrubAllocIds, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (DynExpr.isAdt adtId) (DynExpr.isAdt adtId)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .isVariant adtId varIdx x, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp [hv, isDynVariantMatch_scrubAllocIds, mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (DynExpr.isVariant adtId varIdx) (DynExpr.isVariant adtId varIdx)
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .asTag tag s elseE, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvs : isDynVal s = true
    · simp only [hvs, ↓reduceIte]
      rw [extractDynGroundVal_scrubAllocIds]
      cases extractDynGroundVal tag s <;> simp [mapScrubStepOut, scrubDynOutcome]
    · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .asTag tag u (scrubAllocIds elseE))
        (fun u => .asTag tag u elseE) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 s hsf.1)
  | .app fn args, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvf : isDynVal fn = true
    · simp only [hvf, ↓reduceIte]
      rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 args hsf.2]
      cases dynStepArgList Δ D σ a0 args with
      | allVals =>
        dsimp only [mapScrubArgStep]
        cases fn <;> try rfl
        case lam arity body =>
          dsimp only [scrubAllocIds]
          rw [length_scrubAllocIdsList]
          by_cases hlen : (args.length == arity) = true
          · simp [hlen, mapScrubStepOut, scrubDynOutcome, scrubAllocIds_dynSubstList]
          · simp [hlen, mapScrubStepOut]
        case recLam arities bodies idx =>
          dsimp only [scrubAllocIds]
          rw [length_scrubAllocIdsList, getElem?_scrubAllocIdsList]
          by_cases hsb : (arities.length == bodies.length) = true
          · simp only [hsb, ↓reduceIte]
            cases arities[idx]? with
            | none => rfl
            | some arity =>
              cases bodies[idx]? with
              | none => rfl
              | some fbody =>
                dsimp only [Option.map]
                rw [length_scrubAllocIdsList]
                by_cases hlen : (args.length == arity) = true
                · simp [hlen, mapScrubStepOut, scrubDynOutcome, scrubAllocIds_dynSubstList,
                    scrubAllocIdsList_append, scrubAllocIdsList_mkDynRecLams]
                · simp [hlen, mapScrubStepOut]
          · simp [hsb, mapScrubStepOut]
      | stepped σ' a1 vs e' rest =>
        simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
          scrubAllocIdsList_append, scrubAllocIdsList]
      | errored _ _ _ _ | stuck => rfl
    · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .app u (scrubAllocIdsList args))
        (fun u => .app u args) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 fn hsf.1)
  | .primApp p args, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn
    rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 args hsf.2]
    cases dynStepArgList Δ D σ a0 args with
    | allVals =>
      dsimp only [mapScrubArgStep]
      have hrel : List.Forall₂ ScrubSim (scrubAllocIdsList args) args :=
        scrubAllocIdsList_iff_forall2.mp (scrubAllocIdsList_idem args)
      rw [delta_step_congr_pure ScrubSim.purePrimRel Δ Δ σ σ p hsf.1 hrel]
      cases hδ : δ_step Δ σ p args with
      | none => rfl
      | some res =>
        cases res with
        | error _ => simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
        | ok v' =>
          obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hδ
          simp [mapScrubStepOut, scrubDynOutcome, scrubAllocIds]
    | stepped σ' a1 vs e' rest =>
      simp [mapScrubArgStep, mapScrubStepOut, scrubDynOutcome, scrubAllocIds,
        scrubAllocIdsList_append, scrubAllocIdsList]
    | errored _ _ _ _ | stuck => rfl
  | .let_ val body, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal val = true
    · simp [hv, mapScrubStepOut, scrubDynOutcome, scrubAllocIds_dynSubstList, scrubAllocIdsList]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .let_ u (scrubAllocIds body))
        (fun u => .let_ u body) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 val hsf.1)
  | .if_ cond tBr eBr, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hvc : isDynVal cond = true
    · simp only [hvc, ↓reduceIte]
      cases cond <;> try rfl
      case lit l =>
        cases l <;> try rfl
        case bool b => cases b <;> simp [scrubAllocIds, mapScrubStepOut, scrubDynOutcome]
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .if_ u (scrubAllocIds tBr) (scrubAllocIds eBr))
        (fun u => .if_ u tBr eBr) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 cond hsf.1.1)
  | .seq e1 e2, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv1 : isDynVal e1 = true
    · simp [hv1, mapScrubStepOut, scrubDynOutcome]
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .seq u (scrubAllocIds e2))
        (fun u => .seq u e2) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 e1 hsf.1)
  | .raise x, hsf => by
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp [hv, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx DynExpr.raise DynExpr.raise
        (fun _ => rfl) (dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf)
  | .refineCast lbl val cond, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal val = true
    · simp [hv, mapScrubStepOut, scrubDynOutcome, scrubAllocIds, scrubAllocIds_dynSubstList, scrubAllocIdsList]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact lift_scrubStep_ctx (fun u => .refineCast lbl u (scrubAllocIds cond))
        (fun u => .refineCast lbl u cond) (fun _ => rfl)
        (dynStepFn_scrubAllocIds Δ D defPure σ a0 val hsf.1)
  | .refineCheck lbl val cond, hsf => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIds]; unfold dynStepFn; rw [isDynVal_scrubAllocIds, isDynVal_scrubAllocIds]
    by_cases hv : isDynVal val = true
    · simp only [hv, ↓reduceIte]
      by_cases hvc : isDynVal cond = true
      · simp only [hvc, ↓reduceIte]
        cases cond <;> try rfl
        case lit l =>
          cases l <;> try rfl
          case bool b => cases b <;> simp [scrubAllocIds, mapScrubStepOut, scrubDynOutcome, scrubAllocIdsOpt]
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_scrubStep_ctx (DynExpr.refineCheck lbl (scrubAllocIds val))
          (DynExpr.refineCheck lbl val) (fun _ => rfl)
          (dynStepFn_scrubAllocIds Δ D defPure σ a0 cond hsf.2)
    · simp [hv, mapScrubStepOut]

theorem dynStepArgList_scrubAllocIds (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool)
    (σ : DynStore) (a0 : Nat) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam true defPure es = true →
      dynStepArgList Δ (D.map scrubAllocIds) σ 0 (scrubAllocIdsList es) =
        mapScrubArgStep a0 (dynStepArgList Δ D σ a0 es)
  | [], _ => rfl
  | x :: xs, hsf => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIdsList]; unfold dynStepArgList; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 xs hsf.2]
      cases dynStepArgList Δ D σ a0 xs <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      rw [dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf.1]
      cases dynStepFn Δ D σ a0 x with
      | none => rfl
      | some tr => rcases tr with ⟨_, _, out⟩; cases out <;> rfl

theorem dynStepFieldList_scrubAllocIds (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool)
    (σ : DynStore) (a0 : Nat) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam true defPure fs = true →
      dynStepFieldList Δ (D.map scrubAllocIds) σ 0 (scrubAllocIdsFields fs) =
        mapScrubFieldStep a0 (dynStepFieldList Δ D σ a0 fs)
  | [], _ => rfl
  | (k, x) :: xs, hsf => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIdsFields]; unfold dynStepFieldList; rw [isDynVal_scrubAllocIds]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      rw [dynStepFieldList_scrubAllocIds Δ D defPure σ a0 xs hsf.2]
      cases dynStepFieldList Δ D σ a0 xs <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      rw [dynStepFn_scrubAllocIds Δ D defPure σ a0 x hsf.1]
      cases dynStepFn Δ D σ a0 x with
      | none => rfl
      | some tr => rcases tr with ⟨_, _, out⟩; cases out <;> rfl

theorem dynStepRowList_scrubAllocIds (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool)
    (σ : DynStore) (a0 : Nat) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam true defPure rs = true →
      dynStepRowList Δ (D.map scrubAllocIds) σ 0 (scrubAllocIdsRows rs) =
        mapScrubRowStep a0 (dynStepRowList Δ D σ a0 rs)
  | [], _ => rfl
  | r :: rs, hsf => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at hsf
    dsimp only [scrubAllocIdsRows]; unfold dynStepRowList
    rw [dynStepArgList_scrubAllocIds Δ D defPure σ a0 r hsf.1]
    cases dynStepArgList Δ D σ a0 r with
    | allVals =>
      dsimp only [mapScrubArgStep]
      rw [dynStepRowList_scrubAllocIds Δ D defPure σ a0 rs hsf.2]
      cases dynStepRowList Δ D σ a0 rs <;> rfl
    | stepped _ _ _ _ _ | errored _ _ _ _ | stuck => rfl
end

theorem ScrubSim.isDynVal_eq {e1 e2 : DynExpr} (h : ScrubSim e1 e2) :
    isDynVal e1 = isDynVal e2 := by
  rw [← isDynVal_scrubAllocIds e1, ← isDynVal_scrubAllocIds e2, h]

theorem ScrubSim.lit_eq_right {l : Lit} {v : DynExpr} (h : ScrubSim (.lit l) v) :
    v = .lit l :=
  ScrubSim.purePrimRel.lit_inv h.symm

theorem PureRedN.scrubSim {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {n a1 a1' : Nat} {e1 v1 e2 : DynExpr}
    (hred : PureRedN Δ D n a1 e1 a1' v1)
    (he1 : rtDynStoreFree defPure e1 = true)
    (hsim : ScrubSim e1 e2) :
    ∀ a2 : Nat, ∃ a2' v2, PureRedN Δ D n a2 e2 a2' v2 ∧ ScrubSim v1 v2 := by
  induction hred generalizing e2 with
  | refl _ _ =>
    intro a2
    exact ⟨a2, e2, .refl a2 e2, hsim⟩
  | @head n' a1_0 a1_mid _ e1_0 e1_mid _ hnv1 hstep1 _ ih =>
    intro a2
    have hnv2 : isDynVal e2 = false := by rw [← hsim.isDynVal_eq]; exact hnv1
    have he2 : rtDynStoreFree defPure e2 = true := by rw [← hsim.rtDynStoreFree_eq]; exact he1
    have hEq : mapScrubStepOut a2 (dynStepFn Δ D [] a2 e2) =
        mapScrubStepOut a1_0 (dynStepFn Δ D [] a1_0 e1_0) := by
      rw [← dynStepFn_scrubAllocIds Δ D defPure [] a2 e2 he2,
          ← dynStepFn_scrubAllocIds Δ D defPure [] a1_0 e1_0 he1, hsim]
    rw [hstep1 []] at hEq
    dsimp only [mapScrubStepOut, scrubDynOutcome] at hEq
    cases hs2 : dynStepFn Δ D [] a2 e2 with
    | none => rw [hs2] at hEq; cases hEq
    | some tr =>
      rcases tr with ⟨σ2_mid, a2_mid, out2⟩
      rw [hs2] at hEq
      cases out2 with
      | err _ _ => dsimp only [mapScrubStepOut, scrubDynOutcome] at hEq; simp at hEq
      | step e2_mid =>
        dsimp only [mapScrubStepOut, scrubDynOutcome] at hEq
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hEq
        have hsim_mid : ScrubSim e1_mid e2_mid := Eq.symm hEq.2.2
        obtain ⟨_, _, hstep2_all⟩ := rtDynStoreFree_dynStepFn_pure hDefs he2 hs2
        obtain ⟨_, hout1, _⟩ := rtDynStoreFree_dynStepFn_pure hDefs he1 (hstep1 [])
        obtain ⟨a2', v2, hrest2, hsim_v⟩ := ih (hout1 e1_mid rfl) hsim_mid a2_mid
        exact ⟨a2', v2, .head hnv2 hstep2_all hrest2, hsim_v⟩

theorem PureRed.scrubSim {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {a1 a1' : Nat} {e1 v1 e2 : DynExpr}
    (hred : PureRed Δ D a1 e1 a1' v1)
    (he1 : rtDynStoreFree defPure e1 = true)
    (hsim : ScrubSim e1 e2) :
    ∀ a2 : Nat, ∃ a2' v2, PureRed Δ D a2 e2 a2' v2 ∧ ScrubSim v1 v2 := by
  intro a2
  obtain ⟨n, hn⟩ := hred.toPureRedN
  obtain ⟨a2', v2, hn2, hsim_v⟩ := hn.scrubSim hDefs he1 hsim a2
  exact ⟨a2', v2, hn2.toPureRed, hsim_v⟩

theorem EvalPureTrue.scrubSim {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {e1 e2 : DynExpr}
    (he1 : rtDynStoreFree defPure e1 = true)
    (hsim : ScrubSim e1 e2)
    (h : EvalPureTrue Δ D e1) :
    EvalPureTrue Δ D e2 := by
  intro a2
  obtain ⟨a1', hred1⟩ := h 0
  obtain ⟨a2', v2, hred2, hsim_v⟩ := hred1.scrubSim hDefs he1 hsim a2
  rw [hsim_v.lit_eq_right] at hred2
  exact ⟨a2', hred2⟩

theorem EvalPureFalse.scrubSim {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {e1 e2 : DynExpr}
    (he1 : rtDynStoreFree defPure e1 = true)
    (hsim : ScrubSim e1 e2)
    (h : EvalPureFalse Δ D e1) :
    EvalPureFalse Δ D e2 := by
  intro a2
  obtain ⟨a1', hred1⟩ := h 0
  obtain ⟨a2', v2, hred2, hsim_v⟩ := hred1.scrubSim hDefs he1 hsim a2
  rw [hsim_v.lit_eq_right] at hred2
  exact ⟨a2', hred2⟩

def defPureBelow (L : Nat) (defPure : Nat → Bool) (i : Nat) : Bool :=
  decide (i < L) && defPure i

mutual
theorem dynGvarsBelow_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (e : DynExpr), dynGvarsBelow L1 e = true → dynGvarsBelow L2 e = true
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => fun _ => rfl
  | .gvar i => fun h => by
    simp only [dynGvarsBelow, decide_eq_true_eq] at h ⊢
    omega
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .raise b => dynGvarsBelow_mono hle b
  | .recLam _ bs _ | .tuple _ bs | .rawArrayLit bs | .adtCtor _ _ _ bs | .primApp _ bs | .eqStep _ _ _ bs =>
    dynGvarsBelowList_mono hle bs
  | .letrec _ bs b => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelowList_mono hle bs h.1, dynGvarsBelow_mono hle b h.2⟩
  | .record _ fs | .rowLit _ fs => dynGvarsBelowFields_mono hle fs
  | .recExtend b u => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle b h.1, dynGvarsBelowFields_mono hle u h.2⟩
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle a h.1, dynGvarsBelow_mono hle b h.2⟩
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynGvarsBelow_mono hle a h.1.1, dynGvarsBelow_mono hle b h.1.2⟩,
      dynGvarsBelow_mono hle c h.2⟩
  | .tableLit _ _ rs => dynGvarsBelowRows_mono hle rs
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle t h.1, dynGvarsBelowList_mono hle as_ h.2⟩
  | .cases_ _ s bs eb => fun h => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynGvarsBelow_mono hle s h.1.1, dynGvarsBelowBranches_mono hle bs h.1.2⟩,
      dynGvarsBelowOpt_mono hle eb h.2⟩

theorem dynGvarsBelowList_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (es : List DynExpr), dynGvarsBelowList L1 es = true → dynGvarsBelowList L2 es = true
  | [] => fun _ => rfl
  | e :: es => fun h => by
    simp only [dynGvarsBelowList, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle e h.1, dynGvarsBelowList_mono hle es h.2⟩

theorem dynGvarsBelowFields_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (fs : List (PString × DynExpr)), dynGvarsBelowFields L1 fs = true → dynGvarsBelowFields L2 fs = true
  | [] => fun _ => rfl
  | (_, e) :: fs => fun h => by
    simp only [dynGvarsBelowFields, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle e h.1, dynGvarsBelowFields_mono hle fs h.2⟩

theorem dynGvarsBelowRows_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (rs : List (List DynExpr)), dynGvarsBelowRows L1 rs = true → dynGvarsBelowRows L2 rs = true
  | [] => fun _ => rfl
  | r :: rs => fun h => by
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelowList_mono hle r h.1, dynGvarsBelowRows_mono hle rs h.2⟩

theorem dynGvarsBelowBranches_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (bs : List (Nat × DynExpr)), dynGvarsBelowBranches L1 bs = true → dynGvarsBelowBranches L2 bs = true
  | [] => fun _ => rfl
  | (_, b) :: bs => fun h => by
    simp only [dynGvarsBelowBranches, Bool.and_eq_true] at h ⊢
    exact ⟨dynGvarsBelow_mono hle b h.1, dynGvarsBelowBranches_mono hle bs h.2⟩

theorem dynGvarsBelowOpt_mono {L1 L2 : Nat} (hle : L1 ≤ L2) :
    ∀ (o : Option DynExpr), dynGvarsBelowOpt L1 o = true → dynGvarsBelowOpt L2 o = true
  | none => fun _ => rfl
  | some e => dynGvarsBelow_mono hle e
end

mutual
theorem dynExprStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (e : DynExpr),
      dynExprStoreFreeParam allowLocVals defPure e = true →
      dynGvarsBelow L e = true →
      dynExprStoreFreeParam allowLocVals (defPureBelow L defPure) e = true
  | .bvar _ | .lit _ => fun h _ => h
  | .refVal _ | .arrVal _ => fun h _ => h
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => fun h _ => by cases h
  | .gvar i => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, defPureBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨hg, hs⟩
  | .primApp p args => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨hs.1, dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure args hs.2 hg⟩
  | .lam _ b | .methVal b
  | .tupleGet b _ | .getField b _ | .getFieldDirect b _
  | .rowColCount b | .tableEmpty1 b | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .isAdt _ b | .isVariant _ _ b | .raise b =>
    dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b
  | .recLam _ bs _ | .tuple _ bs | .adtCtor _ _ _ bs =>
    dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure bs
  | .letrec _ bs b => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure bs hs.1 hg.1,
      dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b hs.2 hg.2⟩
  | .record _ fs | .rowLit _ fs =>
    dynExprFieldsStoreFreeParam_defPureBelow allowLocVals L defPure fs
  | .recExtend b u => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b hs.1 hg.1,
      dynExprFieldsStoreFreeParam_defPureBelow allowLocVals L defPure u hs.2 hg.2⟩
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ a b | .seq a b
  | .refineCast _ a b | .refineCheck _ a b => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure a hs.1 hg.1,
      dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b hs.2 hg.2⟩
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure a hs.1.1 hg.1.1,
      dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b hs.1.2 hg.1.2⟩,
      dynExprStoreFreeParam_defPureBelow allowLocVals L defPure c hs.2 hg.2⟩
  | .tableLit _ _ rows =>
    dynExprRowsStoreFreeParam_defPureBelow allowLocVals L defPure rows
  | .tableRow t as_ | .tableSelect t as_ | .app t as_ => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure t hs.1 hg.1,
      dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure as_ hs.2 hg.2⟩
  | .cases_ _ s bs eb => fun hs hg => by
    simp only [dynExprStoreFreeParam, dynGvarsBelow, Bool.and_eq_true] at hs hg ⊢
    exact ⟨⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure s hs.1.1 hg.1.1,
      dynExprBranchesStoreFreeParam_defPureBelow allowLocVals L defPure bs hs.1.2 hg.1.2⟩,
      dynExprOptStoreFreeParam_defPureBelow allowLocVals L defPure eb hs.2 hg.2⟩

theorem dynExprListStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure es = true →
      dynGvarsBelowList L es = true →
      dynExprListStoreFreeParam allowLocVals (defPureBelow L defPure) es = true
  | [] => fun _ _ => rfl
  | e :: es => fun hs hg => by
    simp only [dynExprListStoreFreeParam, dynGvarsBelowList, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure e hs.1 hg.1,
      dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure es hs.2 hg.2⟩

theorem dynExprFieldsStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals defPure fs = true →
      dynGvarsBelowFields L fs = true →
      dynExprFieldsStoreFreeParam allowLocVals (defPureBelow L defPure) fs = true
  | [] => fun _ _ => rfl
  | (_, e) :: fs => fun hs hg => by
    simp only [dynExprFieldsStoreFreeParam, dynGvarsBelowFields, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure e hs.1 hg.1,
      dynExprFieldsStoreFreeParam_defPureBelow allowLocVals L defPure fs hs.2 hg.2⟩

theorem dynExprRowsStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rs = true →
      dynGvarsBelowRows L rs = true →
      dynExprRowsStoreFreeParam allowLocVals (defPureBelow L defPure) rs = true
  | [] => fun _ _ => rfl
  | r :: rs => fun hs hg => by
    simp only [dynExprRowsStoreFreeParam, dynGvarsBelowRows, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprListStoreFreeParam_defPureBelow allowLocVals L defPure r hs.1 hg.1,
      dynExprRowsStoreFreeParam_defPureBelow allowLocVals L defPure rs hs.2 hg.2⟩

theorem dynExprBranchesStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam allowLocVals defPure bs = true →
      dynGvarsBelowBranches L bs = true →
      dynExprBranchesStoreFreeParam allowLocVals (defPureBelow L defPure) bs = true
  | [] => fun _ _ => rfl
  | (_, b) :: bs => fun hs hg => by
    simp only [dynExprBranchesStoreFreeParam, dynGvarsBelowBranches, Bool.and_eq_true] at hs hg ⊢
    exact ⟨dynExprStoreFreeParam_defPureBelow allowLocVals L defPure b hs.1 hg.1,
      dynExprBranchesStoreFreeParam_defPureBelow allowLocVals L defPure bs hs.2 hg.2⟩

theorem dynExprOptStoreFreeParam_defPureBelow (allowLocVals : Bool) (L : Nat) (defPure : Nat → Bool) :
    ∀ (o : Option DynExpr),
      dynExprOptStoreFreeParam allowLocVals defPure o = true →
      dynGvarsBelowOpt L o = true →
      dynExprOptStoreFreeParam allowLocVals (defPureBelow L defPure) o = true
  | none => fun _ _ => rfl
  | some e => dynExprStoreFreeParam_defPureBelow allowLocVals L defPure e
end

theorem rtDynStoreFree_defPureBelow {L : Nat} {defPure : Nat → Bool} {e : DynExpr}
    (hs : rtDynStoreFree defPure e = true) (hg : dynGvarsBelow L e = true) :
    rtDynStoreFree (defPureBelow L defPure) e = true :=
  dynExprStoreFreeParam_defPureBelow true L defPure e hs hg

theorem dynExprStoreFreeGiven_defPureBelow {L : Nat} {defPure : Nat → Bool} {e : DynExpr}
    (hs : dynExprStoreFreeGiven defPure e = true) (hg : dynGvarsBelow L e = true) :
    dynExprStoreFreeGiven (defPureBelow L defPure) e = true := by
  rw [← dynExprStoreFreeParam_false_eq] at hs ⊢
  exact dynExprStoreFreeParam_defPureBelow false L defPure e hs hg

private theorem dynGvarsBelow_of_getElem? {L : Nat} {vs : List DynExpr} {idx : Nat} {v : DynExpr}
    (hvs : dynGvarsBelowList L vs = true) (hg : vs[idx]? = some v) :
    dynGvarsBelow L v = true :=
  (dynGvarsBelowList_iff_forall L vs).mp hvs v (List.mem_of_getElem? hg)

private theorem dynGvarsBelowList_append {L : Nat} :
    ∀ {xs ys : List DynExpr},
      dynGvarsBelowList L xs = true → dynGvarsBelowList L ys = true →
      dynGvarsBelowList L (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, _, hx, hy => by
    simp only [dynGvarsBelowList, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynGvarsBelowList_append hx.2 hy⟩

private theorem dynGvarsBelowFields_append {L : Nat} :
    ∀ {xs ys : List (PString × DynExpr)},
      dynGvarsBelowFields L xs = true → dynGvarsBelowFields L ys = true →
      dynGvarsBelowFields L (xs ++ ys) = true
  | [], _, _, hy => hy
  | (_, _) :: xs, _, hx, hy => by
    simp only [dynGvarsBelowFields, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynGvarsBelowFields_append hx.2 hy⟩

private theorem dynGvarsBelowRows_append {L : Nat} :
    ∀ {xs ys : List (List DynExpr)},
      dynGvarsBelowRows L xs = true → dynGvarsBelowRows L ys = true →
      dynGvarsBelowRows L (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, _, hx, hy => by
    simp only [dynGvarsBelowRows, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynGvarsBelowRows_append hx.2 hy⟩

private theorem dynGvarsBelow_lookupDynFieldExpr {L : Nat} {k : PString} :
    ∀ {fs : List (PString × DynExpr)} {fv : DynExpr},
      dynGvarsBelowFields L fs = true → lookupDynFieldExpr fs k = some fv →
      dynGvarsBelow L fv = true
  | [], _, _, h => by cases h
  | (fk, v) :: fs, fv, hfs, hlk => by
    simp only [dynGvarsBelowFields, Bool.and_eq_true] at hfs
    dsimp only [lookupDynFieldExpr] at hlk
    by_cases hfk : (fk == k) = true
    · simp only [hfk, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact hfs.1
    · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hlk
      exact dynGvarsBelow_lookupDynFieldExpr hfs.2 hlk

private theorem dynGvarsBelowFields_mergeDynRecExtend {L : Nat}
    {vfs uvs : List (PString × DynExpr)}
    (hv : dynGvarsBelowFields L vfs = true) (hu : dynGvarsBelowFields L uvs = true) :
    dynGvarsBelowFields L (mergeDynRecExtend vfs uvs) = true := by
  have hrep : ∀ {xs : List (PString × DynExpr)},
      dynGvarsBelowFields L xs = true →
      dynGvarsBelowFields L (replaceDynRecExtendFields uvs xs) = true := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, fv⟩
      simp only [dynGvarsBelowFields, Bool.and_eq_true] at hxs
      dsimp only [replaceDynRecExtendFields, dynGvarsBelowFields]
      rw [Bool.and_eq_true]
      refine ⟨?_, ih hxs.2⟩
      cases hlk : lookupDynFieldExpr uvs k with
      | none => exact hxs.1
      | some uv => exact dynGvarsBelow_lookupDynFieldExpr hu hlk
  have happ : ∀ {ys : List (PString × DynExpr)},
      dynGvarsBelowFields L ys = true →
      dynGvarsBelowFields L (appendDynRecExtendFields vfs ys) = true := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, uv⟩
      simp only [dynGvarsBelowFields, Bool.and_eq_true] at hys
      dsimp only [appendDynRecExtendFields]
      cases lookupDynFieldExpr vfs k with
      | some _ => exact ih hys.2
      | none => simp [dynGvarsBelowFields, hys.1, ih hys.2]
  exact dynGvarsBelowFields_append (hrep hv) (happ hu)

private theorem dynGvarsBelowFields_zip {L : Nat} :
    ∀ (cols : List PString) {r : List DynExpr},
      dynGvarsBelowList L r = true → dynGvarsBelowFields L (cols.zip r) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cs, _ :: vs, h => by
    simp only [dynGvarsBelowList, Bool.and_eq_true] at h
    simp [dynGvarsBelowFields, h.1, dynGvarsBelowFields_zip cs h.2]

private theorem dynGvarsBelow_of_rowGetElem? {L : Nat} :
    ∀ {rows : List (List DynExpr)} {i : Nat} {r : List DynExpr},
      dynGvarsBelowRows L rows = true → rows[i]? = some r → dynGvarsBelowList L r = true
  | [], _, _, _, hg => by simp at hg
  | _ :: _, 0, _, h, hg => by
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at h
    rcases Option.some.inj hg with rfl; exact h.1
  | _ :: rs, i + 1, _, h, hg => by
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at h
    exact dynGvarsBelow_of_rowGetElem? h.2 hg

private theorem dynGvarsBelow_evalDynTableRowN {L : Nat} {cols : List PString}
    {rows : List (List DynExpr)} {nv : NumVal} {fs : List (PString × DynExpr)}
    (hrows : dynGvarsBelowRows L rows = true)
    (hev : evalDynTableRowN cols rows nv = .ok fs) :
    dynGvarsBelowFields L fs = true := by
  unfold evalDynTableRowN at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => rw [hci] at hev; cases hev
  | ok i =>
    rw [hci] at hev; dsimp only at hev
    cases hr : rows[i]? with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; rcases Except.ok.inj hev with rfl
      exact dynGvarsBelowFields_zip cols (dynGvarsBelow_of_rowGetElem? hrows hr)

private theorem dynGvarsBelow_evalDynTableCell {L : Nat} {cols : List PString}
    {rows : List (List DynExpr)} {nv : NumVal} {k : PString} {cell : DynExpr}
    (hrows : dynGvarsBelowRows L rows = true)
    (hev : evalDynTableCell cols rows nv k = .ok cell) :
    dynGvarsBelow L cell = true := by
  unfold evalDynTableCell at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => rw [hci] at hev; cases hev
  | ok i =>
    rw [hci] at hev; dsimp only at hev
    cases hr : rows[i]? with
    | none => rw [hr] at hev; cases hcol : findColIdx cols k <;> rw [hcol] at hev <;> cases hev
    | some r =>
      rw [hr] at hev
      cases hcol : findColIdx cols k with
      | none => rw [hcol] at hev; cases hev
      | some j =>
        rw [hcol] at hev; dsimp only at hev
        cases hc : r[j]? with
        | none => rw [hc] at hev; cases hev
        | some v =>
          rw [hc] at hev; rcases Except.ok.inj hev with rfl
          exact dynGvarsBelow_of_getElem? (dynGvarsBelow_of_rowGetElem? hrows hr) hc

private theorem dynGvarsBelow_evalDynTableCellIndex {L : Nat} {cols : List PString}
    {rows : List (List DynExpr)} {rnv cnv : NumVal} {cell : DynExpr}
    (hrows : dynGvarsBelowRows L rows = true)
    (hev : evalDynTableCellIndex cols rows rnv cnv = .ok cell) :
    dynGvarsBelow L cell = true := by
  unfold evalDynTableCellIndex at hev
  cases hci1 : checkExactIndex rnv rows.length with
  | error _ => rw [hci1] at hev; cases hev
  | ok i =>
    rw [hci1] at hev; dsimp only at hev
    cases hci2 : checkExactIndex cnv cols.length with
    | error _ => rw [hci2] at hev; cases hev
    | ok j =>
      rw [hci2] at hev; dsimp only at hev
      cases hr : rows[i]? with
      | none => rw [hr] at hev; cases hev
      | some r =>
        rw [hr] at hev; dsimp only at hev
        cases hc : r[j]? with
        | none => rw [hc] at hev; cases hev
        | some v =>
          rw [hc] at hev; rcases Except.ok.inj hev with rfl
          exact dynGvarsBelow_of_getElem? (dynGvarsBelow_of_rowGetElem? hrows hr) hc

private theorem dynGvarsBelowRows_hconcatDynRows {L : Nat} :
    ∀ {rs1 rs2 out : List (List DynExpr)},
      dynGvarsBelowRows L rs1 = true → dynGvarsBelowRows L rs2 = true →
      hconcatDynRows rs1 rs2 = some out → dynGvarsBelowRows L out = true
  | [], [], _, _, _, h => by rcases Option.some.inj h with rfl; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | r1 :: rs1, r2 :: rs2, _, h1, h2, h => by
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at h1 h2
    dsimp only [hconcatDynRows] at h
    cases hh : hconcatDynRows rs1 rs2 with
    | none => rw [hh] at h; cases h
    | some rest =>
      rw [hh] at h; rcases Option.some.inj h with rfl
      simp [dynGvarsBelowRows, dynGvarsBelowList_append h1.1 h2.1,
        dynGvarsBelowRows_hconcatDynRows h1.2 h2.2 hh]

private theorem dynGvarsBelowRows_evalDynTableHConcat {L : Nat}
    {cols1 : List PString} {rows1 : List (List DynExpr)}
    {cols2 : List PString} {rows2 out : List (List DynExpr)}
    (h1 : dynGvarsBelowRows L rows1 = true) (h2 : dynGvarsBelowRows L rows2 = true)
    (hev : evalDynTableHConcat cols1 rows1 cols2 rows2 = .ok out) :
    dynGvarsBelowRows L out = true := by
  unfold evalDynTableHConcat at hev
  split at hev
  · cases hev
  · cases hh : hconcatDynRows rows1 rows2 with
    | none => rw [hh] at hev; cases hev
    | some rs => rw [hh] at hev; rcases Except.ok.inj hev with rfl; exact dynGvarsBelowRows_hconcatDynRows h1 h2 hh

private theorem dynGvarsBelowList_replaceColInDynRow {L : Nat} :
    ∀ {j : Nat} {v : DynExpr} {r out : List DynExpr},
      dynGvarsBelow L v = true → dynGvarsBelowList L r = true →
      replaceColInDynRow j v r = some out → dynGvarsBelowList L out = true
  | j, _, [], _, _, _, h => by cases j <;> cases h
  | 0, _, _ :: cs, _, hv, hr, h => by
    simp only [dynGvarsBelowList, Bool.and_eq_true] at hr
    rcases Option.some.inj h with rfl
    simp [dynGvarsBelowList, hv, hr.2]
  | j + 1, v, c :: cs, _, hv, hr, h => by
    simp only [dynGvarsBelowList, Bool.and_eq_true] at hr
    dsimp only [replaceColInDynRow] at h
    cases hh : replaceColInDynRow j v cs with
    | none => rw [hh] at h; cases h
    | some cs' =>
      rw [hh] at h; rcases Option.some.inj h with rfl
      simp [dynGvarsBelowList, hr.1, dynGvarsBelowList_replaceColInDynRow hv hr.2 hh]

private theorem dynGvarsBelowRows_replaceColInDynRows {L : Nat} {j : Nat} :
    ∀ {rows vRows out : List (List DynExpr)},
      dynGvarsBelowRows L rows = true → dynGvarsBelowRows L vRows = true →
      replaceColInDynRows j rows vRows = some out → dynGvarsBelowRows L out = true
  | [], [], _, _, _, h => by rcases Option.some.inj h with rfl; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | _ :: _, [] :: _, _, _, _, h => by cases h
  | _ :: _, (_ :: _ :: _) :: _, _, _, _, h => by cases h
  | r :: rs, [v] :: vrs, _, hr, hvr, h => by
    simp only [dynGvarsBelowRows, dynGvarsBelowList, Bool.and_eq_true] at hr hvr
    dsimp only [replaceColInDynRows] at h
    cases h1 : replaceColInDynRow j v r with
    | none => rw [h1] at h; cases h
    | some r' =>
      rw [h1] at h
      cases h2 : replaceColInDynRows j rs vrs with
      | none => rw [h2] at h; cases h
      | some rs' =>
        rw [h2] at h; rcases Option.some.inj h with rfl
        simp [dynGvarsBelowRows, dynGvarsBelowList_replaceColInDynRow hvr.1.1 hr.1 h1,
          dynGvarsBelowRows_replaceColInDynRows hr.2 hvr.2 h2]

private theorem dynGvarsBelowRows_evalDynTableReplaceCol {L : Nat}
    {cols : List PString} {rows : List (List DynExpr)} {k : PString}
    {vCols : List PString} {vRows out : List (List DynExpr)}
    (hr : dynGvarsBelowRows L rows = true) (hvr : dynGvarsBelowRows L vRows = true)
    (hev : evalDynTableReplaceCol cols rows k vCols vRows = .ok out) :
    dynGvarsBelowRows L out = true := by
  unfold evalDynTableReplaceCol at hev
  cases hcol : findColIdx cols k with
  | none => rw [hcol] at hev; cases hev
  | some j =>
    rw [hcol] at hev; dsimp only at hev
    split at hev
    · cases hev
    · cases hh : replaceColInDynRows j rows vRows with
      | none => rw [hh] at hev; cases hev
      | some rs => rw [hh] at hev; rcases Except.ok.inj hev with rfl; exact dynGvarsBelowRows_replaceColInDynRows hr hvr hh

private theorem dynGvarsBelowList_dropIdxList {L : Nat} :
    ∀ (j : Nat) {r : List DynExpr},
      dynGvarsBelowList L r = true → dynGvarsBelowList L (dropIdxList j r) = true
  | j, [], _ => by cases j <;> rfl
  | 0, _ :: cs, h => by simp only [dynGvarsBelowList, Bool.and_eq_true] at h; exact h.2
  | j + 1, _ :: cs, h => by
    simp only [dynGvarsBelowList, Bool.and_eq_true] at h
    simp [dropIdxList, dynGvarsBelowList, h.1, dynGvarsBelowList_dropIdxList j h.2]

private theorem dynGvarsBelowRows_evalDynTableDrop {L : Nat}
    {cols outC : List PString} {rows outR : List (List DynExpr)} {k : PString}
    (hr : dynGvarsBelowRows L rows = true)
    (hev : evalDynTableDrop cols rows k = .ok (outC, outR)) :
    dynGvarsBelowRows L outR = true := by
  unfold evalDynTableDrop at hev
  cases hcol : findColIdx cols k with
  | none => rw [hcol] at hev; cases hev
  | some j =>
    rw [hcol] at hev
    rcases Prod.mk.inj (Except.ok.inj hev) with ⟨_, rfl⟩
    clear hev hcol
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [dynGvarsBelowRows, Bool.and_eq_true] at hr
      dsimp only [List.map, dynGvarsBelowRows]
      rw [Bool.and_eq_true]
      exact ⟨dynGvarsBelowList_dropIdxList j hr.1, ih hr.2⟩

private theorem dynGvarsBelowList_projectDynRow {L : Nat} {r : List DynExpr}
    (hr : dynGvarsBelowList L r = true) :
    ∀ {js : List Nat} {out : List DynExpr},
      projectDynRow r js = some out → dynGvarsBelowList L out = true
  | [], _, h => by rcases Option.some.inj h with rfl; rfl
  | j :: js, _, h => by
    dsimp only [projectDynRow] at h
    cases hc : r[j]? with
    | none => rw [hc] at h; cases h
    | some cell =>
      rw [hc] at h
      cases hp : projectDynRow r js with
      | none => rw [hp] at h; cases h
      | some cells =>
        rw [hp] at h; rcases Option.some.inj h with rfl
        simp [dynGvarsBelowList, dynGvarsBelow_of_getElem? hr hc, dynGvarsBelowList_projectDynRow hr hp]

private theorem dynGvarsBelowRows_projectDynRows {L : Nat} :
    ∀ {rows : List (List DynExpr)} {js : List Nat} {out : List (List DynExpr)},
      dynGvarsBelowRows L rows = true → projectDynRows rows js = some out →
      dynGvarsBelowRows L out = true
  | [], _, _, _, h => by rcases Option.some.inj h with rfl; rfl
  | r :: rs, js, _, hrows, h => by
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at hrows
    dsimp only [projectDynRows] at h
    cases h1 : projectDynRow r js with
    | none => rw [h1] at h; cases h
    | some r' =>
      rw [h1] at h
      cases h2 : projectDynRows rs js with
      | none => rw [h2] at h; cases h
      | some rs' =>
        rw [h2] at h; rcases Option.some.inj h with rfl
        simp [dynGvarsBelowRows, dynGvarsBelowList_projectDynRow hrows.1 h1,
          dynGvarsBelowRows_projectDynRows hrows.2 h2]

private theorem dynGvarsBelowRows_evalDynTableSelect {L : Nat}
    {cols outC : List PString} {rows outR : List (List DynExpr)} {vs : List DynExpr}
    (hr : dynGvarsBelowRows L rows = true)
    (hev : evalDynTableSelect cols rows vs = .ok (outC, outR)) :
    dynGvarsBelowRows L outR = true := by
  unfold evalDynTableSelect at hev
  cases hs : extractDynStrList vs with
  | none => rw [hs] at hev; cases hev
  | some cs =>
    rw [hs] at hev; dsimp only at hev
    split at hev
    · cases hev
    · cases hi : evalTableColIdxs cols cs with
      | none => rw [hi] at hev; cases hev
      | some idxs =>
        rw [hi] at hev; dsimp only at hev
        cases hp : projectDynRows rows idxs with
        | none => rw [hp] at hev; cases hev
        | some rs =>
          rw [hp] at hev; rcases Prod.mk.inj (Except.ok.inj hev) with ⟨_, rfl⟩
          exact dynGvarsBelowRows_projectDynRows hr hp

private theorem dynGvarsBelow_findDynCasesBranch {L : Nat} {vi : Nat} :
    ∀ {bs : List (Nat × DynExpr)} {body : DynExpr},
      dynGvarsBelowBranches L bs = true → findDynCasesBranch bs vi = some body →
      dynGvarsBelow L body = true
  | [], _, _, h => by cases h
  | (vIdx, b) :: rest, body, hbs, hfind => by
    simp only [dynGvarsBelowBranches, Bool.and_eq_true] at hbs
    dsimp only [findDynCasesBranch] at hfind
    by_cases hv : (vIdx == vi) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind; exact hbs.1
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hfind
      exact dynGvarsBelow_findDynCasesBranch hbs.2 hfind

private theorem dynGvarsBelow_extractDynGroundVal {L : Nat} {tag : GroundTag} {s v : DynExpr}
    (hs : dynGvarsBelow L s = true) (hex : extractDynGroundVal tag s = some v) :
    dynGvarsBelow L v = true := by
  cases tag <;> cases s <;> try cases hex
  all_goals
    try (rename_i l; cases l <;> cases hex <;> rfl)
  case adt0.adtCtor adtId a varIdx opt vs =>
    cases opt with
    | none => cases hex
    | some id =>
      dsimp only [extractDynGroundVal] at hex
      split at hex
      · rcases Option.some.inj hex with rfl; exact hs
      · cases hex

private theorem dynGvarsBelowList_mkDynRecLams {L : Nat} {arities : List Nat} {bodies : List DynExpr}
    (hbs : dynGvarsBelowList L bodies = true) :
    dynGvarsBelowList L (mkDynRecLams arities bodies) = true := by
  rw [dynGvarsBelowList_iff_forall]
  intro e hm
  unfold mkDynRecLams at hm
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm
  exact hbs

theorem dynStepFieldList_allVals_of_isDynValFields (Δ : Adts) (D : DynDefs) (σ : DynStore) (a0 : Nat) :
    ∀ {fs : List (PString × DynExpr)}, isDynValFields fs = true → dynStepFieldList Δ D σ a0 fs = .allVals
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp only [isDynValFields, Bool.and_eq_true] at h
    simp [dynStepFieldList, h.1, dynStepFieldList_allVals_of_isDynValFields Δ D σ a0 h.2]

theorem dynStepRowList_allVals_of_isDynValRows (Δ : Adts) (D : DynDefs) (σ : DynStore) (a0 : Nat) :
    ∀ {rs : List (List DynExpr)}, isDynValRows rs = true → dynStepRowList Δ D σ a0 rs = .allVals
  | [], _ => rfl
  | _ :: _, h => by
    simp only [isDynValRows, Bool.and_eq_true] at h
    simp [dynStepRowList, dynStepArgList_allVals_of_isDynValList Δ D σ a0 h.1,
      dynStepRowList_allVals_of_isDynValRows Δ D σ a0 h.2]

theorem dynStepArgList_allVals_inv {Δ : Adts} {D : DynDefs} {σ : DynStore} {a0 : Nat}
    {es : List DynExpr} (h : dynStepArgList Δ D σ a0 es = .allVals) : isDynValList es = true := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    unfold dynStepArgList at h
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte] at h
      cases hrest : dynStepArgList Δ D σ a0 xs <;> rw [hrest] at h <;> try cases h
      simp [isDynValList, hv, ih hrest]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : dynStepFn Δ D σ a0 x with
      | none => rw [hst] at h; cases h
      | some tr => rcases tr with ⟨_, _, out⟩; rw [hst] at h; cases out <;> cases h

theorem dynStepFieldList_allVals_inv {Δ : Adts} {D : DynDefs} {σ : DynStore} {a0 : Nat}
    {fs : List (PString × DynExpr)} (h : dynStepFieldList Δ D σ a0 fs = .allVals) :
    isDynValFields fs = true := by
  induction fs with
  | nil => rfl
  | cons kv xs ih =>
    rcases kv with ⟨_, x⟩
    unfold dynStepFieldList at h
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte] at h
      cases hrest : dynStepFieldList Δ D σ a0 xs <;> rw [hrest] at h <;> try cases h
      simp [isDynValFields, hv, ih hrest]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : dynStepFn Δ D σ a0 x with
      | none => rw [hst] at h; cases h
      | some tr => rcases tr with ⟨_, _, out⟩; rw [hst] at h; cases out <;> cases h

theorem dynStepRowList_allVals_inv {Δ : Adts} {D : DynDefs} {σ : DynStore} {a0 : Nat}
    {rs : List (List DynExpr)} (h : dynStepRowList Δ D σ a0 rs = .allVals) :
    isDynValRows rs = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold dynStepRowList at h
    cases hr : dynStepArgList Δ D σ a0 r with
    | allVals =>
      rw [hr] at h
      cases hrest : dynStepRowList Δ D σ a0 rs <;> rw [hrest] at h <;> try cases h
      simp [isDynValRows, dynStepArgList_allVals_inv hr, ih hrest]
    | stepped _ _ _ _ _ | errored _ _ _ _ | stuck => rw [hr] at h; cases h

private theorem isDynValList_append : ∀ (xs ys : List DynExpr),
    isDynValList (xs ++ ys) = (isDynValList xs && isDynValList ys)
  | [], _ => by simp [isDynValList]
  | x :: xs, ys => by simp [isDynValList, isDynValList_append xs ys, Bool.and_assoc]

private theorem isDynValFields_append : ∀ (xs ys : List (PString × DynExpr)),
    isDynValFields (xs ++ ys) = (isDynValFields xs && isDynValFields ys)
  | [], _ => by simp [isDynValFields]
  | (_, x) :: xs, ys => by simp [isDynValFields, isDynValFields_append xs ys, Bool.and_assoc]

private theorem isDynValRows_append : ∀ (xs ys : List (List DynExpr)),
    isDynValRows (xs ++ ys) = (isDynValRows xs && isDynValRows ys)
  | [], _ => by simp [isDynValRows]
  | r :: xs, ys => by simp [isDynValRows, isDynValRows_append xs ys, Bool.and_assoc]

structure PureEvalCtxSpec (Δ : Adts) (defPure : Nat → Bool) (L : Nat) (C : DynExpr → DynExpr) : Prop where
  evalCtx : IsPureEvalCtx Δ C
  scrubCongr : ∀ {u1 u2}, ScrubSim u1 u2 → ScrubSim (C u1) (C u2)
  presStoreFree : ∀ {u}, rtDynStoreFree defPure u = true → rtDynStoreFree defPure (C u) = true
  presGvars : ∀ {u}, dynGvarsBelow L u = true → dynGvarsBelow L (C u) = true

theorem PureEvalCtxSpec.id (Δ : Adts) (defPure : Nat → Bool) (L : Nat) :
    PureEvalCtxSpec Δ defPure L (fun x => x) where
  evalCtx := IsPureEvalCtx.id Δ
  scrubCongr h := h
  presStoreFree h := h
  presGvars h := h

theorem PureEvalCtxSpec.comp {Δ : Adts} {defPure : Nat → Bool} {L : Nat}
    {C1 C2 : DynExpr → DynExpr}
    (h1 : PureEvalCtxSpec Δ defPure L C1) (h2 : PureEvalCtxSpec Δ defPure L C2) :
    PureEvalCtxSpec Δ defPure L (fun x => C1 (C2 x)) where
  evalCtx := IsPureEvalCtx.comp h1.evalCtx h2.evalCtx
  scrubCongr h := h1.scrubCongr (h2.scrubCongr h)
  presStoreFree h := h1.presStoreFree (h2.presStoreFree h)
  presGvars h := h1.presGvars (h2.presGvars h)

def PureStepDecomp (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L a0 : Nat)
    (e : DynExpr) (a1 : Nat) (e' : DynExpr) : Prop :=
  (∃ i b C,
    i < L ∧ defPure i = true ∧ D[i]? = some b ∧ a1 = a0 ∧
    e = C (.gvar i) ∧ e' = C b ∧ PureEvalCtxSpec Δ defPure L C) ∨
  ((∀ D' σ, dynStepFn Δ D' σ a0 e = some (σ, a1, .step e')) ∧ dynGvarsBelow L e' = true)

private theorem lift_decompose_ctx {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool} {L a0 a1 : Nat}
    (f : DynExpr → DynExpr)
    (hfCtx : PureEvalCtxSpec Δ defPure L f)
    {u u' : DynExpr} (hnv : isDynVal u = false)
    (ih : PureStepDecomp Δ D defPure L a0 u a1 u') :
    PureStepDecomp Δ D defPure L a0 (f u) a1 (f u') := by
  rcases ih with ⟨i, b, C, hi, hdef, hDi, rfl, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
  · exact Or.inl ⟨i, b, fun x => f (C x), hi, hdef, hDi, rfl, rfl, rfl, hfCtx.comp hC⟩
  · exact Or.inr ⟨fun D' σ => (hfCtx.evalCtx D' hnv (hAll D')).2 σ, hfCtx.presGvars hGv'⟩

private theorem dynExprListStoreFreeParam_append_true {d : Nat → Bool} :
    ∀ {xs ys : List DynExpr},
      dynExprListStoreFreeParam true d xs = true → dynExprListStoreFreeParam true d ys = true →
      dynExprListStoreFreeParam true d (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, _, hx, hy => by
    simp only [dynExprListStoreFreeParam, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynExprListStoreFreeParam_append_true hx.2 hy⟩

private theorem dynExprFieldsStoreFreeParam_append_true {d : Nat → Bool} :
    ∀ {xs ys : List (PString × DynExpr)},
      dynExprFieldsStoreFreeParam true d xs = true → dynExprFieldsStoreFreeParam true d ys = true →
      dynExprFieldsStoreFreeParam true d (xs ++ ys) = true
  | [], _, _, hy => hy
  | (_, _) :: xs, _, hx, hy => by
    simp only [dynExprFieldsStoreFreeParam, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynExprFieldsStoreFreeParam_append_true hx.2 hy⟩

private theorem dynExprRowsStoreFreeParam_append_true {d : Nat → Bool} :
    ∀ {xs ys : List (List DynExpr)},
      dynExprRowsStoreFreeParam true d xs = true → dynExprRowsStoreFreeParam true d ys = true →
      dynExprRowsStoreFreeParam true d (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, _, hx, hy => by
    simp only [dynExprRowsStoreFreeParam, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, dynExprRowsStoreFreeParam_append_true hx.2 hy⟩

private theorem stepCtx_inv {f : DynExpr → DynExpr} {res : Option (DynStore × Nat × DynStepOutcome)}
    {a1 : Nat} {e' : DynExpr}
    (h : (match res with
          | some (σ', alloc', .step u') => some (σ', alloc', DynStepOutcome.step (f u'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', DynStepOutcome.err err optV)
          | none => none) = some ([], a1, .step e')) :
    ∃ u', res = some ([], a1, .step u') ∧ e' = f u' := by
  cases res with
  | none => cases h
  | some tr =>
    rcases tr with ⟨σ', alloc', out⟩
    cases out with
    | err _ _ => cases h
    | step u' =>
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at h
      rcases h with ⟨rfl, rfl, hfe⟩
      exact ⟨u', rfl, hfe.symm⟩

def PureArgStepDecomp (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L a0 : Nat)
    (es : List DynExpr) (a1 : Nat) (vs : List DynExpr) (u' : DynExpr) (rest : List DynExpr) : Prop :=
  (∃ i b C,
    i < L ∧ defPure i = true ∧ D[i]? = some b ∧ a1 = a0 ∧
    isDynValList vs = true ∧
    dynExprListStoreFreeParam true defPure vs = true ∧
    dynExprListStoreFreeParam true defPure rest = true ∧
    dynGvarsBelowList L vs = true ∧
    dynGvarsBelowList L rest = true ∧
    es = vs ++ C (.gvar i) :: rest ∧ u' = C b ∧ PureEvalCtxSpec Δ defPure L C) ∨
  ((∀ D' σ, dynStepArgList Δ D' σ a0 es = .stepped σ a1 vs u' rest) ∧
   dynGvarsBelowList L (vs ++ u' :: rest) = true)

def PureFieldStepDecomp (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L a0 : Nat)
    (fs : List (PString × DynExpr)) (a1 : Nat)
    (vfs : List (PString × DynExpr)) (k : PString) (u' : DynExpr) (rest : List (PString × DynExpr)) : Prop :=
  (∃ i b C,
    i < L ∧ defPure i = true ∧ D[i]? = some b ∧ a1 = a0 ∧
    isDynValFields vfs = true ∧
    dynExprFieldsStoreFreeParam true defPure vfs = true ∧
    dynExprFieldsStoreFreeParam true defPure rest = true ∧
    dynGvarsBelowFields L vfs = true ∧
    dynGvarsBelowFields L rest = true ∧
    fs = vfs ++ (k, C (.gvar i)) :: rest ∧ u' = C b ∧ PureEvalCtxSpec Δ defPure L C) ∨
  ((∀ D' σ, dynStepFieldList Δ D' σ a0 fs = .stepped σ a1 vfs k u' rest) ∧
   dynGvarsBelowFields L (vfs ++ (k, u') :: rest) = true)

def PureRowStepDecomp (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L a0 : Nat)
    (rs : List (List DynExpr)) (a1 : Nat)
    (vrows : List (List DynExpr)) (vs : List DynExpr) (u' : DynExpr)
    (restCells : List DynExpr) (restRows : List (List DynExpr)) : Prop :=
  (∃ i b C,
    i < L ∧ defPure i = true ∧ D[i]? = some b ∧ a1 = a0 ∧
    isDynValRows vrows = true ∧ isDynValList vs = true ∧
    dynExprRowsStoreFreeParam true defPure vrows = true ∧
    dynExprListStoreFreeParam true defPure vs = true ∧
    dynExprListStoreFreeParam true defPure restCells = true ∧
    dynExprRowsStoreFreeParam true defPure restRows = true ∧
    dynGvarsBelowRows L vrows = true ∧
    dynGvarsBelowList L vs = true ∧
    dynGvarsBelowList L restCells = true ∧
    dynGvarsBelowRows L restRows = true ∧
    rs = vrows ++ (vs ++ C (.gvar i) :: restCells) :: restRows ∧
    u' = C b ∧ PureEvalCtxSpec Δ defPure L C) ∨
  ((∀ D' σ, dynStepRowList Δ D' σ a0 rs = .stepped σ a1 vrows vs u' restCells restRows) ∧
   dynGvarsBelowRows L (vrows ++ (vs ++ u' :: restCells) :: restRows) = true)

set_option maxHeartbeats 1600000 in
mutual
theorem pureStep_decompose_one (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L : Nat) :
    ∀ (e : DynExpr) {a0 a1 : Nat} {e' : DynExpr},
      rtDynStoreFree defPure e = true →
      dynGvarsBelow L e = true →
      dynStepFn Δ D [] a0 e = some ([], a1, .step e') →
      PureStepDecomp Δ D defPure L a0 e a1 e'
  | .bvar _ | .lit _ | .lam _ _ | .recLam _ _ _ | .methVal _ | .refVal _ | .arrVal _ =>
    fun _ _ h => by cases h
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ =>
    fun hsf _ _ => by cases hsf
  | .gvar i => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    simp only [dynGvarsBelow, decide_eq_true_eq] at hgv
    unfold dynStepFn at hstep
    cases hDi : D[i]? with
    | none => rw [hDi] at hstep; cases hstep
    | some b =>
      rw [hDi] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inl ⟨i, b, fun x => x, hgv, hsf, hDi, rfl, rfl, rfl, PureEvalCtxSpec.id Δ defPure L⟩
  | .letrec ars bs b => fun _ hgv hstep => by
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
    rcases hstep with ⟨_, rfl, rfl⟩
    exact Or.inr ⟨fun _ _ => rfl, dynGvarsBelow_dynSubstList Δ (dynGvarsBelowList_mkDynRecLams hgv.1) hgv.2⟩
  | .tuple opt es => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases harg : dynStepArgList Δ D [] _ es with
    | allVals =>
      rw [harg] at hstep
      have hvl := dynStepArgList_allVals_inv harg
      cases opt with
      | some _ => cases hstep
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun D' σ => by simp [dynStepFn, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hvl], hgv⟩
    | stepped σ1 a1 vs u' rest =>
      rw [harg] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureArgStep_decompose Δ D defPure L es hsf hgv harg with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .tuple opt (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          refine ⟨by cases opt <;> simp [isDynVal, isDynValList_append, hvs, isDynValList, hnvC],
            fun σ => by simp [dynStepFn, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
          dsimp only [scrubAllocIdsList]
          rw [hC.scrubCongr hs]
        · intro u hu
          exact dynExprListStoreFreeParam_append_true hvsSf (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])
        · intro u hu
          exact dynGvarsBelowList_append hvsGv (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
  | .tupleGet x idx => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases x <;> try (cases hstep; done)
      case tuple opt vs =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvl : isDynValList vs = true
          · simp only [hvl, ↓reduceIte] at hstep
            cases hget : vs[idx]? with
            | none => rw [hget] at hstep; cases hstep
            | some v =>
              rw [hget] at hstep
              simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
              rcases hstep with ⟨_, rfl, rfl⟩
              exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv, hvl, hget], dynGvarsBelow_of_getElem? hgv hget⟩
          · simp [hvl] at hstep
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := fun u => .tupleGet u idx) hstep
      exact lift_decompose_ctx (fun u => .tupleGet u idx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .record opt fs => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hfld : dynStepFieldList Δ D [] _ fs with
    | allVals =>
      rw [hfld] at hstep
      have hvf := dynStepFieldList_allVals_inv hfld
      cases opt with
      | some _ => cases hstep
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun D' σ => by simp [dynStepFn, dynStepFieldList_allVals_of_isDynValFields Δ D' σ _ hvf], hgv⟩
    | stepped σ1 a1 vfs k u' rest =>
      rw [hfld] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureFieldStep_decompose Δ D defPure L fs hsf hgv hfld with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvfs, hvfsSf, hrestSf, hvfsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .record opt (vfs ++ (k, C x) :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          refine ⟨by cases opt <;> simp [isDynVal, isDynValFields_append, hvfs, isDynValFields, hnvC],
            fun σ => by simp [dynStepFn, dynStepFieldList_ctx_step hvfs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsFields_append, scrubAllocIdsFields_append]
          dsimp only [scrubAllocIdsFields]
          rw [hC.scrubCongr hs]
        · intro u hu
          exact dynExprFieldsStoreFreeParam_append_true hvfsSf (by simp [dynExprFieldsStoreFreeParam, hC.presStoreFree hu, hrestSf])
        · intro u hu
          exact dynGvarsBelowFields_append hvfsGv (by simp [dynGvarsBelowFields, hC.presGvars hu, hrestGv])
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [hfld] at hstep; cases hstep
  | .recExtend base updates => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvb : isDynVal base with
    | true =>
      simp only [hvb, ↓reduceIte] at hstep
      cases hfld : dynStepFieldList Δ D [] _ updates with
      | allVals =>
        rw [hfld] at hstep
        have hvu := dynStepFieldList_allVals_inv hfld
        cases base <;> try (cases hstep; done)
        case record opt vfs =>
          cases opt with
          | none => cases hstep
          | some _ =>
            by_cases hvf : isDynValFields vfs = true
            · simp only [hvf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
              rcases hstep with ⟨_, rfl, rfl⟩
              exact Or.inr ⟨fun D' σ => by
                simp [dynStepFn, hvb, dynStepFieldList_allVals_of_isDynValFields Δ D' σ _ hvu, hvf],
                dynGvarsBelowFields_mergeDynRecExtend hgv.1 hgv.2⟩
            · simp [hvf] at hstep
      | stepped σ1 a1 uvs k u' rest =>
        rw [hfld] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases pureFieldStep_decompose Δ D defPure L updates hsf.2 hgv.2 hfld with
          ⟨i, b, C, hi, hdef, hDi, rfl, huvs, huvsSf, hrestSf, huvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · refine Or.inl ⟨i, b, fun x => .recExtend base (uvs ++ (k, C x) :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro D' b0 b1 u u1 hnv hst
            obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
            exact ⟨rfl, fun σ => by simp [dynStepFn, hvb, dynStepFieldList_ctx_step huvs hnvC hstC σ]⟩
          · intro u1 u2 hs
            dsimp only [ScrubSim, scrubAllocIds]
            rw [scrubAllocIdsFields_append, scrubAllocIdsFields_append]
            dsimp only [scrubAllocIdsFields]
            rw [hC.scrubCongr hs]
          · intro u hu
            simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true]
            exact ⟨hsf.1, dynExprFieldsStoreFreeParam_append_true huvsSf
              (by simp [dynExprFieldsStoreFreeParam, hC.presStoreFree hu, hrestSf])⟩
          · intro u hu
            simp only [dynGvarsBelow, Bool.and_eq_true]
            exact ⟨hgv.1, dynGvarsBelowFields_append huvsGv
              (by simp [dynGvarsBelowFields, hC.presGvars hu, hrestGv])⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hvb, hAll D' σ],
            by simp [dynGvarsBelow, hgv.1, hGv']⟩
      | errored _ _ _ _ | stuck => rw [hfld] at hstep; cases hstep
    | false =>
      simp only [hvb, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨b', hb', rfl⟩ := stepCtx_inv (f := fun u => .recExtend u updates) hstep
      exact lift_decompose_ctx (fun u => .recExtend u updates)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvb (pureStep_decompose_one Δ D defPure L base hsf.1 hgv.1 hb')
  | .getField x k => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases x <;> try (cases hstep; done)
      case record opt vfs =>
        cases opt with
        | none => cases hstep
        | some id =>
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte] at hstep
            cases hlk : lookupDynFieldExpr vfs k with
            | none => rw [hlk] at hstep; cases hstep
            | some fv =>
              rw [hlk] at hstep
              have hfvGv := dynGvarsBelow_lookupDynFieldExpr hgv hlk
              cases fv <;>
                (simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep;
                 rcases hstep with ⟨_, rfl, rfl⟩)
              all_goals
                try exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv, hvf, hlk], hfvGv⟩
              case methVal fnBody =>
                exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv, hvf, hlk],
                  dynGvarsBelow_dynSubstList Δ
                    (by simp only [dynGvarsBelowList, dynGvarsBelow] at hgv ⊢; simpa using hgv)
                    hfvGv⟩
          · simp [hvf] at hstep
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := fun u => .getField u k) hstep
      exact lift_decompose_ctx (fun u => .getField u k)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .getFieldDirect x k => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases x <;> try (cases hstep; done)
      case record opt vfs =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte] at hstep
            cases hlk : lookupDynFieldExpr vfs k with
            | none => rw [hlk] at hstep; cases hstep
            | some fv =>
              rw [hlk] at hstep
              have hfvGv := dynGvarsBelow_lookupDynFieldExpr hgv hlk
              cases fv with
              | methVal _ => cases hstep
              | _ =>
                simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                rcases hstep with ⟨_, rfl, rfl⟩
                exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv, hvf, hlk], hfvGv⟩
          · simp [hvf] at hstep
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := fun u => .getFieldDirect u k) hstep
      exact lift_decompose_ctx (fun u => .getFieldDirect u k)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .rowLit opt fs => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hfld : dynStepFieldList Δ D [] _ fs with
    | allVals =>
      rw [hfld] at hstep
      have hvf := dynStepFieldList_allVals_inv hfld
      cases opt with
      | some _ => cases hstep
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun D' σ => by simp [dynStepFn, dynStepFieldList_allVals_of_isDynValFields Δ D' σ _ hvf], hgv⟩
    | stepped σ1 a1 vfs k u' rest =>
      rw [hfld] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureFieldStep_decompose Δ D defPure L fs hsf hgv hfld with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvfs, hvfsSf, hrestSf, hvfsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .rowLit opt (vfs ++ (k, C x) :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          refine ⟨by cases opt <;> simp [isDynVal, isDynValFields_append, hvfs, isDynValFields, hnvC],
            fun σ => by simp [dynStepFn, dynStepFieldList_ctx_step hvfs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsFields_append, scrubAllocIdsFields_append]
          dsimp only [scrubAllocIdsFields]
          rw [hC.scrubCongr hs]
        · intro u hu
          exact dynExprFieldsStoreFreeParam_append_true hvfsSf (by simp [dynExprFieldsStoreFreeParam, hC.presStoreFree hu, hrestSf])
        · intro u hu
          exact dynGvarsBelowFields_append hvfsGv (by simp [dynGvarsBelowFields, hC.presGvars hu, hrestGv])
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [hfld] at hstep; cases hstep
  | .rowLit1 col val => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvc : isDynVal col with
    | true =>
      simp only [hvc, ↓reduceIte] at hstep
      cases hvv : isDynVal val with
      | true =>
        simp only [hvv, ↓reduceIte] at hstep
        cases col <;> try (cases hstep; done)
        case lit l =>
          cases l <;> try (cases hstep; done)
          case str s =>
            simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvc, hvv], by simp [dynGvarsBelow, dynGvarsBelowFields, hgv.2]⟩
      | false =>
        simp only [hvv, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨v', hv', rfl⟩ := stepCtx_inv (f := DynExpr.rowLit1 col) hstep
        exact lift_decompose_ctx (DynExpr.rowLit1 col)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvc, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvv (pureStep_decompose_one Δ D defPure L val hsf.2 hgv.2 hv')
    | false =>
      simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := fun u => .rowLit1 u val) hstep
      exact lift_decompose_ctx (fun u => .rowLit1 u val)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvc (pureStep_decompose_one Δ D defPure L col hsf.1 hgv.1 hc')
  | .rowGet row col => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvr : isDynVal row with
    | true =>
      simp only [hvr, ↓reduceIte] at hstep
      cases hvc : isDynVal col with
      | true =>
        simp only [hvc, ↓reduceIte] at hstep
        cases row <;> try (cases hstep; done)
        case rowLit opt vfs =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases col <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case str k =>
                by_cases hvf : isDynValFields vfs = true
                · simp only [hvf, ↓reduceIte] at hstep
                  cases hlk : lookupDynFieldExpr vfs k with
                  | none => rw [hlk] at hstep; cases hstep
                  | some v =>
                    rw [hlk] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvr, hvc, hvf, hlk],
                      dynGvarsBelow_lookupDynFieldExpr hgv.1 hlk⟩
                · simp [hvf] at hstep
      | false =>
        simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.rowGet row) hstep
        exact lift_decompose_ctx (DynExpr.rowGet row)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvr, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvc (pureStep_decompose_one Δ D defPure L col hsf.2 hgv.2 hc')
    | false =>
      simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := fun u => .rowGet u col) hstep
      exact lift_decompose_ctx (fun u => .rowGet u col)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvr (pureStep_decompose_one Δ D defPure L row hsf.1 hgv.1 hr')
  | .rowHas row col => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvr : isDynVal row with
    | true =>
      simp only [hvr, ↓reduceIte] at hstep
      cases hvc : isDynVal col with
      | true =>
        simp only [hvc, ↓reduceIte] at hstep
        cases row <;> try (cases hstep; done)
        case rowLit opt vfs =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases col <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case str k =>
                by_cases hvf : isDynValFields vfs = true
                · simp only [hvf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                  rcases hstep with ⟨_, rfl, rfl⟩
                  exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvr, hvc, hvf], rfl⟩
                · simp [hvf] at hstep
      | false =>
        simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.rowHas row) hstep
        exact lift_decompose_ctx (DynExpr.rowHas row)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvr, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvc (pureStep_decompose_one Δ D defPure L col hsf.2 hgv.2 hc')
    | false =>
      simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := fun u => .rowHas u col) hstep
      exact lift_decompose_ctx (fun u => .rowHas u col)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvr (pureStep_decompose_one Δ D defPure L row hsf.1 hgv.1 hr')
  | .rowColCount row => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvr : isDynVal row with
    | true =>
      simp only [hvr, ↓reduceIte] at hstep
      cases row <;> try (cases hstep; done)
      case rowLit opt vfs =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvr, hvf], rfl⟩
          · simp [hvf] at hstep
    | false =>
      simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := DynExpr.rowColCount) hstep
      exact lift_decompose_ctx DynExpr.rowColCount
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.rowColCount hs,
         fun h => h, fun h => h⟩
        hvr (pureStep_decompose_one Δ D defPure L row hsf hgv hr')
  | .rowColNameN row idx => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvr : isDynVal row with
    | true =>
      simp only [hvr, ↓reduceIte] at hstep
      cases hvi : isDynVal idx with
      | true =>
        simp only [hvi, ↓reduceIte] at hstep
        cases row <;> try (cases hstep; done)
        case rowLit opt vfs =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases idx <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case num nv =>
                by_cases hvf : isDynValFields vfs = true
                · simp only [hvf, ↓reduceIte] at hstep
                  cases hev : evalDynRowColNameN vfs nv with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok c =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvr, hvi, hvf, hev], rfl⟩
                · simp [hvf] at hstep
      | false =>
        simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨i', hi', rfl⟩ := stepCtx_inv (f := DynExpr.rowColNameN row) hstep
        exact lift_decompose_ctx (DynExpr.rowColNameN row)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvr, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvi (pureStep_decompose_one Δ D defPure L idx hsf.2 hgv.2 hi')
    | false =>
      simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := fun u => .rowColNameN u idx) hstep
      exact lift_decompose_ctx (fun u => .rowColNameN u idx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvr (pureStep_decompose_one Δ D defPure L row hsf.1 hgv.1 hr')
  | .tableLit opt cols rows => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hrow : dynStepRowList Δ D [] _ rows with
    | allVals =>
      rw [hrow] at hstep
      have hvr := dynStepRowList_allVals_inv hrow
      cases opt with
      | some _ => cases hstep
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun D' σ => by simp [dynStepFn, dynStepRowList_allVals_of_isDynValRows Δ D' σ _ hvr], hgv⟩
    | stepped σ1 a1 vrows vs u' restCells restRows =>
      rw [hrow] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureRowStep_decompose Δ D defPure L rows hsf hgv hrow with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvrows, hvs, hvrowsSf, hvsSf, hrcSf, hrrSf, hvrowsGv, hvsGv, hrcGv, hrrGv, rfl, rfl, hC⟩ |
        ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .tableLit opt cols (vrows ++ (vs ++ C x :: restCells) :: restRows),
          hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          refine ⟨by cases opt <;> simp [isDynVal, isDynValRows_append, hvrows, isDynValRows,
            isDynValList_append, hvs, isDynValList, hnvC],
            fun σ => by simp [dynStepFn, dynStepRowList_ctx_step hvrows hvs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsRows_append, scrubAllocIdsRows_append]
          dsimp only [scrubAllocIdsRows]
          rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
          dsimp only [scrubAllocIdsList]
          rw [hC.scrubCongr hs]
        · intro u hu
          have htail : dynExprListStoreFreeParam true defPure (C u :: restCells) = true := by
            dsimp only [dynExprListStoreFreeParam]; rw [Bool.and_eq_true]; exact ⟨hC.presStoreFree hu, hrcSf⟩
          have hcell : dynExprListStoreFreeParam true defPure (vs ++ C u :: restCells) = true :=
            dynExprListStoreFreeParam_append_true hvsSf htail
          have hrt : dynExprRowsStoreFreeParam true defPure ((vs ++ C u :: restCells) :: restRows) = true := by
            dsimp only [dynExprRowsStoreFreeParam]; rw [Bool.and_eq_true]; exact ⟨hcell, hrrSf⟩
          exact dynExprRowsStoreFreeParam_append_true hvrowsSf hrt
        · intro u hu
          have htail : dynGvarsBelowList L (C u :: restCells) = true := by
            dsimp only [dynGvarsBelowList]; rw [Bool.and_eq_true]; exact ⟨hC.presGvars hu, hrcGv⟩
          have hcell : dynGvarsBelowList L (vs ++ C u :: restCells) = true :=
            dynGvarsBelowList_append hvsGv htail
          have hrt : dynGvarsBelowRows L ((vs ++ C u :: restCells) :: restRows) = true := by
            dsimp only [dynGvarsBelowRows]; rw [Bool.and_eq_true]; exact ⟨hcell, hrrGv⟩
          exact dynGvarsBelowRows_append hvrowsGv hrt
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [hrow] at hstep; cases hstep
  | .tableEmpty1 col => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvc : isDynVal col with
    | true =>
      simp only [hvc, ↓reduceIte] at hstep
      cases col <;> try (cases hstep; done)
      case lit l =>
        cases l <;> try (cases hstep; done)
        case str s =>
          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
          rcases hstep with ⟨_, rfl, rfl⟩
          exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvc], rfl⟩
    | false =>
      simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.tableEmpty1) hstep
      exact lift_decompose_ctx DynExpr.tableEmpty1
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.tableEmpty1 hs,
         fun h => h, fun h => h⟩
        hvc (pureStep_decompose_one Δ D defPure L col hsf hgv hc')
  | .tableEmptyFromRow row => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvr : isDynVal row with
    | true =>
      simp only [hvr, ↓reduceIte] at hstep
      cases row <;> try (cases hstep; done)
      case rowLit opt vfs =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvf : isDynValFields vfs = true
          · simp only [hvf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvr, hvf], rfl⟩
          · simp [hvf] at hstep
    | false =>
      simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := DynExpr.tableEmptyFromRow) hstep
      exact lift_decompose_ctx DynExpr.tableEmptyFromRow
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.tableEmptyFromRow hs,
         fun h => h, fun h => h⟩
        hvr (pureStep_decompose_one Δ D defPure L row hsf hgv hr')
  | .tableLen tbl => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases tbl <;> try (cases hstep; done)
      case tableLit opt cols rows =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvr : isDynValRows rows = true
          · simp only [hvr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr], rfl⟩
          · simp [hvr] at hstep
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := DynExpr.tableLen) hstep
      exact lift_decompose_ctx DynExpr.tableLen
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.tableLen hs,
         fun h => h, fun h => h⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf hgv ht')
  | .tableColCount tbl => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases tbl <;> try (cases hstep; done)
      case tableLit opt cols rows =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvr : isDynValRows rows = true
          · simp only [hvr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr], rfl⟩
          · simp [hvr] at hstep
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := DynExpr.tableColCount) hstep
      exact lift_decompose_ctx DynExpr.tableColCount
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.tableColCount hs,
         fun h => h, fun h => h⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf hgv ht')
  | .tableColNameN tbl idx => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvi : isDynVal idx with
      | true =>
        simp only [hvi, ↓reduceIte] at hstep
        cases tbl <;> try (cases hstep; done)
        case tableLit opt cols rows =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases idx <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case num nv =>
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte] at hstep
                  cases hev : evalTableColNameN cols nv with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok c =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvi, hvr, hev], rfl⟩
                · simp [hvr] at hstep
      | false =>
        simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨i', hi', rfl⟩ := stepCtx_inv (f := DynExpr.tableColNameN tbl) hstep
        exact lift_decompose_ctx (DynExpr.tableColNameN tbl)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvi (pureStep_decompose_one Δ D defPure L idx hsf.2 hgv.2 hi')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableColNameN u idx) hstep
      exact lift_decompose_ctx (fun u => .tableColNameN u idx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .tableRowN tbl idx => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvi : isDynVal idx with
      | true =>
        simp only [hvi, ↓reduceIte] at hstep
        cases tbl <;> try (cases hstep; done)
        case tableLit opt cols rows =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases idx <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case num nv =>
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte] at hstep
                  cases hev : evalDynTableRowN cols rows nv with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok fs =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvi, hvr, hev],
                      dynGvarsBelow_evalDynTableRowN hgv.1 hev⟩
                · simp [hvr] at hstep
      | false =>
        simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨i', hi', rfl⟩ := stepCtx_inv (f := DynExpr.tableRowN tbl) hstep
        exact lift_decompose_ctx (DynExpr.tableRowN tbl)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvi (pureStep_decompose_one Δ D defPure L idx hsf.2 hgv.2 hi')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableRowN u idx) hstep
      exact lift_decompose_ctx (fun u => .tableRowN u idx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .tableCell tbl rowIdx col => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvr : isDynVal rowIdx with
      | true =>
        simp only [hvr, ↓reduceIte] at hstep
        cases hvc : isDynVal col with
        | true =>
          simp only [hvc, ↓reduceIte] at hstep
          cases tbl <;> try (cases hstep; done)
          case tableLit opt cols rows =>
            cases opt with
            | none => cases hstep
            | some _ =>
              cases rowIdx <;> try (cases hstep; done)
              case lit lr =>
                cases lr <;> try (cases hstep; done)
                case num nv =>
                  cases col <;> try (cases hstep; done)
                  case lit lc =>
                    cases lc <;> try (cases hstep; done)
                    case str k =>
                      by_cases hvrs : isDynValRows rows = true
                      · simp only [hvrs, ↓reduceIte] at hstep
                        cases hev : evalDynTableCell cols rows nv k with
                        | error _ => rw [hev] at hstep; cases hstep
                        | ok cell =>
                          rw [hev] at hstep
                          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                          rcases hstep with ⟨_, rfl, rfl⟩
                          exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr, hvc, hvrs, hev],
                            dynGvarsBelow_evalDynTableCell hgv.1.1 hev⟩
                      · simp [hvrs] at hstep
        | false =>
          simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.tableCell tbl rowIdx) hstep
          exact lift_decompose_ctx (DynExpr.tableCell tbl rowIdx)
            ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hvr, hnv, hst σ]⟩,
             fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
             fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, hsf.1.2, h],
             fun h => by simp [dynGvarsBelow, hgv.1.1, hgv.1.2, h]⟩
            hvc (pureStep_decompose_one Δ D defPure L col hsf.2 hgv.2 hc')
      | false =>
        simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := fun u => .tableCell tbl u col) hstep
        exact lift_decompose_ctx (fun u => .tableCell tbl u col)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, h, hsf.2],
           fun h => by simp [dynGvarsBelow, hgv.1.1, h, hgv.2]⟩
          hvr (pureStep_decompose_one Δ D defPure L rowIdx hsf.1.2 hgv.1.2 hr')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableCell u rowIdx col) hstep
      exact lift_decompose_ctx (fun u => .tableCell u rowIdx col)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1.1 hgv.1.1 ht')
  | .tableCellIndex tbl rowIdx colIdx => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvr : isDynVal rowIdx with
      | true =>
        simp only [hvr, ↓reduceIte] at hstep
        cases hvc : isDynVal colIdx with
        | true =>
          simp only [hvc, ↓reduceIte] at hstep
          cases tbl <;> try (cases hstep; done)
          case tableLit opt cols rows =>
            cases opt with
            | none => cases hstep
            | some _ =>
              cases rowIdx <;> try (cases hstep; done)
              case lit lr =>
                cases lr <;> try (cases hstep; done)
                case num rnv =>
                  cases colIdx <;> try (cases hstep; done)
                  case lit lc =>
                    cases lc <;> try (cases hstep; done)
                    case num cnv =>
                      by_cases hvrs : isDynValRows rows = true
                      · simp only [hvrs, ↓reduceIte] at hstep
                        cases hev : evalDynTableCellIndex cols rows rnv cnv with
                        | error _ => rw [hev] at hstep; cases hstep
                        | ok cell =>
                          rw [hev] at hstep
                          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                          rcases hstep with ⟨_, rfl, rfl⟩
                          exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr, hvc, hvrs, hev],
                            dynGvarsBelow_evalDynTableCellIndex hgv.1.1 hev⟩
                      · simp [hvrs] at hstep
        | false =>
          simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.tableCellIndex tbl rowIdx) hstep
          exact lift_decompose_ctx (DynExpr.tableCellIndex tbl rowIdx)
            ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hvr, hnv, hst σ]⟩,
             fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
             fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, hsf.1.2, h],
             fun h => by simp [dynGvarsBelow, hgv.1.1, hgv.1.2, h]⟩
            hvc (pureStep_decompose_one Δ D defPure L colIdx hsf.2 hgv.2 hc')
      | false =>
        simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := fun u => .tableCellIndex tbl u colIdx) hstep
        exact lift_decompose_ctx (fun u => .tableCellIndex tbl u colIdx)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, h, hsf.2],
           fun h => by simp [dynGvarsBelow, hgv.1.1, h, hgv.2]⟩
          hvr (pureStep_decompose_one Δ D defPure L rowIdx hsf.1.2 hgv.1.2 hr')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableCellIndex u rowIdx colIdx) hstep
      exact lift_decompose_ctx (fun u => .tableCellIndex u rowIdx colIdx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1.1 hgv.1.1 ht')
  | .tableRow tbl args => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases harg : dynStepArgList Δ D [] _ args with
      | allVals =>
        rw [harg] at hstep
        have hva := dynStepArgList_allVals_inv harg
        cases tbl <;> try (cases hstep; done)
        case tableLit opt cols rows =>
          cases opt with
          | none => cases hstep
          | some _ =>
            by_cases hvr : isDynValRows rows = true
            · simp only [hvr, ↓reduceIte] at hstep
              cases hev : evalDynTableRow cols args with
              | error _ => rw [hev] at hstep; cases hstep
              | ok outFs =>
                rw [hev] at hstep
                simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                rcases hstep with ⟨_, rfl, rfl⟩
                have houtGv : dynGvarsBelowFields L outFs = true := by
                  unfold evalDynTableRow at hev
                  split at hev
                  · rcases Except.ok.inj hev with rfl
                    exact dynGvarsBelowFields_zip cols hgv.2
                  · cases hev
                exact Or.inr ⟨fun D' σ => by
                  simp [dynStepFn, hvt, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hva, hvr, hev],
                  houtGv⟩
            · simp [hvr] at hstep
      | stepped σ1 a1 vs u' rest =>
        rw [harg] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases pureArgStep_decompose Δ D defPure L args hsf.2 hgv.2 harg with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · refine Or.inl ⟨i, b, fun x => .tableRow tbl (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro D' b0 b1 u u1 hnv hst
            obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
            exact ⟨rfl, fun σ => by simp [dynStepFn, hvt, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
          · intro u1 u2 hs
            dsimp only [ScrubSim, scrubAllocIds]
            rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
            dsimp only [scrubAllocIdsList]
            rw [hC.scrubCongr hs]
          · intro u hu
            simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true]
            exact ⟨hsf.1, dynExprListStoreFreeParam_append_true hvsSf
              (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])⟩
          · intro u hu
            simp only [dynGvarsBelow, Bool.and_eq_true]
            exact ⟨hgv.1, dynGvarsBelowList_append hvsGv
              (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hvt, hAll D' σ], by simp [dynGvarsBelow, hgv.1, hGv']⟩
      | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableRow u args) hstep
      exact lift_decompose_ctx (fun u => .tableRow u args)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .tableEmpty tbl => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases tbl <;> try (cases hstep; done)
      case tableLit opt cols rows =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvr : isDynValRows rows = true
          · simp only [hvr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr], rfl⟩
          · simp [hvr] at hstep
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := DynExpr.tableEmpty) hstep
      exact lift_decompose_ctx DynExpr.tableEmpty
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.tableEmpty hs,
         fun h => h, fun h => h⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf hgv ht')
  | .tableAddRow tbl row => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvr : isDynVal row with
      | true =>
        simp only [hvr, ↓reduceIte] at hstep
        cases tbl <;> try (cases hstep; done)
        case tableLit opt1 cols rows =>
          cases opt1 with
          | none => cases hstep
          | some _ =>
            cases row <;> try (cases hstep; done)
            case rowLit opt2 vfs =>
              cases opt2 with
              | none => cases hstep
              | some _ =>
                by_cases hok : (isDynValRows rows && isDynValFields vfs) = true
                · simp only [Bool.and_eq_true] at hok
                  simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte] at hstep
                  cases hev : evalDynTableAddRow cols rows vfs with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok outRows =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    have houtGv : dynGvarsBelowRows L outRows = true := by
                      unfold evalDynTableAddRow at hev
                      split at hev
                      · rcases Except.ok.inj hev with rfl
                        have hmapGv : ∀ (fs : List (PString × DynExpr)),
                            dynGvarsBelowFields L fs = true → dynGvarsBelowList L (fs.map Prod.snd) = true := by
                          intro fs
                          induction fs with
                          | nil => intro _; rfl
                          | cons p rest ih =>
                            intro h
                            simp only [dynGvarsBelowFields, Bool.and_eq_true] at h
                            simp [dynGvarsBelowList, h.1, ih h.2]
                        exact dynGvarsBelowRows_append hgv.1 (by simp [dynGvarsBelowRows, hmapGv vfs hgv.2])
                      · cases hev
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvr, hok.1, hok.2, hev], houtGv⟩
                · simp only [Bool.and_eq_true, not_and] at hok
                  by_cases hvrs : isDynValRows rows = true
                  · simp [hvrs, hok hvrs] at hstep
                  · simp [hvrs] at hstep
      | false =>
        simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨r', hr', rfl⟩ := stepCtx_inv (f := DynExpr.tableAddRow tbl) hstep
        exact lift_decompose_ctx (DynExpr.tableAddRow tbl)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvr (pureStep_decompose_one Δ D defPure L row hsf.2 hgv.2 hr')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableAddRow u row) hstep
      exact lift_decompose_ctx (fun u => .tableAddRow u row)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .tableStack t1 t2 => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv1 : isDynVal t1 with
    | true =>
      simp only [hv1, ↓reduceIte] at hstep
      cases hv2 : isDynVal t2 with
      | true =>
        simp only [hv2, ↓reduceIte] at hstep
        cases t1 <;> try (cases hstep; done)
        case tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => cases hstep
          | some _ =>
            cases t2 <;> try (cases hstep; done)
            case tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => cases hstep
              | some _ =>
                by_cases hok : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [Bool.and_eq_true] at hok
                  simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte] at hstep
                  cases hev : evalDynTableStack cols1 rows1 cols2 rows2 with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok outRows =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    have houtGv : dynGvarsBelowRows L outRows = true := by
                      unfold evalDynTableStack at hev
                      split at hev
                      · cases hev
                      · cases hi : evalTableColIdxs cols2 cols1 with
                        | none => rw [hi] at hev; cases hev
                        | some idxs =>
                          rw [hi] at hev
                          dsimp only at hev
                          cases hp : projectDynRows rows2 idxs with
                          | none => rw [hp] at hev; cases hev
                          | some rs2 =>
                            rw [hp] at hev; rcases Except.ok.inj hev with rfl
                            exact dynGvarsBelowRows_append hgv.1 (dynGvarsBelowRows_projectDynRows hgv.2 hp)
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv1, hv2, hok.1, hok.2, hev], houtGv⟩
                · simp only [Bool.and_eq_true, not_and] at hok
                  by_cases hvr1 : isDynValRows rows1 = true
                  · simp [hvr1, hok hvr1] at hstep
                  · simp [hvr1] at hstep
      | false =>
        simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨u', hu', rfl⟩ := stepCtx_inv (f := DynExpr.tableStack t1) hstep
        exact lift_decompose_ctx (DynExpr.tableStack t1)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hv1, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hv2 (pureStep_decompose_one Δ D defPure L t2 hsf.2 hgv.2 hu')
    | false =>
      simp only [hv1, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨u', hu', rfl⟩ := stepCtx_inv (f := fun u => .tableStack u t2) hstep
      exact lift_decompose_ctx (fun u => .tableStack u t2)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hv1 (pureStep_decompose_one Δ D defPure L t1 hsf.1 hgv.1 hu')
  | .tableHConcat t1 t2 => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv1 : isDynVal t1 with
    | true =>
      simp only [hv1, ↓reduceIte] at hstep
      cases hv2 : isDynVal t2 with
      | true =>
        simp only [hv2, ↓reduceIte] at hstep
        cases t1 <;> try (cases hstep; done)
        case tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => cases hstep
          | some _ =>
            cases t2 <;> try (cases hstep; done)
            case tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => cases hstep
              | some _ =>
                by_cases hok : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [Bool.and_eq_true] at hok
                  simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte] at hstep
                  cases hev : evalDynTableHConcat cols1 rows1 cols2 rows2 with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok outRows =>
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv1, hv2, hok.1, hok.2, hev],
                      dynGvarsBelowRows_evalDynTableHConcat hgv.1 hgv.2 hev⟩
                · simp only [Bool.and_eq_true, not_and] at hok
                  by_cases hvr1 : isDynValRows rows1 = true
                  · simp [hvr1, hok hvr1] at hstep
                  · simp [hvr1] at hstep
      | false =>
        simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨u', hu', rfl⟩ := stepCtx_inv (f := DynExpr.tableHConcat t1) hstep
        exact lift_decompose_ctx (DynExpr.tableHConcat t1)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hv1, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hv2 (pureStep_decompose_one Δ D defPure L t2 hsf.2 hgv.2 hu')
    | false =>
      simp only [hv1, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨u', hu', rfl⟩ := stepCtx_inv (f := fun u => .tableHConcat u t2) hstep
      exact lift_decompose_ctx (fun u => .tableHConcat u t2)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hv1 (pureStep_decompose_one Δ D defPure L t1 hsf.1 hgv.1 hu')
  | .tableReplaceCol tbl col valsTbl => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvc : isDynVal col with
      | true =>
        simp only [hvc, ↓reduceIte] at hstep
        cases hvv : isDynVal valsTbl with
        | true =>
          simp only [hvv, ↓reduceIte] at hstep
          cases tbl <;> try (cases hstep; done)
          case tableLit opt1 cols rows =>
            cases opt1 with
            | none => cases hstep
            | some _ =>
              cases col <;> try (cases hstep; done)
              case lit lc =>
                cases lc <;> try (cases hstep; done)
                case str k =>
                  cases valsTbl <;> try (cases hstep; done)
                  case tableLit opt2 vCols vRows =>
                    cases opt2 with
                    | none => cases hstep
                    | some _ =>
                      by_cases hok : (isDynValRows rows && isDynValRows vRows) = true
                      · simp only [Bool.and_eq_true] at hok
                        simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte] at hstep
                        cases hev : evalDynTableReplaceCol cols rows k vCols vRows with
                        | error _ => rw [hev] at hstep; cases hstep
                        | ok outRows =>
                          rw [hev] at hstep
                          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                          rcases hstep with ⟨_, rfl, rfl⟩
                          exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvc, hvv, hok.1, hok.2, hev],
                            dynGvarsBelowRows_evalDynTableReplaceCol hgv.1.1 hgv.2 hev⟩
                      · simp only [Bool.and_eq_true, not_and] at hok
                        by_cases hvr : isDynValRows rows = true
                        · simp [hvr, hok hvr] at hstep
                        · simp [hvr] at hstep
        | false =>
          simp only [hvv, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨v', hv', rfl⟩ := stepCtx_inv (f := DynExpr.tableReplaceCol tbl col) hstep
          exact lift_decompose_ctx (DynExpr.tableReplaceCol tbl col)
            ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hvc, hnv, hst σ]⟩,
             fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
             fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, hsf.1.2, h],
             fun h => by simp [dynGvarsBelow, hgv.1.1, hgv.1.2, h]⟩
            hvv (pureStep_decompose_one Δ D defPure L valsTbl hsf.2 hgv.2 hv')
      | false =>
        simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := fun u => .tableReplaceCol tbl u valsTbl) hstep
        exact lift_decompose_ctx (fun u => .tableReplaceCol tbl u valsTbl)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, h, hsf.2],
           fun h => by simp [dynGvarsBelow, hgv.1.1, h, hgv.2]⟩
          hvc (pureStep_decompose_one Δ D defPure L col hsf.1.2 hgv.1.2 hc')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableReplaceCol u col valsTbl) hstep
      exact lift_decompose_ctx (fun u => .tableReplaceCol u col valsTbl)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1.1 hgv.1.1 ht')
  | .tableDrop tbl col => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvc : isDynVal col with
      | true =>
        simp only [hvc, ↓reduceIte] at hstep
        cases tbl <;> try (cases hstep; done)
        case tableLit opt cols rows =>
          cases opt with
          | none => cases hstep
          | some _ =>
            cases col <;> try (cases hstep; done)
            case lit l =>
              cases l <;> try (cases hstep; done)
              case str k =>
                by_cases hvr : isDynValRows rows = true
                · simp only [hvr, ↓reduceIte] at hstep
                  cases hev : evalDynTableDrop cols rows k with
                  | error _ => rw [hev] at hstep; cases hstep
                  | ok pair =>
                    rcases pair with ⟨outC, outR⟩
                    rw [hev] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                    rcases hstep with ⟨_, rfl, rfl⟩
                    exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvc, hvr, hev],
                      dynGvarsBelowRows_evalDynTableDrop hgv.1 hev⟩
                · simp [hvr] at hstep
      | false =>
        simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.tableDrop tbl) hstep
        exact lift_decompose_ctx (DynExpr.tableDrop tbl)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvc (pureStep_decompose_one Δ D defPure L col hsf.2 hgv.2 hc')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableDrop u col) hstep
      exact lift_decompose_ctx (fun u => .tableDrop u col)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .tableRename tbl oldCol newCol => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases hvo : isDynVal oldCol with
      | true =>
        simp only [hvo, ↓reduceIte] at hstep
        cases hvn : isDynVal newCol with
        | true =>
          simp only [hvn, ↓reduceIte] at hstep
          cases tbl <;> try (cases hstep; done)
          case tableLit opt cols rows =>
            cases opt with
            | none => cases hstep
            | some _ =>
              cases oldCol <;> try (cases hstep; done)
              case lit lo =>
                cases lo <;> try (cases hstep; done)
                case str kOld =>
                  cases newCol <;> try (cases hstep; done)
                  case lit ln =>
                    cases ln <;> try (cases hstep; done)
                    case str kNew =>
                      by_cases hvr : isDynValRows rows = true
                      · simp only [hvr, ↓reduceIte] at hstep
                        cases hev : evalTableRename cols kOld kNew with
                        | error _ => rw [hev] at hstep; cases hstep
                        | ok outC =>
                          rw [hev] at hstep
                          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                          rcases hstep with ⟨_, rfl, rfl⟩
                          exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvt, hvo, hvn, hvr, hev], hgv.1.1⟩
                      · simp [hvr] at hstep
        | false =>
          simp only [hvn, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨n', hn', rfl⟩ := stepCtx_inv (f := DynExpr.tableRename tbl oldCol) hstep
          exact lift_decompose_ctx (DynExpr.tableRename tbl oldCol)
            ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hvo, hnv, hst σ]⟩,
             fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
             fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, hsf.1.2, h],
             fun h => by simp [dynGvarsBelow, hgv.1.1, hgv.1.2, h]⟩
            hvn (pureStep_decompose_one Δ D defPure L newCol hsf.2 hgv.2 hn')
      | false =>
        simp only [hvo, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨o', ho', rfl⟩ := stepCtx_inv (f := fun u => .tableRename tbl u newCol) hstep
        exact lift_decompose_ctx (fun u => .tableRename tbl u newCol)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hvt, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1.1, h, hsf.2],
           fun h => by simp [dynGvarsBelow, hgv.1.1, h, hgv.2]⟩
          hvo (pureStep_decompose_one Δ D defPure L oldCol hsf.1.2 hgv.1.2 ho')
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableRename u oldCol newCol) hstep
      exact lift_decompose_ctx (fun u => .tableRename u oldCol newCol)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1.1 hgv.1.1 ht')
  | .tableSelect tbl colsExprs => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvt : isDynVal tbl with
    | true =>
      simp only [hvt, ↓reduceIte] at hstep
      cases harg : dynStepArgList Δ D [] _ colsExprs with
      | allVals =>
        rw [harg] at hstep
        have hva := dynStepArgList_allVals_inv harg
        cases tbl <;> try (cases hstep; done)
        case tableLit opt cols rows =>
          cases opt with
          | none => cases hstep
          | some _ =>
            by_cases hvr : isDynValRows rows = true
            · simp only [hvr, ↓reduceIte] at hstep
              cases hev : evalDynTableSelect cols rows colsExprs with
              | error _ => rw [hev] at hstep; cases hstep
              | ok pair =>
                rcases pair with ⟨outC, outR⟩
                rw [hev] at hstep
                simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                rcases hstep with ⟨_, rfl, rfl⟩
                exact Or.inr ⟨fun D' σ => by
                  simp [dynStepFn, hvt, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hva, hvr, hev],
                  dynGvarsBelowRows_evalDynTableSelect hgv.1 hev⟩
            · simp [hvr] at hstep
      | stepped σ1 a1 vs u' rest =>
        rw [harg] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases pureArgStep_decompose Δ D defPure L colsExprs hsf.2 hgv.2 harg with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · refine Or.inl ⟨i, b, fun x => .tableSelect tbl (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro D' b0 b1 u u1 hnv hst
            obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
            exact ⟨rfl, fun σ => by simp [dynStepFn, hvt, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
          · intro u1 u2 hs
            dsimp only [ScrubSim, scrubAllocIds]
            rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
            dsimp only [scrubAllocIdsList]
            rw [hC.scrubCongr hs]
          · intro u hu
            simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true]
            exact ⟨hsf.1, dynExprListStoreFreeParam_append_true hvsSf
              (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])⟩
          · intro u hu
            simp only [dynGvarsBelow, Bool.and_eq_true]
            exact ⟨hgv.1, dynGvarsBelowList_append hvsGv
              (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hvt, hAll D' σ], by simp [dynGvarsBelow, hgv.1, hGv']⟩
      | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
    | false =>
      simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨t', ht', rfl⟩ := stepCtx_inv (f := fun u => .tableSelect u colsExprs) hstep
      exact lift_decompose_ctx (fun u => .tableSelect u colsExprs)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvt (pureStep_decompose_one Δ D defPure L tbl hsf.1 hgv.1 ht')
  | .adtCtor adtId varIdx opt args => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases harg : dynStepArgList Δ D [] _ args with
    | allVals =>
      rw [harg] at hstep
      have hvl := dynStepArgList_allVals_inv harg
      cases opt with
      | some _ => cases hstep
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun D' σ => by simp [dynStepFn, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hvl], hgv⟩
    | stepped σ1 a1 vs u' rest =>
      rw [harg] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureArgStep_decompose Δ D defPure L args hsf hgv harg with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .adtCtor adtId varIdx opt (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          refine ⟨by cases opt <;> simp [isDynVal, isDynValList_append, hvs, isDynValList, hnvC],
            fun σ => by simp [dynStepFn, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
          dsimp only [scrubAllocIdsList]
          rw [hC.scrubCongr hs]
        · intro u hu
          exact dynExprListStoreFreeParam_append_true hvsSf (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])
        · intro u hu
          exact dynGvarsBelowList_append hvsGv (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
  | .cases_ adtId scrut branches elseBr => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvs : isDynVal scrut with
    | true =>
      simp only [hvs, ↓reduceIte] at hstep
      cases scrut <;> try (cases hstep; done)
      case adtCtor _ varIdx opt vs =>
        cases opt with
        | none => cases hstep
        | some _ =>
          by_cases hvl : isDynValList vs = true
          · simp only [hvl, ↓reduceIte] at hstep
            cases hbr : findDynCasesBranch branches varIdx with
            | some body =>
              rw [hbr] at hstep
              simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
              rcases hstep with ⟨_, rfl, rfl⟩
              exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvs, hvl, hbr],
                dynGvarsBelow_dynSubstList Δ hgv.1.1 (dynGvarsBelow_findDynCasesBranch hgv.1.2 hbr)⟩
            | none =>
              rw [hbr] at hstep
              cases elseBr with
              | none => cases hstep
              | some eb =>
                simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                rcases hstep with ⟨_, rfl, rfl⟩
                exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvs, hvl, hbr], hgv.2⟩
          · simp [hvl] at hstep
    | false =>
      simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨s', hs', rfl⟩ := stepCtx_inv (f := fun u => .cases_ adtId u branches elseBr) hstep
      exact lift_decompose_ctx (fun u => .cases_ adtId u branches elseBr)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvs (pureStep_decompose_one Δ D defPure L scrut hsf.1.1 hgv.1.1 hs')
  | .isAdt adtId x => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv], rfl⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := DynExpr.isAdt adtId) hstep
      exact lift_decompose_ctx (DynExpr.isAdt adtId)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg (DynExpr.isAdt adtId) hs,
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .isVariant adtId varIdx x => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv], rfl⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := DynExpr.isVariant adtId varIdx) hstep
      exact lift_decompose_ctx (DynExpr.isVariant adtId varIdx)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg (DynExpr.isVariant adtId varIdx) hs,
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .asTag tag s elseE => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvs : isDynVal s with
    | true =>
      simp only [hvs, ↓reduceIte] at hstep
      cases hex : extractDynGroundVal tag s with
      | some v =>
        rw [hex] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvs, hex], dynGvarsBelow_extractDynGroundVal hgv.1 hex⟩
      | none =>
        rw [hex] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvs, hex], hgv.2⟩
    | false =>
      simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨s', hs', rfl⟩ := stepCtx_inv (f := fun u => .asTag tag u elseE) hstep
      exact lift_decompose_ctx (fun u => .asTag tag u elseE)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvs (pureStep_decompose_one Δ D defPure L s hsf.1 hgv.1 hs')
  | .app fn args => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvf : isDynVal fn with
    | true =>
      simp only [hvf, ↓reduceIte] at hstep
      cases harg : dynStepArgList Δ D [] _ args with
      | allVals =>
        rw [harg] at hstep
        have hva := dynStepArgList_allVals_inv harg
        cases fn <;> try (cases hstep; done)
        case lam arity body =>
          by_cases hlen : (args.length == arity) = true
          · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
            rcases hstep with ⟨_, rfl, rfl⟩
            exact Or.inr ⟨fun D' σ => by
              simp [dynStepFn, hvf, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hva, hlen],
              dynGvarsBelow_dynSubstList Δ hgv.2 hgv.1⟩
          · simp [hlen] at hstep
        case recLam arities bodies idx =>
          by_cases hsb : (arities.length == bodies.length) = true
          · simp only [hsb, ↓reduceIte] at hstep
            cases har : arities[idx]? with
            | none => rw [har] at hstep; cases hstep
            | some arity =>
              cases hbo : bodies[idx]? with
              | none => rw [har, hbo] at hstep; cases hstep
              | some fbody =>
                rw [har, hbo] at hstep
                by_cases hlen : (args.length == arity) = true
                · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
                  rcases hstep with ⟨_, rfl, rfl⟩
                  exact Or.inr ⟨fun D' σ => by
                    simp [dynStepFn, hvf, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hva, hsb, har, hbo, hlen],
                    dynGvarsBelow_dynSubstList Δ
                      (dynGvarsBelowList_append hgv.2 (dynGvarsBelowList_mkDynRecLams hgv.1))
                      (dynGvarsBelow_of_getElem? hgv.1 hbo)⟩
                · simp [hlen] at hstep
          · simp [hsb] at hstep
      | stepped σ1 a1 vs u' rest =>
        rw [harg] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases pureArgStep_decompose Δ D defPure L args hsf.2 hgv.2 harg with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · refine Or.inl ⟨i, b, fun x => .app fn (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro D' b0 b1 u u1 hnv hst
            obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
            exact ⟨rfl, fun σ => by simp [dynStepFn, hvf, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
          · intro u1 u2 hs
            dsimp only [ScrubSim, scrubAllocIds]
            rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
            dsimp only [scrubAllocIdsList]
            rw [hC.scrubCongr hs]
          · intro u hu
            simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true]
            exact ⟨hsf.1, dynExprListStoreFreeParam_append_true hvsSf
              (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])⟩
          · intro u hu
            simp only [dynGvarsBelow, Bool.and_eq_true]
            exact ⟨hgv.1, dynGvarsBelowList_append hvsGv
              (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hvf, hAll D' σ], by simp [dynGvarsBelow, hgv.1, hGv']⟩
      | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
    | false =>
      simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨f', hf', rfl⟩ := stepCtx_inv (f := fun u => .app u args) hstep
      exact lift_decompose_ctx (fun u => .app u args)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hvf (pureStep_decompose_one Δ D defPure L fn hsf.1 hgv.1 hf')
  | .primApp p args => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at hsf
    unfold dynStepFn at hstep
    cases harg : dynStepArgList Δ D [] _ args with
    | allVals =>
      rw [harg] at hstep
      have hva := dynStepArgList_allVals_inv harg
      cases hδ : δ_step Δ [] p args with
      | none => rw [hδ] at hstep; cases hstep
      | some res =>
        rw [hδ] at hstep
        cases res with
        | error _ => cases hstep
        | ok v' =>
          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
          rcases hstep with ⟨_, rfl, rfl⟩
          obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hδ
          exact Or.inr ⟨fun D' σ => by
            simp [dynStepFn, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hva,
              delta_step_indep Δ Δ σ [] p args hsf.1, hδ],
            rfl⟩
    | stepped σ1 a1 vs u' rest =>
      rw [harg] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases pureArgStep_decompose Δ D defPure L args hsf.2 hgv harg with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · refine Or.inl ⟨i, b, fun x => .primApp p (vs ++ C x :: rest), hi, hdef, hDi, rfl, rfl, rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro D' b0 b1 u u1 hnv hst
          obtain ⟨hnvC, hstC⟩ := hC.evalCtx D' hnv hst
          exact ⟨rfl, fun σ => by simp [dynStepFn, dynStepArgList_ctx_step hvs hnvC hstC σ]⟩
        · intro u1 u2 hs
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsList_append, scrubAllocIdsList_append]
          dsimp only [scrubAllocIdsList]
          rw [hC.scrubCongr hs]
        · intro u hu
          simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨hsf.1, dynExprListStoreFreeParam_append_true hvsSf
            (by simp [dynExprListStoreFreeParam, hC.presStoreFree hu, hrestSf])⟩
        · intro u hu
          exact dynGvarsBelowList_append hvsGv
            (by simp [dynGvarsBelowList, hC.presGvars hu, hrestGv])
      · exact Or.inr ⟨fun D' σ => by simp [dynStepFn, hAll D' σ], hGv'⟩
    | errored _ _ _ _ | stuck => rw [harg] at hstep; cases hstep
  | .let_ val body => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv : isDynVal val with
    | true =>
      simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv],
        dynGvarsBelow_dynSubstList Δ (by simp [dynGvarsBelowList, hgv.1]) hgv.2⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨v', hv', rfl⟩ := stepCtx_inv (f := fun u => .let_ u body) hstep
      exact lift_decompose_ctx (fun u => .let_ u body)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hv (pureStep_decompose_one Δ D defPure L val hsf.1 hgv.1 hv')
  | .if_ cond tBr eBr => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hvc : isDynVal cond with
    | true =>
      simp only [hvc, ↓reduceIte] at hstep
      cases cond <;> try (cases hstep; done)
      case lit l =>
        cases l <;> try (cases hstep; done)
        case bool b =>
          cases b <;>
            (simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep;
             rcases hstep with ⟨_, rfl, rfl⟩)
          · exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvc], hgv.2⟩
          · exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hvc], hgv.1.2⟩
    | false =>
      simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := fun u => .if_ u tBr eBr) hstep
      exact lift_decompose_ctx (fun u => .if_ u tBr eBr)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.1.2, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.1.2, hgv.2]⟩
        hvc (pureStep_decompose_one Δ D defPure L cond hsf.1.1 hgv.1.1 hc')
  | .seq e1 e2 => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv1 : isDynVal e1 with
    | true =>
      simp only [hv1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv1], hgv.2⟩
    | false =>
      simp only [hv1, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨e1', he1', rfl⟩ := stepCtx_inv (f := fun u => .seq u e2) hstep
      exact lift_decompose_ctx (fun u => .seq u e2)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hv1 (pureStep_decompose_one Δ D defPure L e1 hsf.1 hgv.1 he1')
  | .raise x => fun hsf hgv hstep => by
    unfold dynStepFn at hstep
    cases hv : isDynVal x with
    | true => simp [hv] at hstep
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨x', hx', rfl⟩ := stepCtx_inv (f := DynExpr.raise) hstep
      exact lift_decompose_ctx DynExpr.raise
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => congrArg DynExpr.raise hs,
         fun h => h, fun h => h⟩
        hv (pureStep_decompose_one Δ D defPure L x hsf hgv hx')
  | .refineCast lbl val cond => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv : isDynVal val with
    | true =>
      simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
      rcases hstep with ⟨_, rfl, rfl⟩
      exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv], by
        dsimp only [dynGvarsBelow]
        rw [Bool.and_eq_true]
        exact ⟨hgv.1, dynGvarsBelow_dynSubstList Δ (by dsimp only [dynGvarsBelowList]; rw [hgv.1]; rfl) hgv.2⟩⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨v', hv', rfl⟩ := stepCtx_inv (f := fun u => .refineCast lbl u cond) hstep
      exact lift_decompose_ctx (fun u => .refineCast lbl u cond)
        ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hnv, hst σ]⟩,
         fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
         fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, h, hsf.2],
         fun h => by simp [dynGvarsBelow, h, hgv.2]⟩
        hv (pureStep_decompose_one Δ D defPure L val hsf.1 hgv.1 hv')
  | .refineCheck lbl val cond => fun hsf hgv hstep => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelow, Bool.and_eq_true] at hgv
    unfold dynStepFn at hstep
    cases hv : isDynVal val with
    | false => simp [hv] at hstep
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases hvc : isDynVal cond with
      | true =>
        simp only [hvc, ↓reduceIte] at hstep
        cases cond <;> try (cases hstep; done)
        case lit l =>
          cases l <;> try (cases hstep; done)
          case bool b =>
            cases b
            · cases hstep
            · simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hstep
              rcases hstep with ⟨_, rfl, rfl⟩
              exact Or.inr ⟨fun _ _ => by simp [dynStepFn, hv, hvc], hgv.1⟩
      | false =>
        simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨c', hc', rfl⟩ := stepCtx_inv (f := DynExpr.refineCheck lbl val) hstep
        exact lift_decompose_ctx (DynExpr.refineCheck lbl val)
          ⟨fun _ {_ _ _ _} hnv hst => ⟨rfl, fun σ => by simp [dynStepFn, hv, hnv, hst σ]⟩,
           fun hs => by dsimp only [ScrubSim, scrubAllocIds]; rw [hs],
           fun h => by simp [rtDynStoreFree, dynExprStoreFreeParam, hsf.1, h],
           fun h => by simp [dynGvarsBelow, hgv.1, h]⟩
          hvc (pureStep_decompose_one Δ D defPure L cond hsf.2 hgv.2 hc')

theorem pureArgStep_decompose (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L : Nat) :
    ∀ (es : List DynExpr) {a0 a1 : Nat} {vs : List DynExpr} {u' : DynExpr} {rest : List DynExpr},
      dynExprListStoreFreeParam true defPure es = true →
      dynGvarsBelowList L es = true →
      dynStepArgList Δ D [] a0 es = .stepped [] a1 vs u' rest →
      PureArgStepDecomp Δ D defPure L a0 es a1 vs u' rest
  | [] => fun _ _ h => by cases h
  | x :: xs => fun hsf hgv hstep => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelowList, Bool.and_eq_true] at hgv
    unfold dynStepArgList at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases hxs : dynStepArgList Δ D [] _ xs with
      | allVals | errored _ _ _ _ | stuck => rw [hxs] at hstep; cases hstep
      | stepped σ1 a1 vs0 u' rest0 =>
        rw [hxs] at hstep
        injection hstep with hσ ha1 hvs hu' hrest
        subst hσ; subst ha1; subst hvs; subst hu'; subst hrest
        rcases pureArgStep_decompose Δ D defPure L xs hsf.2 hgv.2 hxs with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvs0, hvsSf, hrestSf, hvsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl,
            by simp [isDynValList, hv, hvs0],
            by simp [dynExprListStoreFreeParam, hsf.1, hvsSf], hrestSf,
            by simp [dynGvarsBelowList, hgv.1, hvsGv], hrestGv, rfl, rfl, hC⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepArgList, hv, hAll D' σ],
            by simp [dynGvarsBelowList, hgv.1, hGv']⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hx : dynStepFn Δ D [] _ x with
      | none => rw [hx] at hstep; cases hstep
      | some tr =>
        rcases tr with ⟨σ1, a1, out⟩
        rw [hx] at hstep
        cases out with
        | err _ _ => cases hstep
        | step u' =>
          injection hstep with hσ ha1 hvs hu' hrest
          subst hσ; subst ha1; subst hvs; subst hu'; subst hrest
          rcases pureStep_decompose_one Δ D defPure L x hsf.1 hgv.1 hx with
            ⟨i, b, C, hi, hdef, hDi, rfl, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
          · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl, rfl, rfl, hsf.2, rfl, hgv.2, rfl, rfl, hC⟩
          · exact Or.inr ⟨fun D' σ => by simp [dynStepArgList, hv, hAll D' σ],
              by simp [dynGvarsBelowList, hGv', hgv.2]⟩

theorem pureFieldStep_decompose (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L : Nat) :
    ∀ (fs : List (PString × DynExpr)) {a0 a1 : Nat}
      {vfs : List (PString × DynExpr)} {k : PString} {u' : DynExpr} {rest : List (PString × DynExpr)},
      dynExprFieldsStoreFreeParam true defPure fs = true →
      dynGvarsBelowFields L fs = true →
      dynStepFieldList Δ D [] a0 fs = .stepped [] a1 vfs k u' rest →
      PureFieldStepDecomp Δ D defPure L a0 fs a1 vfs k u' rest
  | [] => fun _ _ h => by cases h
  | (fk, x) :: xs => fun hsf hgv hstep => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelowFields, Bool.and_eq_true] at hgv
    unfold dynStepFieldList at hstep
    cases hv : isDynVal x with
    | true =>
      simp only [hv, ↓reduceIte] at hstep
      cases hxs : dynStepFieldList Δ D [] _ xs with
      | allVals | errored _ _ _ _ | stuck => rw [hxs] at hstep; cases hstep
      | stepped σ1 a1 vfs0 k u' rest0 =>
        rw [hxs] at hstep
        injection hstep with hσ ha1 hvfs hk hu' hrest
        subst hσ; subst ha1; subst hvfs; subst hk; subst hu'; subst hrest
        rcases pureFieldStep_decompose Δ D defPure L xs hsf.2 hgv.2 hxs with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvfs0, hvfsSf, hrestSf, hvfsGv, hrestGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl,
            by simp [isDynValFields, hv, hvfs0],
            by simp [dynExprFieldsStoreFreeParam, hsf.1, hvfsSf], hrestSf,
            by simp [dynGvarsBelowFields, hgv.1, hvfsGv], hrestGv, rfl, rfl, hC⟩
        · exact Or.inr ⟨fun D' σ => by simp [dynStepFieldList, hv, hAll D' σ],
            by simp [dynGvarsBelowFields, hgv.1, hGv']⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hx : dynStepFn Δ D [] _ x with
      | none => rw [hx] at hstep; cases hstep
      | some tr =>
        rcases tr with ⟨σ1, a1, out⟩
        rw [hx] at hstep
        cases out with
        | err _ _ => cases hstep
        | step u' =>
          injection hstep with hσ ha1 hvfs hk hu' hrest
          subst hσ; subst ha1; subst hvfs; subst hk; subst hu'; subst hrest
          rcases pureStep_decompose_one Δ D defPure L x hsf.1 hgv.1 hx with
            ⟨i, b, C, hi, hdef, hDi, rfl, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
          · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl, rfl, rfl, hsf.2, rfl, hgv.2, rfl, rfl, hC⟩
          · exact Or.inr ⟨fun D' σ => by simp [dynStepFieldList, hv, hAll D' σ],
              by simp [dynGvarsBelowFields, hGv', hgv.2]⟩

theorem pureRowStep_decompose (Δ : Adts) (D : DynDefs) (defPure : Nat → Bool) (L : Nat) :
    ∀ (rs : List (List DynExpr)) {a0 a1 : Nat}
      {vrows : List (List DynExpr)} {vs : List DynExpr} {u' : DynExpr}
      {restCells : List DynExpr} {restRows : List (List DynExpr)},
      dynExprRowsStoreFreeParam true defPure rs = true →
      dynGvarsBelowRows L rs = true →
      dynStepRowList Δ D [] a0 rs = .stepped [] a1 vrows vs u' restCells restRows →
      PureRowStepDecomp Δ D defPure L a0 rs a1 vrows vs u' restCells restRows
  | [] => fun _ _ h => by cases h
  | r :: rs => fun hsf hgv hstep => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at hsf
    simp only [dynGvarsBelowRows, Bool.and_eq_true] at hgv
    unfold dynStepRowList at hstep
    cases hr : dynStepArgList Δ D [] _ r with
    | allVals =>
      rw [hr] at hstep
      have hvr := dynStepArgList_allVals_inv hr
      cases hrs : dynStepRowList Δ D [] _ rs with
      | allVals | errored _ _ _ _ | stuck => rw [hrs] at hstep; cases hstep
      | stepped σ1 a1 vrows0 vs u' restCells restRows0 =>
        rw [hrs] at hstep
        injection hstep with hσ ha1 hvrows hvs hu' hrc hrr
        subst hσ; subst ha1; subst hvrows; subst hvs; subst hu'; subst hrc; subst hrr
        rcases pureRowStep_decompose Δ D defPure L rs hsf.2 hgv.2 hrs with
          ⟨i, b, C, hi, hdef, hDi, rfl, hvrows0, hvs, hvrowsSf, hvsSf, hrcSf, hrrSf,
            hvrowsGv, hvsGv, hrcGv, hrrGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
        · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl,
            by simp [isDynValRows, hvr, hvrows0], hvs,
            by simp [dynExprRowsStoreFreeParam, hsf.1, hvrowsSf], hvsSf, hrcSf, hrrSf,
            by simp [dynGvarsBelowRows, hgv.1, hvrowsGv], hvsGv, hrcGv, hrrGv, rfl, rfl, hC⟩
        · exact Or.inr ⟨fun D' σ => by
            simp [dynStepRowList, dynStepArgList_allVals_of_isDynValList Δ D' σ _ hvr, hAll D' σ],
            by simp [dynGvarsBelowRows, hgv.1, hGv']⟩
    | stepped σ1 a1 vs u' restCells =>
      rw [hr] at hstep
      injection hstep with hσ ha1 hvrows hvs hu' hrc hrr
      subst hσ; subst ha1; subst hvrows; subst hvs; subst hu'; subst hrc; subst hrr
      rcases pureArgStep_decompose Δ D defPure L r hsf.1 hgv.1 hr with
        ⟨i, b, C, hi, hdef, hDi, rfl, hvs, hvsSf, hrcSf, hvsGv, hrcGv, rfl, rfl, hC⟩ | ⟨hAll, hGv'⟩
      · exact Or.inl ⟨i, b, C, hi, hdef, hDi, rfl, rfl, hvs, rfl, hvsSf, hrcSf, hsf.2,
          rfl, hvsGv, hrcGv, hgv.2, rfl, rfl, hC⟩
      · exact Or.inr ⟨fun D' σ => by simp [dynStepRowList, hAll D' σ],
          by simp [dynGvarsBelowRows, hGv', hgv.2]⟩
    | errored _ _ _ _ | stuck => rw [hr] at hstep; cases hstep
end

structure PureDefsBridge (Δ : Adts) (L : Nat) (D_rt canonDefs : DynDefs) (defPure : Nat → Bool) : Prop where
  len_rt : D_rt.length = L
  defsRtPure : DynDefsStoreFreeOn D_rt (defPureBelow L defPure)
  defsCanonPure : DynDefsStoreFreeOn canonDefs defPure
  gvarBridge :
    ∀ i, i < L → defPure i = true →
      ∃ b_rt b_can,
        D_rt[i]? = some b_rt ∧
        canonDefs[i]? = some b_can ∧
        dynGvarsBelow L b_rt = true ∧
        dynGvarsBelow L b_can = true ∧
        ((b_can = b_rt) ∨
         (isDynVal b_rt = true ∧
          (∀ a0, ∃ a1 v_can, isDynVal v_can = true ∧ PureRed Δ canonDefs a0 b_can a1 v_can ∧ ScrubSim b_rt v_can)))

theorem pureDefs_fwd_pureRed {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {a1 a1' : Nat} {e v1 : DynExpr}
    (hred : PureRed Δ D_rt a1 e a1' v1)
    (heSf : rtDynStoreFree defPure e = true)
    (heGv : dynGvarsBelow L e = true) :
    ∀ a2 : Nat, ∃ a2' v2, PureRed Δ canonDefs a2 e a2' v2 ∧ ScrubSim v1 v2 := by
  induction hred with
  | refl _ e0 =>
    intro a2
    exact ⟨a2, e0, .refl a2 e0, ScrubSim.refl e0⟩
  | @head a1_0 a1_mid _ e0 e_mid _ hnv hstep _ ih =>
    intro a2
    have heSfBelow := rtDynStoreFree_defPureBelow heSf heGv
    obtain ⟨_, houtBelow, _⟩ := rtDynStoreFree_dynStepFn_pure hB.defsRtPure heSfBelow (hstep [])
    have heMidSf : rtDynStoreFree defPure e_mid = true :=
      dynExprStoreFreeParam_mono true (fun j hj => by simp [defPureBelow] at hj; exact hj.2) e_mid (houtBelow e_mid rfl)
    rcases pureStep_decompose_one Δ D_rt defPure L e0 heSf heGv (hstep []) with
      ⟨i, b_rt, C, hi, hdef, hDrt, rfl, rfl, rfl, hC⟩ | ⟨hAll, hMidGv⟩
    · obtain ⟨b_rt', b_can, hDrt', hCan, hbRtGv, _, hCases⟩ := hB.gvarBridge i hi hdef
      rw [hDrt] at hDrt'; rcases Option.some.inj hDrt' with rfl
      have hMidGv : dynGvarsBelow L (C b_rt) = true := hC.presGvars hbRtGv
      rcases hCases with rfl | ⟨_, hRedCan⟩
      · obtain ⟨a2', v2, hrestCan, hsimV⟩ := ih heMidSf hMidGv a2
        exact ⟨a2', v2, (PureRed.congr_ctx hC.evalCtx (PureRed.gvar_step hCan)).trans hrestCan, hsimV⟩
      · obtain ⟨a_mid, v_can, _, hRedB, hSimB⟩ := hRedCan a2
        have hStep1 : PureRed Δ canonDefs a2 (C (.gvar i)) a_mid (C v_can) :=
          PureRed.congr_ctx hC.evalCtx ((PureRed.gvar_step hCan).trans hRedB)
        obtain ⟨a_tmp, v_tmp, hrestTmp, hsimTmp⟩ := ih heMidSf hMidGv 0
        obtain ⟨a2', v2, hrestCan, hsimCan⟩ :=
          hrestTmp.scrubSim hB.defsCanonPure heMidSf (hC.scrubCongr hSimB) a_mid
        exact ⟨a2', v2, hStep1.trans hrestCan, hsimTmp.trans hsimCan⟩
    · obtain ⟨a_tmp, v_tmp, hrestTmp, hsimTmp⟩ := ih heMidSf hMidGv a1_mid
      have hFull1 : PureRed Δ canonDefs a1_0 e0 a_tmp v_tmp :=
        .head hnv (fun σ => hAll canonDefs σ) hrestTmp
      obtain ⟨a2', v2, hFull2, hsim2⟩ :=
        hFull1.scrubSim hB.defsCanonPure heSf (ScrubSim.refl e0) a2
      exact ⟨a2', v2, hFull2, hsimTmp.trans hsim2⟩

theorem pureDefs_bwd_pureRed {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {a1 a1' : Nat} {e v1 : DynExpr}
    (hred : PureRed Δ canonDefs a1 e a1' v1)
    (hv1 : isDynVal v1 = true)
    (heSf : rtDynStoreFree defPure e = true)
    (heGv : dynGvarsBelow L e = true) :
    ∀ a2 : Nat, ∃ a2' v2, PureRed Δ D_rt a2 e a2' v2 ∧ ScrubSim v1 v2 := by
  obtain ⟨N, hN⟩ := hred.toPureRedN
  have hMain : ∀ (n : Nat) {a1 a1' : Nat} {e v1 : DynExpr},
      PureRedN Δ canonDefs n a1 e a1' v1 →
      isDynVal v1 = true →
      rtDynStoreFree defPure e = true →
      dynGvarsBelow L e = true →
      ∀ a2 : Nat, ∃ a2' v2, PureRed Δ D_rt a2 e a2' v2 ∧ ScrubSim v1 v2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a1 a1' e v1 hredN hv1 heSf heGv a2
      cases hredN with
      | refl _ _ =>
        exact ⟨a2, e, .refl a2 e, ScrubSim.refl e⟩
      | @head n' _ a1_mid _ _ e_can _ hnv hstep hrestN =>
        obtain ⟨_, houtCan, _⟩ := rtDynStoreFree_dynStepFn_pure hB.defsCanonPure heSf (hstep [])
        have heCanSf : rtDynStoreFree defPure e_can = true := houtCan e_can rfl
        rcases pureStep_decompose_one Δ canonDefs defPure L e heSf heGv (hstep []) with
          ⟨i, b_can, C, hi, hdef, hCan, rfl, rfl, rfl, hC⟩ | ⟨hAll, hCanGv⟩
        · obtain ⟨b_rt, b_can', hDrt, hCan', hbRtGv, hbCanGv, hCases⟩ := hB.gvarBridge i hi hdef
          rw [hCan] at hCan'; rcases Option.some.inj hCan' with rfl
          rcases hCases with rfl | ⟨_, hRedCan⟩
          · obtain ⟨a2', v2, hrestRt, hsimV⟩ := ih n' (Nat.lt_succ_self n') hrestN hv1 heCanSf (hC.presGvars hbCanGv) a2
            exact ⟨a2', v2, (PureRed.congr_ctx hC.evalCtx (PureRed.gvar_step hDrt)).trans hrestRt, hsimV⟩
          · obtain ⟨a_mid, v_can, _, hRedB, hSimB⟩ := hRedCan a1_mid
            have hPreC : PureRed Δ canonDefs a1_mid (C b_can) a_mid (C v_can) :=
              PureRed.congr_ctx hC.evalCtx hRedB
            obtain ⟨m, hle, hremN⟩ := PureRedN.strip_prefix hv1 hrestN hPreC
            have hSimC : ScrubSim (C v_can) (C b_rt) := hC.scrubCongr hSimB.symm
            have houtB : rtDynStoreFree defPure (C v_can) = true := by
              have hStarB := hPreC.to_dynStepFnStar []
              have hPres : ∀ {s1 s2 b0 b1 u1 u2}, DynStepFnStar Δ canonDefs s1 b0 u1 s2 b1 u2 →
                  rtDynStoreFree defPure u1 = true → rtDynStoreFree defPure u2 = true := by
                intro s1 s2 b0 b1 u1 u2 hst hsf1
                induction hst with
                | refl => exact hsf1
                | head _ hs _ ihs =>
                  obtain ⟨_, ho, _⟩ := rtDynStoreFree_dynStepFn_pure hB.defsCanonPure hsf1 hs
                  exact ihs (ho _ rfl)
              exact hPres hStarB heCanSf
            obtain ⟨a_end, v1', hremRtN, hsimV1⟩ :=
              hremN.scrubSim hB.defsCanonPure houtB hSimC 0
            have hv1' : isDynVal v1' = true := by rw [← hsimV1.isDynVal_eq]; exact hv1
            have hRtSf : rtDynStoreFree defPure (C b_rt) = true := by rw [← hSimC.rtDynStoreFree_eq]; exact houtB
            obtain ⟨a2', v2, hrestRt, hsimV2⟩ :=
              ih m (Nat.lt_succ_of_le hle) hremRtN hv1' hRtSf (hC.presGvars hbRtGv) a2
            exact ⟨a2', v2,
              (PureRed.congr_ctx hC.evalCtx (PureRed.gvar_step hDrt)).trans hrestRt,
              hsimV1.trans hsimV2⟩
        · obtain ⟨a_tmp, v_tmp, hrestTmp, hsimTmp⟩ :=
            ih n' (Nat.lt_succ_self n') hrestN hv1 heCanSf hCanGv a1_mid
          have hFull1 : PureRed Δ D_rt a1 e a_tmp v_tmp :=
            .head hnv (fun σ => hAll D_rt σ) hrestTmp
          obtain ⟨a2', v2, hFull2, hsim2⟩ :=
            hFull1.scrubSim hB.defsRtPure (rtDynStoreFree_defPureBelow heSf heGv) (ScrubSim.refl e) a2
          exact ⟨a2', v2, hFull2, hsimTmp.trans hsim2⟩
  exact hMain N hN hv1 heSf heGv

theorem pureDefs_evalPureTrue_iff {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {e : DynExpr} (heSf : rtDynStoreFree defPure e = true) (heGv : dynGvarsBelow L e = true) :
    EvalPureTrue Δ D_rt e ↔ EvalPureTrue Δ canonDefs e := by
  constructor
  · intro h a2
    obtain ⟨a1', hred⟩ := h 0
    obtain ⟨a2', v2, hred2, hsim⟩ := pureDefs_fwd_pureRed hB hred heSf heGv a2
    rw [hsim.lit_eq_right] at hred2
    exact ⟨a2', hred2⟩
  · intro h a2
    obtain ⟨a1', hred⟩ := h 0
    obtain ⟨a2', v2, hred2, hsim⟩ := pureDefs_bwd_pureRed hB hred rfl heSf heGv a2
    rw [hsim.lit_eq_right] at hred2
    exact ⟨a2', hred2⟩

theorem pureDefs_evalPureFalse_iff {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {e : DynExpr} (heSf : rtDynStoreFree defPure e = true) (heGv : dynGvarsBelow L e = true) :
    EvalPureFalse Δ D_rt e ↔ EvalPureFalse Δ canonDefs e := by
  constructor
  · intro h a2
    obtain ⟨a1', hred⟩ := h 0
    obtain ⟨a2', v2, hred2, hsim⟩ := pureDefs_fwd_pureRed hB hred heSf heGv a2
    rw [hsim.lit_eq_right] at hred2
    exact ⟨a2', hred2⟩
  · intro h a2
    obtain ⟨a1', hred⟩ := h 0
    obtain ⟨a2', v2, hred2, hsim⟩ := pureDefs_bwd_pureRed hB hred rfl heSf heGv a2
    rw [hsim.lit_eq_right] at hred2
    exact ⟨a2', hred2⟩

theorem pureDefs_stepStar_to_canonPureRed {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {σ σ' : DynStore} {a0 a1 : Nat} {e v_rt : DynExpr}
    (heSf : rtDynStoreFree defPure e = true) (heGv : dynGvarsBelow L e = true)
    (hstar : DynStepFnStar Δ D_rt σ a0 e σ' a1 v_rt) :
    ∀ a2 : Nat, ∃ a2' v_can, PureRed Δ canonDefs a2 e a2' v_can ∧ ScrubSim v_rt v_can := by
  have ⟨_, hredRt⟩ := dynStepFnStar_to_pureRed_of_rtDynStoreFree hB.defsRtPure
    (rtDynStoreFree_defPureBelow heSf heGv) hstar
  exact pureDefs_fwd_pureRed hB hredRt heSf heGv

theorem pureDefs_stepStar_to_evalPureTrue {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {σ σ' : DynStore} {a0 a1 : Nat} {e : DynExpr}
    (heSf : rtDynStoreFree defPure e = true) (heGv : dynGvarsBelow L e = true)
    (hstar : DynStepFnStar Δ D_rt σ a0 e σ' a1 (.lit (.bool true))) :
    EvalPureTrue Δ canonDefs e := by
  intro a2
  obtain ⟨a2', v_can, hred, hsim⟩ := pureDefs_stepStar_to_canonPureRed hB heSf heGv hstar a2
  rw [hsim.lit_eq_right] at hred
  exact ⟨a2', hred⟩

theorem pureDefs_stepStar_to_evalPureFalse {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {σ σ' : DynStore} {a0 a1 : Nat} {e : DynExpr}
    (heSf : rtDynStoreFree defPure e = true) (heGv : dynGvarsBelow L e = true)
    (hstar : DynStepFnStar Δ D_rt σ a0 e σ' a1 (.lit (.bool false))) :
    EvalPureFalse Δ canonDefs e := by
  intro a2
  obtain ⟨a2', v_can, hred, hsim⟩ := pureDefs_stepStar_to_canonPureRed hB heSf heGv hstar a2
  rw [hsim.lit_eq_right] at hred
  exact ⟨a2', hred⟩

theorem pureDefs_init (Δ : Adts) {canonDefs : DynDefs} {defPure : Nat → Bool}
    (hCanon : DynDefsStoreFreeOn canonDefs defPure) :
    PureDefsBridge Δ 0 [] canonDefs defPure where
  len_rt := rfl
  defsRtPure := fun _ h => by simp [defPureBelow] at h
  defsCanonPure := hCanon
  gvarBridge := fun _ hi _ => absurd hi (Nat.not_lt_zero _)

theorem pureDefs_extend_funGroup {Δ : Adts} {L : Nat} {D_rt canonDefs fg : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    (hCanFg : ∀ k < fg.length, canonDefs[L + k]? = fg[k]?)
    (hFgGv : ∀ b ∈ fg, dynGvarsBelow (L + fg.length) b = true) :
    PureDefsBridge Δ (L + fg.length) (D_rt ++ fg) canonDefs defPure where
  len_rt := by simp [hB.len_rt]
  defsRtPure := by
    intro idx hidx
    simp only [defPureBelow, Bool.and_eq_true, decide_eq_true_eq] at hidx
    by_cases hlt : idx < L
    · obtain ⟨body, hDrt, hSf⟩ := hB.defsRtPure idx (by simp [defPureBelow, hlt, hidx.2])
      refine ⟨body, getElem?_append_of_some hDrt, dynExprStoreFreeGiven_mono (fun j hj => ?_) hSf⟩
      simp only [defPureBelow, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · have hk : idx - L < fg.length := by omega
      have heq : L + (idx - L) = idx := by omega
      have hfg : fg[idx - L]? = some (fg[idx - L]'hk) := List.getElem?_eq_getElem hk
      have hcan : canonDefs[idx]? = some (fg[idx - L]'hk) := by
        have hc := hCanFg (idx - L) hk
        rw [heq] at hc
        exact hc.trans hfg
      obtain ⟨body, hcan', hSfCan⟩ := hB.defsCanonPure idx hidx.2
      rw [hcan] at hcan'; rcases Option.some.inj hcan' with rfl
      have hDrt' : (D_rt ++ fg)[idx]? = some (fg[idx - L]'hk) := by
        rw [List.getElem?_append_right (by rw [hB.len_rt]; omega), hB.len_rt, hfg]
      exact ⟨_, hDrt', dynExprStoreFreeGiven_defPureBelow hSfCan (hFgGv _ (List.getElem_mem hk))⟩
  defsCanonPure := hB.defsCanonPure
  gvarBridge := by
    intro i hi hdef
    by_cases hlt : i < L
    · obtain ⟨b_rt, b_can, hDrt, hCan, hGv1, hGv2, hCases⟩ := hB.gvarBridge i hlt hdef
      exact ⟨b_rt, b_can, getElem?_append_of_some hDrt, hCan,
        dynGvarsBelow_mono (Nat.le_add_right L fg.length) b_rt hGv1,
        dynGvarsBelow_mono (Nat.le_add_right L fg.length) b_can hGv2, hCases⟩
    · have hk : i - L < fg.length := by omega
      have heq : L + (i - L) = i := by omega
      have hfg : fg[i - L]? = some (fg[i - L]'hk) := List.getElem?_eq_getElem hk
      have hCan : canonDefs[i]? = some (fg[i - L]'hk) := by
        have hc := hCanFg (i - L) hk
        rw [heq] at hc
        exact hc.trans hfg
      have hDrt' : (D_rt ++ fg)[i]? = some (fg[i - L]'hk) := by
        rw [List.getElem?_append_right (by rw [hB.len_rt]; omega), hB.len_rt, hfg]
      have hGv := hFgGv _ (List.getElem_mem hk)
      exact ⟨_, _, hDrt', hCan, hGv, hGv, Or.inl rfl⟩

private theorem pureRed_preserves_storeFree_and_gvars {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs}
    {defPure : Nat → Bool} (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {a0 a1 : Nat} {e v : DynExpr}
    (hred : PureRed Δ D_rt a0 e a1 v)
    (heSf : dynExprStoreFreeGiven (defPureBelow L defPure) e = true)
    (heGv : dynGvarsBelow L e = true) :
    dynExprStoreFreeGiven (defPureBelow L defPure) v = true ∧ dynGvarsBelow L v = true := by
  induction hred with
  | refl _ _ => exact ⟨heSf, heGv⟩
  | @head _ _ _ e0 e_mid _ _ hstep _ ih =>
    obtain ⟨_, houtSf, _⟩ := dynExprStoreFreeGiven_dynStepFn_pure hB.defsRtPure heSf (hstep [])
    have heSfRt : rtDynStoreFree defPure e0 = true :=
      dynExprStoreFreeParam_mono true (fun j hj => by simp [defPureBelow] at hj; exact hj.2) e0
        (dynExprStoreFreeGiven_implies_param true _ heSf)
    have hMidGv : dynGvarsBelow L e_mid = true := by
      rcases pureStep_decompose_one Δ D_rt defPure L e0 heSfRt heGv (hstep []) with
        ⟨i, b_rt, C, hi, hdef, hDrt, _, rfl, rfl, hC⟩ | ⟨_, hGv'⟩
      · obtain ⟨b_rt', _, hDrt', _, hbRtGv, _, _⟩ := hB.gvarBridge i hi hdef
        rw [hDrt] at hDrt'; rcases Option.some.inj hDrt' with rfl
        exact hC.presGvars hbRtGv
      · exact hGv'
    exact ih (houtSf e_mid rfl) hMidGv

theorem pureDefs_extend_valDecl {Δ : Adts} {L : Nat} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool}
    (hB : PureDefsBridge Δ L D_rt canonDefs defPure)
    {σ σ' : DynStore} {a0 a1 : Nat} {init v_rt : DynExpr}
    (hv : isDynVal v_rt = true)
    (hCanInit : canonDefs[L]? = some init)
    (hInitGv : dynGvarsBelow L init = true)
    (hstar : DynStepFnStar Δ D_rt σ a0 init σ' a1 v_rt) :
    PureDefsBridge Δ (L + 1) (D_rt ++ [v_rt]) canonDefs defPure where
  len_rt := by simp [hB.len_rt]
  defsRtPure := by
    intro idx hidx
    simp only [defPureBelow, Bool.and_eq_true, decide_eq_true_eq] at hidx
    by_cases hlt : idx < L
    · obtain ⟨body, hDrt, hSf⟩ := hB.defsRtPure idx (by simp [defPureBelow, hlt, hidx.2])
      refine ⟨body, getElem?_append_of_some hDrt, dynExprStoreFreeGiven_mono (fun j hj => ?_) hSf⟩
      simp only [defPureBelow, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · have heq : idx = L := by omega
      subst idx
      obtain ⟨body, hcan', hSfCan⟩ := hB.defsCanonPure L hidx.2
      rw [hCanInit] at hcan'; rcases Option.some.inj hcan' with rfl
      have hInitSfBelow := dynExprStoreFreeGiven_defPureBelow hSfCan hInitGv
      obtain ⟨_, hredRt⟩ := dynStepFnStar_to_pureRed_of_storeFree hB.defsRtPure hInitSfBelow hstar
      obtain ⟨hvSfBelow, _⟩ := pureRed_preserves_storeFree_and_gvars hB hredRt hInitSfBelow hInitGv
      have hDrt' : (D_rt ++ [v_rt])[L]? = some v_rt := by
        rw [List.getElem?_append_right (by rw [hB.len_rt]; omega), hB.len_rt, Nat.sub_self]; rfl
      refine ⟨v_rt, hDrt', dynExprStoreFreeGiven_mono (fun j hj => ?_) hvSfBelow⟩
      simp only [defPureBelow, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
      exact ⟨by omega, hj.2⟩
  defsCanonPure := hB.defsCanonPure
  gvarBridge := by
    intro i hi hdef
    by_cases hlt : i < L
    · obtain ⟨b_rt, b_can, hDrt, hCan, hGv1, hGv2, hCases⟩ := hB.gvarBridge i hlt hdef
      exact ⟨b_rt, b_can, getElem?_append_of_some hDrt, hCan,
        dynGvarsBelow_mono (Nat.le_succ L) b_rt hGv1,
        dynGvarsBelow_mono (Nat.le_succ L) b_can hGv2, hCases⟩
    · have heq : i = L := by omega
      subst i
      obtain ⟨body, hcan', hSfCan⟩ := hB.defsCanonPure L hdef
      rw [hCanInit] at hcan'; rcases Option.some.inj hcan' with rfl
      have hInitSfBelow := dynExprStoreFreeGiven_defPureBelow hSfCan hInitGv
      obtain ⟨_, hredRt⟩ := dynStepFnStar_to_pureRed_of_storeFree hB.defsRtPure hInitSfBelow hstar
      obtain ⟨_, hvGv⟩ := pureRed_preserves_storeFree_and_gvars hB hredRt hInitSfBelow hInitGv
      have hDrt' : (D_rt ++ [v_rt])[L]? = some v_rt := by
        rw [List.getElem?_append_right (by rw [hB.len_rt]; omega), hB.len_rt, Nat.sub_self]; rfl
      have hInitRtSf : rtDynStoreFree defPure init = true :=
        dynExprStoreFreeGiven_implies_param true defPure hSfCan
      refine ⟨v_rt, init, hDrt', hCanInit,
        dynGvarsBelow_mono (Nat.le_succ L) v_rt hvGv,
        dynGvarsBelow_mono (Nat.le_succ L) init hInitGv,
        Or.inr ⟨hv, fun a2 => ?_⟩⟩
      obtain ⟨a2', v_can, hredCan, hsim⟩ := pureDefs_fwd_pureRed hB hredRt hInitRtSf hInitGv a2
      have hvCan : isDynVal v_can = true := by rw [← hsim.isDynVal_eq]; exact hv
      exact ⟨a2', v_can, hvCan, hredCan, hsim⟩

private theorem forall2_getElem?_of_left {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {idx : Nat} {x : α}
    (hf : List.Forall₂ R xs ys) (h : xs[idx]? = some x) :
    ∃ y, ys[idx]? = some y ∧ R x y := by
  induction hf generalizing idx with
  | nil => simp at h
  | cons hhd _ ih =>
    cases idx with
    | zero => rcases Option.some.inj h with rfl; exact ⟨_, rfl, hhd⟩
    | succ idx' => exact ih h

private theorem forall2_getElem?_of_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {idx : Nat} {y : β}
    (hf : List.Forall₂ R xs ys) (h : ys[idx]? = some y) :
    ∃ x, xs[idx]? = some x ∧ R x y := by
  induction hf generalizing idx with
  | nil => simp at h
  | cons hhd _ ih =>
    cases idx with
    | zero => rcases Option.some.inj h with rfl; exact ⟨_, rfl, hhd⟩
    | succ idx' => exact ih h

private theorem resolveFullValPredArgs_scrubSim
    {dMax : Nat → Bool} {binders : List VcBinderEntry} {vs1 vs2 : List DynExpr}
    (hvs : List.Forall₂ ScrubSim vs1 vs2)
    (hPureSlot1 : ∀ (idx : Nat) ent u1, binders[idx]? = some ent → vs1[idx]? = some u1 →
      isPureVcBinder ent = true → ∀ d : Nat → Bool, rtDynStoreFree d u1 = true) :
    ∀ (valArgs : List ValPredArg) {args2 : List DynExpr},
      (∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → dMax defIdx = true) →
      resolveFullValPredArgs binders vs2 valArgs = some args2 →
      ∃ args1,
        resolveFullValPredArgs binders vs1 valArgs = some args1 ∧
        List.Forall₂ ScrubSim args1 args2 ∧
        dynExprListStoreFreeParam true dMax args1 = true
  | [], _, _, h => by
    rcases Option.some.inj h with rfl
    exact ⟨[], rfl, .nil, rfl⟩
  | .unresolvable :: _, _, _, h => by cases h
  | .localBvar idx :: rest, _, hGlob, h => by
    dsimp only [resolveFullValPredArgs] at h
    cases hb : binders[idx]? with
    | none => rw [hb] at h; cases h
    | some ent =>
      cases hv2 : vs2[idx]? with
      | none => rw [hb, hv2] at h; cases h
      | some u2 =>
        rw [hb, hv2] at h
        by_cases hnp : (!isPureVcBinder ent) = true
        · simp [hnp] at h
        · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h
          have hpure : isPureVcBinder ent = true := by revert hnp; cases isPureVcBinder ent <;> simp
          cases htail2 : resolveFullValPredArgs binders vs2 rest with
          | none => rw [htail2] at h; cases h
          | some tail2 =>
            rw [htail2] at h
            rcases Option.some.inj h with rfl
            obtain ⟨u1, hv1, huSim⟩ := forall2_getElem?_of_right hvs hv2
            obtain ⟨tail1, htail1, htailSim, htailSf⟩ :=
              resolveFullValPredArgs_scrubSim hvs hPureSlot1 rest
                (fun d hm => hGlob d (List.mem_cons_of_mem _ hm)) htail2
            refine ⟨u1 :: tail1, ?_, .cons huSim htailSim, ?_⟩
            · simp [resolveFullValPredArgs, hb, hv1, hpure, htail1]
            · simp [dynExprListStoreFreeParam, hPureSlot1 idx ent u1 hb hv1 hpure dMax, htailSf]
  | .globalDef defIdx :: rest, _, hGlob, h => by
    dsimp only [resolveFullValPredArgs] at h
    cases htail2 : resolveFullValPredArgs binders vs2 rest with
    | none => rw [htail2] at h; cases h
    | some tail2 =>
      rw [htail2] at h
      rcases Option.some.inj h with rfl
      obtain ⟨tail1, htail1, htailSim, htailSf⟩ :=
        resolveFullValPredArgs_scrubSim hvs hPureSlot1 rest
          (fun d hm => hGlob d (List.mem_cons_of_mem _ hm)) htail2
      refine ⟨.gvar defIdx :: tail1, ?_, .cons (ScrubSim.refl _) htailSim, ?_⟩
      · simp [resolveFullValPredArgs, htail1]
      · simp [dynExprListStoreFreeParam, dynExprStoreFreeParam, hGlob defIdx List.mem_cons_self, htailSf]

private def isNotMethVal : DynExpr → Bool
  | .methVal _ => false
  | _ => true

private theorem isNotMethVal_of_scrubSim {fv1 fv2 : DynExpr}
    (hsim : ScrubSim fv1 fv2) (h1 : isNotMethVal fv1 = true) :
    isNotMethVal fv2 = true := by
  cases fv1 <;> cases fv2 <;> try rfl
  all_goals try cases hsim
  exact h1

private theorem HasDirectField_scrubSim
    {fnm : PString} {P1 P2 : DynExpr → Prop} {r1 r2 : DynExpr}
    (hP : ∀ {u1 u2}, ScrubSim u1 u2 → P1 u1 → P2 u2)
    (hsim : ScrubSim r1 r2)
    (h : HasDirectField fnm P1 r1) :
    HasDirectField fnm P2 r2 := by
  rcases h with ⟨hrVal, aid1, vfs1, fv1, rfl, hvfs1, hlk1, hnm1, hfp1⟩
  cases r2 <;> try cases hsim
  case record opt2 vfs2 =>
    cases opt2 with
    | none => cases hsim
    | some aid2 =>
      have hr2Val : isDynVal (.record (some aid2) vfs2) = true := by rw [← hsim.isDynVal_eq]; exact hrVal
      simp only [ScrubSim, scrubAllocIds, scrubOptAlloc, DynExpr.record.injEq, true_and] at hsim
      have hvfs2 : isDynValFields vfs2 = true := by
        rw [← isDynValFields_scrubAllocIds vfs2, ← hsim, isDynValFields_scrubAllocIds]; exact hvfs1
      have hlkEq := lookupDynFieldExpr_scrubAllocIdsFields fnm vfs1
      rw [hsim, lookupDynFieldExpr_scrubAllocIdsFields, hlk1] at hlkEq
      cases hlk2 : lookupDynFieldExpr vfs2 fnm with
      | none => rw [hlk2] at hlkEq; cases hlkEq
      | some fv2 =>
        rw [hlk2] at hlkEq
        have hfvSim : ScrubSim fv1 fv2 := Eq.symm (Option.some.inj hlkEq)
        exact ⟨hr2Val, aid2, vfs2, fv2, rfl, hvfs2, hlk2,
          isNotMethVal_of_scrubSim hfvSim hnm1, hP hfvSim hfp1⟩

mutual
theorem FullValPredHolds_scrubSim
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs1 vs2 : List DynExpr}
    (hvs : List.Forall₂ ScrubSim vs1 vs2)
    (hPureSlot1 : ∀ (idx : Nat) ent u1, binders[idx]? = some ent → vs1[idx]? = some u1 →
      isPureVcBinder ent = true → ∀ d : Nat → Bool, rtDynStoreFree d u1 = true) :
    ∀ (spec : ValPredSpec) {v1 v2 : DynExpr},
      ScrubSim v1 v2 →
      FullValPredHolds allAdts canonDefs binders vs1 spec v1 →
      FullValPredHolds allAdts canonDefs binders vs2 spec v2
  | .num, _, _, hsim, h => by
    cases h with
    | mk n => rw [hsim.lit_eq_right]; exact .mk n
  | .str, _, _, hsim, h => by
    cases h with
    | mk s => rw [hsim.lit_eq_right]; exact .mk s
  | .bool, _, _, hsim, h => by
    cases h with
    | mk b => rw [hsim.lit_eq_right]; exact .mk b
  | .nothing, _, _, hsim, h => by
    cases h; rw [hsim.lit_eq_right]; exact .mk
  | .anyVal, _, _, hsim, h => by dsimp only [FullValPredHolds] at h ⊢; rw [← hsim.isDynVal_eq]; exact h
  | .adtOther _ _ _, _, _, hsim, h => by dsimp only [FullValPredHolds] at h ⊢; rw [← hsim.isDynVal_eq]; exact h
  | .recordSeedOnly _, _, _, hsim, h => by dsimp only [FullValPredHolds] at h ⊢; rw [← hsim.isDynVal_eq]; exact h
  | .list adtId _ elemPred, _, v2, hsim, h => by
    dsimp only [FullValPredHolds] at h ⊢
    induction h generalizing v2 with
    | empty aid =>
      cases v2 <;> try cases hsim
      case adtCtor a2 vi2 opt2 args2 =>
        cases opt2 with
        | none => cases hsim
        | some aid2 =>
          simp only [ScrubSim, scrubAllocIds, scrubOptAlloc, DynExpr.adtCtor.injEq] at hsim
          rcases hsim with ⟨rfl, rfl, _, hargs⟩
          cases args2 <;> try cases hargs
          exact .empty aid2
    | @link aid hd1 tl1 hhd _ iht =>
      cases v2 <;> try cases hsim
      case adtCtor a2 vi2 opt2 args2 =>
        cases opt2 with
        | none => cases hsim
        | some aid2 =>
          simp only [ScrubSim, scrubAllocIds, scrubOptAlloc, DynExpr.adtCtor.injEq] at hsim
          rcases hsim with ⟨rfl, rfl, _, hargs⟩
          have hf2 := scrubAllocIdsList_iff_forall2.mp hargs
          cases hf2 with
          | cons hhdSim htl2 =>
            cases htl2 with
            | cons htlSim hnil =>
              cases hnil
              exact .link aid2 (FullValPredHolds_scrubSim hvs hPureSlot1 elemPred hhdSim hhd) (iht _ htlSim)
  | .record [], _, _, hsim, h => by dsimp only [FullValPredHolds] at h ⊢; rw [← hsim.isDynVal_eq]; exact h
  | .record (f :: fs), _, _, hsim, h => by
    dsimp only [FullValPredHolds] at h ⊢
    rcases h with ⟨hval, hfields⟩
    exact ⟨by rw [← hsim.isDynVal_eq]; exact hval,
      FullValPredRecordFieldsHold_scrubSim hvs hPureSlot1 (f :: fs) hsim hfields⟩
  | .refine base none _ _, _, _, hsim, h =>
    FullValPredHolds_scrubSim hvs hPureSlot1 base hsim h
  | .refine base (some predDefIdx) _ valArgs, v1, v2, hsim, h => by
    dsimp only [FullValPredHolds] at h ⊢
    by_cases hnp : (!isPureValPredSpec base) = true
    · simp only [hnp, ↓reduceIte] at h ⊢
      exact FullValPredHolds_scrubSim hvs hPureSlot1 base hsim h
    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hpureBase : isPureValPredSpec base = true := by revert hnp; cases isPureValPredSpec base <;> simp
      rcases h with ⟨hBase1, hRefn1⟩
      refine ⟨FullValPredHolds_scrubSim hvs hPureSlot1 base hsim hBase1, fun hPredPure hGlobPure => ?_⟩
      cases hres2 : resolveFullValPredArgs binders vs2 valArgs with
      | none => trivial
      | some args2 =>
        let dMax := maxDynStoreFreePred canonDefs
        have hGlobMax : ∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → dMax defIdx = true :=
          fun defIdx hm => (maxDynStoreFreePred_iff canonDefs defIdx).mpr (hGlobPure defIdx hm)
        obtain ⟨args1, hres1, hargsSim, hargsSf⟩ :=
          resolveFullValPredArgs_scrubSim hvs hPureSlot1 valArgs hGlobMax hres2
        have hEval1 := hRefn1 hPredPure hGlobPure
        rw [hres1] at hEval1
        dsimp only at hEval1
        obtain ⟨_, hv1Sf, _, _⟩ := FullValPredHolds_pure_wf base hpureBase hBase1
        have hPredMax : dMax predDefIdx = true := (maxDynStoreFreePred_iff canonDefs predDefIdx).mpr hPredPure
        have he1Sf : rtDynStoreFree dMax (.app (.gvar predDefIdx) (args1 ++ [v1])) = true := by
          simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true]
          exact ⟨hPredMax, dynExprListStoreFreeParam_append_true hargsSf (by simp [dynExprListStoreFreeParam, hv1Sf dMax])⟩
        have hAppSim : ScrubSim (.app (.gvar predDefIdx) (args1 ++ [v1]))
            (.app (.gvar predDefIdx) (args2 ++ [v2])) := by
          dsimp only [ScrubSim, scrubAllocIds]
          rw [scrubAllocIdsList_append, scrubAllocIdsList_append, scrubAllocIdsList_iff_forall2.mpr hargsSim]
          dsimp only [scrubAllocIdsList]
          rw [hsim]
        exact hEval1.scrubSim (maxDynStoreFreePred_on canonDefs) he1Sf hAppSim

theorem FullValPredRecordFieldsHold_scrubSim
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs1 vs2 : List DynExpr}
    (hvs : List.Forall₂ ScrubSim vs1 vs2)
    (hPureSlot1 : ∀ (idx : Nat) ent u1, binders[idx]? = some ent → vs1[idx]? = some u1 →
      isPureVcBinder ent = true → ∀ d : Nat → Bool, rtDynStoreFree d u1 = true) :
    ∀ (fs : List (PString × ValPredSpec)) {r1 r2 : DynExpr},
      ScrubSim r1 r2 →
      FullValPredRecordFieldsHold allAdts canonDefs binders vs1 fs r1 →
      FullValPredRecordFieldsHold allAdts canonDefs binders vs2 fs r2
  | [], _, _, _, _ => trivial
  | [(_, fp)], _, _, hsim, h =>
    HasDirectField_scrubSim (FullValPredHolds_scrubSim hvs hPureSlot1 fp) hsim h
  | (_, fp) :: f2 :: rest, _, _, hsim, h =>
    ⟨HasDirectField_scrubSim (FullValPredHolds_scrubSim hvs hPureSlot1 fp) hsim h.1,
     FullValPredRecordFieldsHold_scrubSim hvs hPureSlot1 (f2 :: rest) hsim h.2⟩
end

end StaticPyretVerify
