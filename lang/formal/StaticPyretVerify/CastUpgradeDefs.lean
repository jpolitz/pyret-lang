import StaticPyretVerify.CastUpgradeWf
import StaticPyret.Modules

namespace StaticPyretVerify

open StaticPyret

inductive LocalFact where
  | letBound (bvarIdx : Nat) (rhs : Expr)
  | ifCond (pol : Bool) (cond : Expr)
  | casesMatch (scrut : Expr) (adtId varIdx : Nat) (fieldBvars : List Nat)

def shiftLocalFact (Δ : Adts) (delta : Nat) : LocalFact → LocalFact
  | .letBound i rhs => .letBound (i + delta) (vcShiftExpr Δ delta rhs)
  | .ifCond pol cond => .ifCond pol (vcShiftExpr Δ delta cond)
  | .casesMatch scrut adtId varIdx fbs =>
    .casesMatch (vcShiftExpr Δ delta scrut) adtId varIdx (fbs.map (· + delta))

def shiftTyLocalFact (dt : Nat) : LocalFact → LocalFact
  | .letBound i rhs => .letBound i (vcShiftTyExpr dt rhs)
  | .ifCond pol cond => .ifCond pol (vcShiftTyExpr dt cond)
  | .casesMatch scrut adtId varIdx fbs =>
    .casesMatch (vcShiftTyExpr dt scrut) adtId varIdx fbs

def LocalFactHolds (Δ : Adts) (defs1 : DynDefs) (γ1 : List DynExpr) : LocalFact → Prop
  | .letBound i rhs =>
    ∃ v1, γ1[i]? = some v1 ∧ isDynVal v1 = true ∧
      ∃ D0 : DynDefs, D0 <+: defs1 ∧
        ∃ σ0 σ1 a0 a1,
          DynStepFnStar Δ D0 σ0 a0 (dynSubstList Δ γ1 (eraseExpr rhs)) σ1 a1 v1
  | .ifCond pol cond =>
    ∃ D0 : DynDefs, D0 <+: defs1 ∧
      ∃ σ0 σ1 a0 a1,
        DynStepFnStar Δ D0 σ0 a0 (dynSubstList Δ γ1 (eraseExpr cond)) σ1 a1 (.lit (.bool pol))
  | .casesMatch scrut adtId varIdx fbs =>
    ∃ allocOpt fieldVals,
      fieldVals.length = fbs.length ∧
      (∀ j, j < fbs.length → ∃ idx, fbs[j]? = some idx ∧ γ1[idx]? = fieldVals[j]?) ∧
      ∃ D0 : DynDefs, D0 <+: defs1 ∧
        ∃ σ0 σ1 a0 a1,
          DynStepFnStar Δ D0 σ0 a0 (dynSubstList Δ γ1 (eraseExpr scrut)) σ1 a1
            (.adtCtor adtId varIdx allocOpt fieldVals)

def LocalFactsHold (Δ : Adts) (defs1 : DynDefs) (γ1 : List DynExpr) (facts : List LocalFact) : Prop :=
  ∀ f ∈ facts, LocalFactHolds Δ defs1 γ1 f

theorem dynSubstList_vcShiftExpr (Δ : Adts) (γ_pre γ1 : List DynExpr) (e : Expr) :
    dynSubstList Δ (γ_pre ++ γ1) (eraseExpr (vcShiftExpr Δ γ_pre.length e)) =
      dynSubstList Δ γ1 (eraseExpr e) := by
  rw [eraseExpr_vcShiftExpr]
  unfold dynSubstList
  rw [dynSubst_dynRename]
  refine dynSubst_congr Δ (fun i => ?_) (eraseExpr e)
  by_cases hi : i < γ1.length
  · have hlt : i + γ_pre.length < (γ_pre ++ γ1).length := by simp; omega
    simp only [dynSubstEnv, hi, hlt, ↓reduceDIte]
    have hge : γ_pre.length ≤ i + γ_pre.length := Nat.le_add_left _ _
    rw [List.getElem_append_right hge]
    simp only [Nat.add_sub_cancel]
  · have hnl : ¬ (i + γ_pre.length < (γ_pre ++ γ1).length) := by simp; omega
    simp only [dynSubstEnv, hi, hnl, ↓reduceDIte]
    exact congrArg DynExpr.bvar (by simp; omega)

theorem LocalFactsHold.mono_defs {Δ : Adts} {defs1 defs1' : DynDefs} {γ1 : List DynExpr}
    {facts : List LocalFact} (hpre : defs1 <+: defs1')
    (h : LocalFactsHold Δ defs1 γ1 facts) :
    LocalFactsHold Δ defs1' γ1 facts := by
  intro f hf
  have h0 := h f hf
  cases f with
  | letBound i rhs =>
    rcases h0 with ⟨v1, hg, hv, D0, hd, hs⟩
    exact ⟨v1, hg, hv, D0, hd.trans hpre, hs⟩
  | ifCond pol cond =>
    rcases h0 with ⟨D0, hd, hs⟩
    exact ⟨D0, hd.trans hpre, hs⟩
  | casesMatch scrut adtId varIdx fbs =>
    rcases h0 with ⟨ao, fvs, hlen, hidx, D0, hd, hs⟩
    exact ⟨ao, fvs, hlen, hidx, D0, hd.trans hpre, hs⟩

theorem LocalFactsHold.shiftTy {Δ : Adts} {defs1 : DynDefs} {γ1 : List DynExpr}
    {facts : List LocalFact} (dt : Nat)
    (h : LocalFactsHold Δ defs1 γ1 facts) :
    LocalFactsHold Δ defs1 γ1 (facts.map (shiftTyLocalFact dt)) := by
  intro f' hf'
  rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
  have h0 := h f hf
  cases f with
  | letBound i rhs =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr]
  | ifCond pol cond =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr]
  | casesMatch scrut adtId varIdx fbs =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr]

theorem LocalFactsHold.shiftVal {Δ : Adts} {defs1 : DynDefs} {γ1 : List DynExpr}
    {facts : List LocalFact} (γ_pre : List DynExpr)
    (h : LocalFactsHold Δ defs1 γ1 facts) :
    LocalFactsHold Δ defs1 (γ_pre ++ γ1) (facts.map (shiftLocalFact Δ γ_pre.length)) := by
  intro f' hf'
  rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
  have h0 := h f hf
  cases f with
  | letBound i rhs =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rcases h0 with ⟨v1, hg, hv, D0, hd, hs⟩
    rw [dynSubstList_vcShiftExpr]
    have hg' : (γ_pre ++ γ1)[i + γ_pre.length]? = some v1 := by
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, hg]
    exact ⟨v1, hg', hv, D0, hd, hs⟩
  | ifCond pol cond =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rwa [dynSubstList_vcShiftExpr]
  | casesMatch scrut adtId varIdx fbs =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rcases h0 with ⟨ao, fvs, hlen, hidx, D0, hd, hs⟩
    rw [dynSubstList_vcShiftExpr]
    refine ⟨ao, fvs, by simp [hlen], ?_, D0, hd, hs⟩
    intro j hj
    simp only [List.length_map] at hj
    obtain ⟨idx, hfb, hγ⟩ := hidx j hj
    refine ⟨idx + γ_pre.length, by simp [List.getElem?_map, hfb], ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, hγ]

def GlobalEnvRel (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) (k : Nat) (w : World k) : Prop :=
  (∀ (i : Nat) (d : DefEntry), D[i]? = some d →
    ∃ v1 v2,
      (wBase w).defs1[i]? = some v1 ∧
      (wBase w).defs2[i]? = some v2 ∧
      isDynVal v1 = true ∧
      isDynVal v2 = true ∧
      interpSlice Δ R k [] [] [] [] [] d.ty w v1 v2) ∧
  ((wBase w).canonDefs = canonDefs ∧
   ∃ D0 : DynDefs, D0 <+: (wBase w).defs1 ∧
     PureDefsBridge Δ D.length D0 canonDefs (maxDynStoreFreePred canonDefs))

theorem GlobalEnvRel.mono {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {k : Nat} {w w' : World k} (hw : WExt k w w')
    (h : GlobalEnvRel Δ R D canonDefs k w) :
    GlobalEnvRel Δ R D canonDefs k w' := by
  refine ⟨fun i d hd => ?_, ?_⟩
  · obtain ⟨v1, v2, hd1, hd2, hv1, hv2, hint⟩ := h.1 i d hd
    rcases hw.base.defs1Pre with ⟨t1, ht1⟩
    rcases hw.base.defs2Pre with ⟨t2, ht2⟩
    refine ⟨v1, v2, ?_, ?_, hv1, hv2, (interpFam Δ R [] [] [] [] [] d.ty).mono hw hint⟩
    · rw [← ht1]; exact getElem?_append_of_some hd1
    · rw [← ht2]; exact getElem?_append_of_some hd2
  · obtain ⟨hcan, D0, hpre, hB⟩ := h.2
    exact ⟨hw.base.canonDefsEq.symm.trans hcan, D0, hpre.trans hw.base.defs1Pre, hB⟩

theorem GlobalEnvRel.antitone_le {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {j k : Nat} (hj : j ≤ k) {w : World k}
    (h : GlobalEnvRel Δ R D canonDefs k w) :
    GlobalEnvRel Δ R D canonDefs j (truncLe hj w) := by
  have hbase : wBase (truncLe hj w) = wBase w := wBase_truncLe hj w
  refine ⟨fun i d hd => ?_, ?_⟩
  · obtain ⟨v1, v2, hd1, hd2, hv1, hv2, hint⟩ := h.1 i d hd
    rw [hbase]
    exact ⟨v1, v2, hd1, hd2, hv1, hv2,
      (interpFam Δ R [] [] [] [] [] d.ty).antiLe hj hint⟩
  · rw [hbase]; exact h.2

def LocalEnvRel (Δ : Adts) (R : Refines) (Γ : List Ty) (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (w : World k) (γ1 γ2 : List DynExpr) : Prop :=
  γ1.length = Γ.length ∧
  γ2.length = Γ.length ∧
  ∀ (i : Nat) (t : Ty), Γ[i]? = some t →
    ∃ v1 v2,
      γ1[i]? = some v1 ∧
      γ2[i]? = some v2 ∧
      isDynVal v1 = true ∧
      isDynVal v2 = true ∧
      interpSlice Δ R k ρT ρK ρR γ1 [] t w v1 v2

theorem LocalEnvRel.empty (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema) (w : World k) :
    LocalEnvRel Δ R [] k ρT ρK ρR w [] [] :=
  ⟨rfl, rfl, fun _ _ h => by simp at h⟩

theorem LocalEnvRel.mono {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w w' : World k} {γ1 γ2 : List DynExpr}
    (hw : WExt k w w')
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R Γ k ρT ρK ρR w' γ1 γ2 :=
  ⟨h.1, h.2.1, fun i t ht => by
    obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 i t ht
    exact ⟨v1, v2, h1, h2, hv1, hv2, (interpFam Δ R ρT ρK ρR γ1 [] t).mono hw hint⟩⟩

theorem LocalEnvRel.antitone_le {Δ : Adts} {R : Refines} {Γ : List Ty} {j k : Nat}
    (hj : j ≤ k)
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr}
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R Γ j ρT ρK ρR (truncLe hj w) γ1 γ2 :=
  ⟨h.1, h.2.1, fun i t ht => by
    obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 i t ht
    exact ⟨v1, v2, h1, h2, hv1, hv2, (interpFam Δ R ρT ρK ρR γ1 [] t).antiLe hj hint⟩⟩

theorem LocalEnvRel.shiftTy {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr} (F : SemTypeFam)
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R (Γ.map (shiftAll 1 0 0)) k (F :: ρT) ρK ρR w γ1 γ2 := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i t' ht' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
  obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 i t ht
  exact ⟨v1, v2, h1, h2, hv1, hv2, (interpSlice_shiftTy1_iff F).mpr hint⟩

theorem LocalEnvRel.shiftKey {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr} (s : PString)
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R (Γ.map (shiftAll 0 1 0)) k ρT (s :: ρK) ρR w γ1 γ2 := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i t' ht' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
  obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 i t ht
  exact ⟨v1, v2, h1, h2, hv1, hv2, (interpSlice_shiftKey1_iff s).mpr hint⟩

theorem LocalEnvRel.shiftRow {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr} (rs : SemSchema)
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R (Γ.map (shiftAll 0 0 1)) k ρT ρK (rs :: ρR) w γ1 γ2 := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i t' ht' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
  obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 i t ht
  exact ⟨v1, v2, h1, h2, hv1, hv2, (interpSlice_shiftRow1_iff rs).mpr hint⟩

theorem LocalEnvRel.prepend {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {Γ_pre Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1_pre γ2_pre γ1 γ2 : List DynExpr}
    (hsemΓ : WfSemList Δ [] Γ = true)
    (hlen1 : γ1_pre.length = Γ_pre.length)
    (hlen2 : γ2_pre.length = Γ_pre.length)
    (hpre : ∀ (i : Nat) (t : Ty), Γ_pre[i]? = some t →
      ∃ v1 v2,
        γ1_pre[i]? = some v1 ∧
        γ2_pre[i]? = some v2 ∧
        isDynVal v1 = true ∧
        isDynVal v2 = true ∧
        interpSlice Δ R k ρT ρK ρR (γ1_pre ++ γ1) [] t w v1 v2)
    (h : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    LocalEnvRel Δ R (Γ_pre ++ Γ.map (shiftValTy Γ_pre.length)) k ρT ρK ρR w
      (γ1_pre ++ γ1) (γ2_pre ++ γ2) := by
  refine ⟨by simp [hlen1, h.1], by simp [hlen2, h.2.1], fun i t' ht' => ?_⟩
  by_cases hlt : i < Γ_pre.length
  · rw [List.getElem?_append_left hlt] at ht'
    obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := hpre i t' ht'
    rw [List.getElem?_append_left (hlen1 ▸ hlt), List.getElem?_append_left (hlen2 ▸ hlt)]
    exact ⟨v1, v2, h1, h2, hv1, hv2, hint⟩
  · have hge : Γ_pre.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at ht'
    obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
    obtain ⟨v1, v2, h1, h2, hv1, hv2, hint⟩ := h.2.2 (i - Γ_pre.length) t ht
    rw [List.getElem?_append_right (hlen1 ▸ hge), List.getElem?_append_right (hlen2 ▸ hge),
        hlen1, hlen2]
    have hwfMap := wfSemTy_to_wfValMapTy_none 0 (wfSemTy_of_getElem hsemΓ ht)
    have hint' : interpSlice Δ R k ρT ρK ρR (γ1_pre ++ γ1) [] (shiftValTy γ1_pre.length t) w v1 v2 :=
      (interpSlice_shiftValTy_iff hwfΔ γ1_pre hwfMap).mp hint
    rw [hlen1] at hint'
    exact ⟨v1, v2, h1, h2, hv1, hv2, hint'⟩

def peeledVal : Expr → Expr
  | .sub inner _ => inner
  | other => other

def SemanticCastSafe
    (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (facts : List LocalFact)
    (unfolded : Ty) (val1 cond1 : Expr) : Prop :=
  WfAdts Δ →
  SepTyList ΓK ΓR Γ = true →
  WfSemList Δ [] Γ = true →
  SepTy ΓK ΓR unfolded = true →
  WfSemTy Δ [] unfolded = true →
  ∀ (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 γ2 : List DynExpr) (w : World k),
    ρT.length = tvars →
    EnvApart ΓK ΓR ρK ρR →
    (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
    (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
    GlobalEnvRel Δ R D canonDefs k w →
    WorldDefsWf Δ R k w →
    LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2 →
    LocalFactsHold Δ (wBase w).defs1 γ1 facts →
    (∃ d_sub : Nat → Bool,
      DynDefsStoreFreeOn (wBase w).defs1 d_sub ∧
      rtDynStoreFree d_sub (dynSubstList Δ γ1 (eraseExpr val1)) = true ∧
      rtDynStoreFree d_sub (dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (eraseExpr cond1)) = true ∧
      EvalPureTrue Δ (wBase w).defs1
        (.let_ (dynSubstList Δ γ1 (eraseExpr val1))
          (dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (eraseExpr cond1)))) ∨
    (∀ (j : Nat) (hj : j ≤ k) (w' : World j) (σ1' σ2' : DynStore) (a1' : Nat) (v1 v2 : DynExpr),
      WExtKeepDefs j (truncLe hj w) w' →
      StoreSat j w' σ1' σ2' →
      (wBase w').alloc1 ≤ a1' →
      isDynVal v1 = true →
      isDynVal v2 = true →
      interpSlice Δ R j ρT ρK ρR γ1 [] unfolded w' v1 v2 →
      (∀ (D_sup : Defs) (t_peel : Ty),
        D.map (·.ty) <+: D_sup.map (·.ty) →
        synthExpr Δ R D_sup tvars ΓK ΓR Γ (peeledVal val1) = .ok t_peel →
        SepTy ΓK ΓR t_peel = true ∧
        WfSemTy Δ [] t_peel = true ∧
        interpSlice Δ R j ρT ρK ρR γ1 [] t_peel w' v1 v2) →
      EvalReadOnlyTrue Δ (wBase w').defs1 σ1' a1'
        (dynSubstList Δ (v1 :: γ1) (eraseExpr cond1)))

mutual
inductive VerifiedUpgrade (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact → Expr → Expr → Prop where
  | bvar {tvars ΓK ΓR Γ facts i} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.bvar i) (.bvar i)
  | gvar {tvars ΓK ΓR Γ facts i} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.gvar i) (.gvar i)
  | lit {tvars ΓK ΓR Γ facts l} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.lit l) (.lit l)
  | lam {tvars ΓK ΓR Γ facts paramTys b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
        (paramTys.map (openArrowTy paramTys.length 0) ++ Γ.map (shiftValTy paramTys.length))
        (facts.map (shiftLocalFact Δ paramTys.length)) b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.lam paramTys b1) (.lam paramTys b2)
  | recLam {tvars ΓK ΓR Γ facts sig bs1 bs2 idx pArgs} :
      VerifiedUpgradeBodies Δ R D canonDefs sig.length tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
        facts sig bs1 bs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.recLam sig bs1 idx pArgs) (.recLam sig bs2 idx pArgs)
  | letrec {tvars ΓK ΓR Γ facts sig bs1 bs2 b1 b2} :
      VerifiedUpgradeBodies Δ R D canonDefs sig.length tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
        facts sig bs1 bs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
        (facts.map (shiftLocalFact Δ sig.length)) b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.letrec sig bs1 b1) (.letrec sig bs2 b2)
  | methVal {tvars ΓK ΓR Γ facts selfTy b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
        (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1))
        (facts.map (shiftLocalFact Δ 1)) b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.methVal selfTy b1) (.methVal selfTy b2)
  | tyLam {tvars ΓK ΓR Γ facts b1 b2} :
      VerifiedUpgrade Δ R D canonDefs (tvars + 1) ΓK ΓR
        (Γ.map (shiftAll 1 0 0))
        (facts.map (shiftTyLocalFact 1)) b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tyLam b1) (.tyLam b2)
  | tyApp {tvars ΓK ΓR Γ facts e1 e2 argTy} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tyApp e1 argTy) (.tyApp e2 argTy)
  | keyLam {tvars ΓK ΓR Γ facts avoid b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0)) facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.keyLam avoid b1) (.keyLam avoid b2)
  | keyApp {tvars ΓK ΓR Γ facts e1 e2 k} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.keyApp e1 k) (.keyApp e2 k)
  | rowLam {tvars ΓK ΓR Γ facts avoid b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK (avoid :: ΓR)
        (Γ.map (shiftAll 0 0 1)) facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowLam avoid b1) (.rowLam avoid b2)
  | rowApp {tvars ΓK ΓR Γ facts e1 e2 sch} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowApp e1 sch) (.rowApp e2 sch)
  | fold {tvars ΓK ΓR Γ facts muTy e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.fold muTy e1) (.fold muTy e2)
  | unfold {tvars ΓK ΓR Γ facts e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.unfold e1) (.unfold e2)
  | tuple {tvars ΓK ΓR Γ facts alloc es1 es2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tuple alloc es1) (.tuple alloc es2)
  | tupleGet {tvars ΓK ΓR Γ facts e1 e2 idx} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tupleGet e1 idx) (.tupleGet e2 idx)
  | record {tvars ΓK ΓR Γ facts alloc fs1 fs2} :
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.record alloc fs1) (.record alloc fs2)
  | recExtend {tvars ΓK ΓR Γ facts b1 b2 u1 u2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts b1 b2 →
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts u1 u2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.recExtend b1 u1) (.recExtend b2 u2)
  | instFields {tvars ΓK ΓR Γ facts e1 e2 insts} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.instFields e1 insts) (.instFields e2 insts)
  | getField {tvars ΓK ΓR Γ facts e1 e2 k} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.getField e1 k) (.getField e2 k)
  | getFieldDirect {tvars ΓK ΓR Γ facts e1 e2 k} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.getFieldDirect e1 k) (.getFieldDirect e2 k)
  | rowLit {tvars ΓK ΓR Γ facts alloc fs1 fs2} :
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowLit alloc fs1) (.rowLit alloc fs2)
  | rowLit1 {tvars ΓK ΓR Γ facts c1 c2 v1 v2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts v1 v2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowLit1 c1 v1) (.rowLit1 c2 v2)
  | rowGet {tvars ΓK ΓR Γ facts r1 r2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowGet r1 c1) (.rowGet r2 c2)
  | rowHas {tvars ΓK ΓR Γ facts r1 r2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowHas r1 c1) (.rowHas r2 c2)
  | rowColCount {tvars ΓK ΓR Γ facts r1 r2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowColCount r1) (.rowColCount r2)
  | rowColNameN {tvars ΓK ΓR Γ facts r1 r2 i1 i2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rowColNameN r1 i1) (.rowColNameN r2 i2)
  | tableLit {tvars ΓK ΓR Γ facts alloc cols hintTys rs1 rs2} :
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts rs1 rs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.tableLit alloc cols hintTys rs1) (.tableLit alloc cols hintTys rs2)
  | tableEmpty1 {tvars ΓK ΓR Γ facts c1 c2 valTy} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableEmpty1 c1 valTy) (.tableEmpty1 c2 valTy)
  | tableEmptyFromRow {tvars ΓK ΓR Γ facts r1 r2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableEmptyFromRow r1) (.tableEmptyFromRow r2)
  | tableLen {tvars ΓK ΓR Γ facts t1 t2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableLen t1) (.tableLen t2)
  | tableColCount {tvars ΓK ΓR Γ facts t1 t2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableColCount t1) (.tableColCount t2)
  | tableColNameN {tvars ΓK ΓR Γ facts t1 t2 i1 i2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableColNameN t1 i1) (.tableColNameN t2 i2)
  | tableRowN {tvars ΓK ΓR Γ facts t1 t2 i1 i2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableRowN t1 i1) (.tableRowN t2 i2)
  | tableCell {tvars ΓK ΓR Γ facts t1 t2 r1 r2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableCell t1 r1 c1) (.tableCell t2 r2 c2)
  | tableCellIndex {tvars ΓK ΓR Γ facts t1 t2 r1 r2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.tableCellIndex t1 r1 c1) (.tableCellIndex t2 r2 c2)
  | tableRow {tvars ΓK ΓR Γ facts t1 t2 as1 as2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts as1 as2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableRow t1 as1) (.tableRow t2 as2)
  | tableEmpty {tvars ΓK ΓR Γ facts t1 t2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableEmpty t1) (.tableEmpty t2)
  | tableAddRow {tvars ΓK ΓR Γ facts t1 t2 r1 r2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableAddRow t1 r1) (.tableAddRow t2 r2)
  | tableStack {tvars ΓK ΓR Γ facts a1 a2 b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableStack a1 b1) (.tableStack a2 b2)
  | tableHConcat {tvars ΓK ΓR Γ facts a1 a2 b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableHConcat a1 b1) (.tableHConcat a2 b2)
  | tableReplaceCol {tvars ΓK ΓR Γ facts t1 t2 c1 c2 v1 v2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts v1 v2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.tableReplaceCol t1 c1 v1) (.tableReplaceCol t2 c2 v2)
  | tableDrop {tvars ΓK ΓR Γ facts t1 t2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableDrop t1 c1) (.tableDrop t2 c2)
  | tableRename {tvars ΓK ΓR Γ facts t1 t2 o1 o2 n1 n2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts o1 o2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts n1 n2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableRename t1 o1 n1) (.tableRename t2 o2 n2)
  | tableSelect {tvars ΓK ΓR Γ facts t1 t2 cs1 cs2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts t1 t2 →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts cs1 cs2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tableSelect t1 cs1) (.tableSelect t2 cs2)
  | allocRef {tvars ΓK ΓR Γ facts ty i1 i2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.allocRef ty i1) (.allocRef ty i2)
  | allocUninit {tvars ΓK ΓR Γ facts ty} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.allocUninit ty) (.allocUninit ty)
  | deref {tvars ΓK ΓR Γ facts e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.deref e1) (.deref e2)
  | setRef {tvars ΓK ΓR Γ facts r1 r2 v1 v2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts v1 v2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.setRef r1 v1) (.setRef r2 v2)
  | rawArrayLit {tvars ΓK ΓR Γ facts elemTy es1 es2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.rawArrayLit elemTy es1) (.rawArrayLit elemTy es2)
  | rawArrayOf {tvars ΓK ΓR Γ facts elemTy i1 i2 c1 c2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.rawArrayOf elemTy i1 c1) (.rawArrayOf elemTy i2 c2)
  | rawArrayGet {tvars ΓK ΓR Γ facts a1 a2 i1 i2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rawArrayGet a1 i1) (.rawArrayGet a2 i2)
  | rawArraySet {tvars ΓK ΓR Γ facts a1 a2 i1 i2 v1 v2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts i1 i2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts v1 v2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.rawArraySet a1 i1 v1) (.rawArraySet a2 i2 v2)
  | rawArrayLen {tvars ΓK ΓR Γ facts a1 a2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.rawArrayLen a1) (.rawArrayLen a2)
  | adtCtor {tvars ΓK ΓR Γ facts adtId varIdx tyArgs alloc as1 as2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts as1 as2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.adtCtor adtId varIdx tyArgs alloc as1) (.adtCtor adtId varIdx tyArgs alloc as2)
  | cases_ {tvars ΓK ΓR Γ facts adtId tyArgs retTy s1 s2 brs1 brs2 eb1 eb2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts s1 s2 →
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs s1 brs1 brs2 →
      VerifiedUpgradeOpt Δ R D canonDefs tvars ΓK ΓR Γ facts eb1 eb2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.cases_ adtId tyArgs retTy s1 brs1 eb1) (.cases_ adtId tyArgs retTy s2 brs2 eb2)
  | isAdt {tvars ΓK ΓR Γ facts adtId e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.isAdt adtId e1) (.isAdt adtId e2)
  | isVariant {tvars ΓK ΓR Γ facts adtId varIdx e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.isVariant adtId varIdx e1) (.isVariant adtId varIdx e2)
  | asTag {tvars ΓK ΓR Γ facts tag s1 s2 e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts s1 s2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.asTag tag s1 e1) (.asTag tag s2 e2)
  | app {tvars ΓK ΓR Γ facts f1 f2 as1 as2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts f1 f2 →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts as1 as2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.app f1 as1) (.app f2 as2)
  | primApp {tvars ΓK ΓR Γ facts p as1 as2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts as1 as2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.primApp p as1) (.primApp p as2)
  | eqStep {tvars ΓK ΓR Γ facts sId rId mId as1 as2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts as1 as2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.eqStep sId rId mId as1) (.eqStep sId rId mId as2)
  | let_ {tvars ΓK ΓR Γ facts ty v1 v2 b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts v1 v2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
        (shiftValTy 1 ty :: Γ.map (shiftValTy 1))
        (.letBound 0 (vcShiftExpr Δ 1 v1) :: facts.map (shiftLocalFact Δ 1)) b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.let_ ty v1 b1) (.let_ ty v2 b2)
  | if_ {tvars ΓK ΓR Γ facts c1 c2 t1 t2 e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts c1 c2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ (facts ++ [.ifCond true c1]) t1 t2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ (facts ++ [.ifCond false c1]) e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.if_ c1 t1 e1) (.if_ c2 t2 e2)
  | seq {tvars ΓK ΓR Γ facts a1 a2 b1 b2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.seq a1 b1) (.seq a2 b2)
  | sub {tvars ΓK ΓR Γ facts e1 e2 ty} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.sub e1 ty) (.sub e2 ty)
  | tryCatch {tvars ΓK ΓR Γ facts b1 b2 h1 h2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts b1 b2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts h1 h2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.tryCatch b1 h1) (.tryCatch b2 h2)
  | raise {tvars ΓK ΓR Γ facts e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts (.raise e1) (.raise e2)
  | unverifiedCast {tvars ΓK ΓR Γ facts ty lbl val1 val2 cond} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts val1 val2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.unverifiedCast ty lbl val1 cond) (.unverifiedCast ty lbl val2 cond)
  | elideCast {tvars ΓK ΓR Γ facts rId args valArgs unfolded lbl val1 val2 cond}
      (vc : Prop)
      (prf : vc)
      (hSound : vc →
        SemanticCastSafe Δ R D canonDefs tvars ΓK ΓR Γ facts unfolded val1 cond) :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts val1 val2 →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
        (.unverifiedCast (.refine rId args valArgs unfolded) lbl val1 cond)
        (.verifiedCast (.refine rId args valArgs unfolded) lbl val2 cond)

inductive VerifiedUpgradeList (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    List Expr → List Expr → Prop where
  | nil {tvars ΓK ΓR Γ facts} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts [] []
  | cons {tvars ΓK ΓR Γ facts e1 e2 es1 es2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts (e1 :: es1) (e2 :: es2)

inductive VerifiedUpgradeFields (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    List (PString × Expr) → List (PString × Expr) → Prop where
  | nil {tvars ΓK ΓR Γ facts} :
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts [] []
  | cons {tvars ΓK ΓR Γ facts k e1 e2 fs1 fs2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts ((k, e1) :: fs1) ((k, e2) :: fs2)

inductive VerifiedUpgradeRows (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    List (List Expr) → List (List Expr) → Prop where
  | nil {tvars ΓK ΓR Γ facts} :
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts [] []
  | cons {tvars ΓK ΓR Γ facts r1 r2 rs1 rs2} :
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2 →
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts rs1 rs2 →
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts (r1 :: rs1) (r2 :: rs2)

inductive VerifiedUpgradeBranches (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    Nat → List Ty → Expr → List (Nat × Expr) → List (Nat × Expr) → Prop where
  | nil {tvars ΓK ΓR Γ facts adtId tyArgs scrut1} :
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 [] []
  | cons {tvars ΓK ΓR Γ facts adtId tyArgs scrut1 varIdx b1 b2 rest1 rest2} :
      (let inst := match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
         | some vd => instantiateVariantFields vd tyArgs
         | none => []
       let m := inst.length
       VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
         (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
         (facts.map (shiftLocalFact Δ m) ++
           [.casesMatch (vcShiftExpr Δ m scrut1) adtId varIdx (List.range m)])
         b1 b2) →
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 rest1 rest2 →
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1
        ((varIdx, b1) :: rest1) ((varIdx, b2) :: rest2)

inductive VerifiedUpgradeOpt (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    Option Expr → Option Expr → Prop where
  | none {tvars ΓK ΓR Γ facts} :
      VerifiedUpgradeOpt Δ R D canonDefs tvars ΓK ΓR Γ facts none none
  | some {tvars ΓK ΓR Γ facts e1 e2} :
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      VerifiedUpgradeOpt Δ R D canonDefs tvars ΓK ΓR Γ facts (some e1) (some e2)

inductive VerifiedUpgradeBodies (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Nat → Nat → List (List ColKey) → List (List ColKey) → List Ty → List LocalFact →
    List RecSig → List Expr → List Expr → Prop where
  | nil {k tvars ΓK ΓR Γ_rec facts} :
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts [] [] []
  | cons {k tvars ΓK ΓR Γ_rec facts pbs ps rt restSig b1 b2 rest1 rest2} :
      (let nt := (countPolyBinders pbs).1
       let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
       let m := ps.length
       let ps_inner := (ps.map (shiftValTy k)).map (openArrowTy m 0)
       VerifiedUpgrade Δ R D canonDefs ep.1 ep.2.1 ep.2.2.1
         (ps_inner ++ ep.2.2.2.map (shiftValTy m))
         (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k) f)))
         b1 b2) →
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts restSig rest1 rest2 →
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts
        ((pbs, ps, rt) :: restSig) (b1 :: rest1) (b2 :: rest2)
end

inductive VerifiedUpgradeDefs (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    List DefEntry → List DefEntry → Prop where
  | nil : VerifiedUpgradeDefs Δ R D canonDefs [] []
  | cons {ty b1 b2 ds1 ds2} :
      VerifiedUpgrade Δ R D canonDefs 0 [] [] [] [] b1 b2 →
      VerifiedUpgradeDefs Δ R D canonDefs ds1 ds2 →
      VerifiedUpgradeDefs Δ R D canonDefs ({ ty := ty, body := b1 } :: ds1) ({ ty := ty, body := b2 } :: ds2)

theorem VerifiedUpgradeDefs.map_ty {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {ds1 ds2 : List DefEntry} (h : VerifiedUpgradeDefs Δ R D canonDefs ds1 ds2) :
    ds1.map (·.ty) = ds2.map (·.ty) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

def stubSigOfDefs (ds : List DefEntry) : Defs :=
  ds.map (fun d => { ty := d.ty, body := .lit .nothing })

inductive VerifiedUpgradeTopDecls (Δ : Adts) (R : Refines) (canonDefs : DynDefs) :
    Defs → List TopDecl → List TopDecl → Defs → Prop where
  | nil {D_sig} : VerifiedUpgradeTopDecls Δ R canonDefs D_sig [] [] D_sig
  | funGroup {D_sig fg1 fg2 rest1 rest2 D_out} :
      VerifiedUpgradeDefs Δ R (D_sig ++ fg1) canonDefs fg1 fg2 →
      VerifiedUpgradeTopDecls Δ R canonDefs (D_sig ++ fg1) rest1 rest2 D_out →
      VerifiedUpgradeTopDecls Δ R canonDefs D_sig (.funGroup fg1 :: rest1) (.funGroup fg2 :: rest2) D_out
  | valDecl {D_sig ty init1 init2 rest1 rest2 D_out} :
      VerifiedUpgrade Δ R D_sig canonDefs 0 [] [] [] [] init1 init2 →
      VerifiedUpgradeTopDecls Δ R canonDefs (D_sig ++ [{ ty := ty, body := .lit .nothing }]) rest1 rest2 D_out →
      VerifiedUpgradeTopDecls Δ R canonDefs D_sig (.valDecl ty init1 :: rest1) (.valDecl ty init2 :: rest2) D_out

inductive VerifiedUpgradeMain (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) :
    Option (Expr × Ty) → Option (Expr × Ty) → Prop where
  | none : VerifiedUpgradeMain Δ R D canonDefs none none
  | some {e1 e2 ty} :
      VerifiedUpgrade Δ R D canonDefs 0 [] [] [] [] e1 e2 →
      VerifiedUpgradeMain Δ R D canonDefs (some (e1, ty)) (some (e2, ty))

structure VerifiedUpgradeModule (Δ_all : Adts) (R_all : Refines) (canonDefs : DynDefs)
    (D_in : Defs) (m1 m2 : ModuleUnit) (D_out : Defs) : Prop where
  baseAdts_eq    : m2.baseAdts = m1.baseAdts
  baseRefines_eq : m2.baseRefines = m1.baseRefines
  baseDefs_eq    : m2.baseDefs = m1.baseDefs
  adts_eq        : m2.adts = m1.adts
  refines_eq     : m2.refines = m1.refines
  decls_upg      : VerifiedUpgradeTopDecls Δ_all R_all canonDefs D_in m1.decls m2.decls D_out
  main_upg       : VerifiedUpgradeMain Δ_all R_all D_out canonDefs m1.main m2.main

inductive VerifiedUpgradeModuleList (Δ_all : Adts) (R_all : Refines) (canonDefs : DynDefs) :
    Defs → List ModuleUnit → List ModuleUnit → Defs → Prop where
  | nil {D} : VerifiedUpgradeModuleList Δ_all R_all canonDefs D [] [] D
  | cons {D0 D1 D2 m1 m2 ms1 ms2} :
      VerifiedUpgradeModule Δ_all R_all canonDefs D0 m1 m2 D1 →
      VerifiedUpgradeModuleList Δ_all R_all canonDefs D1 ms1 ms2 D2 →
      VerifiedUpgradeModuleList Δ_all R_all canonDefs D0 (m1 :: ms1) (m2 :: ms2) D2

def dagAllAdts (mods : List ModuleUnit) (leaf : ModuleUnit) : Adts :=
  (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []

def dagAllRefines (mods : List ModuleUnit) (leaf : ModuleUnit) : Refines :=
  (mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) []

def dagCanonDefs (mods : List ModuleUnit) (leaf : ModuleUnit) : DynDefs :=
  eraseDefs ((collectDagEnv mods leaf).2.2)

structure VerifiedUpgradeDAG (mods : List ModuleUnit) (leaf : ModuleUnit)
    (mods' : List ModuleUnit) (leaf' : ModuleUnit) : Prop where
  mods_upg : ∃ D_mid D_end,
    VerifiedUpgradeModuleList (dagAllAdts mods leaf) (dagAllRefines mods leaf) (dagCanonDefs mods leaf)
      [] mods mods' D_mid ∧
    VerifiedUpgradeModule (dagAllAdts mods leaf) (dagAllRefines mods leaf) (dagCanonDefs mods leaf)
      D_mid leaf leaf' D_end

mutual
def wfRecArities : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => true
  | .lam _ b | .methVal _ b | .tyLam b | .tyApp b _ | .keyLam _ b | .keyApp b _
  | .rowLam _ b | .rowApp b _ | .fold _ b | .unfold b | .tupleGet b _
  | .instFields b _ | .getField b _ | .getFieldDirect b _ | .rowColCount b
  | .tableEmpty1 b _ | .tableEmptyFromRow b | .tableLen b | .tableColCount b
  | .tableEmpty b | .allocRef _ b | .deref b | .rawArrayLen b
  | .isAdt _ b | .isVariant _ _ b | .sub b _ | .raise b => wfRecArities b
  | .recLam sig bs _ _ => sig.length == bs.length && wfRecAritiesList bs
  | .letrec sig bs b => sig.length == bs.length && wfRecAritiesList bs && wfRecArities b
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    wfRecAritiesList es
  | .record _ fs | .rowLit _ fs => wfRecAritiesFields fs
  | .recExtend b u => wfRecArities b && wfRecAritiesFields u
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b
  | .tableHConcat a b | .tableDrop a b | .setRef a b | .rawArrayOf _ a b
  | .rawArrayGet a b | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b
  | .unverifiedCast _ _ a b | .verifiedCast _ _ a b => wfRecArities a && wfRecArities b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c =>
    wfRecArities a && wfRecArities b && wfRecArities c
  | .tableRow a es | .tableSelect a es | .app a es => wfRecArities a && wfRecAritiesList es
  | .tableLit _ _ _ rs => wfRecAritiesRows rs
  | .cases_ _ _ _ s brs eb => wfRecArities s && wfRecAritiesBranches brs && wfRecAritiesOpt eb

def wfRecAritiesList : List Expr → Bool
  | [] => true
  | e :: es => wfRecArities e && wfRecAritiesList es

def wfRecAritiesFields : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => wfRecArities e && wfRecAritiesFields fs

def wfRecAritiesRows : List (List Expr) → Bool
  | [] => true
  | r :: rs => wfRecAritiesList r && wfRecAritiesRows rs

def wfRecAritiesBranches : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: brs => wfRecArities b && wfRecAritiesBranches brs

def wfRecAritiesOpt : Option Expr → Bool
  | none => true
  | some e => wfRecArities e
end

private theorem applyLetExitOne_ok_inv {x : Except String Ty} {T : Ty}
    (h : applyLetExitOne x = .ok T) :
    ∃ t0, x = .ok t0 := by
  cases x with
  | error _ => simp [applyLetExitOne] at h
  | ok t0 => exact ⟨t0, rfl⟩

private theorem applyLetExitExcept_ok_ex :
    ∀ {n : Nat} {x : Except String Ty} {T : Ty},
      applyLetExitExcept n x = .ok T →
      ∃ t0, x = .ok t0
  | 0, _, T, h => ⟨T, h⟩
  | _ + 1, _, _, h => by
    unfold applyLetExitExcept at h
    obtain ⟨t1, h1⟩ := applyLetExitExcept_ok_ex h
    exact applyLetExitOne_ok_inv h1

private theorem bind_ok_ex {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
theorem wfRecArities_of_synthExprTR {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      wfRecArities e = true
  | _, _, _, _, _, .bvar _, _, _ | _, _, _, _, _, .gvar _, _, _ | _, _, _, _, _, .lit _, _, _
  | _, _, _, _, _, .refVal _, _, _ | _, _, _, _, _, .arrVal _, _, _ | _, _, _, _, _, .allocUninit _, _, _ => rfl
  | _, _, _, _, _, .let_ _ v b, _, h => by
    unfold synthExprTR at h
    split at h
    · cases hv : synthExprTR Δ R D _ _ _ _ 0 v with
      | error _ => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h
        dsimp only at h
        split at h
        · simp [wfRecArities, wfRecArities_of_synthExprTR hv, wfRecArities_of_synthExprTR h]
        · cases h
    · cases h
  | _, _, _, _, _, .seq a b, _, h => by
    unfold synthExprTR at h
    cases ha : synthExprTR Δ R D _ _ _ _ 0 a with
    | error _ => rw [ha] at h; cases h
    | ok _ =>
      rw [ha] at h
      simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecArities_of_synthExprTR h]
  | _, _, _, _, _, .lam _ b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_ex h0
      simp only [wfRecArities]
      exact wfRecArities_of_synthExprTR hb
    · cases h0
  | tvars, ΓK, ΓR, _, _, .recLam sig bs idx pArgs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases hsig : sig[idx]? with
      | none => simp [hsig] at h0
      | some triple =>
        rcases triple with ⟨pbs, ps, rt⟩
        simp only [hsig] at h0
        cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => simp [happ] at h0
        | some _ =>
          simp only [happ] at h0
          obtain ⟨_, hrec, _⟩ := bind_ok_ex h0
          simp [wfRecArities, hc.1.1.1, wfRecAritiesList_of_checkRecBodies hrec]
    · cases h0
  | _, _, _, _, _, .letrec sig bs b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hrec, hrest⟩ := bind_ok_ex h0
      obtain ⟨_, hb, _⟩ := bind_ok_ex hrest
      simp [wfRecArities, hc.1.1, wfRecAritiesList_of_checkRecBodies hrec, wfRecArities_of_synthExprTR hb]
    · cases h0
  | _, _, _, _, _, .methVal _ b, _, h | _, _, _, _, _, .tyLam b, _, h
  | _, _, _, _, _, .keyLam _ b, _, h | _, _, _, _, _, .rowLam _ b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_ex h0
      simp only [wfRecArities]
      exact wfRecArities_of_synthExprTR hb
    · cases h0
  | _, _, _, _, _, .tyApp b _, _, h | _, _, _, _, _, .keyApp b _, _, h
  | _, _, _, _, _, .rowApp b _, _, h | _, _, _, _, _, .instFields b _, _, h
  | _, _, _, _, _, .tableEmpty1 b _, _, h | _, _, _, _, _, .allocRef _ b, _, h
  | _, _, _, _, _, .isAdt _ b, _, h | _, _, _, _, _, .sub b _, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_ex h0
      simp only [wfRecArities]
      exact wfRecArities_of_synthExprTR hb
    · cases h0
  | _, _, _, _, _, .fold muTy b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases muTy with
    | mu _ =>
      dsimp only at h0
      split at h0
      · obtain ⟨_, hb, _⟩ := bind_ok_ex h0
        simp only [wfRecArities]
        exact wfRecArities_of_synthExprTR hb
      · cases h0
    | _ => cases h0
  | _, _, _, _, _, .unfold b, _, h | _, _, _, _, _, .tupleGet b _, _, h
  | _, _, _, _, _, .getField b _, _, h | _, _, _, _, _, .getFieldDirect b _, _, h
  | _, _, _, _, _, .rowColCount b, _, h | _, _, _, _, _, .tableEmptyFromRow b, _, h
  | _, _, _, _, _, .tableLen b, _, h | _, _, _, _, _, .tableColCount b, _, h
  | _, _, _, _, _, .tableEmpty b, _, h | _, _, _, _, _, .deref b, _, h
  | _, _, _, _, _, .rawArrayLen b, _, h | _, _, _, _, _, .raise b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨_, hb, _⟩ := bind_ok_ex h0
    simp only [wfRecArities]
    exact wfRecArities_of_synthExprTR hb
  | _, _, _, _, _, .isVariant adtId _ b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some _ =>
      simp only [hadt] at h0
      split at h0
      · obtain ⟨_, hb, _⟩ := bind_ok_ex h0
        simp only [wfRecArities]
        exact wfRecArities_of_synthExprTR hb
      · cases h0
  | _, _, _, _, _, .tuple _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨_, hes, _⟩ := bind_ok_ex h0
    exact wfRecAritiesList_of_synthTupleList hes
  | _, _, _, _, _, .record _ fs, _, h | _, _, _, _, _, .rowLit _ fs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hfs, _⟩ := bind_ok_ex h0
      exact wfRecAritiesFields_of_synthFieldList hfs
    · cases h0
  | _, _, _, _, _, .recExtend b u, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hb, h1⟩ := bind_ok_ex h0
      obtain ⟨_, hu, _⟩ := bind_ok_ex h1
      simp [wfRecArities, wfRecArities_of_synthExprTR hb, wfRecAritiesFields_of_synthFieldList hu]
    · cases h0
  | _, _, _, _, _, .rowLit1 a b, _, h | _, _, _, _, _, .rowGet a b, _, h
  | _, _, _, _, _, .rowHas a b, _, h | _, _, _, _, _, .rowColNameN a b, _, h
  | _, _, _, _, _, .tableColNameN a b, _, h | _, _, _, _, _, .tableRowN a b, _, h
  | _, _, _, _, _, .tableAddRow a b, _, h | _, _, _, _, _, .tableStack a b, _, h
  | _, _, _, _, _, .tableHConcat a b, _, h | _, _, _, _, _, .tableDrop a b, _, h
  | _, _, _, _, _, .setRef a b, _, h | _, _, _, _, _, .rawArrayGet a b, _, h
  | _, _, _, _, _, .tryCatch a b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex h0
    obtain ⟨_, hb, _⟩ := bind_ok_ex h1
    simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecArities_of_synthExprTR hb]
  | _, _, _, _, _, .rawArrayOf _ a b, _, h | _, _, _, _, _, .asTag _ a b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, ha, h1⟩ := bind_ok_ex h0
      obtain ⟨_, hb, _⟩ := bind_ok_ex h1
      simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecArities_of_synthExprTR hb]
    · cases h0
  | _, _, _, _, _, .tableCell a b c, _, h | _, _, _, _, _, .tableCellIndex a b c, _, h
  | _, _, _, _, _, .tableReplaceCol a b c, _, h | _, _, _, _, _, .tableRename a b c, _, h
  | _, _, _, _, _, .rawArraySet a b c, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex h0
    obtain ⟨_, hb, h2⟩ := bind_ok_ex h1
    obtain ⟨_, hc, _⟩ := bind_ok_ex h2
    simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecArities_of_synthExprTR hb, wfRecArities_of_synthExprTR hc]
  | _, _, _, _, _, .if_ a b c, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex h0
    split at h1
    · obtain ⟨_, hb, h2⟩ := bind_ok_ex h1
      obtain ⟨_, hc, _⟩ := bind_ok_ex h2
      simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecArities_of_synthExprTR hb, wfRecArities_of_synthExprTR hc]
    · cases h1
  | _, _, _, _, _, .tableLit _ _ _ rs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hrs, _⟩ := bind_ok_ex h0
      exact wfRecAritiesRows_of_checkTableRows hrs
    · cases h0
  | _, _, _, _, _, .tableRow a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨tblTy0, ha, h1⟩ := bind_ok_ex h0
    generalize unfoldRefineHead tblTy0 = uTy at h1
    cases uTy with
    | table s =>
      cases s with
      | mk entries tl ord =>
        cases tl <;> cases ord <;> try cases h1
        dsimp only at h1
        obtain ⟨_, hes, _⟩ := bind_ok_ex h1
        simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecAritiesList_of_checkArgList hes]
    | _ => cases h1
  | _, _, _, _, _, .tableSelect a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, ha, h1⟩ := bind_ok_ex h0
      obtain ⟨_, hes, _⟩ := bind_ok_ex h1
      simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecAritiesList_of_synthTupleList hes]
    · cases h0
  | _, _, _, _, _, .rawArrayLit _ es, _, h | _, _, _, _, _, .eqStep _ _ _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    split at h0
    · obtain ⟨_, hes, _⟩ := bind_ok_ex h0
      exact wfRecAritiesList_of_checkArgList hes
    · cases h0
  | _, _, _, _, _, .adtCtor adtId varIdx _ _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some adt =>
      simp only [hadt] at h0
      cases hvar : adt.variants[varIdx]? with
      | none => simp [hvar] at h0
      | some _ =>
        simp only [hvar] at h0
        split at h0
        · split at h0
          · obtain ⟨_, hes, _⟩ := bind_ok_ex h0
            exact wfRecAritiesList_of_checkArgList hes
          · cases h0
        · cases h0
  | _, _, _, _, _, .cases_ adtId _ _ s brs eb, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some adt =>
      simp only [hadt] at h0
      split at h0
      · split at h0
        · obtain ⟨_, hs, h1⟩ := bind_ok_ex h0
          split at h1
          · obtain ⟨_, hbrs, h2⟩ := bind_ok_ex h1
            obtain ⟨_, heb, _⟩ := bind_ok_ex h2
            simp [wfRecArities, wfRecArities_of_synthExprTR hs,
              wfRecAritiesBranches_of_checkCasesBranches hbrs,
              wfRecAritiesOpt_of_checkCasesElse heb]
          · cases h1
        · cases h0
      · cases h0
  | _, _, _, _, _, .app a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    obtain ⟨fnTy0, ha, h1⟩ := bind_ok_ex h0
    generalize unfoldRefineHead fnTy0 = uTy at h1
    cases uTy with
    | arrow _ _ =>
      dsimp only at h1
      split at h1
      · obtain ⟨_, hes, _⟩ := bind_ok_ex h1
        simp [wfRecArities, wfRecArities_of_synthExprTR ha, wfRecAritiesList_of_checkArgList hes]
      · cases h1
    | _ => cases h1
  | _, _, _, _, _, .primApp p es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases hp2 : isStructEq2Prim p with
    | some _ =>
      simp only [hp2] at h0
      cases es with
      | nil => cases h0
      | cons e1 es1 =>
        cases es1 with
        | nil => cases h0
        | cons e2 es2 =>
          cases es2 with
          | nil =>
            obtain ⟨_, h1, hrest⟩ := bind_ok_ex h0
            obtain ⟨_, h2, _⟩ := bind_ok_ex hrest
            simp [wfRecArities, wfRecAritiesList, wfRecArities_of_synthExprTR h1, wfRecArities_of_synthExprTR h2]
          | cons _ _ => cases h0
    | none =>
      simp only [hp2] at h0
      cases hp3 : isStructWithin3Prim p with
      | some _ =>
        simp only [hp3] at h0
        cases es with
        | nil => cases h0
        | cons e0 es1 =>
          cases es1 with
          | nil => cases h0
          | cons e1 es2 =>
            cases es2 with
            | nil => cases h0
            | cons e2 es3 =>
              cases es3 with
              | nil =>
                obtain ⟨_, h1, hr1⟩ := bind_ok_ex h0
                obtain ⟨_, h2, hr2⟩ := bind_ok_ex hr1
                obtain ⟨_, h3, _⟩ := bind_ok_ex hr2
                simp [wfRecArities, wfRecAritiesList, wfRecArities_of_synthExprTR h1,
                  wfRecArities_of_synthExprTR h2, wfRecArities_of_synthExprTR h3]
              | cons _ _ => cases h0
      | none =>
        simp only [hp3] at h0
        obtain ⟨_, hes, _⟩ := bind_ok_ex h0
        exact wfRecAritiesList_of_checkArgList hes
  | _, _, _, _, _, .unverifiedCast ty _ val cond, _, h
  | _, _, _, _, _, .verifiedCast ty _ val cond, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex h
    cases ty with
    | refine rId _ _ _ =>
      dsimp only at h0
      split at h0
      · cases hrd : R[rId]? with
        | none => simp [hrd] at h0
        | some _ =>
          simp only [hrd] at h0
          split at h0
          · obtain ⟨_, hv, h1⟩ := bind_ok_ex h0
            split at h1
            · obtain ⟨_, hc, _⟩ := bind_ok_ex h1
              simp [wfRecArities, wfRecArities_of_synthExprTR hv, wfRecArities_of_synthExprTR hc]
            · cases h1
          · cases h0
      · cases h0
    | _ => cases h0

theorem wfRecAritiesList_of_synthTupleList {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      wfRecAritiesList es = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _ :: _, _, h => by
    unfold synthTupleList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex h
    obtain ⟨_, hes, _⟩ := bind_ok_ex h1
    simp [wfRecAritiesList, wfRecArities_of_synthExprTR he, wfRecAritiesList_of_synthTupleList hes]

theorem wfRecAritiesFields_of_synthFieldList {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      wfRecAritiesFields fs = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, (_, _) :: _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex h
    obtain ⟨_, hfs, _⟩ := bind_ok_ex h1
    simp [wfRecAritiesFields, wfRecArities_of_synthExprTR he, wfRecAritiesFields_of_synthFieldList hfs]

theorem wfRecAritiesList_of_checkArgList {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () →
      wfRecAritiesList es = true
  | _, _, _, _, [], [], _ => rfl
  | _, _, _, _, [], _ :: _, h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, [], h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, _ :: _, h => by
    unfold checkArgList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex h
    split at h1
    · simp [wfRecAritiesList, wfRecArities_of_synthExprTR he, wfRecAritiesList_of_checkArgList h1]
    · cases h1

theorem wfRecAritiesRows_of_checkTableRows {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rs : List (List Expr)} {colTys : List Ty},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs colTys = .ok () →
      wfRecAritiesRows rs = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _ :: _, _, h => by
    unfold checkTableRows at h
    obtain ⟨_, hr, hrs⟩ := bind_ok_ex h
    simp [wfRecAritiesRows, wfRecAritiesList_of_checkArgList hr, wfRecAritiesRows_of_checkTableRows hrs]

theorem wfRecAritiesList_of_checkRecBodies {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr},
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok () →
      wfRecAritiesList bs = true
  | _, _, _, _, _, [], [], _ => rfl
  | _, _, _, _, _, _ :: _, [], _ => rfl
  | _, _, _, _, _, [], _ :: _, h => by simp [checkRecBodies] at h
  | _, _, _, _, _, (_, _, _) :: _, _ :: _, h => by
    unfold checkRecBodies at h
    obtain ⟨_, hb, h1⟩ := bind_ok_ex h
    split at h1
    · simp [wfRecAritiesList, wfRecArities_of_synthExprTR hb, wfRecAritiesList_of_checkRecBodies h1]
    · cases h1

theorem wfRecAritiesBranches_of_checkCasesBranches {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} {brs : List (Nat × Expr)},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok () →
      wfRecAritiesBranches brs = true
  | _, _, _, _, _, _, _, [], _ => rfl
  | _, _, _, _, adt, _, _, (vIdx, _) :: _, h => by
    unfold checkCasesBranches at h
    cases hvar : adt.variants[vIdx]? with
    | none => simp [hvar] at h
    | some _ =>
      simp only [hvar] at h
      obtain ⟨_, hb, h1⟩ := bind_ok_ex h
      split at h1
      · simp [wfRecAritiesBranches, wfRecArities_of_synthExprTR hb, wfRecAritiesBranches_of_checkCasesBranches h1]
      · cases h1

theorem wfRecAritiesOpt_of_checkCasesElse {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {numVars : Nat} {brs : List (Nat × Expr)} {retTy : Ty} {opt : Option Expr},
      checkCasesElse Δ R D tvars ΓK ΓR Γ numVars brs retTy opt = .ok () →
      wfRecAritiesOpt opt = true
  | _, _, _, _, _, _, _, none, _ => rfl
  | _, _, _, _, _, _, _, some _, h => by
    unfold checkCasesElse at h
    obtain ⟨_, he, _⟩ := bind_ok_ex h
    exact wfRecArities_of_synthExprTR he
end

mutual
theorem VerifiedUpgrade.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e : Expr},
      checkInputAllocsWith false Δ_c e = true →
      wfRecArities e = true →
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e e
  | _, _, _, _, _, .bvar _, _, _ => .bvar
  | _, _, _, _, _, .gvar _, _, _ => .gvar
  | _, _, _, _, _, .lit _, _, _ => .lit
  | _, _, _, _, _, .lam _ b, h, hr => .lam (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .recLam sig _ _ _, h, hr => by
    simp only [wfRecArities, Bool.and_eq_true, beq_iff_eq] at hr
    exact .recLam (VerifiedUpgradeBodies.refl_of_list sig hr.1 h hr.2)
  | _, _, _, _, _, .letrec sig _ _, h, hr => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h
    simp only [wfRecArities, Bool.and_eq_true, beq_iff_eq] at hr
    exact .letrec (VerifiedUpgradeBodies.refl_of_list sig hr.1.1 h.1 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .methVal _ b, h, hr => .methVal (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tyLam b, h, hr => .tyLam (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tyApp e _, h, hr => .tyApp (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .keyLam _ b, h, hr => .keyLam (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .keyApp e _, h, hr => .keyApp (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .rowLam _ b, h, hr => .rowLam (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .rowApp e _, h, hr => .rowApp (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .fold _ e, h, hr => .fold (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .unfold e, h, hr => .unfold (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tuple (some _) _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .tuple none _, h, hr => .tuple (VerifiedUpgradeList.refl h hr)
  | _, _, _, _, _, .tupleGet e _, h, hr => .tupleGet (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .record (some _) _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .record none _, h, hr => .record (VerifiedUpgradeFields.refl h hr)
  | _, _, _, _, _, .recExtend _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .recExtend (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeFields.refl h.2 hr.2)
  | _, _, _, _, _, .instFields e _, h, hr => .instFields (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .getField e _, h, hr => .getField (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .getFieldDirect e _, h, hr => .getFieldDirect (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .rowLit (some _) _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .rowLit none _, h, hr => .rowLit (VerifiedUpgradeFields.refl h hr)
  | _, _, _, _, _, .rowLit1 _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rowLit1 (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rowGet _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rowGet (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rowHas _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rowHas (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rowColCount r, h, hr => .rowColCount (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .rowColNameN _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rowColNameN (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableLit (some _) _ _ _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .tableLit none _ _ _, h, hr => .tableLit (VerifiedUpgradeRows.refl h hr)
  | _, _, _, _, _, .tableEmpty1 c _, h, hr => .tableEmpty1 (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tableEmptyFromRow r, h, hr => .tableEmptyFromRow (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tableLen t, h, hr => .tableLen (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tableColCount t, h, hr => .tableColCount (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tableColNameN _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableColNameN (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableRowN _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableRowN (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableCell _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableCell (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableCellIndex _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableCellIndex (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableRow _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableRow (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeList.refl h.2 hr.2)
  | _, _, _, _, _, .tableEmpty t, h, hr => .tableEmpty (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tableAddRow _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableAddRow (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableStack _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableStack (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableHConcat _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableHConcat (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableReplaceCol _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableReplaceCol (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableDrop _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableDrop (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableRename _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableRename (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .tableSelect _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tableSelect (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeList.refl h.2 hr.2)
  | _, _, _, _, _, .refVal _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .allocRef _ i, h, hr => .allocRef (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .allocUninit _, _, _ => .allocUninit
  | _, _, _, _, _, .deref e, h, hr => .deref (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .setRef _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .setRef (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .arrVal _, h, _ => by simp [checkInputAllocsWith] at h
  | _, _, _, _, _, .rawArrayLit _ _, h, hr => .rawArrayLit (VerifiedUpgradeList.refl h hr)
  | _, _, _, _, _, .rawArrayOf _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rawArrayOf (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rawArrayGet _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rawArrayGet (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rawArraySet _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .rawArraySet (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .rawArrayLen a, h, hr => .rawArrayLen (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .adtCtor _ _ _ (some _) as_, h, _ => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h
    have hemp : as_ = [] := List.isEmpty_iff.mp h.1.2
    subst hemp
    exact .adtCtor .nil
  | _, _, _, _, _, .adtCtor _ _ _ none _, h, hr => .adtCtor (VerifiedUpgradeList.refl h hr)
  | _, _, _, _, _, .cases_ _ _ _ _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .cases_ (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgradeBranches.refl h.1.2 hr.1.2) (VerifiedUpgradeOpt.refl h.2 hr.2)
  | _, _, _, _, _, .isAdt _ e, h, hr => .isAdt (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .isVariant _ _ e, h, hr => .isVariant (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .asTag _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .asTag (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .app _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .app (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeList.refl h.2 hr.2)
  | _, _, _, _, _, .primApp _ _, h, hr => .primApp (VerifiedUpgradeList.refl h hr)
  | _, _, _, _, _, .eqStep _ _ _ _, h, hr => .eqStep (VerifiedUpgradeList.refl h hr)
  | _, _, _, _, _, .let_ _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .let_ (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .if_ _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .if_ (VerifiedUpgrade.refl h.1.1 hr.1.1) (VerifiedUpgrade.refl h.1.2 hr.1.2) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .seq _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .seq (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .sub e _, h, hr => .sub (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .tryCatch _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .tryCatch (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgrade.refl h.2 hr.2)
  | _, _, _, _, _, .raise e, h, hr => .raise (VerifiedUpgrade.refl h hr)
  | _, _, _, _, _, .unverifiedCast _ _ _ _, h, hr => by
    simp only [checkInputAllocsWith, wfRecArities, Bool.and_eq_true] at h hr
    exact .unverifiedCast (VerifiedUpgrade.refl h.1 hr.1)
  | _, _, _, _, _, .verifiedCast _ _ _ _, h, _ => by simp [checkInputAllocsWith] at h
termination_by _ _ _ _ _ e _ _ => sizeOf e

theorem VerifiedUpgradeList.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es : List Expr},
      checkInputAllocsListWith false Δ_c es = true →
      wfRecAritiesList es = true →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es es
  | _, _, _, _, _, [], _, _ => .nil
  | _, _, _, _, _, _ :: _, h, hr => by
    simp only [checkInputAllocsListWith, wfRecAritiesList, Bool.and_eq_true] at h hr
    exact .cons (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeList.refl h.2 hr.2)
termination_by _ _ _ _ _ es _ _ => sizeOf es

theorem VerifiedUpgradeFields.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {fs : List (PString × Expr)},
      checkInputAllocsFieldsWith false Δ_c fs = true →
      wfRecAritiesFields fs = true →
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs fs
  | _, _, _, _, _, [], _, _ => .nil
  | _, _, _, _, _, (_, _) :: _, h, hr => by
    simp only [checkInputAllocsFieldsWith, wfRecAritiesFields, Bool.and_eq_true] at h hr
    exact .cons (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeFields.refl h.2 hr.2)
termination_by _ _ _ _ _ fs _ _ => sizeOf fs

theorem VerifiedUpgradeRows.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {rs : List (List Expr)},
      checkInputAllocsRowsWith false Δ_c rs = true →
      wfRecAritiesRows rs = true →
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts rs rs
  | _, _, _, _, _, [], _, _ => .nil
  | _, _, _, _, _, _ :: _, h, hr => by
    simp only [checkInputAllocsRowsWith, wfRecAritiesRows, Bool.and_eq_true] at h hr
    exact .cons (VerifiedUpgradeList.refl h.1 hr.1) (VerifiedUpgradeRows.refl h.2 hr.2)
termination_by _ _ _ _ _ rs _ _ => sizeOf rs

theorem VerifiedUpgradeBranches.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {adtId : Nat} {tyArgs : List Ty} {scrut1 : Expr} {brs : List (Nat × Expr)},
      checkInputAllocsBranchesWith false Δ_c brs = true →
      wfRecAritiesBranches brs = true →
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs brs
  | _, _, _, _, _, _, _, _, [], _, _ => .nil
  | _, _, _, _, _, _, _, _, (_, _) :: _, h, hr => by
    simp only [checkInputAllocsBranchesWith, wfRecAritiesBranches, Bool.and_eq_true] at h hr
    exact .cons (VerifiedUpgrade.refl h.1 hr.1) (VerifiedUpgradeBranches.refl h.2 hr.2)
termination_by _ _ _ _ _ _ _ _ brs _ _ => sizeOf brs

theorem VerifiedUpgradeOpt.refl {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {opt : Option Expr},
      checkInputAllocsOptWith false Δ_c opt = true →
      wfRecAritiesOpt opt = true →
      VerifiedUpgradeOpt Δ R D canonDefs tvars ΓK ΓR Γ facts opt opt
  | _, _, _, _, _, none, _, _ => .none
  | _, _, _, _, _, some _, h, hr => .some (VerifiedUpgrade.refl h hr)
termination_by _ _ _ _ _ opt _ _ => sizeOf opt

theorem VerifiedUpgradeBodies.refl_of_list {Δ_c Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {facts : List LocalFact}
      (sig : List RecSig) {bs : List Expr},
      sig.length = bs.length →
      checkInputAllocsListWith false Δ_c bs = true →
      wfRecAritiesList bs = true →
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts sig bs bs
  | _, _, _, _, _, _, [], [], _, _, _ => .nil
  | _, _, _, _, _, _, [], _ :: _, hlen, _, _ => by cases hlen
  | _, _, _, _, _, _, _ :: _, [], hlen, _, _ => by cases hlen
  | _, _, _, _, _, _, _ :: restSig, _ :: _, hlen, h, hr => by
    simp only [checkInputAllocsListWith, wfRecAritiesList, Bool.and_eq_true] at h hr
    exact .cons (VerifiedUpgrade.refl h.1 hr.1)
      (VerifiedUpgradeBodies.refl_of_list restSig (Nat.succ.inj hlen) h.2 hr.2)
termination_by _ _ _ _ _ _ _ bs _ _ _ => sizeOf bs
end

private theorem getElem?_map_ty_eq {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) (i : Nat) :
    (D1[i]?).map (·.ty) = (D2[i]?).map (·.ty) := by
  have h1 := congrArg (·[i]?) h
  simpa [List.getElem?_map] using h1

private theorem getElem?_isSome_sameDefTys {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) (i : Nat) :
    (D1[i]?).isSome = (D2[i]?).isSome := by
  have hm := getElem?_map_ty_eq h i
  cases h1 : D1[i]? <;> cases h2 : D2[i]? <;> simp [h1, h2] at hm ⊢

theorem wfRefineValIndex_sameDefTys {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty))
    (vd : Nat) (ar : List Nat) (au : Bool) (vi : ValIndex) :
    WfRefineValIndex D1 vd ar au vi = WfRefineValIndex D2 vd ar au vi := by
  cases vi with
  | global defIdx hasSelf =>
    cases hasSelf with
    | false => exact getElem?_isSome_sameDefTys h defIdx
    | true => rfl
  | _ => rfl

mutual
theorem wfRefineTy_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (t : Ty),
      WfRefineTy R D1 vd ar au t = WfRefineTy R D2 vd ar au t
  | _, _, _, .num | _, _, _, .str | _, _, _, .singStr _ | _, _, _, .bool
  | _, _, _, .nothing | _, _, _, .top | _, _, _, .bot | _, _, _, .tvar _ => rfl
  | vd, ar, au, .arrow ps r => by
    simp [WfRefineTy, wfRefineTyList_sameDefTys h vd (ps.length :: ar) au ps,
      wfRefineTy_sameDefTys h vd (ps.length :: ar) au r]
  | vd, ar, au, .meth s fn => by
    simp [WfRefineTy, wfRefineTy_sameDefTys h vd ar au s, wfRefineTy_sameDefTys h vd ar au fn]
  | vd, ar, au, .forall_ b | vd, ar, au, .forallKey _ b | vd, ar, au, .forallRow _ b =>
    wfRefineTy_sameDefTys h vd ar au b
  | vd, ar, _, .ref b | vd, ar, _, .rawArray b => wfRefineTy_sameDefTys h vd ar false b
  | _, _, _, .mu b => wfRefineTy_sameDefTys h 0 [] false b
  | vd, ar, au, .tuple ts => wfRefineTyList_sameDefTys h vd ar au ts
  | vd, ar, au, .record fs => wfRefineTyFields_sameDefTys h vd ar au fs
  | vd, ar, _, .openRec s => wfRefineSchema_sameDefTys h vd ar false s
  | vd, ar, au, .table s | vd, ar, au, .row s => wfRefineSchema_sameDefTys h vd ar au s
  | vd, ar, au, .data _ args => wfRefineTyVars_sameDefTys h vd ar au args
  | vd, ar, au, .refine rId args valArgs u => by
    have hall : valArgs.all (WfRefineValIndex D1 vd ar au) = valArgs.all (WfRefineValIndex D2 vd ar au) :=
      congrArg valArgs.all (funext (wfRefineValIndex_sameDefTys h vd ar au))
    simp only [WfRefineTy]
    cases R[rId]? <;> simp [hall, wfRefineTyVars_sameDefTys h vd ar au args, wfRefineTy_sameDefTys h vd ar au u]
  | vd, ar, au, .union a b => by
    simp [WfRefineTy, wfRefineTy_sameDefTys h vd ar au a, wfRefineTy_sameDefTys h vd ar au b]

theorem wfRefineRowTail_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (tl : RowTail),
      WfRefineRowTail R D1 vd ar au tl = WfRefineRowTail R D2 vd ar au tl
  | _, _, _, .closed | _, _, _, .rvar _ => rfl
  | vd, ar, au, .slush t => wfRefineTy_sameDefTys h vd ar au t

theorem wfRefineSchema_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (s : Schema),
      WfRefineSchema R D1 vd ar au s = WfRefineSchema R D2 vd ar au s
  | vd, ar, au, .mk es tl _ => by
    simp [WfRefineSchema, wfRefineKeyFields_sameDefTys h vd ar au es, wfRefineRowTail_sameDefTys h vd ar au tl]

theorem wfRefineKeyFields_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (es : List (ColKey × Ty)),
      WfRefineKeyFields R D1 vd ar au es = WfRefineKeyFields R D2 vd ar au es
  | _, _, _, [] => rfl
  | vd, ar, au, (_, t) :: rest => by
    simp [WfRefineKeyFields, wfRefineTy_sameDefTys h vd ar au t, wfRefineKeyFields_sameDefTys h vd ar au rest]

theorem wfRefineTyList_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (ts : List Ty),
      WfRefineTyList R D1 vd ar au ts = WfRefineTyList R D2 vd ar au ts
  | _, _, _, [] => rfl
  | vd, ar, au, t :: ts => by
    simp [WfRefineTyList, wfRefineTy_sameDefTys h vd ar au t, wfRefineTyList_sameDefTys h vd ar au ts]

theorem wfRefineTyFields_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (fs : List (PString × Ty)),
      WfRefineTyFields R D1 vd ar au fs = WfRefineTyFields R D2 vd ar au fs
  | _, _, _, [] => rfl
  | vd, ar, au, (_, t) :: rest => by
    simp [WfRefineTyFields, wfRefineTy_sameDefTys h vd ar au t, wfRefineTyFields_sameDefTys h vd ar au rest]

theorem wfRefineTyVars_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (vd : Nat) (ar : List Nat) (au : Bool) (vs : List (Variance × Ty)),
      WfRefineTyVars R D1 vd ar au vs = WfRefineTyVars R D2 vd ar au vs
  | _, _, _, [] => rfl
  | vd, ar, au, (v, t) :: rest => by
    simp [WfRefineTyVars, wfRefineTy_sameDefTys h vd ar (au && v != .inv) t,
      wfRefineTyVars_sameDefTys h vd ar au rest]
end

theorem wfRefinePolyArgs_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty))
    (vd : Nat) (ar : List Nat) (au : Bool) :
    ∀ (pas : List PolyArg), WfRefinePolyArgs R D1 vd ar au pas = WfRefinePolyArgs R D2 vd ar au pas
  | [] => rfl
  | .ty t :: rest => by
    simp [WfRefinePolyArgs, wfRefineTy_sameDefTys h vd ar au t, wfRefinePolyArgs_sameDefTys h vd ar au rest]
  | .key _ :: rest => wfRefinePolyArgs_sameDefTys h vd ar au rest
  | .row s :: rest => by
    simp [WfRefinePolyArgs, wfRefineSchema_sameDefTys h vd ar au s, wfRefinePolyArgs_sameDefTys h vd ar au rest]

theorem wfRefineFieldInsts_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty))
    (vd : Nat) (ar : List Nat) (au : Bool) :
    ∀ (insts : List FieldPolyInst), WfRefineFieldInsts R D1 vd ar au insts = WfRefineFieldInsts R D2 vd ar au insts
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [WfRefineFieldInsts, wfRefinePolyArgs_sameDefTys h vd ar au pas,
      wfRefineTyList_sameDefTys h vd ar au ps, wfRefineFieldInsts_sameDefTys h vd ar au rest]

theorem wfRefineSig_sameDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) = D2.map (·.ty))
    (vd : Nat) :
    ∀ (sig : List RecSig), WfRefineSig R D1 vd sig = WfRefineSig R D2 vd sig
  | [] => rfl
  | (_, ps, rt) :: rest => by
    simp [WfRefineSig, wfRefineTyList_sameDefTys h vd [ps.length] true ps,
      wfRefineTy_sameDefTys h vd [ps.length] true rt, wfRefineSig_sameDefTys h vd rest]

theorem checkWfRefinesFull_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (h : D1.map (·.ty) = D2.map (·.ty)) :
    checkWfRefinesFull Δ R D1 = checkWfRefinesFull Δ R D2 := by
  unfold checkWfRefinesFull
  have h1 : R.all (fun rd =>
      WfRefineTyList R D1 0 [rd.valParamTys.length] false rd.valParamTys &&
      WfRefineTy R D1 0 [rd.valParamTys.length] false rd.baseTy) =
    R.all (fun rd =>
      WfRefineTyList R D2 0 [rd.valParamTys.length] false rd.valParamTys &&
      WfRefineTy R D2 0 [rd.valParamTys.length] false rd.baseTy) :=
    congrArg (List.all R) (funext fun rd => by
      rw [wfRefineTyList_sameDefTys h, wfRefineTy_sameDefTys h])
  have h2 : Δ.all (fun adt => adt.variants.all (fun vd => vd.fields.all (fun (_, ft) => WfRefineTy R D1 0 [] false ft))) =
    Δ.all (fun adt => adt.variants.all (fun vd => vd.fields.all (fun (_, ft) => WfRefineTy R D2 0 [] false ft))) :=
    congrArg (List.all Δ) (funext fun adt =>
      congrArg (List.all adt.variants) (funext fun vd =>
        congrArg (List.all vd.fields) (funext fun (_, ft) =>
          wfRefineTy_sameDefTys h 0 [] false ft)))
  rw [h1, h2]

theorem checkHooksInDefs_sameDefTys {Δ : Adts} {D1 D2 : Defs}
    (h : D1.map (·.ty) = D2.map (·.ty)) :
    checkHooksInDefs Δ D1 = checkHooksInDefs Δ D2 := by
  unfold checkHooksInDefs
  refine congrArg (List.all (List.range Δ.length)) (funext fun adtId => ?_)
  cases Δ[adtId]? with
  | none => rfl
  | some adt =>
    dsimp only
    cases adt.equalsHook with
    | none => rfl
    | some hk =>
      dsimp only
      have hm := getElem?_map_ty_eq h hk.defIdx
      cases hd1 : D1[hk.defIdx]? <;> cases hd2 : D2[hk.defIdx]? <;> simp [hd1, hd2] at hm ⊢
      rw [hm]

theorem checkRefinesInDefs_sameDefTys {R : Refines} {D1 D2 : Defs}
    (h : D1.map (·.ty) = D2.map (·.ty)) :
    checkRefinesInDefs R D1 = checkRefinesInDefs R D2 := by
  unfold checkRefinesInDefs
  refine congrArg (List.all (List.range R.length)) (funext fun rId => ?_)
  cases R[rId]? with
  | none => rfl
  | some rd =>
    dsimp only
    cases rd.predDefIdx with
    | none => rfl
    | some defIdx =>
      dsimp only
      have hm := getElem?_map_ty_eq h defIdx
      cases hd1 : D1[defIdx]? <;> cases hd2 : D2[defIdx]? <;> simp [hd1, hd2] at hm ⊢
      rw [hm]

mutual
theorem checkInputAllocsWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {e : Expr}, checkInputAllocsWith allow1 Δ e = true → checkInputAllocsWith true Δ e = true
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .allocUninit _, _ => rfl
  | .refVal _, h | .arrVal _, h | .tuple (some _) _, h | .record (some _) _, h
  | .rowLit (some _) _, h | .tableLit (some _) _ _ _, h => by simp [checkInputAllocsWith] at h
  | .lam _ b, h | .methVal _ b, h | .tyLam b, h | .tyApp b _, h
  | .keyLam _ b, h | .keyApp b _, h | .rowLam _ b, h | .rowApp b _, h
  | .fold _ b, h | .unfold b, h | .tupleGet b _, h | .instFields b _, h
  | .getField b _, h | .getFieldDirect b _, h | .rowColCount b, h
  | .tableEmpty1 b _, h | .tableEmptyFromRow b, h | .tableLen b, h
  | .tableColCount b, h | .tableEmpty b, h | .allocRef _ b, h | .deref b, h
  | .rawArrayLen b, h | .isAdt _ b, h | .isVariant _ _ b, h | .sub b _, h | .raise b, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsWith_allow_true h
  | .recLam _ bs _ _, h | .tuple none bs, h | .rawArrayLit _ bs, h
  | .adtCtor _ _ _ none bs, h | .primApp _ bs, h | .eqStep _ _ _ bs, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsListWith_allow_true h
  | .adtCtor _ _ _ (some _) _, h => h
  | .letrec _ bs b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsListWith_allow_true h.1, checkInputAllocsWith_allow_true h.2⟩
  | .record none fs, h | .rowLit none fs, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsFieldsWith_allow_true h
  | .recExtend base updates, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsFieldsWith_allow_true h.2⟩
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h | .tableDrop a b, h
  | .setRef a b, h | .rawArrayOf _ a b, h | .rawArrayGet a b, h
  | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h | .tryCatch a b, h
  | .unverifiedCast _ _ a b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsWith_allow_true h.2⟩
  | .verifiedCast _ _ a b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨trivial, checkInputAllocsWith_allow_true h.1.2⟩, checkInputAllocsWith_allow_true h.2⟩
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkInputAllocsWith_allow_true h.1.1, checkInputAllocsWith_allow_true h.1.2⟩,
      checkInputAllocsWith_allow_true h.2⟩
  | .tableRow a bs, h | .tableSelect a bs, h | .app a bs, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsListWith_allow_true h.2⟩
  | .tableLit none _ _ rows, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsRowsWith_allow_true h
  | .cases_ _ _ _ s brs eb, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkInputAllocsWith_allow_true h.1.1, checkInputAllocsBranchesWith_allow_true h.1.2⟩,
      checkInputAllocsOptWith_allow_true h.2⟩

theorem checkInputAllocsListWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {es : List Expr}, checkInputAllocsListWith allow1 Δ es = true → checkInputAllocsListWith true Δ es = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsListWith_allow_true h.2⟩

theorem checkInputAllocsFieldsWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {fs : List (PString × Expr)},
      checkInputAllocsFieldsWith allow1 Δ fs = true → checkInputAllocsFieldsWith true Δ fs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp only [checkInputAllocsFieldsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsFieldsWith_allow_true h.2⟩

theorem checkInputAllocsRowsWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {rs : List (List Expr)},
      checkInputAllocsRowsWith allow1 Δ rs = true → checkInputAllocsRowsWith true Δ rs = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [checkInputAllocsRowsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsListWith_allow_true h.1, checkInputAllocsRowsWith_allow_true h.2⟩

theorem checkInputAllocsBranchesWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {brs : List (Nat × Expr)},
      checkInputAllocsBranchesWith allow1 Δ brs = true → checkInputAllocsBranchesWith true Δ brs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp only [checkInputAllocsBranchesWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_allow_true h.1, checkInputAllocsBranchesWith_allow_true h.2⟩

theorem checkInputAllocsOptWith_allow_true {allow1 : Bool} {Δ : Adts} :
    ∀ {opt : Option Expr},
      checkInputAllocsOptWith allow1 Δ opt = true → checkInputAllocsOptWith true Δ opt = true
  | none, _ => rfl
  | some _, h => checkInputAllocsWith_allow_true h
end

mutual
theorem synthExprTR_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (letExit : Nat) (e : Expr),
      synthExprTR Δ R D2 tvars ΓK ΓR Γ letExit e = synthExprTR Δ R D1 tvars ΓK ΓR Γ letExit e
  | tvars, ΓK, ΓR, Γ, letExit, .let_ ty val body => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 val,
      synthExprTR_sameDefTys hD tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) (letExit + 1) body]
  | tvars, ΓK, ΓR, Γ, letExit, .seq e1 e2 => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e1,
      synthExprTR_sameDefTys hD tvars ΓK ΓR Γ letExit e2]
  | _, _, _, _, _, .lit l => by cases l <;> unfold synthExprTR <;> rfl
  | _, _, _, _, _, .bvar _
  | _, _, _, _, _, .refVal _ | _, _, _, _, _, .arrVal _ => by unfold synthExprTR; rfl
  | _, _, _, _, _, .gvar i => by
    unfold synthExprTR
    have hm := getElem?_map_ty_eq hD i
    cases hd1 : D1[i]? <;> cases hd2 : D2[i]? <;> simp [hd1, hd2] at hm ⊢
    rw [hm]
  | tvars, ΓK, ΓR, Γ, _, .lam paramTys body => by
    unfold synthExprTR; dsimp only
    rw [wfRefineTyList_sameDefTys hD,
      synthExprTR_sameDefTys hD tvars ΓK ΓR
        (paramTys.map (openArrowTy paramTys.length 0) ++ Γ.map (shiftValTy paramTys.length)) 0 body]
  | tvars, ΓK, ΓR, Γ, _, .recLam sig bodies idx pArgs => by
    unfold synthExprTR; dsimp only
    rw [wfRefineSig_sameDefTys hD, wfRefinePolyArgs_sameDefTys hD]
    congr 1; congr 1
    cases sig[idx]? with
    | none => rfl
    | some triple =>
      rcases triple with ⟨pbs, ps, rt⟩
      dsimp only
      cases applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
      | none => rfl
      | some _ =>
        dsimp only
        rw [checkRecBodies_sameDefTys hD sig.length tvars ΓK ΓR
          ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) sig bodies]
  | tvars, ΓK, ΓR, Γ, _, .letrec sig bodies body => by
    unfold synthExprTR; dsimp only
    rw [wfRefineSig_sameDefTys hD,
      checkRecBodies_sameDefTys hD sig.length tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) sig bodies,
      synthExprTR_sameDefTys hD tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) 0 body]
  | tvars, ΓK, ΓR, Γ, _, .methVal selfTy fnBody => by
    unfold synthExprTR; dsimp only
    rw [wfRefineTy_sameDefTys hD,
      synthExprTR_sameDefTys hD tvars ΓK ΓR (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) 0 fnBody]
  | tvars, ΓK, ΓR, Γ, _, .tyLam body => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) 0 body]
  | tvars, ΓK, ΓR, Γ, _, .tyApp e argTy => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .keyLam avoid body => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars
      ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (Γ.map (shiftAll 0 1 0)) 0 body]
  | tvars, ΓK, ΓR, Γ, _, .keyApp e _ => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .rowLam avoid body => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) 0 body]
  | tvars, ΓK, ΓR, Γ, _, .rowApp e _ => by
    unfold synthExprTR
    rw [wfRefineSchema_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .fold muTy e => by
    unfold synthExprTR
    cases muTy <;> simp [wfRefineTy_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .unfold e | tvars, ΓK, ΓR, Γ, _, .tupleGet e _
  | tvars, ΓK, ΓR, Γ, _, .getField e _ | tvars, ΓK, ΓR, Γ, _, .getFieldDirect e _
  | tvars, ΓK, ΓR, Γ, _, .rowColCount e | tvars, ΓK, ΓR, Γ, _, .tableEmptyFromRow e
  | tvars, ΓK, ΓR, Γ, _, .tableLen e | tvars, ΓK, ΓR, Γ, _, .tableColCount e
  | tvars, ΓK, ΓR, Γ, _, .tableEmpty e | tvars, ΓK, ΓR, Γ, _, .deref e
  | tvars, ΓK, ΓR, Γ, _, .rawArrayLen e | tvars, ΓK, ΓR, Γ, _, .isAdt _ e
  | tvars, ΓK, ΓR, Γ, _, .isVariant _ _ e | tvars, ΓK, ΓR, Γ, _, .raise e => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .tuple _ es => by
    unfold synthExprTR
    rw [synthTupleList_sameDefTys hD tvars ΓK ΓR Γ es]
  | tvars, ΓK, ΓR, Γ, _, .record _ fs | tvars, ΓK, ΓR, Γ, _, .rowLit _ fs => by
    unfold synthExprTR
    rw [synthFieldList_sameDefTys hD tvars ΓK ΓR Γ fs]
  | tvars, ΓK, ΓR, Γ, _, .recExtend base updates => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 base,
      synthFieldList_sameDefTys hD tvars ΓK ΓR Γ updates]
  | tvars, ΓK, ΓR, Γ, _, .instFields e _ => by
    unfold synthExprTR
    rw [wfRefineFieldInsts_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e]
  | tvars, ΓK, ΓR, Γ, _, .rowLit1 a b | tvars, ΓK, ΓR, Γ, _, .rowGet a b
  | tvars, ΓK, ΓR, Γ, _, .rowHas a b | tvars, ΓK, ΓR, Γ, _, .rowColNameN a b
  | tvars, ΓK, ΓR, Γ, _, .tableColNameN a b | tvars, ΓK, ΓR, Γ, _, .tableRowN a b
  | tvars, ΓK, ΓR, Γ, _, .tableAddRow a b | tvars, ΓK, ΓR, Γ, _, .tableStack a b
  | tvars, ΓK, ΓR, Γ, _, .tableHConcat a b | tvars, ΓK, ΓR, Γ, _, .tableDrop a b
  | tvars, ΓK, ΓR, Γ, _, .setRef a b | tvars, ΓK, ΓR, Γ, _, .rawArrayGet a b
  | tvars, ΓK, ΓR, Γ, _, .asTag _ a b | tvars, ΓK, ΓR, Γ, _, .tryCatch a b => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 a, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 b]
  | tvars, ΓK, ΓR, Γ, _, .tableLit _ _ hintTys rows => by
    unfold synthExprTR
    rw [wfRefineTyList_sameDefTys hD, checkTableRows_sameDefTys hD tvars ΓK ΓR Γ rows hintTys]
  | tvars, ΓK, ΓR, Γ, _, .tableEmpty1 col _ | tvars, ΓK, ΓR, Γ, _, .allocRef _ col
  | tvars, ΓK, ΓR, Γ, _, .sub col _ => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 col]
  | _, _, _, _, _, .allocUninit _ => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD]
  | tvars, ΓK, ΓR, Γ, _, .tableCell a b c | tvars, ΓK, ΓR, Γ, _, .tableCellIndex a b c
  | tvars, ΓK, ΓR, Γ, _, .tableReplaceCol a b c | tvars, ΓK, ΓR, Γ, _, .tableRename a b c
  | tvars, ΓK, ΓR, Γ, _, .rawArraySet a b c | tvars, ΓK, ΓR, Γ, _, .if_ a b c => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 a,
      synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 b,
      synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 c]
  | tvars, ΓK, ΓR, Γ, _, .tableRow tbl args => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 tbl]
    congr 1
    cases synthExprTR Δ R D1 tvars ΓK ΓR Γ 0 tbl with
    | error _ => rfl
    | ok tblTy0 =>
      dsimp only [Bind.bind, Except.bind]
      cases unfoldRefineHead tblTy0 with
      | table s =>
        cases s with
        | mk es tl ord =>
          cases tl <;> cases ord <;> try rfl
          dsimp only
          rw [checkArgList_sameDefTys hD tvars ΓK ΓR Γ args (es.map Prod.snd)]
      | _ => rfl
  | tvars, ΓK, ΓR, Γ, _, .tableSelect tbl colsExprs => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 tbl,
      synthTupleList_sameDefTys hD tvars ΓK ΓR Γ colsExprs]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayLit elemTy elems => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD,
      checkArgList_sameDefTys hD tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy)]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayOf _ a b => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD,
      synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 a,
      synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 b]
  | tvars, ΓK, ΓR, Γ, _, .adtCtor adtId varIdx tyArgs _ args => by
    unfold synthExprTR
    cases Δ[adtId]? with
    | none => rfl
    | some adt =>
      dsimp only
      cases adt.variants[varIdx]? with
      | none => rfl
      | some vdecl =>
        dsimp only
        rw [wfRefineTyList_sameDefTys hD, wfRefineTyVars_sameDefTys hD,
          checkArgList_sameDefTys hD tvars ΓK ΓR Γ args (instantiateVariantFields vdecl tyArgs)]
  | tvars, ΓK, ΓR, Γ, _, .cases_ adtId tyArgs retTy scrut branches elseBr => by
    unfold synthExprTR
    cases Δ[adtId]? with
    | none => rfl
    | some adt =>
      dsimp only
      rw [wfRefineTyList_sameDefTys hD, wfRefineTy_sameDefTys hD, wfRefineTyVars_sameDefTys hD,
        synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 scrut,
        checkCasesBranches_sameDefTys hD tvars ΓK ΓR Γ adt tyArgs retTy branches,
        checkCasesElse_sameDefTys hD tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr]
  | tvars, ΓK, ΓR, Γ, _, .app fn args => by
    unfold synthExprTR
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 fn]
    congr 1
    cases synthExprTR Δ R D1 tvars ΓK ΓR Γ 0 fn with
    | error _ => rfl
    | ok fnTy0 =>
      dsimp only [Bind.bind, Except.bind]
      cases unfoldRefineHead fnTy0 with
      | arrow paramTys _ =>
        dsimp only
        rw [checkArgList_sameDefTys hD tvars ΓK ΓR Γ args
          (substArrowParamsInTyList (args.map extractArgValIdx) 0 .contra paramTys)]
      | _ => rfl
  | tvars, ΓK, ΓR, Γ, _, .primApp p args => by
    unfold synthExprTR
    cases isStructEq2Prim p with
    | some _ =>
      cases args with
      | nil => rfl
      | cons e1 es1 =>
        cases es1 with
        | nil => rfl
        | cons e2 es2 =>
          cases es2 with
          | nil =>
            dsimp only
            rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e1,
              synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e2]
          | cons _ _ => rfl
    | none =>
      cases isStructWithin3Prim p with
      | some _ =>
        cases args with
        | nil => rfl
        | cons e0 es1 =>
          cases es1 with
          | nil => rfl
          | cons e1 es2 =>
            cases es2 with
            | nil => rfl
            | cons e2 es3 =>
              cases es3 with
              | nil =>
                dsimp only
                rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e0,
                  synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e1,
                  synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e2]
              | cons _ _ => rfl
      | none =>
        dsimp only
        rw [checkArgList_sameDefTys hD tvars ΓK ΓR Γ args (δ_ty p).1]
  | tvars, ΓK, ΓR, Γ, _, .eqStep _ _ _ args => by
    unfold synthExprTR
    rw [checkArgList_sameDefTys hD tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num]]
  | tvars, ΓK, ΓR, Γ, _, .unverifiedCast ty _ val cond
  | tvars, ΓK, ΓR, Γ, _, .verifiedCast ty _ val cond => by
    unfold synthExprTR
    cases ty with
    | refine rId _ _ unfolded =>
      dsimp only
      rw [wfRefineTy_sameDefTys hD]
      cases R[rId]? with
      | none => rfl
      | some _ =>
        dsimp only
        rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 val,
          synthExprTR_sameDefTys hD tvars ΓK ΓR (shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)) 0 cond]
    | _ => rfl

theorem synthTupleList_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (es : List Expr),
      synthTupleList Δ R D2 tvars ΓK ΓR Γ es = synthTupleList Δ R D1 tvars ΓK ΓR Γ es
  | _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, e :: es => by
    unfold synthTupleList
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e,
      synthTupleList_sameDefTys hD tvars ΓK ΓR Γ es]

theorem synthFieldList_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (fs : List (PString × Expr)),
      synthFieldList Δ R D2 tvars ΓK ΓR Γ fs = synthFieldList Δ R D1 tvars ΓK ΓR Γ fs
  | _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, (_, e) :: fs => by
    unfold synthFieldList
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e,
      synthFieldList_sameDefTys hD tvars ΓK ΓR Γ fs]

theorem checkArgList_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (es : List Expr) (ts : List Ty),
      checkArgList Δ R D2 tvars ΓK ΓR Γ es ts = checkArgList Δ R D1 tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [] | _, _, _, _, [], _ :: _ | _, _, _, _, _ :: _, [] => rfl
  | tvars, ΓK, ΓR, Γ, e :: es, _ :: ts => by
    unfold checkArgList
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 e,
      checkArgList_sameDefTys hD tvars ΓK ΓR Γ es ts]

theorem checkTableRows_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (rs : List (List Expr)) (colTys : List Ty),
      checkTableRows Δ R D2 tvars ΓK ΓR Γ rs colTys = checkTableRows Δ R D1 tvars ΓK ΓR Γ rs colTys
  | _, _, _, _, [], _ => rfl
  | tvars, ΓK, ΓR, Γ, r :: rs, colTys => by
    unfold checkTableRows
    rw [checkArgList_sameDefTys hD tvars ΓK ΓR Γ r colTys,
      checkTableRows_sameDefTys hD tvars ΓK ΓR Γ rs colTys]

theorem checkRecBodies_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (k tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty) (ss : List RecSig) (bs : List Expr),
      checkRecBodies Δ R D2 k tvars ΓK ΓR Γ_rec ss bs = checkRecBodies Δ R D1 k tvars ΓK ΓR Γ_rec ss bs
  | _, _, _, _, _, [], [] | _, _, _, _, _, _ :: _, [] | _, _, _, _, _, [], _ :: _ => rfl
  | k, tvars, ΓK, ΓR, Γ_rec, (pbs, ps, _) :: restS, b :: bs => by
    unfold checkRecBodies; dsimp only
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      dsimp only
      rw [synthExprTR_sameDefTys hD tvars' ΓK' ΓR'
        ((ps.map (shiftValTy k)).map (openArrowTy ps.length 0) ++ Γ_rec'.map (shiftValTy ps.length)) 0 b,
        checkRecBodies_sameDefTys hD k tvars ΓK ΓR Γ_rec restS bs]

theorem checkCasesBranches_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
      (adt : AdtDecl) (tyArgs : List Ty) (retTy : Ty) (brs : List (Nat × Expr)),
      checkCasesBranches Δ R D2 tvars ΓK ΓR Γ adt tyArgs retTy brs =
        checkCasesBranches Δ R D1 tvars ΓK ΓR Γ adt tyArgs retTy brs
  | _, _, _, _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, adt, tyArgs, retTy, (vIdx, body) :: rest => by
    unfold checkCasesBranches
    cases adt.variants[vIdx]? with
    | none => rfl
    | some vdecl =>
      dsimp only
      let inst := instantiateVariantFields vdecl tyArgs
      rw [synthExprTR_sameDefTys hD tvars ΓK ΓR
        (inst.map (shiftValTy inst.length) ++ Γ.map (shiftValTy inst.length)) 0 body,
        checkCasesBranches_sameDefTys hD tvars ΓK ΓR Γ adt tyArgs retTy rest]

theorem checkCasesElse_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
      (numVars : Nat) (brs : List (Nat × Expr)) (retTy : Ty) (opt : Option Expr),
      checkCasesElse Δ R D2 tvars ΓK ΓR Γ numVars brs retTy opt =
        checkCasesElse Δ R D1 tvars ΓK ΓR Γ numVars brs retTy opt
  | _, _, _, _, _, _, _, none => rfl
  | tvars, ΓK, ΓR, Γ, _, _, _, some elseE => by
    unfold checkCasesElse
    rw [synthExprTR_sameDefTys hD tvars ΓK ΓR Γ 0 elseE]
end

mutual
theorem VerifiedUpgrade.isVal_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      isVal e2 = isVal e1
  | _, _, _, _, _, _, _, .fold hu => by simp only [isVal]; exact VerifiedUpgrade.isVal_eq hu
  | _, _, _, _, _, .tuple (some _) _, .tuple (some _) _, .tuple hu => by
    simp only [isVal]; exact VerifiedUpgradeList.isValList_eq hu
  | _, _, _, _, _, .tuple none _, .tuple none _, .tuple _ => rfl
  | _, _, _, _, _, .record (some _) _, .record (some _) _, .record hu => by
    simp only [isVal]; exact VerifiedUpgradeFields.isValFields_eq hu
  | _, _, _, _, _, .record none _, .record none _, .record _ => rfl
  | _, _, _, _, _, .rowLit (some _) _, .rowLit (some _) _, .rowLit hu => by
    simp only [isVal]; exact VerifiedUpgradeFields.isValFields_eq hu
  | _, _, _, _, _, .rowLit none _, .rowLit none _, .rowLit _ => rfl
  | _, _, _, _, _, .tableLit (some _) _ _ _, .tableLit (some _) _ _ _, .tableLit hu => by
    simp only [isVal]; exact VerifiedUpgradeRows.isValRows_eq hu
  | _, _, _, _, _, .tableLit none _ _ _, .tableLit none _ _ _, .tableLit _ => rfl
  | _, _, _, _, _, .adtCtor _ _ _ (some _) _, .adtCtor _ _ _ (some _) _, .adtCtor hu => by
    simp only [isVal]; exact VerifiedUpgradeList.isValList_eq hu
  | _, _, _, _, _, .adtCtor _ _ _ none _, .adtCtor _ _ _ none _, .adtCtor _ => rfl
  | _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, .gvar | _, _, _, _, _, _, _, .lit
  | _, _, _, _, _, _, _, .lam _ | _, _, _, _, _, _, _, .recLam _ | _, _, _, _, _, _, _, .letrec _ _
  | _, _, _, _, _, _, _, .methVal _ | _, _, _, _, _, _, _, .tyLam _ | _, _, _, _, _, _, _, .tyApp _
  | _, _, _, _, _, _, _, .keyLam _ | _, _, _, _, _, _, _, .keyApp _ | _, _, _, _, _, _, _, .rowLam _
  | _, _, _, _, _, _, _, .rowApp _ | _, _, _, _, _, _, _, .unfold _ | _, _, _, _, _, _, _, .tupleGet _
  | _, _, _, _, _, _, _, .recExtend _ _ | _, _, _, _, _, _, _, .instFields _
  | _, _, _, _, _, _, _, .getField _ | _, _, _, _, _, _, _, .getFieldDirect _
  | _, _, _, _, _, _, _, .rowLit1 _ _ | _, _, _, _, _, _, _, .rowGet _ _ | _, _, _, _, _, _, _, .rowHas _ _
  | _, _, _, _, _, _, _, .rowColCount _ | _, _, _, _, _, _, _, .rowColNameN _ _
  | _, _, _, _, _, _, _, .tableEmpty1 _ | _, _, _, _, _, _, _, .tableEmptyFromRow _
  | _, _, _, _, _, _, _, .tableLen _ | _, _, _, _, _, _, _, .tableColCount _
  | _, _, _, _, _, _, _, .tableColNameN _ _ | _, _, _, _, _, _, _, .tableRowN _ _
  | _, _, _, _, _, _, _, .tableCell _ _ _ | _, _, _, _, _, _, _, .tableCellIndex _ _ _
  | _, _, _, _, _, _, _, .tableRow _ _ | _, _, _, _, _, _, _, .tableEmpty _
  | _, _, _, _, _, _, _, .tableAddRow _ _ | _, _, _, _, _, _, _, .tableStack _ _
  | _, _, _, _, _, _, _, .tableHConcat _ _ | _, _, _, _, _, _, _, .tableReplaceCol _ _ _
  | _, _, _, _, _, _, _, .tableDrop _ _ | _, _, _, _, _, _, _, .tableRename _ _ _
  | _, _, _, _, _, _, _, .tableSelect _ _ | _, _, _, _, _, _, _, .allocRef _
  | _, _, _, _, _, _, _, .allocUninit | _, _, _, _, _, _, _, .deref _ | _, _, _, _, _, _, _, .setRef _ _
  | _, _, _, _, _, _, _, .rawArrayLit _ | _, _, _, _, _, _, _, .rawArrayOf _ _
  | _, _, _, _, _, _, _, .rawArrayGet _ _ | _, _, _, _, _, _, _, .rawArraySet _ _ _
  | _, _, _, _, _, _, _, .rawArrayLen _ | _, _, _, _, _, _, _, .cases_ _ _ _
  | _, _, _, _, _, _, _, .isAdt _ | _, _, _, _, _, _, _, .isVariant _ | _, _, _, _, _, _, _, .asTag _ _
  | _, _, _, _, _, _, _, .app _ _ | _, _, _, _, _, _, _, .primApp _ | _, _, _, _, _, _, _, .eqStep _
  | _, _, _, _, _, _, _, .let_ _ _ | _, _, _, _, _, _, _, .if_ _ _ _ | _, _, _, _, _, _, _, .seq _ _
  | _, _, _, _, _, _, _, .sub _ | _, _, _, _, _, _, _, .tryCatch _ _ | _, _, _, _, _, _, _, .raise _
  | _, _, _, _, _, _, _, .unverifiedCast _ | _, _, _, _, _, _, _, .elideCast _ _ _ _ => rfl

theorem VerifiedUpgradeList.isValList_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es1 es2 : List Expr},
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      isValList es2 = isValList es1
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons h hs => by
    simp [isValList, VerifiedUpgrade.isVal_eq h, VerifiedUpgradeList.isValList_eq hs]

theorem VerifiedUpgradeFields.isValFields_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {fs1 fs2 : List (PString × Expr)},
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      isValFields fs2 = isValFields fs1
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons h hs => by
    simp [isValFields, VerifiedUpgrade.isVal_eq h, VerifiedUpgradeFields.isValFields_eq hs]

theorem VerifiedUpgradeRows.isValRows_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {rs1 rs2 : List (List Expr)},
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts rs1 rs2 →
      isValRows rs2 = isValRows rs1
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons h hs => by
    simp [isValRows, VerifiedUpgradeList.isValList_eq h, VerifiedUpgradeRows.isValRows_eq hs]
end

theorem VerifiedUpgrade.isMethFnLam_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      isMethFnLam e2 = isMethFnLam e1
  | _, _, _, _, _, _, _, .tyLam hu | _, _, _, _, _, _, _, .tyApp hu
  | _, _, _, _, _, _, _, .keyLam hu | _, _, _, _, _, _, _, .keyApp hu
  | _, _, _, _, _, _, _, .rowLam hu | _, _, _, _, _, _, _, .rowApp hu
  | _, _, _, _, _, _, _, .fold hu | _, _, _, _, _, _, _, .unfold hu
  | _, _, _, _, _, _, _, .instFields hu | _, _, _, _, _, _, _, .sub hu => by
    simp only [isMethFnLam]; exact VerifiedUpgrade.isMethFnLam_eq hu
  | _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, .gvar | _, _, _, _, _, _, _, .lit
  | _, _, _, _, _, _, _, .lam _ | _, _, _, _, _, _, _, .recLam _ | _, _, _, _, _, _, _, .letrec _ _
  | _, _, _, _, _, _, _, .methVal _ | _, _, _, _, _, _, _, .tuple _ | _, _, _, _, _, _, _, .tupleGet _
  | _, _, _, _, _, _, _, .record _ | _, _, _, _, _, _, _, .recExtend _ _
  | _, _, _, _, _, _, _, .getField _ | _, _, _, _, _, _, _, .getFieldDirect _
  | _, _, _, _, _, _, _, .rowLit _ | _, _, _, _, _, _, _, .rowLit1 _ _
  | _, _, _, _, _, _, _, .rowGet _ _ | _, _, _, _, _, _, _, .rowHas _ _
  | _, _, _, _, _, _, _, .rowColCount _ | _, _, _, _, _, _, _, .rowColNameN _ _
  | _, _, _, _, _, _, _, .tableLit _ | _, _, _, _, _, _, _, .tableEmpty1 _
  | _, _, _, _, _, _, _, .tableEmptyFromRow _ | _, _, _, _, _, _, _, .tableLen _
  | _, _, _, _, _, _, _, .tableColCount _ | _, _, _, _, _, _, _, .tableColNameN _ _
  | _, _, _, _, _, _, _, .tableRowN _ _ | _, _, _, _, _, _, _, .tableCell _ _ _
  | _, _, _, _, _, _, _, .tableCellIndex _ _ _ | _, _, _, _, _, _, _, .tableRow _ _
  | _, _, _, _, _, _, _, .tableEmpty _ | _, _, _, _, _, _, _, .tableAddRow _ _
  | _, _, _, _, _, _, _, .tableStack _ _ | _, _, _, _, _, _, _, .tableHConcat _ _
  | _, _, _, _, _, _, _, .tableReplaceCol _ _ _ | _, _, _, _, _, _, _, .tableDrop _ _
  | _, _, _, _, _, _, _, .tableRename _ _ _ | _, _, _, _, _, _, _, .tableSelect _ _
  | _, _, _, _, _, _, _, .allocRef _ | _, _, _, _, _, _, _, .allocUninit
  | _, _, _, _, _, _, _, .deref _ | _, _, _, _, _, _, _, .setRef _ _
  | _, _, _, _, _, _, _, .rawArrayLit _ | _, _, _, _, _, _, _, .rawArrayOf _ _
  | _, _, _, _, _, _, _, .rawArrayGet _ _ | _, _, _, _, _, _, _, .rawArraySet _ _ _
  | _, _, _, _, _, _, _, .rawArrayLen _ | _, _, _, _, _, _, _, .adtCtor _
  | _, _, _, _, _, _, _, .cases_ _ _ _ | _, _, _, _, _, _, _, .isAdt _
  | _, _, _, _, _, _, _, .isVariant _ | _, _, _, _, _, _, _, .asTag _ _
  | _, _, _, _, _, _, _, .app _ _ | _, _, _, _, _, _, _, .primApp _ | _, _, _, _, _, _, _, .eqStep _
  | _, _, _, _, _, _, _, .let_ _ _ | _, _, _, _, _, _, _, .if_ _ _ _ | _, _, _, _, _, _, _, .seq _ _
  | _, _, _, _, _, _, _, .tryCatch _ _ | _, _, _, _, _, _, _, .raise _
  | _, _, _, _, _, _, _, .unverifiedCast _ | _, _, _, _, _, _, _, .elideCast _ _ _ _ => rfl

theorem VerifiedUpgrade.isPolySafe_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      isPolySafe e2 = isPolySafe e1
  | _, _, _, _, _, _, _, .tyLam hu | _, _, _, _, _, _, _, .keyLam hu
  | _, _, _, _, _, _, _, .rowLam hu | _, _, _, _, _, _, _, .fold hu
  | _, _, _, _, _, _, _, .sub hu => by
    simp only [isPolySafe]; exact VerifiedUpgrade.isPolySafe_eq hu
  | _, _, _, _, _, .adtCtor _ _ _ (some _) _, .adtCtor _ _ _ (some _) _, .adtCtor hu => by
    cases hu <;> rfl
  | _, _, _, _, _, .adtCtor _ _ _ none _, .adtCtor _ _ _ none _, .adtCtor _ => rfl
  | _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, .gvar | _, _, _, _, _, _, _, .lit
  | _, _, _, _, _, _, _, .lam _ | _, _, _, _, _, _, _, .recLam _ | _, _, _, _, _, _, _, .letrec _ _
  | _, _, _, _, _, _, _, .methVal _ | _, _, _, _, _, _, _, .tyApp _ | _, _, _, _, _, _, _, .keyApp _
  | _, _, _, _, _, _, _, .rowApp _ | _, _, _, _, _, _, _, .unfold _ | _, _, _, _, _, _, _, .tuple _
  | _, _, _, _, _, _, _, .tupleGet _ | _, _, _, _, _, _, _, .record _ | _, _, _, _, _, _, _, .recExtend _ _
  | _, _, _, _, _, _, _, .instFields _ | _, _, _, _, _, _, _, .getField _
  | _, _, _, _, _, _, _, .getFieldDirect _ | _, _, _, _, _, _, _, .rowLit _
  | _, _, _, _, _, _, _, .rowLit1 _ _ | _, _, _, _, _, _, _, .rowGet _ _ | _, _, _, _, _, _, _, .rowHas _ _
  | _, _, _, _, _, _, _, .rowColCount _ | _, _, _, _, _, _, _, .rowColNameN _ _
  | _, _, _, _, _, _, _, .tableLit _ | _, _, _, _, _, _, _, .tableEmpty1 _
  | _, _, _, _, _, _, _, .tableEmptyFromRow _ | _, _, _, _, _, _, _, .tableLen _
  | _, _, _, _, _, _, _, .tableColCount _ | _, _, _, _, _, _, _, .tableColNameN _ _
  | _, _, _, _, _, _, _, .tableRowN _ _ | _, _, _, _, _, _, _, .tableCell _ _ _
  | _, _, _, _, _, _, _, .tableCellIndex _ _ _ | _, _, _, _, _, _, _, .tableRow _ _
  | _, _, _, _, _, _, _, .tableEmpty _ | _, _, _, _, _, _, _, .tableAddRow _ _
  | _, _, _, _, _, _, _, .tableStack _ _ | _, _, _, _, _, _, _, .tableHConcat _ _
  | _, _, _, _, _, _, _, .tableReplaceCol _ _ _ | _, _, _, _, _, _, _, .tableDrop _ _
  | _, _, _, _, _, _, _, .tableRename _ _ _ | _, _, _, _, _, _, _, .tableSelect _ _
  | _, _, _, _, _, _, _, .allocRef _ | _, _, _, _, _, _, _, .allocUninit
  | _, _, _, _, _, _, _, .deref _ | _, _, _, _, _, _, _, .setRef _ _
  | _, _, _, _, _, _, _, .rawArrayLit _ | _, _, _, _, _, _, _, .rawArrayOf _ _
  | _, _, _, _, _, _, _, .rawArrayGet _ _ | _, _, _, _, _, _, _, .rawArraySet _ _ _
  | _, _, _, _, _, _, _, .rawArrayLen _ | _, _, _, _, _, _, _, .cases_ _ _ _
  | _, _, _, _, _, _, _, .isAdt _ | _, _, _, _, _, _, _, .isVariant _ | _, _, _, _, _, _, _, .asTag _ _
  | _, _, _, _, _, _, _, .app _ _ | _, _, _, _, _, _, _, .primApp _ | _, _, _, _, _, _, _, .eqStep _
  | _, _, _, _, _, _, _, .let_ _ _ | _, _, _, _, _, _, _, .if_ _ _ _ | _, _, _, _, _, _, _, .seq _ _
  | _, _, _, _, _, _, _, .tryCatch _ _ | _, _, _, _, _, _, _, .raise _
  | _, _, _, _, _, _, _, .unverifiedCast _ | _, _, _, _, _, _, _, .elideCast _ _ _ _ => rfl

theorem VerifiedUpgrade.extractArgValIdx_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      extractArgValIdx e2 = extractArgValIdx e1
  | _, _, _, _, _, _, _, .sub hu | _, _, _, _, _, _, _, .tyApp hu
  | _, _, _, _, _, _, _, .keyApp hu | _, _, _, _, _, _, _, .rowApp hu => by
    unfold extractArgValIdx; dsimp only [peelValArgExpr]
    exact VerifiedUpgrade.extractArgValIdx_eq hu
  | _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, .gvar | _, _, _, _, _, _, _, .lit
  | _, _, _, _, _, _, _, .lam _ | _, _, _, _, _, _, _, .recLam _ | _, _, _, _, _, _, _, .letrec _ _
  | _, _, _, _, _, _, _, .methVal _ | _, _, _, _, _, _, _, .tyLam _ | _, _, _, _, _, _, _, .keyLam _
  | _, _, _, _, _, _, _, .rowLam _ | _, _, _, _, _, _, _, .fold _ | _, _, _, _, _, _, _, .unfold _
  | _, _, _, _, _, _, _, .tuple _ | _, _, _, _, _, _, _, .tupleGet _
  | _, _, _, _, _, _, _, .record _ | _, _, _, _, _, _, _, .recExtend _ _
  | _, _, _, _, _, _, _, .instFields _ | _, _, _, _, _, _, _, .getField _
  | _, _, _, _, _, _, _, .getFieldDirect _ | _, _, _, _, _, _, _, .rowLit _
  | _, _, _, _, _, _, _, .rowLit1 _ _ | _, _, _, _, _, _, _, .rowGet _ _ | _, _, _, _, _, _, _, .rowHas _ _
  | _, _, _, _, _, _, _, .rowColCount _ | _, _, _, _, _, _, _, .rowColNameN _ _
  | _, _, _, _, _, _, _, .tableLit _ | _, _, _, _, _, _, _, .tableEmpty1 _
  | _, _, _, _, _, _, _, .tableEmptyFromRow _ | _, _, _, _, _, _, _, .tableLen _
  | _, _, _, _, _, _, _, .tableColCount _ | _, _, _, _, _, _, _, .tableColNameN _ _
  | _, _, _, _, _, _, _, .tableRowN _ _ | _, _, _, _, _, _, _, .tableCell _ _ _
  | _, _, _, _, _, _, _, .tableCellIndex _ _ _ | _, _, _, _, _, _, _, .tableRow _ _
  | _, _, _, _, _, _, _, .tableEmpty _ | _, _, _, _, _, _, _, .tableAddRow _ _
  | _, _, _, _, _, _, _, .tableStack _ _ | _, _, _, _, _, _, _, .tableHConcat _ _
  | _, _, _, _, _, _, _, .tableReplaceCol _ _ _ | _, _, _, _, _, _, _, .tableDrop _ _
  | _, _, _, _, _, _, _, .tableRename _ _ _ | _, _, _, _, _, _, _, .tableSelect _ _
  | _, _, _, _, _, _, _, .allocRef _ | _, _, _, _, _, _, _, .allocUninit
  | _, _, _, _, _, _, _, .deref _ | _, _, _, _, _, _, _, .setRef _ _
  | _, _, _, _, _, _, _, .rawArrayLit _ | _, _, _, _, _, _, _, .rawArrayOf _ _
  | _, _, _, _, _, _, _, .rawArrayGet _ _ | _, _, _, _, _, _, _, .rawArraySet _ _ _
  | _, _, _, _, _, _, _, .rawArrayLen _ | _, _, _, _, _, _, _, .adtCtor _
  | _, _, _, _, _, _, _, .cases_ _ _ _ | _, _, _, _, _, _, _, .isAdt _
  | _, _, _, _, _, _, _, .isVariant _ | _, _, _, _, _, _, _, .asTag _ _
  | _, _, _, _, _, _, _, .app _ _ | _, _, _, _, _, _, _, .primApp _ | _, _, _, _, _, _, _, .eqStep _
  | _, _, _, _, _, _, _, .let_ _ _ | _, _, _, _, _, _, _, .if_ _ _ _ | _, _, _, _, _, _, _, .seq _ _
  | _, _, _, _, _, _, _, .tryCatch _ _ | _, _, _, _, _, _, _, .raise _
  | _, _, _, _, _, _, _, .unverifiedCast _ | _, _, _, _, _, _, _, .elideCast _ _ _ _ => rfl

theorem VerifiedUpgradeList.map_extractArgValIdx_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es1 es2 : List Expr},
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      es2.map extractArgValIdx = es1.map extractArgValIdx
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons h hs => by
    simp [VerifiedUpgrade.extractArgValIdx_eq h, VerifiedUpgradeList.map_extractArgValIdx_eq hs]

theorem VerifiedUpgradeList.length_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es1 es2 : List Expr},
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      es2.length = es1.length
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons _ hs => congrArg (· + 1) (VerifiedUpgradeList.length_eq hs)

theorem VerifiedUpgradeList.isEmpty_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es1 es2 : List Expr}
    (h : VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2) :
    es2.isEmpty = es1.isEmpty := by
  cases h <;> rfl

theorem VerifiedUpgradeFields.map_fst_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {fs1 fs2 : List (PString × Expr)},
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      fs2.map Prod.fst = fs1.map Prod.fst
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons _ hs => congrArg (_ :: ·) (VerifiedUpgradeFields.map_fst_eq hs)

theorem VerifiedUpgradeBranches.any_fst_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {adtId : Nat} {tyArgs : List Ty} {scrut1 : Expr} (p : Nat → Bool) :
    ∀ {brs1 brs2 : List (Nat × Expr)},
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2 →
      brs2.any (fun (vIdx, _) => p vIdx) = brs1.any (fun (vIdx, _) => p vIdx)
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg (_ || ·) (VerifiedUpgradeBranches.any_fst_eq p hs)

theorem VerifiedUpgradeBranches.branchesCoverAll_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {adtId : Nat} {tyArgs : List Ty} {scrut1 : Expr} {brs1 brs2 : List (Nat × Expr)}
    (numVars : Nat)
    (h : VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2) :
    branchesCoverAll numVars brs2 = branchesCoverAll numVars brs1 := by
  unfold branchesCoverAll
  exact congrArg (List.all (List.range numVars)) (funext fun i =>
    VerifiedUpgradeBranches.any_fst_eq (· == i) h)

theorem VerifiedUpgradeBodies.length_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {facts : List LocalFact}
      {sig : List RecSig} {bs1 bs2 : List Expr},
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts sig bs1 bs2 →
      bs2.length = bs1.length
  | _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, _, _, .cons _ hs => congrArg (· + 1) (VerifiedUpgradeBodies.length_eq hs)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
mutual
theorem VerifiedUpgrade.checkInputAllocsWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      checkInputAllocsWith allow1 Δ_c e1 = true →
      checkInputAllocsWith true Δ_c e2 = true
  | _, _, _, _, _, _, _, .bvar, _ | _, _, _, _, _, _, _, .gvar, _
  | _, _, _, _, _, _, _, .lit, _ | _, _, _, _, _, _, _, .allocUninit, _ => rfl
  | _, _, _, _, _, _, _, .lam hu, h | _, _, _, _, _, _, _, .methVal hu, h
  | _, _, _, _, _, _, _, .tyLam hu, h | _, _, _, _, _, _, _, .tyApp hu, h
  | _, _, _, _, _, _, _, .keyLam hu, h | _, _, _, _, _, _, _, .keyApp hu, h
  | _, _, _, _, _, _, _, .rowLam hu, h | _, _, _, _, _, _, _, .rowApp hu, h
  | _, _, _, _, _, _, _, .fold hu, h | _, _, _, _, _, _, _, .unfold hu, h
  | _, _, _, _, _, _, _, .tupleGet hu, h | _, _, _, _, _, _, _, .instFields hu, h
  | _, _, _, _, _, _, _, .getField hu, h | _, _, _, _, _, _, _, .getFieldDirect hu, h
  | _, _, _, _, _, _, _, .rowColCount hu, h | _, _, _, _, _, _, _, .tableEmpty1 hu, h
  | _, _, _, _, _, _, _, .tableEmptyFromRow hu, h | _, _, _, _, _, _, _, .tableLen hu, h
  | _, _, _, _, _, _, _, .tableColCount hu, h | _, _, _, _, _, _, _, .tableEmpty hu, h
  | _, _, _, _, _, _, _, .allocRef hu, h | _, _, _, _, _, _, _, .deref hu, h
  | _, _, _, _, _, _, _, .rawArrayLen hu, h | _, _, _, _, _, _, _, .isAdt hu, h
  | _, _, _, _, _, _, _, .isVariant hu, h | _, _, _, _, _, _, _, .sub hu, h
  | _, _, _, _, _, _, _, .raise hu, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact VerifiedUpgrade.checkInputAllocsWith_true hu h
  | _, _, _, _, _, _, _, .recLam hu, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact VerifiedUpgradeBodies.checkInputAllocsListWith_true hu h
  | _, _, _, _, _, _, _, .letrec hu1 hu2, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgradeBodies.checkInputAllocsListWith_true hu1 h.1,
      VerifiedUpgrade.checkInputAllocsWith_true hu2 h.2⟩
  | _, _, _, _, _, _, _, .tuple (alloc := optId) hu, h => by
    cases optId with
    | none =>
      simp only [checkInputAllocsWith] at h ⊢
      exact VerifiedUpgradeList.checkInputAllocsListWith_true hu h
    | some _ => simp [checkInputAllocsWith] at h
  | _, _, _, _, _, _, _, .rawArrayLit hu, h | _, _, _, _, _, _, _, .primApp hu, h
  | _, _, _, _, _, _, _, .eqStep hu, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact VerifiedUpgradeList.checkInputAllocsListWith_true hu h
  | _, _, _, _, _, _, _, .adtCtor (alloc := optId) hu, h => by
    cases optId with
    | none =>
      simp only [checkInputAllocsWith] at h ⊢
      exact VerifiedUpgradeList.checkInputAllocsListWith_true hu h
    | some _ =>
      simp only [checkInputAllocsWith] at h ⊢
      rw [VerifiedUpgradeList.isEmpty_eq hu]
      exact h
  | _, _, _, _, _, _, _, .record (alloc := optId) hu, h
  | _, _, _, _, _, _, _, .rowLit (alloc := optId) hu, h => by
    cases optId with
    | none =>
      simp only [checkInputAllocsWith] at h ⊢
      exact VerifiedUpgradeFields.checkInputAllocsFieldsWith_true hu h
    | some _ => simp [checkInputAllocsWith] at h
  | _, _, _, _, _, _, _, .recExtend hu1 hu2, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu1 h.1,
      VerifiedUpgradeFields.checkInputAllocsFieldsWith_true hu2 h.2⟩
  | _, _, _, _, _, _, _, .tableLit (alloc := optId) hu, h => by
    cases optId with
    | none =>
      simp only [checkInputAllocsWith] at h ⊢
      exact VerifiedUpgradeRows.checkInputAllocsRowsWith_true hu h
    | some _ => simp [checkInputAllocsWith] at h
  | _, _, _, _, _, _, _, .rowLit1 hu1 hu2, h | _, _, _, _, _, _, _, .rowGet hu1 hu2, h
  | _, _, _, _, _, _, _, .rowHas hu1 hu2, h | _, _, _, _, _, _, _, .rowColNameN hu1 hu2, h
  | _, _, _, _, _, _, _, .tableColNameN hu1 hu2, h | _, _, _, _, _, _, _, .tableRowN hu1 hu2, h
  | _, _, _, _, _, _, _, .tableAddRow hu1 hu2, h | _, _, _, _, _, _, _, .tableStack hu1 hu2, h
  | _, _, _, _, _, _, _, .tableHConcat hu1 hu2, h | _, _, _, _, _, _, _, .tableDrop hu1 hu2, h
  | _, _, _, _, _, _, _, .setRef hu1 hu2, h | _, _, _, _, _, _, _, .rawArrayOf hu1 hu2, h
  | _, _, _, _, _, _, _, .rawArrayGet hu1 hu2, h | _, _, _, _, _, _, _, .asTag hu1 hu2, h
  | _, _, _, _, _, _, _, .let_ hu1 hu2, h | _, _, _, _, _, _, _, .seq hu1 hu2, h
  | _, _, _, _, _, _, _, .tryCatch hu1 hu2, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu1 h.1,
      VerifiedUpgrade.checkInputAllocsWith_true hu2 h.2⟩
  | _, _, _, _, _, _, _, .tableCell hu1 hu2 hu3, h | _, _, _, _, _, _, _, .tableCellIndex hu1 hu2 hu3, h
  | _, _, _, _, _, _, _, .tableReplaceCol hu1 hu2 hu3, h | _, _, _, _, _, _, _, .tableRename hu1 hu2 hu3, h
  | _, _, _, _, _, _, _, .rawArraySet hu1 hu2 hu3, h | _, _, _, _, _, _, _, .if_ hu1 hu2 hu3, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨VerifiedUpgrade.checkInputAllocsWith_true hu1 h.1.1,
      VerifiedUpgrade.checkInputAllocsWith_true hu2 h.1.2⟩,
      VerifiedUpgrade.checkInputAllocsWith_true hu3 h.2⟩
  | _, _, _, _, _, _, _, .tableRow hu1 hu2, h | _, _, _, _, _, _, _, .tableSelect hu1 hu2, h
  | _, _, _, _, _, _, _, .app hu1 hu2, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu1 h.1,
      VerifiedUpgradeList.checkInputAllocsListWith_true hu2 h.2⟩
  | _, _, _, _, _, _, _, .cases_ hu1 hu2 hu3, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨VerifiedUpgrade.checkInputAllocsWith_true hu1 h.1.1,
      VerifiedUpgradeBranches.checkInputAllocsBranchesWith_true hu2 h.1.2⟩,
      VerifiedUpgradeOpt.checkInputAllocsOptWith_true hu3 h.2⟩
  | _, _, _, _, _, _, _, .unverifiedCast hu, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu h.1, checkInputAllocsWith_allow_true h.2⟩
  | _, _, _, _, _, _, _, .elideCast _ _ _ hu, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨trivial, VerifiedUpgrade.checkInputAllocsWith_true hu h.1⟩,
      checkInputAllocsWith_allow_true h.2⟩
termination_by _ _ _ _ _ e1 _ _ _ => sizeOf e1

theorem VerifiedUpgradeList.checkInputAllocsListWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {es1 es2 : List Expr},
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      checkInputAllocsListWith allow1 Δ_c es1 = true →
      checkInputAllocsListWith true Δ_c es2 = true
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, .cons hu hus, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu h.1,
      VerifiedUpgradeList.checkInputAllocsListWith_true hus h.2⟩
termination_by _ _ _ _ _ es1 _ _ _ => sizeOf es1

theorem VerifiedUpgradeFields.checkInputAllocsFieldsWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {fs1 fs2 : List (PString × Expr)},
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      checkInputAllocsFieldsWith allow1 Δ_c fs1 = true →
      checkInputAllocsFieldsWith true Δ_c fs2 = true
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, .cons hu hus, h => by
    simp only [checkInputAllocsFieldsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu h.1,
      VerifiedUpgradeFields.checkInputAllocsFieldsWith_true hus h.2⟩
termination_by _ _ _ _ _ fs1 _ _ _ => sizeOf fs1

theorem VerifiedUpgradeRows.checkInputAllocsRowsWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {rs1 rs2 : List (List Expr)},
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts rs1 rs2 →
      checkInputAllocsRowsWith allow1 Δ_c rs1 = true →
      checkInputAllocsRowsWith true Δ_c rs2 = true
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, .cons hu hus, h => by
    simp only [checkInputAllocsRowsWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgradeList.checkInputAllocsListWith_true hu h.1,
      VerifiedUpgradeRows.checkInputAllocsRowsWith_true hus h.2⟩
termination_by _ _ _ _ _ rs1 _ _ _ => sizeOf rs1

theorem VerifiedUpgradeBranches.checkInputAllocsBranchesWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {adtId : Nat} {tyArgs : List Ty} {scrut1 : Expr} {brs1 brs2 : List (Nat × Expr)},
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2 →
      checkInputAllocsBranchesWith allow1 Δ_c brs1 = true →
      checkInputAllocsBranchesWith true Δ_c brs2 = true
  | _, _, _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, .cons hu hus, h => by
    simp only [checkInputAllocsBranchesWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu h.1,
      VerifiedUpgradeBranches.checkInputAllocsBranchesWith_true hus h.2⟩
termination_by _ _ _ _ _ _ _ _ brs1 _ _ _ => sizeOf brs1

theorem VerifiedUpgradeOpt.checkInputAllocsOptWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {opt1 opt2 : Option Expr},
      VerifiedUpgradeOpt Δ R D canonDefs tvars ΓK ΓR Γ facts opt1 opt2 →
      checkInputAllocsOptWith allow1 Δ_c opt1 = true →
      checkInputAllocsOptWith true Δ_c opt2 = true
  | _, _, _, _, _, _, _, .none, _ => rfl
  | _, _, _, _, _, _, _, .some hu, h => by
    simp only [checkInputAllocsOptWith] at h ⊢
    exact VerifiedUpgrade.checkInputAllocsWith_true hu h
termination_by _ _ _ _ _ opt1 _ _ _ => sizeOf opt1

theorem VerifiedUpgradeBodies.checkInputAllocsListWith_true {allow1 : Bool} {Δ_c Δ : Adts} {R : Refines}
    {D : Defs} {canonDefs : DynDefs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {facts : List LocalFact}
      {sig : List RecSig} {bs1 bs2 : List Expr},
      VerifiedUpgradeBodies Δ R D canonDefs k tvars ΓK ΓR Γ_rec facts sig bs1 bs2 →
      checkInputAllocsListWith allow1 Δ_c bs1 = true →
      checkInputAllocsListWith true Δ_c bs2 = true
  | _, _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, _, _, _, _, .cons hu hus, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at h ⊢
    exact ⟨VerifiedUpgrade.checkInputAllocsWith_true hu h.1,
      VerifiedUpgradeBodies.checkInputAllocsListWith_true hus h.2⟩
termination_by _ _ _ _ _ _ _ bs1 _ _ _ => sizeOf bs1
end

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
mutual
theorem VerifiedUpgrade.synthExprTR_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      (letExit : Nat) {e1 e2 : Expr},
      VerifiedUpgrade Δ R D0 canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      synthExprTR Δ' R' D2 tvars ΓK ΓR Γ letExit e2 = synthExprTR Δ' R' D1 tvars ΓK ΓR Γ letExit e1
  | _, _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, _, .lit
  | _, _, _, _, _, _, _, _, .allocUninit => synthExprTR_sameDefTys hD _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, .gvar => synthExprTR_sameDefTys hD _ _ _ _ _ _
  | _, _, _, _, _, letExit, _, _, .let_ hu1 hu2 => by
    unfold synthExprTR; dsimp only
    rw [wfRefineTy_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD (letExit + 1) hu2]
  | _, _, _, _, _, letExit, _, _, .seq hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD letExit hu2]
  | _, _, _, _, _, _, _, _, .lam hu => by
    unfold synthExprTR; dsimp only
    rw [wfRefineTyList_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | tvars, ΓK, ΓR, Γ, _, _, _, _, .recLam (sig := sig) (idx := idx) (pArgs := pArgs) hu => by
    unfold synthExprTR; dsimp only
    rw [VerifiedUpgradeBodies.length_eq hu, wfRefineSig_sameDefTys hD, wfRefinePolyArgs_sameDefTys hD]
    congr 1; congr 1
    cases sig[idx]? with
    | none => rfl
    | some triple =>
      rcases triple with ⟨pbs, ps, rt⟩
      dsimp only
      cases applyPolyArgs Δ' tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
      | none => rfl
      | some _ =>
        dsimp only
        rw [VerifiedUpgradeBodies.checkRecBodies_eq R' hΔ hD hu]
  | _, _, _, _, _, _, _, _, .letrec hu1 hu2 => by
    unfold synthExprTR; dsimp only
    rw [VerifiedUpgradeBodies.length_eq hu1, wfRefineSig_sameDefTys hD,
      VerifiedUpgradeBodies.checkRecBodies_eq R' hΔ hD hu1,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu2]
  | _, _, _, _, _, _, _, _, .methVal hu => by
    unfold synthExprTR; dsimp only
    rw [wfRefineTy_sameDefTys hD, VerifiedUpgrade.isMethFnLam_eq hu,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .tyLam hu => by
    unfold synthExprTR
    rw [VerifiedUpgrade.isPolySafe_eq hu, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .tyApp hu => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .keyLam hu => by
    unfold synthExprTR
    rw [VerifiedUpgrade.isPolySafe_eq hu, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .keyApp hu => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .rowLam hu => by
    unfold synthExprTR
    rw [VerifiedUpgrade.isPolySafe_eq hu, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .rowApp hu => by
    unfold synthExprTR
    rw [wfRefineSchema_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .fold (muTy := muTy) hu => by
    unfold synthExprTR
    cases muTy <;> simp [wfRefineTy_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .unfold hu | _, _, _, _, _, _, _, _, .tupleGet hu
  | _, _, _, _, _, _, _, _, .getField hu | _, _, _, _, _, _, _, _, .getFieldDirect hu
  | _, _, _, _, _, _, _, _, .rowColCount hu | _, _, _, _, _, _, _, _, .tableEmptyFromRow hu
  | _, _, _, _, _, _, _, _, .tableLen hu | _, _, _, _, _, _, _, _, .tableColCount hu
  | _, _, _, _, _, _, _, _, .tableEmpty hu | _, _, _, _, _, _, _, _, .deref hu
  | _, _, _, _, _, _, _, _, .rawArrayLen hu | _, _, _, _, _, _, _, _, .isAdt hu
  | _, _, _, _, _, _, _, _, .isVariant hu | _, _, _, _, _, _, _, _, .raise hu => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .tuple hu => by
    unfold synthExprTR
    rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).1]
  | _, _, _, _, _, _, _, _, .record hu | _, _, _, _, _, _, _, _, .rowLit hu => by
    unfold synthExprTR
    rw [VerifiedUpgradeFields.map_fst_eq hu, VerifiedUpgradeFields.synthFieldList_eq R' hΔ hD hu]
  | _, _, _, _, _, _, _, _, .recExtend hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgradeFields.map_fst_eq hu2,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgradeFields.synthFieldList_eq R' hΔ hD hu2]
  | _, _, _, _, _, _, _, _, .instFields hu => by
    unfold synthExprTR
    rw [wfRefineFieldInsts_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .rowLit1 hu1 hu2 | _, _, _, _, _, _, _, _, .rowGet hu1 hu2
  | _, _, _, _, _, _, _, _, .rowHas hu1 hu2 | _, _, _, _, _, _, _, _, .rowColNameN hu1 hu2
  | _, _, _, _, _, _, _, _, .tableColNameN hu1 hu2 | _, _, _, _, _, _, _, _, .tableRowN hu1 hu2
  | _, _, _, _, _, _, _, _, .tableAddRow hu1 hu2 | _, _, _, _, _, _, _, _, .tableStack hu1 hu2
  | _, _, _, _, _, _, _, _, .tableHConcat hu1 hu2 | _, _, _, _, _, _, _, _, .tableDrop hu1 hu2
  | _, _, _, _, _, _, _, _, .setRef hu1 hu2 | _, _, _, _, _, _, _, _, .rawArrayGet hu1 hu2
  | _, _, _, _, _, _, _, _, .asTag hu1 hu2 | _, _, _, _, _, _, _, _, .tryCatch hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu2]
  | _, _, _, _, _, _, _, _, .tableLit (hintTys := hintTys) hu => by
    unfold synthExprTR
    rw [wfRefineTyList_sameDefTys hD, VerifiedUpgradeRows.checkTableRows_eq R' hΔ hD hintTys hu]
  | _, _, _, _, _, _, _, _, .tableEmpty1 hu | _, _, _, _, _, _, _, _, .allocRef hu
  | _, _, _, _, _, _, _, _, .sub hu => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
  | _, _, _, _, _, _, _, _, .tableCell hu1 hu2 hu3 | _, _, _, _, _, _, _, _, .tableCellIndex hu1 hu2 hu3
  | _, _, _, _, _, _, _, _, .tableReplaceCol hu1 hu2 hu3 | _, _, _, _, _, _, _, _, .tableRename hu1 hu2 hu3
  | _, _, _, _, _, _, _, _, .rawArraySet hu1 hu2 hu3 | _, _, _, _, _, _, _, _, .if_ hu1 hu2 hu3 => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu2,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu3]
  | tvars, ΓK, ΓR, Γ, _, _, _, _, .tableRow (t1 := t1) hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1]
    congr 1
    cases synthExprTR Δ' R' D1 tvars ΓK ΓR Γ 0 t1 with
    | error _ => rfl
    | ok tblTy0 =>
      dsimp only [Bind.bind, Except.bind]
      cases unfoldRefineHead tblTy0 with
      | table s =>
        cases s with
        | mk es tl ord =>
          cases tl <;> cases ord <;> try rfl
          dsimp only
          rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu2).2 (es.map Prod.snd)]
      | _ => rfl
  | _, _, _, _, _, _, _, _, .tableSelect hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgradeList.isEmpty_eq hu2,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      (VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu2).1]
  | _, _, _, _, _, _, _, _, .rawArrayLit (elemTy := elemTy) hu => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD, VerifiedUpgradeList.length_eq hu,
      (VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).2 (List.replicate _ elemTy)]
  | _, _, _, _, _, _, _, _, .rawArrayOf hu1 hu2 => by
    unfold synthExprTR
    rw [wfRefineTy_sameDefTys hD,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu2]
  | _, _, _, _, _, _, _, _, .adtCtor (adtId := adtId) (varIdx := varIdx) (tyArgs := tyArgs) hu => by
    unfold synthExprTR
    cases Δ'[adtId]? with
    | none => rfl
    | some adt =>
      dsimp only
      cases adt.variants[varIdx]? with
      | none => rfl
      | some vdecl =>
        dsimp only
        rw [wfRefineTyList_sameDefTys hD, wfRefineTyVars_sameDefTys hD,
          (VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).2 (instantiateVariantFields vdecl tyArgs)]
  | _, _, _, _, _, _, _, _, .cases_ (adtId := adtId) (tyArgs := tyArgs) (retTy := retTy) hu1 hu2 hu3 => by
    unfold synthExprTR
    cases hadt' : Δ'[adtId]? with
    | none => rfl
    | some adt =>
      dsimp only
      have hadt : Δ[adtId]? = some adt := by
        obtain ⟨Δ_tail, hEq⟩ := hΔ
        rw [← hEq]
        exact getElem?_append_of_some hadt'
      rw [wfRefineTyList_sameDefTys hD, wfRefineTy_sameDefTys hD, wfRefineTyVars_sameDefTys hD,
        VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
        VerifiedUpgradeBranches.checkCasesBranches_eq R' hΔ hD hadt retTy hu2,
        VerifiedUpgradeOpt.checkCasesElse_eq R' hΔ hD adt.variants.length retTy
          (VerifiedUpgradeBranches.branchesCoverAll_eq adt.variants.length hu2) hu3]
  | tvars, ΓK, ΓR, Γ, _, _, _, _, .app (f1 := f1) hu1 hu2 => by
    unfold synthExprTR
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu1,
      VerifiedUpgradeList.map_extractArgValIdx_eq hu2]
    congr 1
    cases synthExprTR Δ' R' D1 tvars ΓK ΓR Γ 0 f1 with
    | error _ => rfl
    | ok fnTy0 =>
      dsimp only [Bind.bind, Except.bind]
      cases unfoldRefineHead fnTy0 with
      | arrow paramTys _ =>
        dsimp only
        rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu2).2 _]
      | _ => rfl
  | _, _, _, _, _, _, _, _, .primApp (p := p) hu => by
    unfold synthExprTR
    cases isStructEq2Prim p with
    | some _ =>
      cases hu with
      | nil => rfl
      | cons h1 hs1 =>
        cases hs1 with
        | nil => rfl
        | cons h2 hs2 =>
          cases hs2 with
          | nil =>
            dsimp only
            rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 h1,
              VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 h2]
          | cons _ _ => rfl
    | none =>
      cases isStructWithin3Prim p with
      | some _ =>
        cases hu with
        | nil => rfl
        | cons h0 hs1 =>
          cases hs1 with
          | nil => rfl
          | cons h1 hs2 =>
            cases hs2 with
            | nil => rfl
            | cons h2 hs3 =>
              cases hs3 with
              | nil =>
                dsimp only
                rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 h0,
                  VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 h1,
                  VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 h2]
              | cons _ _ => rfl
      | none =>
        dsimp only
        rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).2 (δ_ty p).1]
  | _, _, _, _, _, _, _, _, .eqStep hu => by
    unfold synthExprTR
    rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).2 [.top, .top, .bool, .num, .num]]
  | _, _, _, _, _, _, _, _, .unverifiedCast (ty := ty) (cond := cond) hu => by
    unfold synthExprTR
    cases ty with
    | refine rId _ _ unfolded =>
      dsimp only
      rw [wfRefineTy_sameDefTys hD]
      cases R'[rId]? with
      | none => rfl
      | some _ =>
        dsimp only
        rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu,
          synthExprTR_sameDefTys hD _ _ _ _ 0 cond]
    | _ => rfl
  | _, _, _, _, _, _, _, _, .elideCast (rId := rId) (unfolded := unfolded) (cond := cond) _ _ _ hu => by
    unfold synthExprTR
    dsimp only
    rw [wfRefineTy_sameDefTys hD]
    cases R'[rId]? with
    | none => rfl
    | some _ =>
      dsimp only
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu,
        synthExprTR_sameDefTys hD _ _ _ _ 0 cond]
termination_by _ _ _ _ _ _ e1 _ _ => sizeOf e1

theorem VerifiedUpgradeList.synthAndCheck_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {es1 es2 : List Expr},
      VerifiedUpgradeList Δ R D0 canonDefs tvars ΓK ΓR Γ facts es1 es2 →
      synthTupleList Δ' R' D2 tvars ΓK ΓR Γ es2 = synthTupleList Δ' R' D1 tvars ΓK ΓR Γ es1 ∧
      ∀ (ts : List Ty),
        checkArgList Δ' R' D2 tvars ΓK ΓR Γ es2 ts = checkArgList Δ' R' D1 tvars ΓK ΓR Γ es1 ts
  | _, _, _, _, _, _, _, .nil => ⟨rfl, fun ts => by cases ts <;> rfl⟩
  | _, _, _, _, _, _, _, .cons hu hus => by
    have ih := VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hus
    refine ⟨?_, fun ts => ?_⟩
    · unfold synthTupleList
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu, ih.1]
    · cases ts with
      | nil => rfl
      | cons _ ts =>
        unfold checkArgList
        rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu, ih.2 ts]
termination_by _ _ _ _ _ es1 _ _ => sizeOf es1

theorem VerifiedUpgradeFields.synthFieldList_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {fs1 fs2 : List (PString × Expr)},
      VerifiedUpgradeFields Δ R D0 canonDefs tvars ΓK ΓR Γ facts fs1 fs2 →
      synthFieldList Δ' R' D2 tvars ΓK ΓR Γ fs2 = synthFieldList Δ' R' D1 tvars ΓK ΓR Γ fs1
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, .cons hu hus => by
    unfold synthFieldList
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu,
      VerifiedUpgradeFields.synthFieldList_eq R' hΔ hD hus]
termination_by _ _ _ _ _ fs1 _ _ => sizeOf fs1

theorem VerifiedUpgradeRows.checkTableRows_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      (colTys : List Ty) {rs1 rs2 : List (List Expr)},
      VerifiedUpgradeRows Δ R D0 canonDefs tvars ΓK ΓR Γ facts rs1 rs2 →
      checkTableRows Δ' R' D2 tvars ΓK ΓR Γ rs2 colTys = checkTableRows Δ' R' D1 tvars ΓK ΓR Γ rs1 colTys
  | _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, colTys, _, _, .cons hu hus => by
    unfold checkTableRows
    rw [(VerifiedUpgradeList.synthAndCheck_eq R' hΔ hD hu).2 colTys,
      VerifiedUpgradeRows.checkTableRows_eq R' hΔ hD colTys hus]
termination_by _ _ _ _ _ _ rs1 _ _ => sizeOf rs1

theorem VerifiedUpgradeBodies.checkRecBodies_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {facts : List LocalFact}
      {sig : List RecSig} {bs1 bs2 : List Expr},
      VerifiedUpgradeBodies Δ R D0 canonDefs k tvars ΓK ΓR Γ_rec facts sig bs1 bs2 →
      checkRecBodies Δ' R' D2 k tvars ΓK ΓR Γ_rec sig bs2 =
        checkRecBodies Δ' R' D1 k tvars ΓK ΓR Γ_rec sig bs1
  | _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, tvars, ΓK, ΓR, Γ_rec, _, (pbs, _, _) :: _, _, _, .cons hu hus => by
    unfold checkRecBodies
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      dsimp only at hu ⊢
      rw [hep] at hu ⊢
      dsimp only at hu ⊢
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu,
        VerifiedUpgradeBodies.checkRecBodies_eq R' hΔ hD hus]
termination_by _ _ _ _ _ _ _ bs1 _ _ => sizeOf bs1

theorem VerifiedUpgradeBranches.checkCasesBranches_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {adtId : Nat} {adt : AdtDecl} {tyArgs : List Ty} {scrut1 : Expr},
      Δ[adtId]? = some adt →
      ∀ (retTy : Ty)
        {brs1 brs2 : List (Nat × Expr)},
        VerifiedUpgradeBranches Δ R D0 canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2 →
        checkCasesBranches Δ' R' D2 tvars ΓK ΓR Γ adt tyArgs retTy brs2 =
          checkCasesBranches Δ' R' D1 tvars ΓK ΓR Γ adt tyArgs retTy brs1
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, adt, _, _, hadt, retTy, _, _, .cons (varIdx := vIdx) hu hus => by
    unfold checkCasesBranches
    dsimp only at hu
    rw [hadt] at hu
    dsimp only [Option.bind] at hu
    cases hvar : adt.variants[vIdx]? with
    | none => rfl
    | some vdecl =>
      rw [hvar] at hu
      dsimp only at hu ⊢
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu,
        VerifiedUpgradeBranches.checkCasesBranches_eq R' hΔ hD hadt retTy hus]
termination_by _ _ _ _ _ _ _ _ _ _ _ brs1 _ _ => sizeOf brs1

theorem VerifiedUpgradeOpt.checkCasesElse_eq {Δ' Δ : Adts} {R : Refines} {D1 D2 D0 : Defs}
    {canonDefs : DynDefs}
    (R' : Refines) (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {brs1 brs2 : List (Nat × Expr)}
      (numVars : Nat) (retTy : Ty),
      branchesCoverAll numVars brs2 = branchesCoverAll numVars brs1 →
      ∀ {opt1 opt2 : Option Expr},
        VerifiedUpgradeOpt Δ R D0 canonDefs tvars ΓK ΓR Γ facts opt1 opt2 →
        checkCasesElse Δ' R' D2 tvars ΓK ΓR Γ numVars brs2 retTy opt2 =
          checkCasesElse Δ' R' D1 tvars ΓK ΓR Γ numVars brs1 retTy opt1
  | _, _, _, _, _, _, _, _, _, hcov, _, _, .none => by
    unfold checkCasesElse
    rw [hcov]
  | _, _, _, _, _, _, _, _, _, _, _, _, .some hu => by
    unfold checkCasesElse
    rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
termination_by _ _ _ _ _ _ _ _ _ _ opt1 _ _ => sizeOf opt1
end

theorem VerifiedUpgradeDefs.checkDefListWith_ok {allow1 : Bool} {Δ' Δ : Adts} {R' R : Refines}
    {D1 D2 D0 : Defs} {canonDefs : DynDefs}
    (hΔ : Δ' <+: Δ) (hD : D1.map (·.ty) = D2.map (·.ty))
    {ds1 ds2 : List DefEntry}
    (h : checkDefListWith allow1 Δ' R' D1 ds1 = .ok ())
    (hupg : VerifiedUpgradeDefs Δ R D0 canonDefs ds1 ds2) :
    checkDefListWith true Δ' R' D2 ds2 = .ok () := by
  induction hupg with
  | nil => rfl
  | @cons ty b1 b2 ds1' ds2' hu _ ih =>
    unfold checkDefListWith at h ⊢
    dsimp only at h ⊢
    rw [VerifiedUpgrade.isVal_eq hu, wfRefineTy_sameDefTys hD.symm]
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hc' : (isVal b1 && checkInputAllocsWith true Δ' b2 && freeFrom 0 0 0 ty &&
          WfTy Δ' 0 [] [] ty && WfRefineTy R' D1 0 [] true ty) = true := by
        simp [hc.1.1.1.1, hu.checkInputAllocsWith_true hc.1.1.1.2,
          hc.1.1.2, hc.1.2, hc.2]
      simp only [hc', ↓reduceIte]
      unfold synthExpr at h ⊢
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
      obtain ⟨bTy, hb, hrest⟩ := bind_ok_ex h
      rw [hb]
      dsimp only [Bind.bind, Except.bind]
      split at hrest
      · rename_i hsub
        simp only [hsub, ↓reduceIte]
        exact ih hrest
      · cases hrest
    · cases h

theorem VerifiedUpgradeDefs.refl {Δ_c Δ : Adts} {R' R : Refines} {D1 D0 : Defs} {canonDefs : DynDefs} :
    ∀ {ds : List DefEntry},
      checkDefListWith false Δ_c R' D1 ds = .ok () →
      VerifiedUpgradeDefs Δ R D0 canonDefs ds ds
  | [], _ => .nil
  | d :: _, h => by
    unfold checkDefListWith at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hb, hrest⟩ := bind_ok_ex h
      split at hrest
      · exact .cons (VerifiedUpgrade.refl hc.1.1.1.2 (wfRecArities_of_synthExprTR hb))
          (VerifiedUpgradeDefs.refl hrest)
      · cases hrest
    · cases h

theorem VerifiedUpgradeTopDecls.checkTopDeclsWith_ok {allow1 : Bool} {Δ' Δ : Adts} {R' R : Refines}
    {canonDefs : DynDefs} (hΔ : Δ' <+: Δ)
    {D_sig1 D_sig2 D_sig0 D_out1 D_out0 : Defs} {decls1 decls2 : List TopDecl}
    (hD : D_sig1.map (·.ty) = D_sig2.map (·.ty))
    (h : checkTopDeclsWith allow1 Δ' R' D_sig1 decls1 = .ok D_out1)
    (hupg : VerifiedUpgradeTopDecls Δ R canonDefs D_sig0 decls1 decls2 D_out0) :
    ∃ D_out2, checkTopDeclsWith true Δ' R' D_sig2 decls2 = .ok D_out2 ∧
      D_out1.map (·.ty) = D_out2.map (·.ty) := by
  induction hupg generalizing D_sig1 D_sig2 D_out1 with
  | nil =>
    cases h
    exact ⟨D_sig2, rfl, hD⟩
  | @funGroup _ fg1 fg2 _ _ _ hfg _ ih =>
    unfold checkTopDeclsWith at h ⊢
    obtain ⟨_, hdefs, htl⟩ := bind_ok_ex h
    have hD' : (D_sig1 ++ fg1).map (·.ty) = (D_sig2 ++ fg2).map (·.ty) := by
      simp [List.map_append, hD, hfg.map_ty]
    have hdefs2 := VerifiedUpgradeDefs.checkDefListWith_ok hΔ hD' hdefs hfg
    rw [hdefs2]
    dsimp only [Bind.bind, Except.bind]
    exact ih hD' htl
  | @valDecl _ ty init1 init2 _ _ _ hu _ ih =>
    unfold checkTopDeclsWith at h ⊢
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hc' : (checkInputAllocsWith true Δ' init2 && freeFrom 0 0 0 ty && WfTy Δ' 0 [] [] ty &&
          WfRefineTy R' D_sig2 0 [] true ty) = true := by
        rw [← wfRefineTy_sameDefTys hD]
        simp [hu.checkInputAllocsWith_true hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
      simp only [hc', ↓reduceIte]
      unfold synthExpr at h ⊢
      rw [VerifiedUpgrade.synthExprTR_eq R' hΔ hD 0 hu]
      obtain ⟨actual, hact, htl⟩ := bind_ok_ex h
      rw [hact]
      dsimp only [Bind.bind, Except.bind]
      split at htl
      · rename_i hsub
        simp only [hsub, ↓reduceIte]
        have hD' : (D_sig1 ++ ([{ ty := ty, body := .lit .nothing }] : List DefEntry)).map (·.ty) =
            (D_sig2 ++ ([{ ty := ty, body := .lit .nothing }] : List DefEntry)).map (·.ty) := by
          simp [List.map_append, hD]
        exact ih hD' htl
      · cases htl
    · cases h

theorem VerifiedUpgradeTopDecls.refl {Δ' Δ : Adts} {R' R : Refines} {canonDefs : DynDefs} :
    ∀ {D_sig D_out : Defs} {decls : List TopDecl},
      checkTopDeclsWith false Δ' R' D_sig decls = .ok D_out →
      VerifiedUpgradeTopDecls Δ R canonDefs D_sig decls decls D_out
  | _, _, [], h => by
    cases h
    exact .nil
  | _, _, .funGroup _ :: _, h => by
    unfold checkTopDeclsWith at h
    obtain ⟨_, hdefs, htl⟩ := bind_ok_ex h
    exact .funGroup (VerifiedUpgradeDefs.refl hdefs) (VerifiedUpgradeTopDecls.refl htl)
  | _, _, .valDecl _ _ :: _, h => by
    unfold checkTopDeclsWith at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hact, htl⟩ := bind_ok_ex h
      split at htl
      · exact .valDecl (VerifiedUpgrade.refl hc.1.1.1 (wfRecArities_of_synthExprTR hact))
          (VerifiedUpgradeTopDecls.refl htl)
      · cases htl
    · cases h

theorem VerifiedUpgradeModule.checkModuleInEnvWith_ok {Δ' Δ_all : Adts} {R' R_all : Refines}
    {canonDefs : DynDefs} {D_sig1 D_sig2 D_in D_out1 D_out0 : Defs} {m1 m2 : ModuleUnit}
    {Δ_out : Adts} {R_out : Refines}
    (hΔ : Δ' ++ m1.adts <+: Δ_all)
    (hD : D_sig1.map (·.ty) = D_sig2.map (·.ty))
    (hm : checkModuleInEnvWith false Δ' R' D_sig1 m1 = .ok (Δ_out, R_out, D_out1))
    (hupg : VerifiedUpgradeModule Δ_all R_all canonDefs D_in m1 m2 D_out0) :
    ∃ D_out2, checkModuleInEnvWith true Δ' R' D_sig2 m2 = .ok (Δ_out, R_out, D_out2) ∧
      D_out1.map (·.ty) = D_out2.map (·.ty) := by
  have hlenD : D_sig1.length = D_sig2.length := by
    have hl := congrArg List.length hD
    simpa using hl
  unfold checkModuleInEnvWith at hm ⊢
  dsimp only at hm ⊢
  rw [hupg.baseAdts_eq, hupg.baseRefines_eq, hupg.baseDefs_eq, hupg.adts_eq, hupg.refines_eq, ← hlenD]
  split at hm
  · rename_i hc1
    simp only [hc1, ↓reduceIte]
    split at hm
    · rename_i hc2
      simp only [hc2, ↓reduceIte]
      obtain ⟨D_top1, htop1, hpost⟩ := bind_ok_ex hm
      obtain ⟨D_top2, htop2, hDtop⟩ :=
        VerifiedUpgradeTopDecls.checkTopDeclsWith_ok hΔ hD htop1 hupg.decls_upg
      rw [htop2]
      dsimp only [Bind.bind, Except.bind]
      rw [← checkWfRefinesFull_sameDefTys hDtop, ← checkHooksInDefs_sameDefTys hDtop,
        ← checkRefinesInDefs_sameDefTys hDtop]
      split at hpost
      · rename_i hc3
        simp only [hc3, ↓reduceIte]
        have hmain := hupg.main_upg
        cases hm1 : m1.main <;> cases hm2 : m2.main
        · rw [hm1] at hpost
          dsimp only at hpost ⊢
          cases hpost
          exact ⟨D_top2, rfl, hDtop⟩
        · rw [hm1, hm2] at hmain; cases hmain
        · rw [hm1, hm2] at hmain; cases hmain
        · rw [hm1, hm2] at hmain
          cases hmain with
          | @some e1 e2 mainTy hu =>
            rw [hm1] at hpost
            dsimp only at hpost ⊢
            split at hpost
            · rename_i hmc
              simp only [Bool.and_eq_true] at hmc
              have hmc' : (checkInputAllocsWith true (Δ' ++ m1.adts) e2 && freeFrom 0 0 0 mainTy &&
                  WfTy (Δ' ++ m1.adts) 0 [] [] mainTy &&
                  WfRefineTy (R' ++ m1.refines) D_top2 0 [] true mainTy) = true := by
                rw [← wfRefineTy_sameDefTys hDtop]
                simp [hu.checkInputAllocsWith_true hmc.1.1.1,
                  hmc.1.1.2, hmc.1.2, hmc.2]
              simp only [hmc', ↓reduceIte]
              unfold synthExpr at hpost ⊢
              rw [VerifiedUpgrade.synthExprTR_eq (R' ++ m1.refines) hΔ hDtop 0 hu]
              obtain ⟨mTy, hms, hsub⟩ := bind_ok_ex hpost
              rw [hms]
              dsimp only [Bind.bind, Except.bind]
              split at hsub
              · rename_i hsubOk
                simp only [hsubOk, ↓reduceIte]
                cases hsub
                exact ⟨D_top2, rfl, hDtop⟩
              · cases hsub
            · cases hpost
      · cases hpost
    · cases hm
  · cases hm

theorem VerifiedUpgradeModule.refl {Δ' Δ_all : Adts} {R' R_all : Refines} {canonDefs : DynDefs}
    {D_sig : Defs} {m : ModuleUnit} {Δ_out : Adts} {R_out : Refines} {D_out : Defs}
    (hm : checkModuleInEnvWith false Δ' R' D_sig m = .ok (Δ_out, R_out, D_out)) :
    VerifiedUpgradeModule Δ_all R_all canonDefs D_sig m m D_out := by
  unfold checkModuleInEnvWith at hm
  dsimp only at hm
  split at hm
  · split at hm
    · obtain ⟨D_top, htop, hpost⟩ := bind_ok_ex hm
      split at hpost
      · cases hmain : m.main with
        | none =>
          rw [hmain] at hpost
          cases hpost
          refine ⟨rfl, rfl, rfl, rfl, rfl, VerifiedUpgradeTopDecls.refl htop, ?_⟩
          rw [hmain]; exact .none
        | some pair =>
          rcases pair with ⟨mainE, mainTy⟩
          rw [hmain] at hpost
          dsimp only at hpost
          split at hpost
          · rename_i hmc
            simp only [Bool.and_eq_true] at hmc
            obtain ⟨_, hms, hsub⟩ := bind_ok_ex hpost
            split at hsub
            · cases hsub
              refine ⟨rfl, rfl, rfl, rfl, rfl, VerifiedUpgradeTopDecls.refl htop, ?_⟩
              rw [hmain]
              exact .some (VerifiedUpgrade.refl hmc.1.1.1 (wfRecArities_of_synthExprTR hms))
            · cases hsub
          · cases hpost
      · cases hpost
    · cases hm
  · cases hm

private theorem foldl_adts_prefix :
    ∀ (ms : List ModuleUnit) (Δ0 : Adts),
      Δ0 <+: ms.foldl (fun acc m => acc ++ m.adts) Δ0
  | [], Δ0 => List.prefix_refl Δ0
  | m :: ms, Δ0 =>
    List.IsPrefix.trans ⟨m.adts, rfl⟩ (foldl_adts_prefix ms (Δ0 ++ m.adts))

private theorem checkModuleListWith_upgrade_aux {Δ_all : Adts} {R_all : Refines} {canonDefs : DynDefs} :
    ∀ {ms1 ms2 : List ModuleUnit} {Δ' Δ_out : Adts} {R' R_out : Refines}
      {D_sig1 D_sig2 D_in D_out1 D_out0 : Defs},
      ms1.foldl (fun acc m => acc ++ m.adts) Δ' <+: Δ_all →
      D_sig1.map (·.ty) = D_sig2.map (·.ty) →
      checkModuleListWith false Δ' R' D_sig1 ms1 = .ok (Δ_out, R_out, D_out1) →
      VerifiedUpgradeModuleList Δ_all R_all canonDefs D_in ms1 ms2 D_out0 →
      ∃ D_out2, checkModuleListWith true Δ' R' D_sig2 ms2 = .ok (Δ_out, R_out, D_out2) ∧
        D_out1.map (·.ty) = D_out2.map (·.ty)
  | _, _, _, _, _, _, _, D_sig2, _, _, _, _, hD, h, .nil => by
    cases h
    exact ⟨D_sig2, rfl, hD⟩
  | m1 :: ms1, _ :: _, Δ', _, R', _, _, _, _, _, _, hfold, hD, h, .cons hm hms => by
    unfold checkModuleListWith at h ⊢
    obtain ⟨⟨Δ1, R1, D1⟩, hm1, hrest1⟩ := bind_ok_ex h
    have hΔ1 : Δ1 = Δ' ++ m1.adts := (checkModuleInEnvWith_sound hm1).2.2.2.1
    have hpre1 : Δ' ++ m1.adts <+: Δ_all :=
      List.IsPrefix.trans (foldl_adts_prefix ms1 (Δ' ++ m1.adts)) hfold
    obtain ⟨D1', hm2, hD1⟩ := VerifiedUpgradeModule.checkModuleInEnvWith_ok hpre1 hD hm1 hm
    rw [hm2]
    dsimp only [Bind.bind, Except.bind]
    subst hΔ1
    exact checkModuleListWith_upgrade_aux hfold hD1 hrest1 hms

private theorem checkModuleListWith_append_split (allowVerified : Bool) :
    ∀ (ms1 ms2 : List ModuleUnit) (Δ : Adts) (R : Refines) (D_sig : Defs),
      checkModuleListWith allowVerified Δ R D_sig (ms1 ++ ms2) =
        (do let (Δ1, R1, D1) ← checkModuleListWith allowVerified Δ R D_sig ms1
            checkModuleListWith allowVerified Δ1 R1 D1 ms2)
  | [], _, _, _, _ => rfl
  | m :: ms1, ms2, Δ, R, D_sig => by
    simp only [List.cons_append, checkModuleListWith]
    cases checkModuleInEnvWith allowVerified Δ R D_sig m with
    | error _ => rfl
    | ok triple => exact checkModuleListWith_append_split allowVerified ms1 ms2 triple.1 triple.2.1 triple.2.2

private theorem foldl_adts_append (ms1 ms2 : List ModuleUnit) (Δ0 : Adts) :
    (ms1 ++ ms2).foldl (fun acc m => acc ++ m.adts) Δ0 =
      ms2.foldl (fun acc m => acc ++ m.adts) (ms1.foldl (fun acc m => acc ++ m.adts) Δ0) :=
  List.foldl_append

theorem VerifiedUpgradeDAG.checkUpgradedDAG_ok {mods mods' : List ModuleUnit} {leaf leaf' : ModuleUnit}
    (hchk : checkDAG mods leaf = .ok ())
    (hupg : VerifiedUpgradeDAG mods leaf mods' leaf') :
    checkUpgradedDAG mods' leaf' = .ok () := by
  unfold checkDAG checkDAGWith at hchk
  obtain ⟨⟨Δ_end, R_end, D_end1⟩, hlist, _⟩ := bind_ok_ex hchk
  rw [checkModuleListWith_append_split] at hlist
  obtain ⟨⟨Δ_mid, R_mid, D_mid1⟩, hmods1, hleafList1⟩ := bind_ok_ex hlist
  dsimp only [checkModuleListWith] at hleafList1
  obtain ⟨⟨Δ_l, R_l, D_l1⟩, hleaf1, hnil⟩ := bind_ok_ex hleafList1
  dsimp only [checkModuleListWith] at hnil
  cases hnil
  rcases hupg.mods_upg with ⟨D_mid0, D_end0, hmodsUpg, hleafUpg⟩
  have hpreMods : mods.foldl (fun acc m => acc ++ m.adts) [] <+: dagAllAdts mods leaf := by
    unfold dagAllAdts
    rw [foldl_adts_append]
    exact foldl_adts_prefix [leaf] _
  obtain ⟨D_mid2, hmods2, hDmid⟩ :=
    checkModuleListWith_upgrade_aux hpreMods rfl hmods1 hmodsUpg
  have hΔmid : Δ_mid = mods.foldl (fun acc m => acc ++ m.adts) [] := by
    clear hmods2 hleaf1
    have haux : ∀ (ms : List ModuleUnit) (Δ0 Δo : Adts) (R0 Ro : Refines) (D0 Do : Defs),
        checkModuleListWith false Δ0 R0 D0 ms = .ok (Δo, Ro, Do) →
        Δo = ms.foldl (fun acc m => acc ++ m.adts) Δ0 := by
      intro ms
      induction ms with
      | nil => intro _ _ _ _ _ _ h; cases h; rfl
      | cons m rest ih =>
        intro Δ0 Δo R0 Ro D0 Do h
        unfold checkModuleListWith at h
        obtain ⟨⟨Δ1, R1, D1⟩, hm, hr⟩ := bind_ok_ex h
        have h1 := (checkModuleInEnvWith_sound hm).2.2.2.1
        subst h1
        exact ih _ _ _ _ _ _ hr
    exact haux mods [] Δ_mid [] R_mid [] D_mid1 hmods1
  have hpreLeaf : Δ_mid ++ leaf.adts <+: dagAllAdts mods leaf := by
    unfold dagAllAdts
    rw [foldl_adts_append, ← hΔmid]
    exact List.prefix_refl _
  obtain ⟨D_end2, hleaf2, _⟩ :=
    VerifiedUpgradeModule.checkModuleInEnvWith_ok hpreLeaf hDmid hleaf1 hleafUpg
  unfold checkUpgradedDAG checkDAGWith
  rw [checkModuleListWith_append_split, hmods2]
  dsimp only [Bind.bind, Except.bind, checkModuleListWith]
  rw [hleaf2]

private theorem VerifiedUpgradeModuleList.refl {Δ_all : Adts} {R_all : Refines} {canonDefs : DynDefs} :
    ∀ {ms : List ModuleUnit} {Δ' Δ_out : Adts} {R' R_out : Refines} {D_sig D_out : Defs},
      checkModuleListWith false Δ' R' D_sig ms = .ok (Δ_out, R_out, D_out) →
      VerifiedUpgradeModuleList Δ_all R_all canonDefs D_sig ms ms D_out
  | [], _, _, _, _, _, _, h => by
    cases h
    exact .nil
  | _ :: _, _, _, _, _, _, _, h => by
    unfold checkModuleListWith at h
    obtain ⟨⟨_, _, _⟩, hm, hrest⟩ := bind_ok_ex h
    exact .cons (VerifiedUpgradeModule.refl hm) (VerifiedUpgradeModuleList.refl hrest)

theorem VerifiedUpgradeDAG.refl {mods : List ModuleUnit} {leaf : ModuleUnit}
    (hchk : checkDAG mods leaf = .ok ()) :
    VerifiedUpgradeDAG mods leaf mods leaf := by
  unfold checkDAG checkDAGWith at hchk
  obtain ⟨⟨_, _, _⟩, hlist, _⟩ := bind_ok_ex hchk
  rw [checkModuleListWith_append_split] at hlist
  obtain ⟨⟨_, _, D_mid⟩, hmods, hleafList⟩ := bind_ok_ex hlist
  dsimp only [checkModuleListWith] at hleafList
  obtain ⟨⟨_, _, D_end⟩, hleaf, _⟩ := bind_ok_ex hleafList
  exact ⟨⟨D_mid, D_end, VerifiedUpgradeModuleList.refl hmods, VerifiedUpgradeModule.refl hleaf⟩⟩

end StaticPyretVerify
