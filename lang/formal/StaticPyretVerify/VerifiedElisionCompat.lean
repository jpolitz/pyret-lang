import StaticPyretVerify.VerifiedElisionCompatA
import StaticPyretVerify.VerifiedElisionCompatAdt
import StaticPyretVerify.VerifiedElisionCompatTable

namespace StaticPyretVerify

open StaticPyret

inductive PolyEnvExt (Δ : Adts) (R : Refines) (k : Nat) :
    List PolyBinder →
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List SemTypeFam → List PString → List SemSchema →
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List SemTypeFam → List PString → List SemSchema → Prop where
  | nil {tvars ΓK ΓR Γ ρT ρK ρR} :
      PolyEnvExt Δ R k [] tvars ΓK ΓR Γ ρT ρK ρR tvars ΓK ΓR Γ ρT ρK ρR
  | ty {pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'} (Rf : SemTypeFam) :
      BoundedByTopUpTo Δ R k Rf →
      PolyEnvExt Δ R k pbs (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) (Rf :: ρT) ρK ρR
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR' →
      PolyEnvExt Δ R k (.ty :: pbs) tvars ΓK ΓR Γ ρT ρK ρR
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'
  | key {avoid pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'} (s : PString) :
      (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
      PolyEnvExt Δ R k pbs tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0))
        ρT (s :: ρK) ρR
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR' →
      PolyEnvExt Δ R k (.key avoid :: pbs) tvars ΓK ΓR Γ ρT ρK ρR
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'
  | row {avoid pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'} (rs : SemSchema) :
      WfSemSchemaUpTo Δ R k rs →
      (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
      PolyEnvExt Δ R k pbs tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1))
        ρT ρK (rs :: ρR)
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR' →
      PolyEnvExt Δ R k (.row avoid :: pbs) tvars ΓK ΓR Γ ρT ρK ρR
        tvars' ΓK' ΓR' Γ' ρT' ρK' ρR'

theorem PolyEnvExt.enter_eq {Δ : Adts} {R : Refines} {k : Nat}
    {pbs : List PolyBinder}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {Γ' : List Ty}
    {ρT' : List SemTypeFam} {ρK' : List PString} {ρR' : List SemSchema}
    (h : PolyEnvExt Δ R k pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR') :
    enterPolyBinders tvars ΓK ΓR Γ pbs = (tvars', ΓK', ΓR', Γ') := by
  induction h with
  | nil => rfl
  | ty _ _ _ ih => exact ih
  | key _ _ _ ih => exact ih
  | row _ _ _ _ ih => exact ih

theorem PolyEnvExt.mono_le {Δ : Adts} {R : Refines} {j k : Nat} (hj : j ≤ k)
    {pbs : List PolyBinder}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {Γ' : List Ty}
    {ρT' : List SemTypeFam} {ρK' : List PString} {ρR' : List SemSchema}
    (h : PolyEnvExt Δ R k pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR') :
    PolyEnvExt Δ R j pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR' := by
  induction h with
  | nil => exact .nil
  | ty Rf hb _ ih => exact .ty Rf (hb.mono_le hj) ih
  | key s hap _ ih => exact .key s hap ih
  | row rs hrs hap _ ih => exact .row rs (hrs.mono_le hj) hap ih

theorem PolyEnvExt.preserves {Δ : Adts} {R : Refines} {k : Nat}
    {pbs : List PolyBinder}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {Γ' : List Ty}
    {ρT' : List SemTypeFam} {ρK' : List PString} {ρR' : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr}
    (h : PolyEnvExt Δ R k pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR')
    (hlenT : ρT.length = tvars)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    ρT'.length = tvars' ∧
    EnvApart ΓK' ΓR' ρK' ρR' ∧
    (∀ F ∈ ρT', BoundedByTopUpTo Δ R k F) ∧
    (∀ rs ∈ ρR', WfSemSchemaUpTo Δ R k rs) ∧
    LocalEnvRel Δ R Γ' k ρT' ρK' ρR' w γ1 γ2 := by
  induction h with
  | nil => exact ⟨hlenT, henv, hT, hR_env, hL⟩
  | ty Rf hb _ ih =>
    refine ih (by simp [hlenT]) henv ?_ hR_env (hL.shiftTy Rf)
    intro F hF
    rcases List.mem_cons.mp hF with rfl | htl
    · exact hb
    · exact hT F htl
  | key s hap _ ih =>
    exact ih hlenT (henv.enterKey hap) hT hR_env (hL.shiftKey s)
  | row rs hrs hap _ ih =>
    refine ih hlenT (henv.enterRow hap) hT ?_ (hL.shiftRow rs)
    intro r0 hr0
    rcases List.mem_cons.mp hr0 with rfl | htl
    · exact hrs
    · exact hR_env r0 htl

private theorem trunc1_eq_truncLe (j' : Nat) (u : World (j' + 1)) :
    trunc1 u = truncLe (Nat.le_succ j') u := by
  cases j' with
  | zero => rfl
  | succ j0 =>
    dsimp only [truncLe]
    have hne : ¬ (j0 + 1 = j0 + 1 + 1) := by omega
    simp only [hne, ↓reduceDIte]

private theorem trunc1_truncLe_of_lt {j' k : Nat} (hj : j' < k) (hjk : j' + 1 ≤ k) (w : World k) :
    trunc1 (truncLe hjk w) = truncLe (Nat.le_of_lt hj) w := by
  rw [trunc1_eq_truncLe j' (truncLe hjk w), truncLe_trans]

theorem PolyEnvExt.wfKeyCtx {Δ : Adts} {R : Refines} {k : Nat}
    {pbs : List PolyBinder}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {Γ' : List Ty}
    {ρT' : List SemTypeFam} {ρK' : List PString} {ρR' : List SemSchema}
    (h : PolyEnvExt Δ R k pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR')
    (hwfK : WfKeyCtx ΓK = true)
    (hpb : checkPolyBindersWf ΓK.length pbs = true) :
    WfKeyCtx ΓK' = true := by
  induction h with
  | nil => exact hwfK
  | ty _ _ _ ih => exact ih hwfK hpb
  | @key avoid _ _ ΓK0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    have hlenK : (shiftKeyList 1 avoid :: ΓK0.map (shiftKeyList 1)).length = ΓK0.length + 1 := by simp
    exact ih (wfKeyCtx_enterKey avoid hwfK) (hlenK ▸ hpb.2)
  | row _ _ _ _ ih =>
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    exact ih hwfK hpb.2

theorem interpSlice_wrapPolyBinders {Δ : Adts} {R : Refines} {k : Nat}
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {v1 v2 : DynExpr} :
    ∀ {pbs : List PolyBinder} {innerTy : Ty},
      (∀ tvars' ΓK' ΓR' Γ' ρT' ρK' ρR',
        PolyEnvExt Δ R k pbs tvars ΓK ΓR Γ ρT ρK ρR tvars' ΓK' ΓR' Γ' ρT' ρK' ρR' →
        interpSlice Δ R k ρT' ρK' ρR' γ1 [] innerTy w v1 v2) →
      interpSlice Δ R k ρT ρK ρR γ1 [] (wrapPolyBinders pbs innerTy) w v1 v2
  | [], _, h => h tvars ΓK ΓR Γ ρT ρK ρR .nil
  | .ty :: pbs, _, h =>
    interpSlice_tyLam (fun Rf hb =>
      interpSlice_wrapPolyBinders (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) (pbs := pbs)
        (fun _ _ _ _ _ _ _ hp => h _ _ _ _ _ _ _ (.ty Rf hb hp)))
  | .key avoid :: pbs, _, h =>
    interpSlice_keyLam (fun s hap =>
      interpSlice_wrapPolyBinders tvars ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1)) (Γ.map (shiftAll 0 1 0)) (pbs := pbs)
        (fun _ _ _ _ _ _ _ hp => h _ _ _ _ _ _ _ (.key s hap hp)))
  | .row avoid :: pbs, _, h =>
    interpSlice_rowLam (fun rs hrs hap =>
      interpSlice_wrapPolyBinders tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) (pbs := pbs)
        (fun _ _ _ _ _ _ _ hp => h _ _ _ _ _ _ _ (.row rs hrs hap hp)))

private theorem dynSubstBodies_length (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (σ : Nat → DynExpr) (ebs : List DynExpr),
      (dynSubstBodies Δ ars nRec σ ebs).length = ebs.length
  | _, _, _, [] => rfl
  | [], nRec, σ, _ :: bs => congrArg (· + 1) (dynSubstBodies_length Δ [] nRec σ bs)
  | _ :: ars, nRec, σ, _ :: bs => congrArg (· + 1) (dynSubstBodies_length Δ ars nRec σ bs)

private theorem dynSubstBodies_getElem? (Δ : Adts) (nRec : Nat) (σ : Nat → DynExpr) :
    ∀ (ars : List Nat) (ebs : List DynExpr) (idx ar : Nat) (fb : DynExpr),
      ars[idx]? = some ar →
      ebs[idx]? = some fb →
      (dynSubstBodies Δ ars nRec σ ebs)[idx]? =
        some (dynSubst Δ (dynLiftN Δ (ar + nRec) σ) fb)
  | [], _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, _, hb => by simp at hb
  | ar0 :: _, fb0 :: _, 0, _, _, ha, hb => by
    injection ha with h1; injection hb with h2; subst h1 h2
    rfl
  | _ :: ars, _ :: bs, idx + 1, ar, fb, ha, hb =>
    dynSubstBodies_getElem? Δ nRec σ ars bs idx ar fb ha hb

private theorem recSigArities_getElem? :
    ∀ (sig : List RecSig) (idx : Nat) (pbs : List PolyBinder) (ps : List Ty) (rt : Ty),
      sig[idx]? = some (pbs, ps, rt) →
      (recSigArities sig)[idx]? = some ps.length
  | [], _, _, _, _, h => by simp at h
  | (_, _, _) :: _, 0, _, _, _, h => by
    rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
    rfl
  | _ :: rest, idx + 1, pbs, ps, rt, h => recSigArities_getElem? rest idx pbs ps rt h

private theorem sigRecTys_getElem? :
    ∀ (sig : List RecSig) (idx : Nat) (t : Ty),
      (sigRecTys sig)[idx]? = some t →
      ∃ pbs ps rt, sig[idx]? = some (pbs, ps, rt) ∧ t = wrapPolyBinders pbs (.arrow ps rt)
  | [], _, _, h => by simp [sigRecTys] at h
  | (pbs, ps, rt) :: _, 0, _, h => by
    simp only [sigRecTys, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨pbs, ps, rt, rfl, h.symm⟩
  | _ :: rest, idx + 1, t, h => by
    simp only [sigRecTys, List.map_cons, List.getElem?_cons_succ] at h
    exact sigRecTys_getElem? rest idx t h

private theorem mkDynRecLams_length (arities : List Nat) (bodies : List DynExpr) :
    (mkDynRecLams arities bodies).length = arities.length := by
  simp [mkDynRecLams]

private theorem mkDynRecLams_getElem? (arities : List Nat) (bodies : List DynExpr)
    {i : Nat} (hi : i < arities.length) :
    (mkDynRecLams arities bodies)[i]? = some (.recLam arities bodies i) := by
  simp [mkDynRecLams, List.getElem?_map, List.getElem?_range hi]

private theorem dynStepArgList_allVals_compat {Δ : Adts} (D : DynDefs) (σ : DynStore) (a : Nat) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → dynStepArgList Δ D σ a vs = .allVals
  | [], _ => rfl
  | u :: us, h => by
    simp [dynStepArgList, h u List.mem_cons_self,
      dynStepArgList_allVals_compat D σ a (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem interpSlice_recGroup {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {sig : List RecSig} {ebs1 ebs2 : List DynExpr}
    (hlen1 : ebs1.length = sig.length)
    (hlen2 : ebs2.length = sig.length)
    (hsemSig : WfSemList Δ [] (sigRecTys sig) = true ∧
      ∀ pbs ps rt, (pbs, ps, rt) ∈ sig →
        WfSemList Δ [ps.length] ps = true ∧ WfSemTy Δ [ps.length] rt = true)
    (hbodies : ∀ (idx : Nat) (pbs : List PolyBinder) (ps : List Ty) (rt : Ty) (fb1 fb2 : DynExpr),
      sig[idx]? = some (pbs, ps, rt) →
      ebs1[idx]? = some fb1 →
      ebs2[idx]? = some fb2 →
      ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
        WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
        WorldDefsWf Δ R j' wj →
        (∀ (rIdx : Nat) (t : Ty),
          (sigRecTys sig)[rIdx]? = some t →
          ∃ v1 v2,
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1))[rIdx]? = some v1 ∧
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2))[rIdx]? = some v2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            interpSlice Δ R j' ρT ρK ρR
              (mkDynRecLams (recSigArities sig)
                (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
              [] (shiftValTy sig.length t) wj v1 v2) →
        ∀ tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR',
          PolyEnvExt Δ R j' pbs tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' →
          ∀ (vs1 vs2 : List DynExpr),
            vs1.length = ps.length →
            vs2.length = ps.length →
            (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
              isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
            (∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              interpSlice Δ R j' ρT' ρK' ρR'
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                [] (openArrowTy ps.length 0 (shiftValTy sig.length (ps[i]'hp))) wj (vs1[i]'h1) (vs2[i]'h2)) →
            exprRel Δ R j' wj
              (fun n wn u1 u2 =>
                interpSlice Δ R n ρT' ρK' ρR'
                  (vs1 ++ mkDynRecLams (recSigArities sig)
                    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                  [] (openArrowTy ps.length 0 (shiftValTy sig.length rt)) wn u1 u2)
              (dynSubstList Δ
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                fb1)
              (dynSubstList Δ
                (vs2 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2) ++ γ2)
                fb2)) :
    ∀ (j : Nat) (hjk : j ≤ k) (wj : World j),
      WExt j (truncLe hjk w) wj →
      ∀ (idx : Nat) (pbs : List PolyBinder) (ps : List Ty) (rt : Ty),
        sig[idx]? = some (pbs, ps, rt) →
        interpSlice Δ R j ρT ρK ρR γ1 [] (wrapPolyBinders pbs (.arrow ps rt)) wj
          (dynSubstList Δ γ1 (.recLam (recSigArities sig) ebs1 idx))
          (dynSubstList Δ γ2 (.recLam (recSigArities sig) ebs2 idx)) := by
  let arities := recSigArities sig
  have harLen : arities.length = sig.length := recSigArities_length sig
  let sbs1 := dynSubstBodies Δ arities sig.length (dynSubstEnv γ1) ebs1
  let sbs2 := dynSubstBodies Δ arities sig.length (dynSubstEnv γ2) ebs2
  have hsbs1Len : sbs1.length = sig.length :=
    (dynSubstBodies_length Δ arities sig.length (dynSubstEnv γ1) ebs1).trans hlen1
  have hsbs2Len : sbs2.length = sig.length :=
    (dynSubstBodies_length Δ arities sig.length (dynSubstEnv γ2) ebs2).trans hlen2
  let recVals1 := mkDynRecLams arities sbs1
  let recVals2 := mkDynRecLams arities sbs2
  have hrv1Len : recVals1.length = sig.length := (mkDynRecLams_length arities sbs1).trans harLen
  intro j
  refine Nat.strongRecOn j (fun j0 ih hjk wj hwj idx pbs ps rt hsig => ?_)
  have hsubst1 : dynSubstList Δ γ1 (.recLam arities ebs1 idx) = .recLam arities sbs1 idx := by
    dsimp only [dynSubstList, dynSubst, sbs1]; rw [harLen]
  have hsubst2 : dynSubstList Δ γ2 (.recLam arities ebs2 idx) = .recLam arities sbs2 idx := by
    dsimp only [dynSubstList, dynSubst, sbs2]; rw [harLen]
  change interpSlice Δ R j0 ρT ρK ρR γ1 [] (wrapPolyBinders pbs (.arrow ps rt)) wj
    (dynSubstList Δ γ1 (.recLam arities ebs1 idx))
    (dynSubstList Δ γ2 (.recLam arities ebs2 idx))
  rw [hsubst1, hsubst2]
  refine interpSlice_wrapPolyBinders tvars ΓK ΓR
    ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
    (fun tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' hpoly => ?_)
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_arrow]
  refine ⟨.recLam arities sbs1 sbs2 idx, rfl, rfl, ?_⟩
  cases j0 with
  | zero => trivial
  | succ j1 =>
    intro j' hj' w_call hw_call hwfDefs vs1 vs2 hvs1 hvs2 hargs
    have hj'lt : j' < j1 + 1 := Nat.lt_succ_of_le hj'
    have hj'k : j' < k := Nat.lt_of_lt_of_le hj'lt hjk
    have hw_tr1 : WExt j' (truncLe (Nat.le_of_lt hj'k) w) (truncLe (Nat.le_succ_of_le hj') wj) := by
      have h1 := truncLe_mono (Nat.le_succ_of_le hj') hwj
      rwa [truncLe_trans] at h1
    have hw_tr2 : WExt j' (truncLe (Nat.le_succ_of_le hj') wj) (trunc1 w_call) := by
      rw [← trunc1_truncLe_succ hj' wj]
      exact trunc1_mono hw_call
    have hw_tr : WExt j' (truncLe (Nat.le_of_lt hj'k) w) (trunc1 w_call) := hw_tr1.trans hw_tr2
    have hidxLt : idx < sig.length :=
      Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hsig; cases hsig)
    have hidxE1 : idx < ebs1.length := hlen1 ▸ hidxLt
    have hidxE2 : idx < ebs2.length := hlen2 ▸ hidxLt
    let fb1 := ebs1[idx]'hidxE1
    let fb2 := ebs2[idx]'hidxE2
    have hfb1 : ebs1[idx]? = some fb1 := List.getElem?_eq_getElem hidxE1
    have hfb2 : ebs2[idx]? = some fb2 := List.getElem?_eq_getElem hidxE2
    have harIdx : arities[idx]? = some ps.length := recSigArities_getElem? sig idx pbs ps rt hsig
    have hsbs1Idx : sbs1[idx]? =
        some (dynSubst Δ (dynLiftN Δ (ps.length + sig.length) (dynSubstEnv γ1)) fb1) :=
      dynSubstBodies_getElem? Δ sig.length (dynSubstEnv γ1) arities ebs1 idx ps.length fb1 harIdx hfb1
    have hsbs2Idx : sbs2[idx]? =
        some (dynSubst Δ (dynLiftN Δ (ps.length + sig.length) (dynSubstEnv γ2)) fb2) :=
      dynSubstBodies_getElem? Δ sig.length (dynSubstEnv γ2) arities ebs2 idx ps.length fb2 harIdx hfb2
    obtain ⟨hpsSem, hrtSem⟩ := hsemSig.2 pbs ps rt (List.mem_of_getElem? hsig)
    have hvals : ∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
        isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true := by
      intro i h1 h2
      have hp : i < ps.length := hvs1 ▸ h1
      have hsh := (interpFam Δ R ρT' ρK' ρR' γ1 [vs1] (ps[i]'hp)).shape (hargs i hp h1 h2)
      exact ⟨hsh.isDynVal_left, hsh.isDynVal_right⟩
    have hvList1 : ∀ v ∈ vs1, isDynVal v = true := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (hvals i hi (hvs2.symm ▸ hvs1 ▸ hi)).1
    have hvList2 : ∀ v ∈ vs2, isDynVal v = true := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (hvals i (hvs1.symm ▸ hvs2 ▸ hi) hi).2
    have hall1 : ∀ D σ a, dynStepArgList Δ D σ a vs1 = .allVals :=
      fun D σ a => dynStepArgList_allVals_compat D σ a hvList1
    have hall2 : ∀ D σ a, dynStepArgList Δ D σ a vs2 = .allVals :=
      fun D σ a => dynStepArgList_allVals_compat D σ a hvList2
    have hrecPre : ∀ (rIdx : Nat) (t : Ty),
        (sigRecTys sig)[rIdx]? = some t →
        ∃ v1 v2,
          recVals1[rIdx]? = some v1 ∧
          recVals2[rIdx]? = some v2 ∧
          isDynVal v1 = true ∧
          isDynVal v2 = true ∧
          interpSlice Δ R j' ρT ρK ρR (recVals1 ++ γ1) [] (shiftValTy sig.length t) (trunc1 w_call) v1 v2 := by
      intro rIdx t ht
      obtain ⟨pbs0, ps0, rt0, hsig0, rfl⟩ := sigRecTys_getElem? sig rIdx t ht
      have hrLt : rIdx < arities.length := by
        rw [harLen]
        exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hsig0; cases hsig0)
      have hint0 := ih j' hj'lt (Nat.le_of_lt hj'k) (trunc1 w_call) hw_tr rIdx pbs0 ps0 rt0 hsig0
      have hsubR1 : dynSubstList Δ γ1 (.recLam arities ebs1 rIdx) = .recLam arities sbs1 rIdx := by
        dsimp only [dynSubstList, dynSubst, sbs1]; rw [harLen]
      have hsubR2 : dynSubstList Δ γ2 (.recLam arities ebs2 rIdx) = .recLam arities sbs2 rIdx := by
        dsimp only [dynSubstList, dynSubst, sbs2]; rw [harLen]
      rw [hsubR1, hsubR2] at hint0
      have hsemT : WfSemTy Δ [] (wrapPolyBinders pbs0 (.arrow ps0 rt0)) = true :=
        wfSemTy_of_getElem hsemSig.1 ht
      have hwfTMap : wfValMapTy Δ none 0 (wrapPolyBinders pbs0 (.arrow ps0 rt0)) = true :=
        wfSemTy_to_wfValMapTy_none 0 hsemT
      have hintSh := (interpSlice_shiftValTy_iff hwfΔ recVals1 hwfTMap).mp hint0
      rw [hrv1Len] at hintSh
      exact ⟨.recLam arities sbs1 rIdx, .recLam arities sbs2 rIdx,
        mkDynRecLams_getElem? arities sbs1 hrLt, mkDynRecLams_getElem? arities sbs2 hrLt,
        rfl, rfl, hintSh⟩
    have hargsOpen : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT' ρK' ρR' (vs1 ++ recVals1 ++ γ1) []
          (openArrowTy ps.length 0 (shiftValTy sig.length (ps[i]'hp))) (trunc1 w_call) (vs1[i]'h1) (vs2[i]'h2) := by
      intro i hp h1 h2
      have hsemPi : WfSemTy Δ [ps.length] (ps[i]'hp) = true :=
        wfSemTy_of_getElem hpsSem (List.getElem?_eq_getElem hp)
      have hwfPiNone : wfValMapTy Δ none 0 (ps[i]'hp) = true :=
        wfSemTy_to_wfValMapTy_none 0 hsemPi
      have hsh1 : interpSlice Δ R j' ρT' ρK' ρR' (recVals1 ++ γ1) [vs1]
          (shiftValTy sig.length (ps[i]'hp)) (trunc1 w_call) (vs1[i]'h1) (vs2[i]'h2) := by
        have h0 := (interpSlice_shiftValTy_iff hwfΔ recVals1 (α1 := [vs1]) hwfPiNone).mp (hargs i hp h1 h2)
        rwa [hrv1Len] at h0
      have hsemPiSh : WfSemTy Δ [ps.length] (shiftValTy sig.length (ps[i]'hp)) = true :=
        wfSemTy_shiftValTy sig.length hsemPi
      have hwfPiSome : wfValMapTy Δ (some vs1.length) 0 (shiftValTy sig.length (ps[i]'hp)) = true :=
        hvs1 ▸ wfSemTy_to_wfValMapTy_some hsemPiSh
      have hopen := (interpSlice_openArrowTy_iff hwfΔ vs1 (γ1 := recVals1 ++ γ1) (α1 := []) hwfPiSome).mp hsh1
      simpa only [List.append_assoc, hvs1] using hopen
    have hpoly' : PolyEnvExt Δ R j' pbs tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
        ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' :=
      hpoly.mono_le (Nat.le_succ_of_le hj')
    have hbodyRel := hbodies idx pbs ps rt fb1 fb2 hsig hfb1 hfb2 j' hj'k (trunc1 w_call)
      hw_tr hwfDefs hrecPre tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' hpoly' vs1 vs2 hvs1 hvs2 hvals hargsOpen
    have hwfRtNone : wfValMapTy Δ none 0 rt = true := wfSemTy_to_wfValMapTy_none 0 hrtSem
    have hsemRtSh : WfSemTy Δ [ps.length] (shiftValTy sig.length rt) = true :=
      wfSemTy_shiftValTy sig.length hrtSem
    have hwfRtSome : wfValMapTy Δ (some vs1.length) 0 (shiftValTy sig.length rt) = true :=
      hvs1 ▸ wfSemTy_to_wfValMapTy_some hsemRtSh
    have hbodyAdapted := exprRelWith_congr_full
      (err2 := fun n wn u1 u2 => if _ : n < j1 + 1 then rawInterp Δ R n [] [] [] [] [] .top wn u1 u2 else False)
      (R2 := fun n wn u1 u2 =>
        if _ : n ≤ j1 + 1 then
          rawInterp Δ R n (ρT'.map SemTypeFam.rel) ρK' (ρR'.map SemSchema.toRaw) γ1 [vs1] rt wn u1 u2
        else False)
      (fun n hn _ _ _ htop => by
        have hlt : n < j1 + 1 := Nat.lt_trans hn hj'lt
        simp [hlt]; exact htop)
      (fun n hn wn u1 u2 hret => by
        have hle : n ≤ j1 + 1 := Nat.le_trans hn (Nat.le_succ_of_le hj')
        simp only [hle, ↓reduceDIte]
        have hretAssoc : interpSlice Δ R n ρT' ρK' ρR' (vs1 ++ (recVals1 ++ γ1)) []
            (openArrowTy vs1.length 0 (shiftValTy sig.length rt)) wn u1 u2 := by
          simpa only [List.append_assoc, hvs1] using hret
        have hcl1 := (interpSlice_openArrowTy_iff hwfΔ vs1 (γ1 := recVals1 ++ γ1) (α1 := []) hwfRtSome).mpr hretAssoc
        have hcl2 : interpSlice Δ R n ρT' ρK' ρR' (recVals1 ++ γ1) [vs1]
            (shiftValTy recVals1.length rt) wn u1 u2 := by
          rwa [hrv1Len]
        exact (interpSlice_shiftValTy_iff hwfΔ recVals1 (α1 := [vs1]) hwfRtNone).mpr hcl2)
      hbodyRel
    refine exprRelWith_step_pair rfl ?_
    intro j_step heq σ1 σ2 a1 a2 w_step hsat ha1 ha2
    injection heq with hjEq; subst hjEq
    dsimp only [w_step] at hsat ha1 ha2 ⊢
    have hlenEq1 : (arities.length == sbs1.length) = true := beq_iff_eq.mpr (harLen.trans hsbs1Len.symm)
    have hlenEq2 : (arities.length == sbs2.length) = true := beq_iff_eq.mpr (harLen.trans hsbs2Len.symm)
    have hvsEq1 : (vs1.length == ps.length) = true := beq_iff_eq.mpr hvs1
    have hvsEq2 : (vs2.length == ps.length) = true := beq_iff_eq.mpr hvs2
    have hsubEq2 : dynSubstList Δ (vs2 ++ mkDynRecLams arities sbs2)
        (dynSubst Δ (dynLiftN Δ (ps.length + sig.length) (dynSubstEnv γ2)) fb2) =
        dynSubstList Δ (vs2 ++ recVals2 ++ γ2) fb2 := by
      have hlenPre2 : (vs2 ++ mkDynRecLams arities sbs2).length = ps.length + sig.length := by
        simp [hvs2, mkDynRecLams_length, harLen]
      rw [← hlenPre2]
      exact dynSubstList_dynLiftN_eq_append Δ (vs2 ++ recVals2) γ2 fb2
    have hsubEq1 : dynSubstList Δ (vs1 ++ mkDynRecLams arities sbs1)
        (dynSubst Δ (dynLiftN Δ (ps.length + sig.length) (dynSubstEnv γ1)) fb1) =
        dynSubstList Δ (vs1 ++ recVals1 ++ γ1) fb1 := by
      have hlenPre1 : (vs1 ++ mkDynRecLams arities sbs1).length = ps.length + sig.length := by
        simp [hvs1, mkDynRecLams_length, harLen]
      rw [← hlenPre1]
      exact dynSubstList_dynLiftN_eq_append Δ (vs1 ++ recVals1) γ1 fb1
    have hs2 : dynStepFn Δ (wBase w_call).defs2 σ2 a2 (.app (.recLam arities sbs2 idx) vs2) =
        some (σ2, a2, .step (dynSubstList Δ (vs2 ++ recVals2 ++ γ2) fb2)) := by
      simp [dynStepFn, isDynVal, hall2, hlenEq2, harIdx, hsbs2Idx, hvsEq2, hsubEq2]
    have hs1 : dynStepFn Δ (wBase w_call).defs1 σ1 a1 (.app (.recLam arities sbs1 idx) vs1) =
        some (σ1, a1, .step (dynSubstList Δ (vs1 ++ recVals1 ++ γ1) fb1)) := by
      simp [dynStepFn, isDynVal, hall1, hlenEq1, harIdx, hsbs1Idx, hvsEq1, hsubEq1]
    exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w_call, hs2, .single rfl hs1,
      WExtKeepDefs.refl j' (trunc1 w_call), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbodyAdapted⟩

private theorem wfTy_wrapPolyBinders_compat {Δ : Adts} {ps : List Ty} {rt : Ty} :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)},
      checkPolyBindersWf ΓK.length pbs = true →
      (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR [] pbs
       WfTyList Δ tvars' ΓK' ΓR' ps = true ∧ WfTy Δ tvars' ΓK' ΓR' rt = true) →
      WfTy Δ tvars ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true
  | [], _, _, _, _, h => by simp [wrapPolyBinders, WfTy, h.1, h.2]
  | .ty :: bs, _, _, _, hpb, h => wfTy_wrapPolyBinders_compat (pbs := bs) hpb h
  | .key avoid :: bs, _, ΓK, _, hpb, h => by
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    have hlen : (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length = ΓK.length + 1 := by simp
    simp [wrapPolyBinders, WfTy, hpb.1, wfTy_wrapPolyBinders_compat (pbs := bs) (hlen ▸ hpb.2) h]
  | .row avoid :: bs, _, _, _, hpb, h => by
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    simp [wrapPolyBinders, WfTy, hpb.1, wfTy_wrapPolyBinders_compat (pbs := bs) hpb.2 h]

private theorem checkSigWf_getElem_compat {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      sig[idx]? = some (pbs, ps, rt) →
      WfTy Δ tvars ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true
  | [], _, _, _, _, _, hg => by simp at hg
  | (_, _, _) :: _, 0, _, _, _, hs, hg => by
    rcases Option.some.inj hg with ⟨rfl, rfl, rfl⟩
    simp only [checkSigWf, Bool.and_eq_true] at hs
    exact wfTy_wrapPolyBinders_compat hs.1.1 hs.1.2
  | _ :: rest, idx + 1, _, _, _, hs, hg => by
    simp only [checkSigWf, Bool.and_eq_true] at hs
    exact checkSigWf_getElem_compat (sig := rest) hs.2 hg

theorem interpSlice_recLam {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {sig : List RecSig} {ebs1 ebs2 : List DynExpr} {idx : Nat} {pArgs : List PolyArg}
    {pbs : List PolyBinder} {ps : List Ty} {rt resTy : Ty}
    (hlen1 : ebs1.length = sig.length)
    (hlen2 : ebs2.length = sig.length)
    (hcheckSig : checkSigWf Δ tvars ΓK ΓR sig = true)
    (hrefSig : WfRefineSig R D Γ.length sig = true)
    (hrefArgs : WfRefinePolyArgs R D Γ.length [] true pArgs = true)
    (hsig : sig[idx]? = some (pbs, ps, rt))
    (happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy)
    (hbodies : ∀ (idx0 : Nat) (pbs0 : List PolyBinder) (ps0 : List Ty) (rt0 : Ty) (fb1 fb2 : DynExpr),
      sig[idx0]? = some (pbs0, ps0, rt0) →
      ebs1[idx0]? = some fb1 →
      ebs2[idx0]? = some fb2 →
      ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
        WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
        WorldDefsWf Δ R j' wj →
        (∀ (rIdx : Nat) (t : Ty),
          (sigRecTys sig)[rIdx]? = some t →
          ∃ v1 v2,
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1))[rIdx]? = some v1 ∧
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2))[rIdx]? = some v2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            interpSlice Δ R j' ρT ρK ρR
              (mkDynRecLams (recSigArities sig)
                (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
              [] (shiftValTy sig.length t) wj v1 v2) →
        ∀ tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR',
          PolyEnvExt Δ R j' pbs0 tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' →
          ∀ (vs1 vs2 : List DynExpr),
            vs1.length = ps0.length →
            vs2.length = ps0.length →
            (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
              isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
            (∀ (i : Nat) (hp : i < ps0.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              interpSlice Δ R j' ρT' ρK' ρR'
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                [] (openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[i]'hp))) wj (vs1[i]'h1) (vs2[i]'h2)) →
            exprRel Δ R j' wj
              (fun n wn u1 u2 =>
                interpSlice Δ R n ρT' ρK' ρR'
                  (vs1 ++ mkDynRecLams (recSigArities sig)
                    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                  [] (openArrowTy ps0.length 0 (shiftValTy sig.length rt0)) wn u1 u2)
              (dynSubstList Δ
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                fb1)
              (dynSubstList Δ
                (vs2 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2) ++ γ2)
                fb2)) :
    interpSlice Δ R k ρT ρK ρR γ1 [] resTy w
      (dynSubstList Δ γ1 (.recLam (recSigArities sig) ebs1 idx))
      (dynSubstList Δ γ2 (.recLam (recSigArities sig) ebs2 idx)) := by
  have hsemSig := wfSemList_sigRecTys hcheckSig hrefSig
  have hw_self : WExt k (truncLe (Nat.le_refl k) w) w := by simpa using WExt.refl k w
  have hpoly := interpSlice_recGroup (Γ := Γ) hwfΔ hlen1 hlen2 hsemSig hbodies k (Nat.le_refl k) w hw_self idx pbs ps rt hsig
  have hwfWrap : WfTy Δ tvars ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true :=
    checkSigWf_getElem_compat hcheckSig hsig
  exact interpSlice_applyPolyArgs henv hT hR_env (wfTy_noOrderedRvar hwfWrap) hrefArgs happ hpoly

theorem exprRel_recLam {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {sig : List RecSig} {ebs1 ebs2 : List DynExpr} {idx : Nat} {pArgs : List PolyArg}
    {pbs : List PolyBinder} {ps : List Ty} {rt resTy : Ty}
    (hlen1 : ebs1.length = sig.length)
    (hlen2 : ebs2.length = sig.length)
    (hcheckSig : checkSigWf Δ tvars ΓK ΓR sig = true)
    (hrefSig : WfRefineSig R D Γ.length sig = true)
    (hrefArgs : WfRefinePolyArgs R D Γ.length [] true pArgs = true)
    (hsig : sig[idx]? = some (pbs, ps, rt))
    (happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy)
    (hbodies : ∀ (idx0 : Nat) (pbs0 : List PolyBinder) (ps0 : List Ty) (rt0 : Ty) (fb1 fb2 : DynExpr),
      sig[idx0]? = some (pbs0, ps0, rt0) →
      ebs1[idx0]? = some fb1 →
      ebs2[idx0]? = some fb2 →
      ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
        WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
        WorldDefsWf Δ R j' wj →
        (∀ (rIdx : Nat) (t : Ty),
          (sigRecTys sig)[rIdx]? = some t →
          ∃ v1 v2,
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1))[rIdx]? = some v1 ∧
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2))[rIdx]? = some v2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            interpSlice Δ R j' ρT ρK ρR
              (mkDynRecLams (recSigArities sig)
                (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
              [] (shiftValTy sig.length t) wj v1 v2) →
        ∀ tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR',
          PolyEnvExt Δ R j' pbs0 tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' →
          ∀ (vs1 vs2 : List DynExpr),
            vs1.length = ps0.length →
            vs2.length = ps0.length →
            (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
              isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
            (∀ (i : Nat) (hp : i < ps0.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              interpSlice Δ R j' ρT' ρK' ρR'
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                [] (openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[i]'hp))) wj (vs1[i]'h1) (vs2[i]'h2)) →
            exprRel Δ R j' wj
              (fun n wn u1 u2 =>
                interpSlice Δ R n ρT' ρK' ρR'
                  (vs1 ++ mkDynRecLams (recSigArities sig)
                    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                  [] (openArrowTy ps0.length 0 (shiftValTy sig.length rt0)) wn u1 u2)
              (dynSubstList Δ
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                fb1)
              (dynSubstList Δ
                (vs2 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2) ++ γ2)
                fb2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] resTy wj u1 u2)
      (dynSubstList Δ γ1 (.recLam (recSigArities sig) ebs1 idx))
      (dynSubstList Δ γ2 (.recLam (recSigArities sig) ebs2 idx)) := by
  have hv1 : isDynVal (dynSubstList Δ γ1 (.recLam (recSigArities sig) ebs1 idx)) = true := rfl
  have hv2 : isDynVal (dynSubstList Δ γ2 (.recLam (recSigArities sig) ebs2 idx)) = true := rfl
  exact exprRelWith_val hv1 hv2
    (interpSlice_recLam (Γ := Γ) hwfΔ henv hT hR_env hlen1 hlen2 hcheckSig hrefSig hrefArgs hsig happ hbodies)

theorem exprRel_letrec {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {sig : List RecSig} {ebs1 ebs2 : List DynExpr} {eb1 eb2 : DynExpr}
    {bodyTyInner : Ty}
    (hlen1 : ebs1.length = sig.length)
    (hlen2 : ebs2.length = sig.length)
    (hcheckSig : checkSigWf Δ tvars ΓK ΓR sig = true)
    (hrefSig : WfRefineSig R D Γ.length sig = true)
    (hsemBody : WfSemTy Δ [] bodyTyInner = true)
    (hnun : noInvUnresTy false (exitValBindersInTy sig.length .cov bodyTyInner) = true)
    (hbodies : ∀ (idx0 : Nat) (pbs0 : List PolyBinder) (ps0 : List Ty) (rt0 : Ty) (fb1 fb2 : DynExpr),
      sig[idx0]? = some (pbs0, ps0, rt0) →
      ebs1[idx0]? = some fb1 →
      ebs2[idx0]? = some fb2 →
      ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
        WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
        WorldDefsWf Δ R j' wj →
        (∀ (rIdx : Nat) (t : Ty),
          (sigRecTys sig)[rIdx]? = some t →
          ∃ v1 v2,
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1))[rIdx]? = some v1 ∧
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2))[rIdx]? = some v2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            interpSlice Δ R j' ρT ρK ρR
              (mkDynRecLams (recSigArities sig)
                (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
              [] (shiftValTy sig.length t) wj v1 v2) →
        ∀ tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR',
          PolyEnvExt Δ R j' pbs0 tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' →
          ∀ (vs1 vs2 : List DynExpr),
            vs1.length = ps0.length →
            vs2.length = ps0.length →
            (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
              isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
            (∀ (i : Nat) (hp : i < ps0.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              interpSlice Δ R j' ρT' ρK' ρR'
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                [] (openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[i]'hp))) wj (vs1[i]'h1) (vs2[i]'h2)) →
            exprRel Δ R j' wj
              (fun n wn u1 u2 =>
                interpSlice Δ R n ρT' ρK' ρR'
                  (vs1 ++ mkDynRecLams (recSigArities sig)
                    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                  [] (openArrowTy ps0.length 0 (shiftValTy sig.length rt0)) wn u1 u2)
              (dynSubstList Δ
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
                fb1)
              (dynSubstList Δ
                (vs2 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2) ++ γ2)
                fb2))
    (hmainBody : ∀ (j' : Nat) (hj : j' < k),
      (∀ (rIdx : Nat) (t : Ty),
        (sigRecTys sig)[rIdx]? = some t →
        ∃ v1 v2,
          (mkDynRecLams (recSigArities sig)
            (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1))[rIdx]? = some v1 ∧
          (mkDynRecLams (recSigArities sig)
            (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2))[rIdx]? = some v2 ∧
          isDynVal v1 = true ∧
          isDynVal v2 = true ∧
          interpSlice Δ R j' ρT ρK ρR
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
            [] (shiftValTy sig.length t) (truncLe (Nat.le_of_lt hj) w) v1 v2) →
      exprRel Δ R j' (truncLe (Nat.le_of_lt hj) w)
        (fun n wn u1 u2 =>
          interpSlice Δ R n ρT ρK ρR
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
            [] bodyTyInner wn u1 u2)
        (dynSubstList Δ
          (mkDynRecLams (recSigArities sig)
            (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) ebs1) ++ γ1)
          eb1)
        (dynSubstList Δ
          (mkDynRecLams (recSigArities sig)
            (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) ebs2) ++ γ2)
          eb2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 [] (exitValBindersInTy sig.length .cov bodyTyInner) wj u1 u2)
      (dynSubstList Δ γ1 (.letrec (recSigArities sig) ebs1 eb1))
      (dynSubstList Δ γ2 (.letrec (recSigArities sig) ebs2 eb2)) := by
  cases k with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ k' =>
    let arities := recSigArities sig
    have harLen : arities.length = sig.length := recSigArities_length sig
    let sbs1 := dynSubstBodies Δ arities sig.length (dynSubstEnv γ1) ebs1
    let sbs2 := dynSubstBodies Δ arities sig.length (dynSubstEnv γ2) ebs2
    let recVals1 := mkDynRecLams arities sbs1
    let recVals2 := mkDynRecLams arities sbs2
    have hrv1Len : recVals1.length = sig.length := (mkDynRecLams_length arities sbs1).trans harLen
    have hsemSig := wfSemList_sigRecTys hcheckSig hrefSig
    have hklt : k' < k' + 1 := Nat.lt_succ_self k'
    have htr1 : truncLe (Nat.le_of_lt hklt) w = trunc1 w := by
      simpa using (trunc1_truncLe_succ (Nat.le_refl k') w).symm.trans (by simp [truncLe])
    have hw_tr : WExt k' (truncLe (Nat.le_of_lt hklt) w) (truncLe (Nat.le_of_lt hklt) w) :=
      WExt.refl k' _
    have hrecGroup := interpSlice_recGroup (Γ := Γ) hwfΔ hlen1 hlen2 hsemSig hbodies
      k' (Nat.le_of_lt hklt) (truncLe (Nat.le_of_lt hklt) w) hw_tr
    have hrecPre : ∀ (rIdx : Nat) (t : Ty),
        (sigRecTys sig)[rIdx]? = some t →
        ∃ v1 v2,
          recVals1[rIdx]? = some v1 ∧
          recVals2[rIdx]? = some v2 ∧
          isDynVal v1 = true ∧
          isDynVal v2 = true ∧
          interpSlice Δ R k' ρT ρK ρR (recVals1 ++ γ1) [] (shiftValTy sig.length t)
            (truncLe (Nat.le_of_lt hklt) w) v1 v2 := by
      intro rIdx t ht
      obtain ⟨pbs0, ps0, rt0, hsig0, rfl⟩ := sigRecTys_getElem? sig rIdx t ht
      have hrLt : rIdx < arities.length := by
        rw [harLen]
        exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hsig0; cases hsig0)
      have hint0 := hrecGroup rIdx pbs0 ps0 rt0 hsig0
      have hsubR1 : dynSubstList Δ γ1 (.recLam arities ebs1 rIdx) = .recLam arities sbs1 rIdx := by
        dsimp only [dynSubstList, dynSubst, sbs1]; rw [harLen]
      have hsubR2 : dynSubstList Δ γ2 (.recLam arities ebs2 rIdx) = .recLam arities sbs2 rIdx := by
        dsimp only [dynSubstList, dynSubst, sbs2]; rw [harLen]
      rw [hsubR1, hsubR2] at hint0
      have hsemT : WfSemTy Δ [] (wrapPolyBinders pbs0 (.arrow ps0 rt0)) = true :=
        wfSemTy_of_getElem hsemSig.1 ht
      have hwfTMap : wfValMapTy Δ none 0 (wrapPolyBinders pbs0 (.arrow ps0 rt0)) = true :=
        wfSemTy_to_wfValMapTy_none 0 hsemT
      have hintSh := (interpSlice_shiftValTy_iff hwfΔ recVals1 hwfTMap).mp hint0
      rw [hrv1Len] at hintSh
      exact ⟨.recLam arities sbs1 rIdx, .recLam arities sbs2 rIdx,
        mkDynRecLams_getElem? arities sbs1 hrLt, mkDynRecLams_getElem? arities sbs2 hrLt,
        rfl, rfl, hintSh⟩
    have hbody0 := hmainBody k' hklt hrecPre
    rw [htr1] at hbody0
    have hwfBodyMap : wfValMapTy Δ none 0 bodyTyInner = true := wfSemTy_to_wfValMapTy_none 0 hsemBody
    have hnun' : noInvUnresTy false (exitValBindersInTy recVals1.length .cov bodyTyInner) = true := by
      rwa [hrv1Len]
    have hbodyOut := exprRelWith_congr_full (fun _ _ _ _ _ h => h)
      (fun n _ wn u1 u2 hret => by
        have hout := interpSlice_exitValBinders_cov hwfΔ recVals1 hwfBodyMap hnun' hret
        rwa [hrv1Len] at hout)
      hbody0
    refine exprRelWith_step_pair rfl ?_
    intro k0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
    injection heq with hk0; subst hk0
    dsimp only [w1] at hsat ha1 ha2 ⊢
    have heqLet2 : dynSubstList Δ γ2 (.letrec arities ebs2 eb2) =
        .letrec arities sbs2 (dynSubst Δ (dynLiftN Δ sig.length (dynSubstEnv γ2)) eb2) := by
      dsimp only [dynSubstList, dynSubst, sbs2]; rw [harLen]
    have heqLet1 : dynSubstList Δ γ1 (.letrec arities ebs1 eb1) =
        .letrec arities sbs1 (dynSubst Δ (dynLiftN Δ sig.length (dynSubstEnv γ1)) eb1) := by
      dsimp only [dynSubstList, dynSubst, sbs1]; rw [harLen]
    have hsubB2 : dynSubstList Δ recVals2 (dynSubst Δ (dynLiftN Δ sig.length (dynSubstEnv γ2)) eb2) =
        dynSubstList Δ (recVals2 ++ γ2) eb2 := by
      have hrv2Len : recVals2.length = sig.length := (mkDynRecLams_length arities sbs2).trans harLen
      rw [← hrv2Len]; exact dynSubstList_dynLiftN_eq_append Δ recVals2 γ2 eb2
    have hsubB1 : dynSubstList Δ recVals1 (dynSubst Δ (dynLiftN Δ sig.length (dynSubstEnv γ1)) eb1) =
        dynSubstList Δ (recVals1 ++ γ1) eb1 := by
      rw [← hrv1Len]; exact dynSubstList_dynLiftN_eq_append Δ recVals1 γ1 eb1
    have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (dynSubstList Δ γ2 (.letrec arities ebs2 eb2)) =
        some (σ2, a2, .step (dynSubstList Δ (recVals2 ++ γ2) eb2)) := by
      rw [heqLet2]; dsimp only [dynStepFn]; rw [hsubB2]
    have hs1 : dynStepFn Δ (wBase w).defs1 σ1 a1 (dynSubstList Δ γ1 (.letrec arities ebs1 eb1)) =
        some (σ1, a1, .step (dynSubstList Δ (recVals1 ++ γ1) eb1)) := by
      rw [heqLet1]; dsimp only [dynStepFn]; rw [hsubB1]
    have hnv1 : isDynVal (dynSubstList Δ γ1 (.letrec arities ebs1 eb1)) = false := by
      rw [heqLet1]; rfl
    exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w, hs2, .single hnv1 hs1,
      WExtKeepDefs.refl k' (trunc1 w), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbodyOut⟩

def casesScrutCtx (Δ : Adts) (adtId : Nat)
    (branches : List (Nat × DynExpr)) (elseBr : Option DynExpr) : DynEvalCtx Δ where
  K := fun s => .cases_ adtId s branches elseBr
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

private theorem isDynValList_forall :
    ∀ {vs : List DynExpr}, isDynValList vs = true → ∀ v ∈ vs, isDynVal v = true
  | [], _, _, hm => nomatch hm
  | v :: rest, h, x, hm => by
    simp only [isDynValList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact isDynValList_forall h.2 x htl

private theorem findDynCasesBranch_dynSubstBranches (Δ : Adts) (adtId : Nat) (σ : Nat → DynExpr) :
    ∀ (brs : List (Nat × DynExpr)) (varIdx : Nat),
      findDynCasesBranch (dynSubstBranches Δ adtId σ brs) varIdx =
        (findDynCasesBranch brs varIdx).map (dynSubst Δ (dynLiftN Δ (branchArity Δ adtId varIdx) σ))
  | [], _ => rfl
  | (vi, _) :: rest, varIdx => by
    dsimp only [dynSubstBranches, findDynCasesBranch]
    by_cases heq : (vi == varIdx) = true
    · have hvEq : vi = varIdx := LawfulBEq.eq_of_beq heq
      subst hvEq
      simp
    · simp [heq, findDynCasesBranch_dynSubstBranches Δ adtId σ rest varIdx]

private theorem noFreeArrowParam_of_wfRefineTyList_compat {R : Refines} {D : Defs} {vd : Nat} {au : Bool} :
    ∀ {ts : List Ty}, WfRefineTyList R D vd [] au ts = true → ∀ u ∈ ts, noFreeArrowParam 0 u = true
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    simp only [WfRefineTyList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact wfRefineTy_noFreeArrowParam _ h.1
    · exact noFreeArrowParam_of_wfRefineTyList_compat h.2 _ htl

private theorem findDynCasesBranch_erase_pair :
    ∀ (brs1 brs2 : List (Nat × Expr)) (varIdx : Nat),
      brs1.map Prod.fst = brs2.map Prod.fst →
      ((findDynCasesBranch (eraseExprBranches brs1) varIdx = none ∧
        findDynCasesBranch (eraseExprBranches brs2) varIdx = none) ∨
       ∃ (idx : Nat) (b1 b2 : Expr),
         brs1[idx]? = some (varIdx, b1) ∧
         brs2[idx]? = some (varIdx, b2) ∧
         findDynCasesBranch (eraseExprBranches brs1) varIdx = some (eraseExpr b1) ∧
         findDynCasesBranch (eraseExprBranches brs2) varIdx = some (eraseExpr b2))
  | [], [], _, _ => Or.inl ⟨rfl, rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | (vi1, b1) :: rest1, (vi2, b2) :: rest2, varIdx, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hvi, hrest⟩
    subst hvi
    dsimp only [eraseExprBranches, findDynCasesBranch]
    by_cases heq : (vi1 == varIdx) = true
    · have hvEq : vi1 = varIdx := LawfulBEq.eq_of_beq heq
      subst hvEq
      exact Or.inr ⟨0, b1, b2, rfl, rfl, by simp, by simp⟩
    · rcases findDynCasesBranch_erase_pair rest1 rest2 varIdx hrest with ⟨hn1, hn2⟩ | ⟨idx, x1, x2, hg1, hg2, hf1, hf2⟩
      · exact Or.inl ⟨by simp [heq, hn1], by simp [heq, hn2]⟩
      · exact Or.inr ⟨idx + 1, x1, x2, hg1, hg2, by simp [heq, hf1], by simp [heq, hf2]⟩

private theorem findDynCasesBranch_isSome_of_any :
    ∀ (brs : List (Nat × Expr)) (varIdx : Nat),
      brs.any (fun b => b.1 == varIdx) = true →
      (findDynCasesBranch (eraseExprBranches brs) varIdx).isSome = true
  | [], _, h => by simp at h
  | (vi, _) :: rest, varIdx, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    dsimp only [eraseExprBranches, findDynCasesBranch]
    by_cases heq : (vi == varIdx) = true
    · simp [heq]
    · rcases h with h1 | h2
      · exact absurd h1 (by simp [heq])
      · simp [heq, findDynCasesBranch_isSome_of_any rest varIdx h2]

private theorem zip_snd_eq_of_length :
    ∀ (vars : List Variance) (ts : List Ty),
      ts.length = vars.length →
      (vars.zip ts).map Prod.snd = ts
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: vs, t :: ts, h => congrArg (t :: ·) (zip_snd_eq_of_length vs ts (Nat.succ.inj h))

theorem exprRel_cases_ {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D = true)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {valDepth : Nat}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {adtId : Nat} {adt : AdtDecl} {tyArgs : List Ty} {retTy sTy : Ty}
    {s1 s2 : Expr} {brs1 brs2 : List (Nat × Expr)} {eb1 eb2 : Option Expr}
    (hadt : Δ[adtId]? = some adt)
    (hlenTy : tyArgs.length = adt.variances.length)
    (hrefArgs : WfRefineTyList R D valDepth [] true tyArgs = true)
    (hsemRet : WfSemTy Δ [] retTy = true)
    (hmcVars : adt.variants.all (fun vd => wfMuValClosedList (instantiateVariantFields vd tyArgs)) = true)
    (hsemPreArgs : ∀ x ∈ tyArgs, WfSemPreTy Δ [] x = true ∧ noOrderedRvar x = true)
    (hwfSTy : WfSubTy Δ ΓK ΓR sTy = true)
    (hwfData : WfSubTy Δ ΓK ΓR (.data adtId (adt.variances.zip tyArgs)) = true)
    (hsubScrut : strictSubCheck subCheckFuel sTy (.data adtId (adt.variances.zip tyArgs)) = true)
    (hbrFst : brs1.map Prod.fst = brs2.map Prod.fst)
    (hscrut : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] sTy).rel
      (dynSubstList Δ γ1 (eraseExpr s1)) (dynSubstList Δ γ2 (eraseExpr s2)))
    (hbranches : ∀ (bIdx varIdx : Nat) (vdecl : VariantDecl) (b1 b2 : Expr),
      brs1[bIdx]? = some (varIdx, b1) →
      brs2[bIdx]? = some (varIdx, b2) →
      adt.variants[varIdx]? = some vdecl →
      let inst := instantiateVariantFields vdecl tyArgs
      let m := inst.length
      ∀ (j' : Nat) (hj : j' < k) (wj : World j') (vs1 vs2 : List DynExpr),
        WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
        vs1.length = m →
        vs2.length = m →
        (∀ x ∈ vs1, isDynVal x = true) →
        (∀ x ∈ vs2, isDynVal x = true) →
        (∀ (i : Nat) (hi : i < m) (h1 : i < vs1.length) (h2 : i < vs2.length),
          interpSlice Δ R j' ρT ρK ρR (vs1 ++ γ1) [] (shiftValTy m (inst[i]'hi)) wj (vs1[i]'h1) (vs2[i]'h2)) →
        LocalFactHolds Δ (wBase wj).defs1 (vs1 ++ γ1)
          (.casesMatch (vcShiftExpr Δ m s1) adtId varIdx (List.range m)) →
        exprRel Δ R j' wj
          (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR (vs1 ++ γ1) [] (shiftValTy m retTy) wn u1 u2)
          (dynSubstList Δ (vs1 ++ γ1) (eraseExpr b1))
          (dynSubstList Δ (vs2 ++ γ2) (eraseExpr b2)))
    (helse : (eb1 = none ∧ eb2 = none ∧ branchesCoverAll adt.variants.length brs1 = true) ∨
      ∃ e1 e2,
        eb1 = some e1 ∧
        eb2 = some e2 ∧
        ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
          WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
          exprRel Δ R j' wj
            (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR γ1 [] retTy wn u1 u2)
            (dynSubstList Δ γ1 (eraseExpr e1))
            (dynSubstList Δ γ2 (eraseExpr e2))) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] retTy wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.cases_ adtId tyArgs retTy s1 brs1 eb1)))
      (dynSubstList Δ γ2 (eraseExpr (.cases_ adtId tyArgs retTy s2 brs2 eb2))) := by
  let sbrs1 := dynSubstBranches Δ adtId (dynSubstEnv γ1) (eraseExprBranches brs1)
  let sbrs2 := dynSubstBranches Δ adtId (dynSubstEnv γ2) (eraseExprBranches brs2)
  let seb1 := dynSubstOpt Δ (dynSubstEnv γ1) (eraseExprOpt eb1)
  let seb2 := dynSubstOpt Δ (dynSubstEnv γ2) (eraseExprOpt eb2)
  change exprRel Δ R k w _
    ((casesScrutCtx Δ adtId sbrs1 seb1).K (dynSubstList Δ γ1 (eraseExpr s1)))
    ((casesScrutCtx Δ adtId sbrs2 seb2).K (dynSubstList Δ γ2 (eraseExpr s2)))
  refine exprRelWith_bind_trace (casesScrutCtx Δ adtId sbrs1 seb1) (casesScrutCtx Δ adtId sbrs2 seb2) hscrut ?_
  intro j hjk w' v1 v2 hkeep hv1 hv2 htrace hsRel
  have hdata : interpSlice Δ R j ρT ρK ρR γ1 [] (.data adtId (adt.variances.zip tyArgs)) w' v1 v2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfSTy hwfData hsubScrut henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hsRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    have hj'lt : j' < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hjk
    dsimp only [interpSlice, interpFam] at hdata
    rw [rawInterp_data] at hdata
    rcases hdata with ⟨_, adt0, varIdx, id1, id2, vdecl, vs1, vs2, hadt0, hvar, rfl, rfl, hl1, hl2, _, hfields, _⟩
    have hadtEq : adt0 = adt := Option.some.inj (hadt0.symm.trans hadt)
    subst adt0
    have hvList1 : isDynValList vs1 = true := hv1
    have hvList2 : isDynValList vs2 = true := hv2
    have hall1 := isDynValList_forall hvList1
    have hall2 := isDynValList_forall hvList2
    let inst := instantiateVariantFields vdecl tyArgs
    let m := inst.length
    have hmEq : m = vdecl.fields.length := by simp [m, inst, instantiateVariantFields]
    have hbaEq : branchArity Δ adtId varIdx = m := by
      simp [branchArity, hadt, hvar, hmEq]
    have hkeepTr : WExtKeepDefs j' (truncLe (Nat.le_of_lt hj'lt) w) (trunc1 w') := by
      have h1 := trunc1_mono_keepDefs hkeep
      rwa [trunc1_truncLe_of_lt hj'lt hjk w] at h1
    have hwfF := wfAdtFieldsSem_of_wfAdts_and_refines hwfΔ hwfRefFull
    have hmcVd := List.all_eq_true.mp hmcVars vdecl (List.mem_of_getElem? hvar)
    have hsemInst := wfSemList_instantiateVariantFields hwfF hadt (List.mem_of_getElem? hvar) hsemPreArgs hmcVd
    have hnfArgs : ∀ u ∈ tyArgs, noFreeArrowParam 0 u = true :=
      noFreeArrowParam_of_wfRefineTyList_compat hrefArgs
    have hzipSnd := zip_snd_eq_of_length adt.variances tyArgs hlenTy
    have hArgEnvEq : RawEnvEqUpTo j'
        ((adt.variances.zip tyArgs).map (fun (_, argTy) => fun n wn u1 u2 =>
          if _ : n < j' + 1 then rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] argTy wn u1 u2
          else False))
        ((tyArgs.map (interpFam Δ R ρT ρK ρR γ1 [])).map SemTypeFam.rel) := by
      intro idx n hn wn x1 x2
      have hnlt : n < j' + 1 := Nat.lt_succ_of_le hn
      by_cases hidx : idx < tyArgs.length
      · have hidxZ : idx < (adt.variances.zip tyArgs).length := by
          have hl : (adt.variances.zip tyArgs).length = tyArgs.length := by
            have := congrArg List.length hzipSnd; simpa using this
          omega
        have hg1 : ((adt.variances.zip tyArgs).map (fun (_, argTy) => fun n wn u1 u2 =>
            if _ : n < j' + 1 then rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] argTy wn u1 u2
            else False)).getD idx botRawFam =
            (fun n wn u1 u2 =>
              if _ : n < j' + 1 then rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] (tyArgs[idx]'hidx) wn u1 u2
              else False) := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidxZ]
        have hg2 : ((tyArgs.map (interpFam Δ R ρT ρK ρR γ1 [])).map SemTypeFam.rel).getD idx botRawFam =
            (interpFam Δ R ρT ρK ρR γ1 [] (tyArgs[idx]'hidx)).rel := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
        rw [hg1, hg2]
        simp [hnlt, interpFam]
      · have hge : tyArgs.length ≤ idx := Nat.le_of_not_lt hidx
        have hgeZ : (adt.variances.zip tyArgs).length ≤ idx := by
          have hl : (adt.variances.zip tyArgs).length = tyArgs.length := by
            have := congrArg List.length hzipSnd; simpa using this
          omega
        simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge, List.getElem?_eq_none hgeZ]
    have hvsShifted : ∀ (i : Nat) (hi : i < m) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT ρK ρR (vs1 ++ γ1) [] (shiftValTy m (inst[i]'hi)) (trunc1 w') (vs1[i]'h1) (vs2[i]'h2) := by
      intro i hi h1 h2
      have hf : i < vdecl.fields.length := hmEq ▸ hi
      have hraw := (rawInterp_congr_env hArgEnvEq (RawRowEnvEqUpTo.refl j' [])).mp (hfields i hf h1 h2)
      obtain ⟨hwfFt, _, hnlFt⟩ := adtField_wf_and_noLocal hwfΔ hwfRefFull hadt hvar i hf
      have hwfFt' : WfTy Δ tyArgs.length [] [] (vdecl.fields[i]'hf).2 = true := hlenTy ▸ hwfFt
      have hinstEq : inst[i]'hi = substTyList tyArgs (vdecl.fields[i]'hf).2 := by
        simp [inst, instantiateVariantFields]
      have hintUnsh : interpSlice Δ R j' ρT ρK ρR γ1 [] (inst[i]'hi) (trunc1 w') (vs1[i]'h1) (vs2[i]'h2) := by
        rw [hinstEq]
        exact (interpSlice_adtField_substTyList_iff hwfFt' hnlFt hnfArgs).mpr hraw
      have hsemI : WfSemTy Δ [] (inst[i]'hi) = true :=
        wfSemTy_of_getElem hsemInst (List.getElem?_eq_getElem hi)
      have hwfMapI : wfValMapTy Δ none 0 (inst[i]'hi) = true := wfSemTy_to_wfValMapTy_none 0 hsemI
      have hsh := (interpSlice_shiftValTy_iff hwfΔ vs1 hwfMapI).mp hintUnsh
      rwa [hl1, ← hmEq] at hsh
    have hfactMatch : LocalFactHolds Δ (wBase (trunc1 w')).defs1 (vs1 ++ γ1)
        (.casesMatch (vcShiftExpr Δ m s1) adtId varIdx (List.range m)) := by
      rcases htrace with ⟨σ0, σ1', a0, a1', hstar⟩
      have hvs1M : vs1.length = m := hl1.trans hmEq.symm
      refine ⟨some id1, vs1, by simp [hvs1M], ?_, (wBase w').defs1,
        by simp [wBase_trunc1], σ0, σ1', a0, a1', ?_⟩
      · intro p hp
        simp only [List.length_range] at hp
        have hpVs : p < vs1.length := hvs1M ▸ hp
        have hpApp : p < (vs1 ++ γ1).length := by simp; omega
        refine ⟨p, List.getElem?_range hp, ?_⟩
        rw [List.getElem?_eq_getElem hpApp, List.getElem?_eq_getElem hpVs, List.getElem_append_left hpVs]
      · have hshEq : dynSubstList Δ (vs1 ++ γ1) (eraseExpr (vcShiftExpr Δ m s1)) =
            dynSubstList Δ γ1 (eraseExpr s1) := by
          rw [← hvs1M]; exact dynSubstList_vcShiftExpr Δ vs1 γ1 s1
        rw [hshEq]; exact hstar
    rcases findDynCasesBranch_erase_pair brs1 brs2 varIdx hbrFst with ⟨hnone1, hnone2⟩ | ⟨bIdx, b1, b2, hgb1, hgb2, hfb1, hfb2⟩
    · have hsbr1None : findDynCasesBranch sbrs1 varIdx = none := by
        dsimp only [sbrs1]; rw [findDynCasesBranch_dynSubstBranches, hnone1]; rfl
      have hsbr2None : findDynCasesBranch sbrs2 varIdx = none := by
        dsimp only [sbrs2]; rw [findDynCasesBranch_dynSubstBranches, hnone2]; rfl
      rcases helse with ⟨_, _, hcov⟩ | ⟨e1, e2, heb1, heb2, helseRel⟩
      · have hvarLt : varIdx < adt.variants.length :=
          Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hvar; cases hvar)
        have hany := List.all_eq_true.mp hcov varIdx (List.mem_range.mpr hvarLt)
        have his := findDynCasesBranch_isSome_of_any brs1 varIdx hany
        rw [hnone1] at his; cases his
      · subst heb1 heb2
        have heRel := helseRel j' hj'lt (trunc1 w') hkeepTr
        refine exprRelWith_step_pair rfl ?_
        intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
        injection heq with hj0; subst hj0
        dsimp only [w1] at hsat ha1 ha2 ⊢
        have hs2 : dynStepFn Δ (wBase w').defs2 σ2 a2
            ((casesScrutCtx Δ adtId sbrs2 seb2).K (.adtCtor adtId varIdx (some id2) vs2)) =
            some (σ2, a2, .step (dynSubstList Δ γ2 (eraseExpr e2))) := by
          dsimp only [casesScrutCtx, seb2, eraseExprOpt, dynSubstOpt, dynSubstList]
          simp [dynStepFn, isDynVal, hvList2, hsbr2None]
        have hs1 : dynStepFn Δ (wBase w').defs1 σ1 a1
            ((casesScrutCtx Δ adtId sbrs1 seb1).K (.adtCtor adtId varIdx (some id1) vs1)) =
            some (σ1, a1, .step (dynSubstList Δ γ1 (eraseExpr e1))) := by
          dsimp only [casesScrutCtx, seb1, eraseExprOpt, dynSubstOpt, dynSubstList]
          simp [dynStepFn, isDynVal, hvList1, hsbr1None]
        exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w', hs2, .single rfl hs1,
          WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, heRel⟩
    · have hsbr1Some : findDynCasesBranch sbrs1 varIdx =
          some (dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ1)) (eraseExpr b1)) := by
        dsimp only [sbrs1]; rw [findDynCasesBranch_dynSubstBranches, hfb1, hbaEq]; rfl
      have hsbr2Some : findDynCasesBranch sbrs2 varIdx =
          some (dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ2)) (eraseExpr b2)) := by
        dsimp only [sbrs2]; rw [findDynCasesBranch_dynSubstBranches, hfb2, hbaEq]; rfl
      have hvs1M : vs1.length = m := hl1.trans hmEq.symm
      have hvs2M : vs2.length = m := hl2.trans hmEq.symm
      have hbrRel := hbranches bIdx varIdx vdecl b1 b2 hgb1 hgb2 hvar j' hj'lt (trunc1 w')
        vs1 vs2 hkeepTr hvs1M hvs2M hall1 hall2 hvsShifted hfactMatch
      have hwfRetMap : wfValMapTy Δ none 0 retTy = true := wfSemTy_to_wfValMapTy_none 0 hsemRet
      have hbrOut := exprRelWith_congr_full (fun _ _ _ _ _ h => h)
        (fun n _ wn u1 u2 hret => by
          have hret' : interpSlice Δ R n ρT ρK ρR (vs1 ++ γ1) [] (shiftValTy vs1.length retTy) wn u1 u2 := by
            rwa [hvs1M]
          exact (interpSlice_shiftValTy_iff hwfΔ vs1 hwfRetMap).mpr hret')
        hbrRel
      refine exprRelWith_step_pair rfl ?_
      intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
      injection heq with hj0; subst hj0
      dsimp only [w1] at hsat ha1 ha2 ⊢
      have hsub2 : dynSubstList Δ vs2 (dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ2)) (eraseExpr b2)) =
          dynSubstList Δ (vs2 ++ γ2) (eraseExpr b2) := by
        rw [← hvs2M]; exact dynSubstList_dynLiftN_eq_append Δ vs2 γ2 (eraseExpr b2)
      have hsub1 : dynSubstList Δ vs1 (dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ1)) (eraseExpr b1)) =
          dynSubstList Δ (vs1 ++ γ1) (eraseExpr b1) := by
        rw [← hvs1M]; exact dynSubstList_dynLiftN_eq_append Δ vs1 γ1 (eraseExpr b1)
      have hs2 : dynStepFn Δ (wBase w').defs2 σ2 a2
          ((casesScrutCtx Δ adtId sbrs2 seb2).K (.adtCtor adtId varIdx (some id2) vs2)) =
          some (σ2, a2, .step (dynSubstList Δ (vs2 ++ γ2) (eraseExpr b2))) := by
        dsimp only [casesScrutCtx]
        simp [dynStepFn, isDynVal, hvList2, hsbr2Some, hsub2]
      have hs1 : dynStepFn Δ (wBase w').defs1 σ1 a1
          ((casesScrutCtx Δ adtId sbrs1 seb1).K (.adtCtor adtId varIdx (some id1) vs1)) =
          some (σ1, a1, .step (dynSubstList Δ (vs1 ++ γ1) (eraseExpr b1))) := by
        dsimp only [casesScrutCtx]
        simp [dynStepFn, isDynVal, hvList1, hsbr1Some, hsub1]
      exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w', hs2, .single rfl hs1,
        WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbrOut⟩

def appFnCtx (Δ : Adts) (args : List DynExpr) : DynEvalCtx Δ where
  K := fun fn => .app fn args
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def appArgCtx (Δ : Adts) {fn : DynExpr} (hfn : isDynVal fn = true) : ArgListCtx Δ where
  K := fun args => .app fn args
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, hfn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, hfn, h]

private theorem exprRel_argList_trace_aux {Δ : Adts} {R : Refines} (C1 C2 : ArgListCtx Δ) :
    ∀ (Rs_rem : List SemTypeFam) (es1 es2 : List DynExpr)
      {k : Nat} {w : World k}
      {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      (Rs_pre : List SemTypeFam) (es1_pre vs1 vs2 : List DynExpr),
      es1.length = Rs_rem.length →
      es2.length = Rs_rem.length →
      es1_pre.length = Rs_pre.length →
      vs1.length = Rs_pre.length →
      vs2.length = Rs_pre.length →
      (∀ v ∈ vs1, isDynVal v = true) →
      (∀ v ∈ vs2, isDynVal v = true) →
      (∀ (i : Nat) (he : i < es1_pre.length) (hv : i < vs1.length),
        ∃ σ0 σ1' a0 a1', DynStepFnStar Δ (wBase w).defs1 σ0 a0 (es1_pre[i]'he) σ1' a1' (vs1[i]'hv)) →
      (∀ (i : Nat) (hi : i < Rs_pre.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        (Rs_pre[i]'hi).rel k w (vs1[i]'h1) (vs2[i]'h2)) →
      (∀ (i : Nat) (hi : i < Rs_rem.length) (h1 : i < es1.length) (h2 : i < es2.length)
        (j : Nat) (hjk : j ≤ k) (w1 : World j),
        WExtKeepDefs j (truncLe hjk w) w1 →
        exprRel Δ R j w1 (Rs_rem[i]'hi).rel (es1[i]'h1) (es2[i]'h2)) →
      (∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (all1 all2 : List DynExpr),
        WExtKeepDefs j (truncLe hjk w) w' →
        all1.length = (Rs_pre ++ Rs_rem).length →
        all2.length = (Rs_pre ++ Rs_rem).length →
        (∀ v ∈ all1, isDynVal v = true) →
        (∀ v ∈ all2, isDynVal v = true) →
        (∀ (i : Nat) (he : i < (es1_pre ++ es1).length) (hv : i < all1.length),
          ∃ σ0 σ1' a0 a1', DynStepFnStar Δ (wBase w').defs1 σ0 a0 ((es1_pre ++ es1)[i]'he) σ1' a1' (all1[i]'hv)) →
        (∀ (i : Nat) (hi : i < (Rs_pre ++ Rs_rem).length) (h1 : i < all1.length) (h2 : i < all2.length),
          ((Rs_pre ++ Rs_rem)[i]'hi).rel j w' (all1[i]'h1) (all2[i]'h2)) →
        exprRel Δ R j w' Q (C1.K all1) (C2.K all2)) →
      exprRel Δ R k w Q (C1.K (vs1 ++ es1)) (C2.K (vs2 ++ es2))
  | [], [], [], _, w, _, _, _, vs1, vs2, _, _, _, hlen1, hlen2, hvs1, hvs2, htrPre, hpreRel, _, hAll => by
    simp only [List.append_nil] at hAll ⊢
    exact hAll _ (Nat.le_refl _) w vs1 vs2 (by simpa using WExtKeepDefs.refl _ w) hlen1 hlen2 hvs1 hvs2 htrPre hpreRel
  | [], _ :: _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => by simp at h1
  | [], [], _ :: _, _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _, _, _ => by simp at h2
  | _ :: _, [], _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _, _, _ => by simp at h2
  | Rf :: Rs_rem, e1 :: rest1, e2 :: rest2, k, w, Q, Rs_pre, es1_pre, vs1, vs2,
      he1, he2, hePre, hlen1, hlen2, hvs1, hvs2, htrPre, hpreRel, hremRel, hAll => by
    have hkeepSelf : WExtKeepDefs k (truncLe (Nat.le_refl k) w) w := by
      simpa using WExtKeepDefs.refl k w
    have hhead : exprRel Δ R k w Rf.rel e1 e2 :=
      hremRel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        k (Nat.le_refl k) w hkeepSelf
    refine exprRelWith_bind_trace (C1.focus hvs1 rest1) (C2.focus hvs2 rest2) hhead ?_
    intro j hjk w1 v1 v2 hkeep1 hv1 hv2 htrHead hvRel
    have hvs1' : ∀ u ∈ vs1 ++ [v1], isDynVal u = true := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hvs1 u h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv1
    have hvs2' : ∀ u ∈ vs2 ++ [v2], isDynVal u = true := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hvs2 u h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv2
    have hdEq : (wBase w1).defs1 = (wBase w).defs1 := by
      simpa [wBase_truncLe] using hkeep1.2.1
    have htrPre' : ∀ (i : Nat) (he : i < (es1_pre ++ [e1]).length) (hv : i < (vs1 ++ [v1]).length),
        ∃ σ0 σ1' a0 a1', DynStepFnStar Δ (wBase w1).defs1 σ0 a0 ((es1_pre ++ [e1])[i]'he) σ1' a1' ((vs1 ++ [v1])[i]'hv) := by
      intro i he hv
      by_cases hlt : i < es1_pre.length
      · have hltV : i < vs1.length := hlen1 ▸ hePre ▸ hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hltV]
        rw [hdEq]; exact htrPre i hlt hltV
      · have hiEq : i = es1_pre.length := by simp at he; omega
        subst hiEq
        have hgeE : es1_pre.length ≤ es1_pre.length := Nat.le_refl _
        have hgeV : vs1.length ≤ es1_pre.length := by omega
        have heqV : es1_pre.length - vs1.length = 0 := by omega
        rw [List.getElem_append_right hgeE, List.getElem_append_right hgeV]
        simp only [Nat.sub_self, heqV, List.getElem_singleton]
        exact htrHead
    have hpreRel' : ∀ (i : Nat) (hi : i < (Rs_pre ++ [Rf]).length)
        (h1 : i < (vs1 ++ [v1]).length) (h2 : i < (vs2 ++ [v2]).length),
        ((Rs_pre ++ [Rf])[i]'hi).rel j w1 ((vs1 ++ [v1])[i]'h1) ((vs2 ++ [v2])[i]'h2) := by
      intro i hi h1 h2
      by_cases hlt : i < Rs_pre.length
      · have hlt1 : i < vs1.length := hlen1 ▸ hlt
        have hlt2 : i < vs2.length := hlen2 ▸ hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hlt1, List.getElem_append_left hlt2]
        exact (Rs_pre[i]'hlt).mono hkeep1.1 ((Rs_pre[i]'hlt).antiLe hjk (hpreRel i hlt hlt1 hlt2))
      · have heq : i = Rs_pre.length := by simp at hi; omega
        subst heq
        have hgeR : Rs_pre.length ≤ Rs_pre.length := Nat.le_refl _
        have hge1 : vs1.length ≤ Rs_pre.length := by omega
        have hge2 : vs2.length ≤ Rs_pre.length := by omega
        rw [List.getElem_append_right hgeR, List.getElem_append_right hge1, List.getElem_append_right hge2]
        simp only [Nat.sub_self, hlen1, hlen2, List.getElem_singleton]
        exact hvRel
    have hremRel' : ∀ (i : Nat) (hi : i < Rs_rem.length)
        (h1 : i < rest1.length) (h2 : i < rest2.length)
        (m : Nat) (hmj : m ≤ j) (w2 : World m),
        WExtKeepDefs m (truncLe hmj w1) w2 →
        exprRel Δ R m w2 (Rs_rem[i]'hi).rel (rest1[i]'h1) (rest2[i]'h2) := by
      intro i hi h1 h2 m hmj w2 hkeep2
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hremRel (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        m (Nat.le_trans hmj hjk) w2 hkeepTot
    have heq1 : vs1 ++ v1 :: rest1 = (vs1 ++ [v1]) ++ rest1 := by simp
    have heq2 : vs2 ++ v2 :: rest2 = (vs2 ++ [v2]) ++ rest2 := by simp
    change exprRel Δ R j w1 Q (C1.K (vs1 ++ v1 :: rest1)) (C2.K (vs2 ++ v2 :: rest2))
    rw [heq1, heq2]
    refine exprRel_argList_trace_aux C1 C2 Rs_rem rest1 rest2 (Rs_pre ++ [Rf]) (es1_pre ++ [e1])
      (vs1 ++ [v1]) (vs2 ++ [v2])
      (Nat.succ.inj he1) (Nat.succ.inj he2) (by simp [hePre]) (by simp [hlen1]) (by simp [hlen2])
      hvs1' hvs2' htrPre' hpreRel' hremRel' ?_
    intro m hmj w2 all1 all2 hkeep2 hall1 hall2 hval1 hval2 htrAll hallRel
    simp only [List.append_assoc, List.singleton_append] at hall1 hall2 htrAll hallRel
    have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
      rw [← truncLe_trans hmj hjk w]
      exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
    exact hAll m (Nat.le_trans hmj hjk) w2 all1 all2 hkeepTot hall1 hall2 hval1 hval2 htrAll hallRel

theorem exprRel_argList_trace {Δ : Adts} {R : Refines} (C1 C2 : ArgListCtx Δ)
    (Rs : List SemTypeFam) {es1 es2 : List DynExpr}
    {k : Nat} {w : World k}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    (hlen1 : es1.length = Rs.length)
    (hlen2 : es2.length = Rs.length)
    (hes : ∀ (i : Nat) (hi : i < Rs.length) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (Rs[i]'hi).rel (es1[i]'h1) (es2[i]'h2))
    (hAll : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (vs1 vs2 : List DynExpr),
      WExtKeepDefs j (truncLe hjk w) w' →
      vs1.length = Rs.length →
      vs2.length = Rs.length →
      (∀ v ∈ vs1, isDynVal v = true) →
      (∀ v ∈ vs2, isDynVal v = true) →
      (∀ (i : Nat) (he : i < es1.length) (hv : i < vs1.length),
        ∃ σ0 σ1' a0 a1', DynStepFnStar Δ (wBase w').defs1 σ0 a0 (es1[i]'he) σ1' a1' (vs1[i]'hv)) →
      (∀ (i : Nat) (hi : i < Rs.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        (Rs[i]'hi).rel j w' (vs1[i]'h1) (vs2[i]'h2)) →
      exprRel Δ R j w' Q (C1.K vs1) (C2.K vs2)) :
    exprRel Δ R k w Q (C1.K es1) (C2.K es2) :=
  exprRel_argList_trace_aux C1 C2 Rs es1 es2 [] [] [] [] hlen1 hlen2 rfl rfl rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) hes hAll

private theorem eraseExpr_peelValArgExpr :
    ∀ (e : Expr), eraseExpr (peelValArgExpr e) = eraseExpr e
  | .sub e _ => eraseExpr_peelValArgExpr e
  | .tyApp e _ => eraseExpr_peelValArgExpr e
  | .keyApp e _ => eraseExpr_peelValArgExpr e
  | .rowApp e _ => eraseExpr_peelValArgExpr e
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _
  | .methVal _ _ | .tyLam _ | .keyLam _ _ | .rowLam _ _ | .fold _ _ | .unfold _
  | .tuple _ _ | .tupleGet _ _ | .record _ _ | .recExtend _ _ | .instFields _ _
  | .getField _ _ | .getFieldDirect _ _ | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _
  | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _ | .tableLit _ _ _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _
  | .tableHConcat _ _ | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _
  | .tableSelect _ _ | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _
  | .setRef _ _ | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _
  | .rawArraySet _ _ _ | .rawArrayLen _ | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _
  | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _ | .app _ _ | .primApp _ _
  | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _ | .tryCatch _ _
  | .raise _ | .checkedCast _ _ _ _ | .skippedCast _ _ _ _ => rfl

private theorem dynStepFnStar_val_eq {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {v u : DynExpr}
    (hv : isDynVal v = true)
    (h : DynStepFnStar Δ D σ0 a0 v σ1 a1 u) : u = v := by
  cases h with
  | refl => rfl
  | head hnv _ _ => rw [hv] at hnv; cases hnv

private theorem resolveRefineValIndex_of_extractArgValIdx {Δ : Adts}
    {defs1 γ1 : List DynExpr} {arg1 : Expr} {v1 : DynExpr} {repl : ValIndex}
    (hγVal : ∀ u ∈ γ1, isDynVal u = true)
    (hdefsVal : ∀ (i : Nat) (d1 : DynExpr), defs1[i]? = some d1 → isDynVal d1 = true)
    (hv1 : isDynVal v1 = true)
    (hext : extractArgValIdx arg1 = some repl)
    (htr : ∃ σ0 σ1' a0 a1', DynStepFnStar Δ defs1 σ0 a0 (dynSubstList Δ γ1 (eraseExpr arg1)) σ1' a1' v1) :
    resolveRefineValIndex defs1 γ1 [] repl = some v1 := by
  rcases htr with ⟨σ0, σ1', a0, a1', hstar⟩
  unfold extractArgValIdx at hext
  have her := eraseExpr_peelValArgExpr arg1
  cases hp : peelValArgExpr arg1 <;> rw [hp] at hext her <;> try cases hext
  · dsimp only [eraseExpr] at her
    rw [← her] at hstar
    rename_i idx
    by_cases hlt : idx < γ1.length
    · have hsub : dynSubstList Δ γ1 (.bvar idx) = γ1[idx] := by
        simp [dynSubstList, dynSubst, dynSubstEnv, hlt]
      rw [hsub] at hstar
      have hvalIdx : isDynVal γ1[idx] = true := hγVal γ1[idx] (List.getElem_mem hlt)
      have heq := dynStepFnStar_val_eq hvalIdx hstar
      rw [heq]
      exact List.getElem?_eq_getElem hlt
    · have hsub : dynSubstList Δ γ1 (.bvar idx) = .bvar (idx - γ1.length) := by
        simp [dynSubstList, dynSubst, dynSubstEnv, hlt]
      rw [hsub] at hstar
      cases hstar with
      | refl => simp [isDynVal] at hv1
      | head _ hs _ => simp [dynStepFn] at hs
  · dsimp only [eraseExpr] at her
    rw [← her] at hstar
    rename_i defIdx
    have hsub : dynSubstList Δ γ1 (.gvar defIdx) = .gvar defIdx := rfl
    rw [hsub] at hstar
    cases hstar with
    | refl => simp [isDynVal] at hv1
    | head _ hs hrest =>
      dsimp only [dynStepFn] at hs
      cases hd : defs1[defIdx]? with
      | none => rw [hd] at hs; cases hs
      | some dVal =>
        rw [hd] at hs
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs
        rcases hs with ⟨_, _, rfl⟩
        have hdVal : isDynVal dVal = true := hdefsVal defIdx dVal hd
        have heq := dynStepFnStar_val_eq hdVal hrest
        rw [heq]; exact hd

private theorem noInvUnresTy_of_list :
    ∀ {ts : List Ty} {i : Nat} {t : Ty},
      noInvUnresTyList false ts = true → ts[i]? = some t → noInvUnresTy false t = true
  | [], _, _, _, hg => by simp at hg
  | _ :: _, 0, _, h, hg => by
    simp only [noInvUnresTyList, Bool.and_eq_true] at h
    injection hg with heq; subst heq; exact h.1
  | _ :: rest, _ + 1, _, h, hg => by
    simp only [noInvUnresTyList, Bool.and_eq_true] at h
    exact noInvUnresTy_of_list h.2 hg

theorem exprRel_app {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hγVal : ∀ u ∈ γ1, isDynVal u = true)
    (hdefsWf : WorldDefsWf Δ R k w)
    {fnTy0 retTy : Ty} {paramTys : List Ty}
    {f1 f2 : Expr} {as1 as2 : List Expr}
    (hunf : unfoldRefineHead fnTy0 = .arrow paramTys retTy)
    (hsemPs : WfSemList Δ [paramTys.length] paramTys = true)
    (hsemRet : WfSemTy Δ [paramTys.length] retTy = true)
    (hnunPs : noInvUnresTyList false (substArrowParamsInTyList (as1.map extractArgValIdx) 0 .contra paramTys) = true)
    (hnunRet : noInvUnresTy false (substArrowParamsInTy (as1.map extractArgValIdx) 0 .cov retTy) = true)
    (hlen1 : as1.length = paramTys.length)
    (hlen2 : as2.length = paramTys.length)
    (hfn : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] fnTy0).rel
      (dynSubstList Δ γ1 (eraseExpr f1)) (dynSubstList Δ γ2 (eraseExpr f2)))
    (hargs : ∀ (i : Nat) (hi : i < (substArrowParamsInTyList (as1.map extractArgValIdx) 0 .contra paramTys).length)
      (h1 : i < as1.length) (h2 : i < as2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1
        (interpFam Δ R ρT ρK ρR γ1 []
          ((substArrowParamsInTyList (as1.map extractArgValIdx) 0 .contra paramTys)[i]'hi)).rel
        (dynSubstList Δ γ1 (eraseExpr (as1[i]'h1)))
        (dynSubstList Δ γ2 (eraseExpr (as2[i]'h2)))) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 []
          (substArrowParamsInTy (as1.map extractArgValIdx) 0 .cov retTy) wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.app f1 as1)))
      (dynSubstList Δ γ2 (eraseExpr (.app f2 as2))) := by
  let actuals := as1.map extractArgValIdx
  let instPs := substArrowParamsInTyList actuals 0 .contra paramTys
  have hinstEq : instPs = paramTys.map (substArrowParamsInTy actuals 0 .contra) :=
    substArrowParamsInTyList_eq_map actuals 0 .contra paramTys
  have hinstLen : instPs.length = paramTys.length := by rw [hinstEq, List.length_map]
  let Rs_arg := instPs.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs_arg.length = paramTys.length := by simp [Rs_arg, hinstLen]
  let sas1 := dynSubstExprs Δ (dynSubstEnv γ1) (eraseExprList as1)
  let sas2 := dynSubstExprs Δ (dynSubstEnv γ2) (eraseExprList as2)
  have hsas1Eq : sas1 = as1.map (fun e => dynSubstList Δ γ1 (eraseExpr e)) := by
    clear hargs hfn hlen1 hnunPs hnunRet actuals instPs hinstEq hinstLen Rs_arg hRsLen sas2
    induction as1 with
    | nil => rfl
    | cons a rest ih => exact congrArg (dynSubstList Δ γ1 (eraseExpr a) :: ·) ih
  have hsas2Eq : sas2 = as2.map (fun e => dynSubstList Δ γ2 (eraseExpr e)) := by
    clear hargs hfn hlen2 sas1 hsas1Eq
    induction as2 with
    | nil => rfl
    | cons a rest ih => exact congrArg (dynSubstList Δ γ2 (eraseExpr a) :: ·) ih
  have hsas1Len : sas1.length = Rs_arg.length := by rw [hsas1Eq, List.length_map, hlen1, hRsLen]
  have hsas2Len : sas2.length = Rs_arg.length := by rw [hsas2Eq, List.length_map, hlen2, hRsLen]
  change exprRel Δ R k w _
    ((appFnCtx Δ sas1).K (dynSubstList Δ γ1 (eraseExpr f1)))
    ((appFnCtx Δ sas2).K (dynSubstList Δ γ2 (eraseExpr f2)))
  refine exprRelWith_bind (appFnCtx Δ sas1) (appFnCtx Δ sas2) hfn ?_
  intro j1 hjk1 w1 vf1 vf2 hkeep1 hvf1 hvf2 hvfRel0
  have hvfArr0 : interpSlice Δ R j1 ρT ρK ρR γ1 [] (.arrow paramTys retTy) w1 vf1 vf2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvfRel0
  refine exprRel_argList_trace (appArgCtx Δ hvf1) (appArgCtx Δ hvf2) Rs_arg hsas1Len hsas2Len
    (fun i hi hs1 hs2 m hmj1 wm hkeepM => by
      have hiInst : i < instPs.length := by simp [Rs_arg] at hi; exact hi
      have h1 : i < as1.length := hlen1.symm ▸ hinstLen ▸ hiInst
      have h2 : i < as2.length := hlen2.symm ▸ hinstLen ▸ hiInst
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj1 hjk1) w) wm := by
        rw [← truncLe_trans hmj1 hjk1 w]
        exact (truncLe_mono_keepDefs hmj1 hkeep1).trans hkeepM
      have hget1 : sas1[i]'hs1 = dynSubstList Δ γ1 (eraseExpr (as1[i]'h1)) := by
        simp [hsas1Eq]
      have hget2 : sas2[i]'hs2 = dynSubstList Δ γ2 (eraseExpr (as2[i]'h2)) := by
        simp [hsas2Eq]
      have hgetR : (Rs_arg[i]'hi).rel = (interpFam Δ R ρT ρK ρR γ1 [] (instPs[i]'hiInst)).rel := by
        simp [Rs_arg]
      rw [hgetR, hget1, hget2]
      exact hargs i hiInst h1 h2 m (Nat.le_trans hmj1 hjk1) wm hkeepTot) ?_
  intro j2 hjk2 w2 vs1 vs2 hkeep2 hvs1 hvs2 hvList1 _ htrArgs hvsRel
  have hvs1P : vs1.length = paramTys.length := hvs1.trans hRsLen
  have hvs2P : vs2.length = paramTys.length := hvs2.trans hRsLen
  have hkeepTot : WExtKeepDefs j2 (truncLe (Nat.le_trans hjk2 hjk1) w) w2 := by
    rw [← truncLe_trans hjk2 hjk1 w]
    exact (truncLe_mono_keepDefs hjk2 hkeep1).trans hkeep2
  have hdefsWf2 : WorldDefsWf Δ R j2 w2 :=
    (hdefsWf.antiLe (Nat.le_trans hjk2 hjk1)).mono_keepDefs hkeepTot
  have hact : ∀ (p : Nat) (hp : p < vs1.length) (repl : ValIndex),
      actuals[p]? = some (some repl) →
      resolveRefineValIndex (wBase w2).defs1 γ1 [] repl = some (vs1[p]'hp) := by
    intro p hp repl ha
    have hpAs : p < as1.length := hlen1.symm ▸ hvs1P ▸ hp
    have hpSas : p < sas1.length := by rw [hsas1Eq, List.length_map]; exact hpAs
    have hextEq : extractArgValIdx (as1[p]'hpAs) = some repl := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hpAs] at ha
      exact Option.some.inj ha
    have htrP := htrArgs p hpSas hp
    have hsasP : sas1[p]'hpSas = dynSubstList Δ γ1 (eraseExpr (as1[p]'hpAs)) := by
      simp [hsas1Eq]
    rw [hsasP] at htrP
    exact resolveRefineValIndex_of_extractArgValIdx hγVal hdefsWf2.2.1
      (hvList1 (vs1[p]'hp) (List.getElem_mem hp)) hextEq htrP
  have hvfArr2 : interpSlice Δ R j2 ρT ρK ρR γ1 [] (.arrow paramTys retTy) w2 vf1 vf2 :=
    (interpFam Δ R ρT ρK ρR γ1 [] (.arrow paramTys retTy)).mono hkeep2.1
      ((interpFam Δ R ρT ρK ρR γ1 [] (.arrow paramTys retTy)).antiLe hjk2 hvfArr0)
  cases j2 with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j2' =>
    dsimp only [interpSlice, interpFam] at hvfArr2
    rw [rawInterp_arrow] at hvfArr2
    have hwSelf : WExt (j2' + 1) (truncLe (Nat.succ_le_succ (Nat.le_refl j2')) w2) w2 := by
      simpa using WExt.refl (j2' + 1) w2
    have hactTr : ∀ (p : Nat) (hp : p < vs1.length) (repl : ValIndex),
        actuals[p]? = some (some repl) →
        resolveRefineValIndex (wBase (trunc1 w2)).defs1 γ1 [] repl = some (vs1[p]'hp) := by
      simpa only [wBase_trunc1] using hact
    have hargsArrow : ∀ (i : Nat) (hp : i < paramTys.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j2' ρT ρK ρR γ1 [vs1] (paramTys[i]'hp) (trunc1 w2) (vs1[i]'h1) (vs2[i]'h2) := by
      intro i hp h1 h2
      have hiR : i < Rs_arg.length := hRsLen ▸ hp
      have hiInst : i < instPs.length := hinstLen ▸ hp
      have hrelI : interpSlice Δ R (j2' + 1) ρT ρK ρR γ1 [] (instPs[i]'hiInst) w2 (vs1[i]'h1) (vs2[i]'h2) := by
        simpa [Rs_arg] using hvsRel i hiR h1 h2
      have hrelTr : interpSlice Δ R j2' ρT ρK ρR γ1 []
          (substArrowParamsInTy actuals 0 .contra (paramTys[i]'hp)) (trunc1 w2) (vs1[i]'h1) (vs2[i]'h2) := by
        have h1' := (interpFam Δ R ρT ρK ρR γ1 [] (instPs[i]'hiInst)).anti hrelI
        have hgetI : instPs[i]'hiInst = substArrowParamsInTy actuals 0 .contra (paramTys[i]'hp) := by
          simp [hinstEq]
        rwa [hgetI] at h1'
      have hsemPi : WfSemTy Δ [paramTys.length] (paramTys[i]'hp) = true :=
        wfSemTy_of_getElem hsemPs (List.getElem?_eq_getElem hp)
      have hwfPi : wfValMapTy Δ (some vs1.length) 0 (paramTys[i]'hp) = true :=
        hvs1P ▸ wfSemTy_to_wfValMapTy_some hsemPi
      have hnunPi : noInvUnresTy false (substArrowParamsInTy actuals 0 .contra (paramTys[i]'hp)) = true := by
        have hg : instPs[i]? = some (substArrowParamsInTy actuals 0 .contra (paramTys[i]'hp)) := by
          rw [List.getElem?_eq_getElem hiInst]; simp [hinstEq]
        exact noInvUnresTy_of_list hnunPs hg
      exact interpSlice_substArrowParams_contra hwfΔ hactTr hwfPi hnunPi hrelTr
    have hcall := hvfArr2.2.2.2 j2' (Nat.le_refl j2') w2 hwSelf hdefsWf2.anti vs1 vs2 hvs1P hvs2P hargsArrow
    have hwfRetMap : wfValMapTy Δ (some vs1.length) 0 retTy = true :=
      hvs1P ▸ wfSemTy_to_wfValMapTy_some hsemRet
    exact exprRelWith_congr_keepDefs
      (fun m hm _ _ _ _ herr => by simp [hm] at herr; exact herr)
      (fun m hm wm hdm u1 u2 hret => by
        simp only [hm, ↓reduceDIte] at hret
        have hactM : ∀ (p : Nat) (hp : p < vs1.length) (repl : ValIndex),
            actuals[p]? = some (some repl) →
            resolveRefineValIndex (wBase wm).defs1 γ1 [] repl = some (vs1[p]'hp) := by
          rwa [hdm]
        exact interpSlice_substArrowParams_cov hwfΔ hactM hwfRetMap hnunRet hret)
      hcall

def letValCtx (Δ : Adts) (body : DynExpr) : DynEvalCtx Δ where
  K := fun v => .let_ v body
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_let_ {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {ty valTy bodyTyInner : Ty} {val1 val2 b1 b2 : Expr}
    (hwfTy : WfSubTy Δ ΓK ΓR ty = true)
    (hsemTy : WfSemTy Δ [] ty = true)
    (hwfValTy : WfSubTy Δ ΓK ΓR valTy = true)
    (hsub : strictSubCheck subCheckFuel valTy ty = true)
    (hsemBody : WfSemTy Δ [] bodyTyInner = true)
    (hnun : noInvUnresTy false (exitValBindersInTy 1 .cov bodyTyInner) = true)
    (hval : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] valTy).rel
      (dynSubstList Δ γ1 (eraseExpr val1)) (dynSubstList Δ γ2 (eraseExpr val2)))
    (hbody : ∀ (j' : Nat) (hj : j' < k) (wj : World j') (v1 v2 : DynExpr),
      WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
      isDynVal v1 = true →
      isDynVal v2 = true →
      interpSlice Δ R j' ρT ρK ρR (v1 :: γ1) [] (shiftValTy 1 ty) wj v1 v2 →
      LocalFactHolds Δ (wBase wj).defs1 (v1 :: γ1) (.letBound 0 (vcShiftExpr Δ 1 val1)) →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR (v1 :: γ1) [] bodyTyInner wn u1 u2)
        (dynSubstList Δ (v1 :: γ1) (eraseExpr b1))
        (dynSubstList Δ (v2 :: γ2) (eraseExpr b2))) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 [] (exitValBindersInTy 1 .cov bodyTyInner) wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.let_ ty val1 b1)))
      (dynSubstList Δ γ2 (eraseExpr (.let_ ty val2 b2))) := by
  let sb1 := dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (eraseExpr b1)
  let sb2 := dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ2)) (eraseExpr b2)
  change exprRel Δ R k w _
    ((letValCtx Δ sb1).K (dynSubstList Δ γ1 (eraseExpr val1)))
    ((letValCtx Δ sb2).K (dynSubstList Δ γ2 (eraseExpr val2)))
  refine exprRelWith_bind_trace (letValCtx Δ sb1) (letValCtx Δ sb2) hval ?_
  intro j hjk w' v1 v2 hkeep hv1 hv2 htrace hvRel0
  have hvTy : interpSlice Δ R j ρT ρK ρR γ1 [] ty w' v1 v2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfValTy hwfTy hsub henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hvRel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    have hj'lt : j' < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hjk
    have hkeepTr : WExtKeepDefs j' (truncLe (Nat.le_of_lt hj'lt) w) (trunc1 w') := by
      have h1 := trunc1_mono_keepDefs hkeep
      rwa [trunc1_truncLe_of_lt hj'lt hjk w] at h1
    have hvTr : interpSlice Δ R j' ρT ρK ρR γ1 [] ty (trunc1 w') v1 v2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] ty).anti hvTy
    have hwfTyMap : wfValMapTy Δ none 0 ty = true := wfSemTy_to_wfValMapTy_none 0 hsemTy
    have hvShifted : interpSlice Δ R j' ρT ρK ρR (v1 :: γ1) [] (shiftValTy 1 ty) (trunc1 w') v1 v2 :=
      (interpSlice_shiftValTy_iff hwfΔ [v1] hwfTyMap).mp hvTr
    have hfactLet : LocalFactHolds Δ (wBase (trunc1 w')).defs1 (v1 :: γ1)
        (.letBound 0 (vcShiftExpr Δ 1 val1)) := by
      rcases htrace with ⟨σ0, σ1', a0, a1', hstar⟩
      refine ⟨v1, rfl, hv1, (wBase w').defs1,
        by simp [wBase_trunc1], σ0, σ1', a0, a1', ?_⟩
      have hshEq := dynSubstList_vcShiftExpr Δ [v1] γ1 val1
      simpa using hshEq.symm ▸ hstar
    have hbRel := hbody j' hj'lt (trunc1 w') v1 v2 hkeepTr hv1 hv2 hvShifted hfactLet
    have hwfBodyMap : wfValMapTy Δ none 0 bodyTyInner = true := wfSemTy_to_wfValMapTy_none 0 hsemBody
    have hbOut := exprRelWith_congr_full (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ _ hret => interpSlice_exitValBinders_cov hwfΔ [v1] hwfBodyMap hnun hret)
      hbRel
    refine exprRelWith_step_pair rfl ?_
    intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
    injection heq with hj0; subst hj0
    dsimp only [w1] at hsat ha1 ha2 ⊢
    have hsub2 : dynSubstList Δ [v2] sb2 = dynSubstList Δ (v2 :: γ2) (eraseExpr b2) :=
      dynSubstList_dynLiftN_eq_append Δ [v2] γ2 (eraseExpr b2)
    have hsub1 : dynSubstList Δ [v1] sb1 = dynSubstList Δ (v1 :: γ1) (eraseExpr b1) :=
      dynSubstList_dynLiftN_eq_append Δ [v1] γ1 (eraseExpr b1)
    have hs2 : dynStepFn Δ (wBase w').defs2 σ2 a2 ((letValCtx Δ sb2).K v2) =
        some (σ2, a2, .step (dynSubstList Δ (v2 :: γ2) (eraseExpr b2))) := by
      dsimp only [letValCtx]; simp [dynStepFn, hv2, hsub2]
    have hs1 : dynStepFn Δ (wBase w').defs1 σ1 a1 ((letValCtx Δ sb1).K v1) =
        some (σ1, a1, .step (dynSubstList Δ (v1 :: γ1) (eraseExpr b1))) := by
      dsimp only [letValCtx]; simp [dynStepFn, hv1, hsub1]
    exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w', hs2, .single rfl hs1,
      WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbOut⟩

def ifCondCtx (Δ : Adts) (tBr eBr : DynExpr) : DynEvalCtx Δ where
  K := fun c => .if_ c tBr eBr
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_if_ {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {cTy tTy eTy outTy : Ty} {c1 c2 t1 t2 e1 e2 : Expr}
    (hwfCTy : WfSubTy Δ ΓK ΓR cTy = true)
    (hsubCond : strictSubCheck subCheckFuel cTy .bool = true)
    (htOut : ∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
      interpSlice Δ R n ρT ρK ρR γ1 [] tTy wn u1 u2 →
      interpSlice Δ R n ρT ρK ρR γ1 [] outTy wn u1 u2)
    (heOut : ∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
      interpSlice Δ R n ρT ρK ρR γ1 [] eTy wn u1 u2 →
      interpSlice Δ R n ρT ρK ρR γ1 [] outTy wn u1 u2)
    (hcond : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] cTy).rel
      (dynSubstList Δ γ1 (eraseExpr c1)) (dynSubstList Δ γ2 (eraseExpr c2)))
    (htBr : ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
      WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
      LocalFactHolds Δ (wBase wj).defs1 γ1 (.ifCond true c1) →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR γ1 [] tTy wn u1 u2)
        (dynSubstList Δ γ1 (eraseExpr t1)) (dynSubstList Δ γ2 (eraseExpr t2)))
    (heBr : ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
      WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
      LocalFactHolds Δ (wBase wj).defs1 γ1 (.ifCond false c1) →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR γ1 [] eTy wn u1 u2)
        (dynSubstList Δ γ1 (eraseExpr e1)) (dynSubstList Δ γ2 (eraseExpr e2))) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.if_ c1 t1 e1)))
      (dynSubstList Δ γ2 (eraseExpr (.if_ c2 t2 e2))) := by
  let st1 := dynSubstList Δ γ1 (eraseExpr t1)
  let st2 := dynSubstList Δ γ2 (eraseExpr t2)
  let se1 := dynSubstList Δ γ1 (eraseExpr e1)
  let se2 := dynSubstList Δ γ2 (eraseExpr e2)
  change exprRel Δ R k w _
    ((ifCondCtx Δ st1 se1).K (dynSubstList Δ γ1 (eraseExpr c1)))
    ((ifCondCtx Δ st2 se2).K (dynSubstList Δ γ2 (eraseExpr c2)))
  refine exprRelWith_bind_trace (ifCondCtx Δ st1 se1) (ifCondCtx Δ st2 se2) hcond ?_
  intro j hjk w' v1 v2 hkeep _ _ htrace hcRel
  have hbool : interpSlice Δ R j ρT ρK ρR γ1 [] .bool w' v1 v2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfCTy rfl hsubCond henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hcRel
  dsimp only [interpSlice, interpFam] at hbool
  rw [rawInterp_bool] at hbool
  rcases hbool with ⟨b, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    have hj'lt : j' < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hjk
    have hkeepTr : WExtKeepDefs j' (truncLe (Nat.le_of_lt hj'lt) w) (trunc1 w') := by
      have h1 := trunc1_mono_keepDefs hkeep
      rwa [trunc1_truncLe_of_lt hj'lt hjk w] at h1
    have hfact : LocalFactHolds Δ (wBase (trunc1 w')).defs1 γ1 (.ifCond b c1) := by
      rcases htrace with ⟨σ0, σ1', a0, a1', hstar⟩
      exact ⟨(wBase w').defs1, by simp [wBase_trunc1], σ0, σ1', a0, a1', hstar⟩
    cases b with
    | true =>
      have hbr := exprRelWith_congr_full (fun _ _ _ _ _ h => h)
        (fun n hn wn u1 u2 hr => htOut n (Nat.le_trans hn (Nat.le_of_lt hj'lt)) wn u1 u2 hr)
        (htBr j' hj'lt (trunc1 w') hkeepTr hfact)
      refine exprRelWith_step_pair rfl ?_
      intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
      injection heq with hj0; subst hj0
      dsimp only [w1] at hsat ha1 ha2 ⊢
      exact ⟨σ2, a2, st2, σ1, a1, st1, trunc1 w', rfl, .single rfl rfl,
        WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbr⟩
    | false =>
      have hbr := exprRelWith_congr_full (fun _ _ _ _ _ h => h)
        (fun n hn wn u1 u2 hr => heOut n (Nat.le_trans hn (Nat.le_of_lt hj'lt)) wn u1 u2 hr)
        (heBr j' hj'lt (trunc1 w') hkeepTr hfact)
      refine exprRelWith_step_pair rfl ?_
      intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
      injection heq with hj0; subst hj0
      dsimp only [w1] at hsat ha1 ha2 ⊢
      exact ⟨σ2, a2, se2, σ1, a1, se1, trunc1 w', rfl, .single rfl rfl,
        WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbr⟩

def seqCtx (Δ : Adts) (e2 : DynExpr) : DynEvalCtx Δ where
  K := fun e1 => .seq e1 e2
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_seq {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {t1 t2 : Ty} {sa1 sa2 sb1 sb2 : DynExpr}
    (ha : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] t1).rel sa1 sa2)
    (hb : ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
      WExtKeepDefs j' (truncLe (Nat.le_of_lt hj) w) wj →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR γ1 [] t2 wn u1 u2)
        sb1 sb2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] t2 wj u1 u2)
      (.seq sa1 sb1) (.seq sa2 sb2) := by
  change exprRel Δ R k w _ ((seqCtx Δ sb1).K sa1) ((seqCtx Δ sb2).K sa2)
  refine exprRelWith_bind (seqCtx Δ sb1) (seqCtx Δ sb2) ha ?_
  intro j hjk w' v1 v2 hkeep hv1 hv2 _
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    have hj'lt : j' < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hjk
    have hkeepTr : WExtKeepDefs j' (truncLe (Nat.le_of_lt hj'lt) w) (trunc1 w') := by
      have h1 := trunc1_mono_keepDefs hkeep
      rwa [trunc1_truncLe_of_lt hj'lt hjk w] at h1
    have hbRel := hb j' hj'lt (trunc1 w') hkeepTr
    refine exprRelWith_step_pair rfl ?_
    intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
    injection heq with hj0; subst hj0
    dsimp only [w1] at hsat ha1 ha2 ⊢
    have hs2 : dynStepFn Δ (wBase w').defs2 σ2 a2 ((seqCtx Δ sb2).K v2) =
        some (σ2, a2, .step sb2) := by
      dsimp only [seqCtx]; simp [dynStepFn, hv2]
    have hs1 : dynStepFn Δ (wBase w').defs1 σ1 a1 ((seqCtx Δ sb1).K v1) =
        some (σ1, a1, .step sb1) := by
      dsimp only [seqCtx]; simp [dynStepFn, hv1]
    exact ⟨σ2, a2, sb2, σ1, a1, sb1, trunc1 w', hs2, .single rfl hs1,
      WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbRel⟩

def raiseCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.raise
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_raise {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {eTy : Ty} {se1 se2 : DynExpr}
    (hnm : noSurfaceMeth eTy = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy).rel se1 se2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bot wj u1 u2)
      (.raise se1) (.raise se2) := by
  change exprRel Δ R k w _ ((raiseCtx Δ).K se1) ((raiseCtx Δ).K se2)
  refine exprRelWith_bind (raiseCtx Δ) (raiseCtx Δ) he ?_
  intro j hjk w' v1 v2 _ hv1 hv2 hvRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    have hj'le : j' ≤ k := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self j')) hjk
    have hvTr : interpSlice Δ R j' ρT ρK ρR γ1 [] eTy (trunc1 w') v1 v2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] eTy).anti hvRel
    have htop : topSlice Δ R j' (trunc1 w') v1 v2 :=
      noSurfaceMeth_semTop hnm (fun F hF => (hT F hF).mono_le hj'le) hvTr
    refine exprRelWith_err_pair rfl ?_
    intro j0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
    injection heq with hj0; subst hj0
    dsimp only [w1] at hsat ha1 ha2 ⊢
    have hs2 : dynStepFn Δ (wBase w').defs2 σ2 a2 (.raise v2) =
        some (σ2, a2, .err .userRaise (some v2)) := by
      simp [dynStepFn, hv2]
    have hs1 : dynStepFn Δ (wBase w').defs1 σ1 a1 (.raise v1) =
        some (σ1, a1, .err .userRaise (some v1)) := by
      simp [dynStepFn, hv1]
    exact ⟨σ2, a2, .userRaise, some v2, σ1, a1, .raise v1, σ1, a1, some v1, trunc1 w',
      hs2, .refl σ1 a1 (.raise v1), rfl, hs1,
      WExtKeepDefs.refl j' (trunc1 w'), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
      ⟨hv1, hv2, htop⟩⟩

private theorem dynStepFnStar_tryCatch {Δ : Adts} {D : DynDefs} (handler : DynExpr)
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1) :
    DynStepFnStar Δ D σ0 a0 (.tryCatch e0 handler) σ1 a1 (.tryCatch e1 handler) := by
  induction h with
  | refl σ a e => exact .refl σ a (.tryCatch e handler)
  | head hnv hs _ ih => exact .head rfl (by simp [dynStepFn, hnv, hs]) ih

private theorem dynStepFnPlus_tryCatch {Δ : Adts} {D : DynDefs} (handler : DynExpr)
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1) :
    DynStepFnPlus Δ D σ0 a0 (.tryCatch e0 handler) σ1 a1 (.tryCatch e1 handler) := by
  cases h with
  | head hnv hs hrest =>
    exact .head rfl (by simp [dynStepFn, hnv, hs]) (dynStepFnStar_tryCatch handler hrest)

private theorem stepSimWith_tryCatch_core {Δ : Adts} {R : Refines} :
    ∀ (k : Nat) (w : World k)
      {Rb Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      {σ1 σ2 : DynStore} {a1 a2 : Nat}
      {b1 b2 h1 h2 : DynExpr},
      (∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
        Rb j wj u1 u2 → Q j wj u1 u2) →
      (∀ {m : Nat} {wm : World (m + 1)} {u1 u2 : DynExpr},
        m + 1 ≤ k → Rb (m + 1) wm u1 u2 → Q m (trunc1 wm) u1 u2) →
      (∀ (j : Nat) (hjk : j < k) (wj : World j) (err : DynErr) (pay1 pay2 : DynExpr),
        WExtKeepDefs j (truncLe (Nat.le_of_lt hjk) w) wj →
        isDynVal pay1 = true →
        isDynVal pay2 = true →
        topSlice Δ R j wj pay1 pay2 →
        exprRel Δ R j wj Q
          (.app h1 [.lit (.str err.toWireName), pay1])
          (.app h2 [.lit (.str err.toWireName), pay2])) →
      stepSimWith (topSlice Δ R) Δ k w Rb σ1 σ2 a1 a2 b1 b2 →
      stepSimWith (topSlice Δ R) Δ k w Q σ1 σ2 a1 a2 (.tryCatch b1 h1) (.tryCatch b2 h2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun hv => nomatch hv
  | k' + 1, w, Rb, Q, σ1, σ2, a1, a2, b1, b2, h1, h2, hRbQ, hRbAnti, hcatch, hb => by
    dsimp only [stepSimWith]
    have hnvTC : isDynVal (.tryCatch b2 h2) = false := rfl
    simp only [hnvTC, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : isDynVal b2 = true
    · dsimp only [stepSimWith] at hb
      simp only [hv2, ↓reduceIte] at hb
      obtain ⟨σ1', a1', v1, w1, hstar1, hv1, hkeep1, hsat1, ha1', ha2', hrb⟩ := hb
      have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (.tryCatch b2 h2) =
          some (σ2, a2, .step b2) := by simp [dynStepFn, hv2]
      refine ⟨⟨(σ2, a2, .step b2), hs2⟩, ?_, ?_⟩
      · intro σ2' a2' u2' hs2'
        rw [hs2] at hs2'
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2'
        rcases hs2' with ⟨rfl, rfl, rfl⟩
        have hs1End : dynStepFn Δ (wBase w).defs1 σ1' a1' (.tryCatch v1 h1) =
            some (σ1', a1', .step v1) := by simp [dynStepFn, hv1]
        have hplus1 : DynStepFnPlus Δ (wBase w).defs1 σ1 a1 (.tryCatch b1 h1) σ1' a1' v1 :=
          (dynStepFnStar_tryCatch h1 hstar1).trans_plus (.single rfl hs1End)
        have hqTr : Q k' (trunc1 w1) v1 b2 := hRbAnti (Nat.le_refl _) hrb
        exact ⟨σ1', a1', v1, trunc1 w1, hplus1, trunc1_mono_keepDefs hkeep1, hsat1.trunc1,
          by simpa [wBase_trunc1] using ha1', by simpa [wBase_trunc1] using ha2',
          (exprRelWith_val hv1 hv2 hqTr) σ1' σ2 a1' a2 hsat1.trunc1
            (by simpa [wBase_trunc1] using ha1') (by simpa [wBase_trunc1] using ha2')⟩
      · intro _ _ _ _ hs2'
        rw [hs2] at hs2'; cases hs2'
    · have hnv2 : isDynVal b2 = false := Bool.eq_false_iff.mpr hv2
      dsimp only [stepSimWith] at hb
      simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨⟨σ2_0, a2_0, out2⟩, hres2⟩, hstepB, herrB⟩ := hb
      cases out2 with
      | step b2' =>
        have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (.tryCatch b2 h2) =
            some (σ2_0, a2_0, .step (.tryCatch b2' h2)) := by
          simp [dynStepFn, hnv2, hres2]
        refine ⟨⟨(σ2_0, a2_0, .step (.tryCatch b2' h2)), hs2⟩, ?_, ?_⟩
        · intro σ2' a2' u2' hs2'
          rw [hs2] at hs2'
          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2'
          rcases hs2' with ⟨rfl, rfl, rfl⟩
          obtain ⟨σ1', a1', b1', w1, hplus1, hkeep1, hsat1, ha1', ha2', hcont⟩ :=
            hstepB σ2_0 a2_0 b2' hres2
          refine ⟨σ1', a1', .tryCatch b1' h1, w1, dynStepFnPlus_tryCatch h1 hplus1,
            hkeep1, hsat1, ha1', ha2', ?_⟩
          refine stepSimWith_tryCatch_core k' w1
            (fun j hj wj u1 u2 hr => hRbQ j (Nat.le_succ_of_le hj) wj u1 u2 hr)
            (fun hm hr => hRbAnti (Nat.le_succ_of_le hm) hr)
            (fun j hjk wj err pay1 pay2 hkeepJ hp1 hp2 htop => by
              have hkeepTot : WExtKeepDefs j (truncLe (Nat.le_of_lt (Nat.lt_succ_of_lt hjk)) w) wj := by
                have heqTr : truncLe (Nat.le_of_lt (Nat.lt_succ_of_lt hjk)) w =
                    truncLe (Nat.le_of_lt hjk) (trunc1 w) := by
                  rw [truncLe_succ_right (Nat.le_of_lt hjk) w]
                rw [heqTr]
                exact (truncLe_mono_keepDefs (Nat.le_of_lt hjk) hkeep1).trans hkeepJ
              exact hcatch j (Nat.lt_succ_of_lt hjk) wj err pay1 pay2 hkeepTot hp1 hp2 htop)
            hcont
        · intro _ _ _ _ hs2'
          rw [hs2] at hs2'; cases hs2'
      | err err0 optV2 =>
        by_cases hunc : err0.isUncatchable = true
        · have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (.tryCatch b2 h2) =
              some (σ2_0, a2_0, .err err0 optV2) := by
            simp [dynStepFn, hnv2, hres2, hunc]
          refine ⟨⟨(σ2_0, a2_0, .err err0 optV2), hs2⟩, ?_, ?_⟩
          · intro _ _ _ hs2'; rw [hs2] at hs2'; cases hs2'
          · intro σ2' a2' err' optV2' hs2'
            rw [hs2] at hs2'
            simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.err.injEq] at hs2'
            rcases hs2' with ⟨rfl, rfl, rfl, rfl⟩
            obtain ⟨σ1_m, a1_m, b1_err, σ1', a1', optV1, w1, hstar1, hnv1, hs1, hkeep1, hsat1, ha1', ha2', hpay⟩ :=
              herrB σ2_0 a2_0 err0 optV2 hres2
            have hs1TC : dynStepFn Δ (wBase w).defs1 σ1_m a1_m (.tryCatch b1_err h1) =
                some (σ1', a1', .err err0 optV1) := by
              simp [dynStepFn, hnv1, hs1, hunc]
            exact ⟨σ1_m, a1_m, .tryCatch b1_err h1, σ1', a1', optV1, w1,
              dynStepFnStar_tryCatch h1 hstar1, rfl, hs1TC, hkeep1, hsat1, ha1', ha2', hpay⟩
        · have huncF : err0.isUncatchable = false := Bool.eq_false_iff.mpr hunc
          let pay2 := match optV2 with | some v => v | none => .lit (.str err0.toWireName)
          have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (.tryCatch b2 h2) =
              some (σ2_0, a2_0, .step (.app h2 [.lit (.str err0.toWireName), pay2])) := by
            dsimp only [dynStepFn, pay2]; simp only [hnv2, Bool.false_eq_true, ↓reduceIte, hres2, huncF]; rfl
          refine ⟨⟨(σ2_0, a2_0, .step (.app h2 [.lit (.str err0.toWireName), pay2])), hs2⟩, ?_, ?_⟩
          · intro σ2' a2' u2' hs2'
            rw [hs2] at hs2'
            simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2'
            rcases hs2' with ⟨rfl, rfl, rfl⟩
            obtain ⟨σ1_m, a1_m, b1_err, σ1', a1', optV1, w1, hstar1, hnv1, hs1, hkeep1, hsat1, ha1', ha2', hpay⟩ :=
              herrB σ2_0 a2_0 err0 optV2 hres2
            let pay1 := match optV1 with | some v => v | none => .lit (.str err0.toWireName)
            have hs1TC : dynStepFn Δ (wBase w).defs1 σ1_m a1_m (.tryCatch b1_err h1) =
                some (σ1', a1', .step (.app h1 [.lit (.str err0.toWireName), pay1])) := by
              dsimp only [dynStepFn, pay1]; simp only [hnv1, Bool.false_eq_true, ↓reduceIte, hs1, huncF]; rfl
            have hplus1 : DynStepFnPlus Δ (wBase w).defs1 σ1 a1 (.tryCatch b1 h1) σ1' a1'
                (.app h1 [.lit (.str err0.toWireName), pay1]) :=
              (dynStepFnStar_tryCatch h1 hstar1).trans_plus (.single rfl hs1TC)
            have hpayProps : isDynVal pay1 = true ∧ isDynVal pay2 = true ∧ topSlice Δ R k' w1 pay1 pay2 := by
              cases optV1 <;> cases optV2
              · exact ⟨rfl, rfl, topSlice_lit_str Δ R k' w1 err0.toWireName⟩
              · exact False.elim hpay
              · exact False.elim hpay
              · exact hpay
            have hkeep1' : WExtKeepDefs k' (truncLe (Nat.le_of_lt (Nat.lt_succ_self k')) w) w1 := by
              have heqTr : truncLe (Nat.le_of_lt (Nat.lt_succ_self k')) w = trunc1 w := by
                rw [truncLe_succ_right (Nat.le_refl k') w]; simp
              rwa [heqTr]
            have hcatchRel := hcatch k' (Nat.lt_succ_self k') w1 err0 pay1 pay2 hkeep1'
              hpayProps.1 hpayProps.2.1 hpayProps.2.2
            exact ⟨σ1', a1', _, w1, hplus1, hkeep1, hsat1, ha1', ha2',
              hcatchRel σ1' σ2_0 a1' a2_0 hsat1 ha1' ha2'⟩
          · intro _ _ _ _ hs2'
            rw [hs2] at hs2'; cases hs2'

theorem exprRel_tryCatch {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hdefsWf : WorldDefsWf Δ R k w)
    {bTy hTy0 p1 p2 rTy outTy : Ty} {sb1 sb2 sh1 sh2 : DynExpr}
    (hunf : unfoldRefineHead hTy0 = .arrow [p1, p2] rTy)
    (hsemP1 : WfSemTy Δ [2] p1 = true)
    (hsemP2 : WfSemTy Δ [2] p2 = true)
    (hsemR : WfSemTy Δ [2] rTy = true)
    (hwfIp1 : WfSubTy Δ ΓK ΓR (substArrowParamsInTy [none, none] 0 .contra p1) = true)
    (hwfIp2 : WfSubTy Δ ΓK ΓR (substArrowParamsInTy [none, none] 0 .contra p2) = true)
    (hnun1 : noInvUnresTy false (substArrowParamsInTy [none, none] 0 .contra p1) = true)
    (hnun2 : noInvUnresTy false (substArrowParamsInTy [none, none] 0 .contra p2) = true)
    (hnunR : noInvUnresTy false (substArrowParamsInTy [none, none] 0 .cov rTy) = true)
    (hsubStr : strictSubCheck subCheckFuel .str (substArrowParamsInTy [none, none] 0 .contra p1) = true)
    (hsubTop : strictSubCheck subCheckFuel .top (substArrowParamsInTy [none, none] 0 .contra p2) = true)
    (hbOut : ∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
      interpSlice Δ R n ρT ρK ρR γ1 [] bTy wn u1 u2 →
      interpSlice Δ R n ρT ρK ρR γ1 [] outTy wn u1 u2)
    (hrOut : ∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
      interpSlice Δ R n ρT ρK ρR γ1 [] (substArrowParamsInTy [none, none] 0 .cov rTy) wn u1 u2 →
      interpSlice Δ R n ρT ρK ρR γ1 [] outTy wn u1 u2)
    (hbody : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] bTy).rel sb1 sb2)
    (hhandler : ∀ (j : Nat) (hj : j < k) (wj : World j),
      WExtKeepDefs j (truncLe (Nat.le_of_lt hj) w) wj →
      exprRel Δ R j wj (interpFam Δ R ρT ρK ρR γ1 [] hTy0).rel sh1 sh2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.tryCatch sb1 sh1) (.tryCatch sb2 sh2) := by
  intro σ1 σ2 a1 a2 hsat ha1 ha2
  refine stepSimWith_tryCatch_core k w
    (fun n hn wn u1 u2 hr => hbOut n hn wn u1 u2 hr)
    (fun hm hr => hbOut _ (Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self _)) hm) _ _ _
      ((interpFam Δ R ρT ρK ρR γ1 [] bTy).anti hr))
    (fun j hjk wj err pay1 pay2 hkeepJ _ _ htop => ?_)
    (hbody σ1 σ2 a1 a2 hsat ha1 ha2)
  let args1 : List DynExpr := [.lit (.str err.toWireName), pay1]
  let args2 : List DynExpr := [.lit (.str err.toWireName), pay2]
  change exprRel Δ R j wj _ ((appFnCtx Δ args1).K sh1) ((appFnCtx Δ args2).K sh2)
  refine exprRelWith_bind (appFnCtx Δ args1) (appFnCtx Δ args2) (hhandler j hjk wj hkeepJ) ?_
  intro j2 hjk2 w2 vh1 vh2 hkeep2 _ _ hvhRel0
  have hvhArr : interpSlice Δ R j2 ρT ρK ρR γ1 [] (.arrow [p1, p2] rTy) w2 vh1 vh2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvhRel0
  cases j2 with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j2' =>
    have hj2le : j2' + 1 ≤ k := Nat.le_trans hjk2 (Nat.le_of_lt hjk)
    have hj2'le : j2' ≤ k := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j2') hj2le)
    have hkeepTot : WExtKeepDefs (j2' + 1) (truncLe hj2le w) w2 := by
      rw [← truncLe_trans hjk2 (Nat.le_of_lt hjk) w]
      exact (truncLe_mono_keepDefs hjk2 hkeepJ).trans hkeep2
    have hdefsWf2 : WorldDefsWf Δ R (j2' + 1) w2 :=
      (hdefsWf.antiLe hj2le).mono_keepDefs hkeepTot
    dsimp only [interpSlice, interpFam] at hvhArr
    rw [rawInterp_arrow] at hvhArr
    have hwSelf : WExt (j2' + 1) (truncLe (Nat.succ_le_succ (Nat.le_refl j2')) w2) w2 := by
      simpa using WExt.refl (j2' + 1) w2
    have hactVac : ∀ {defs0 : DynDefs} (p : Nat) (_ : p < args1.length) (repl : ValIndex),
        ([none, none] : List (Option ValIndex))[p]? = some (some repl) →
        resolveRefineValIndex defs0 γ1 [] repl = some args1[p] := by
      intro _ p _ _ ha
      cases p with
      | zero => cases ha
      | succ p0 =>
        cases p0 with
        | zero => cases ha
        | succ _ => simp at ha
    have hstrRel : interpSlice Δ R j2' ρT ρK ρR γ1 [] .str (trunc1 w2)
        (.lit (.str err.toWireName)) (.lit (.str err.toWireName)) := by
      dsimp only [interpSlice, interpFam]; rw [rawInterp_str]; exact ⟨err.toWireName, rfl, rfl⟩
    have hip1Rel : interpSlice Δ R j2' ρT ρK ρR γ1 []
        (substArrowParamsInTy [none, none] 0 .contra p1) (trunc1 w2)
        (.lit (.str err.toWireName)) (.lit (.str err.toWireName)) :=
      strictSubCheck_semSub hwfΔ hwfK rfl hwfIp1 hsubStr henv
        (fun F hF => (hT F hF).mono_le hj2'le) (fun rs hrs => (hR_env rs hrs).mono_le hj2'le) hstrRel
    have hp1Rel : interpSlice Δ R j2' ρT ρK ρR γ1 [args1] p1 (trunc1 w2)
        (.lit (.str err.toWireName)) (.lit (.str err.toWireName)) :=
      interpSlice_substArrowParams_contra hwfΔ hactVac (wfSemTy_to_wfValMapTy_some hsemP1) hnun1 hip1Rel
    have htopW2 : topSlice Δ R j2' (trunc1 w2) pay1 pay2 := by
      have hj2'lt : j2' < j := Nat.lt_of_lt_of_le (Nat.lt_succ_self j2') hjk2
      have hw12 : WExt j2' (truncLe (Nat.le_of_lt hj2'lt) wj) (trunc1 w2) := by
        have h1 := (trunc1_mono_keepDefs hkeep2).1
        rwa [trunc1_truncLe_of_lt hj2'lt hjk2 wj] at h1
      exact (topFam Δ R).mono hw12 ((topFam Δ R).antiLe (Nat.le_of_lt hj2'lt) htop)
    have htopEnv : interpSlice Δ R j2' ρT ρK ρR γ1 [] .top (trunc1 w2) pay1 pay2 := by
      dsimp only [interpSlice, interpFam]; rw [rawInterp_top_env]; exact htopW2
    have hip2Rel : interpSlice Δ R j2' ρT ρK ρR γ1 []
        (substArrowParamsInTy [none, none] 0 .contra p2) (trunc1 w2) pay1 pay2 :=
      strictSubCheck_semSub hwfΔ hwfK rfl hwfIp2 hsubTop henv
        (fun F hF => (hT F hF).mono_le hj2'le) (fun rs hrs => (hR_env rs hrs).mono_le hj2'le) htopEnv
    have hp2Rel : interpSlice Δ R j2' ρT ρK ρR γ1 [args1] p2 (trunc1 w2) pay1 pay2 :=
      interpSlice_substArrowParams_contra hwfΔ hactVac (wfSemTy_to_wfValMapTy_some hsemP2) hnun2 hip2Rel
    have hargs2 : ∀ (i : Nat) (hp : i < ([p1, p2] : List Ty).length)
        (h1 : i < args1.length) (h2 : i < args2.length),
        interpSlice Δ R j2' ρT ρK ρR γ1 [args1] ([p1, p2][i]'hp) (trunc1 w2) (args1[i]'h1) (args2[i]'h2) := by
      intro i hp _ _
      cases i with
      | zero => exact hp1Rel
      | succ i0 =>
        cases i0 with
        | zero => exact hp2Rel
        | succ _ => simp at hp; omega
    have hcall := hvhArr.2.2.2 j2' (Nat.le_refl j2') w2 hwSelf hdefsWf2.anti args1 args2 rfl rfl hargs2
    exact exprRelWith_congr_keepDefs
      (fun m hm _ _ _ _ herr => by simp [hm] at herr; exact herr)
      (fun m hm wm _ u1 u2 hret => by
        simp only [hm, ↓reduceDIte] at hret
        have hout := interpSlice_substArrowParams_cov hwfΔ hactVac (wfSemTy_to_wfValMapTy_some hsemR) hnunR hret
        exact hrOut m (Nat.le_trans hm hj2le) wm u1 u2 hout)
      hcall

end StaticPyretVerify
