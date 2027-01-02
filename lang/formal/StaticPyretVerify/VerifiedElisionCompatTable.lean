import StaticPyretVerify.VerifiedElisionCompatTableA

namespace StaticPyretVerify

open StaticPyret

private theorem exprRel_tableStack_same {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    {sOut : Schema} {vt1_1 vt1_2 vt2_1 vt2_2 : DynExpr}
    (hwfOut : WfSubSchema Δ ΓK ΓR sOut = true)
    (hv1_1 : isDynVal vt1_1 = true) (hv1_2 : isDynVal vt1_2 = true)
    (hv2_1 : isDynVal vt2_1 = true) (hv2_2 : isDynVal vt2_2 = true)
    (ht1 : interpSlice Δ R k ρT ρK ρR γ1 [] (.table sOut) w vt1_1 vt1_2)
    (ht2 : interpSlice Δ R k ρT ρK ρR γ1 [] (.table sOut) w vt2_1 vt2_2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableStack vt1_1 vt2_1) (.tableStack vt1_2 vt2_2) := by
  cases k with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ k' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have ht1_0 := ht1; have ht2_0 := ht2
    cases hsEq : sOut with
    | mk es tl ord =>
      rw [hsEq] at ht1_0 ht2_0 hwfOut
      dsimp only [interpSlice, interpFam] at ht1_0 ht2_0
      rw [rawInterp_table] at ht1_0; rw [rawInterp_table] at ht2_0
      rcases ht1_0 with ⟨_, id1_1, id1_2, cols1, rs1_1, rs1_2, rfl, rfl, _, _, _, _, _, _⟩
      rcases ht2_0 with ⟨_, id2_1, id2_2, cols2, rs2_1, rs2_2, rfl, rfl, _, hlenR2_0, htop2_0, _, _, _⟩
      have hvr1_1 : isDynValRows rs1_1 = true := hv1_1
      have hvr1_2 : isDynValRows rs1_2 = true := hv1_2
      have hvr2_1 : isDynValRows rs2_1 = true := hv2_1
      have hvr2_2 : isDynValRows rs2_2 = true := hv2_2
      by_cases hcolNe : (cols1.length != cols2.length) = true
      · have hev1 : evalDynTableStack cols1 rs1_1 cols2 rs2_1 = .error .domainError := by
          simp [evalDynTableStack, hcolNe]
        have hev2 : evalDynTableStack cols1 rs1_2 cols2 rs2_2 = .error .domainError := by
          simp [evalDynTableStack, hcolNe]
        have herr2 : dynStepFn Δ (wBase w).defs2 σ2 a2
            (.tableStack (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
            some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
        have herr1 : dynStepFn Δ (wBase w).defs1 σ1 a1
            (.tableStack (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
            some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl k' (trunc1 w)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      · have hcolNeF : (cols1.length != cols2.length) = false := Bool.eq_false_iff.mpr hcolNe
        cases hp : evalTableColIdxs cols2 cols1 with
        | none =>
          have hev1 : evalDynTableStack cols1 rs1_1 cols2 rs2_1 = .error .columnNotFound := by
            simp [evalDynTableStack, hcolNeF, hp]
          have hev2 : evalDynTableStack cols1 rs1_2 cols2 rs2_2 = .error .columnNotFound := by
            simp [evalDynTableStack, hcolNeF, hp]
          have herr2 : dynStepFn Δ (wBase w).defs2 σ2 a2
              (.tableStack (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
              some (σ2, a2, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
          have herr1 : dynStepFn Δ (wBase w).defs1 σ1 a1
              (.tableStack (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
              some (σ1, a1, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl k' (trunc1 w)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        | some perm =>
          obtain ⟨hpermLen, hpermSpec⟩ := evalTableColIdxs_spec hp
          have hpermBnd : ∀ (i : Nat) (hi : i < perm.length), perm[i] < cols2.length :=
            fun i hi => (hpermSpec i hi (hpermLen ▸ hi)).1
          obtain ⟨prs1, hpr1, hprs1Len, hprs1Get⟩ := projectDynRows_of_bounds rs2_1 perm
            (fun r hr => (htop2_0 r hr (hlenR2_0 ▸ hr)).1) hpermBnd
          obtain ⟨prs2, hpr2, hprs2Len, hprs2Get⟩ := projectDynRows_of_bounds rs2_2 perm
            (fun r hr => (htop2_0 r (hlenR2_0.symm ▸ hr) hr).2.1) hpermBnd
          obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
            stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
          have ht1' : interpSlice Δ R k' ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w'
              (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id1_2) cols1 rs1_2) :=
            (interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).mono hkeep'.1
              ((interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).anti (hsEq ▸ ht1))
          have ht2' : interpSlice Δ R k' ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w'
              (.tableLit (some id2_1) cols2 rs2_1) (.tableLit (some id2_2) cols2 rs2_2) :=
            (interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).mono hkeep'.1
              ((interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).anti (hsEq ▸ ht2))
          dsimp only [interpSlice, interpFam] at ht1' ht2'
          rw [rawInterp_table] at ht1'; rw [rawInterp_table] at ht2'
          rcases ht1' with ⟨_, _, _, c1', r11', r12', he11, he12, hdist1, hlenR1, htop1, hord1, hexp1, htail1⟩
          injection he11 with _ hc11 hr11; injection he12 with _ _ hr12
          subst hc11; subst hr11; subst hr12
          rcases ht2' with ⟨_, _, _, c2', r21', r22', he21, he22, hdist2, hlenR2, htop2, _, hexp2, htail2⟩
          injection he21 with _ hc21 hr21; injection he22 with _ _ hr22
          subst hc21; subst hr21; subst hr22
          have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
            simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfOut; exact hwfOut.1.1.1.1.1
          let outRs1 := rs1_1 ++ prs1
          let outRs2 := rs1_2 ++ prs2
          have hsplitStack : ∀ {P : DynExpr → DynExpr → Prop} (cIdx : Nat) (hc : cIdx < cols1.length),
              (∀ (rIdx : Nat) (hr1 : rIdx < rs1_1.length) (hr2 : rIdx < rs1_2.length)
                (hc1 : cIdx < rs1_1[rIdx].length) (hc2 : cIdx < rs1_2[rIdx].length),
                P rs1_1[rIdx][cIdx] rs1_2[rIdx][cIdx]) →
              (∀ (r2 : Nat) (hr1 : r2 < rs2_1.length) (hr2 : r2 < rs2_2.length)
                (hp1 : perm[cIdx]'(hpermLen.symm ▸ hc) < rs2_1[r2].length)
                (hp2 : perm[cIdx]'(hpermLen.symm ▸ hc) < rs2_2[r2].length),
                P (rs2_1[r2][perm[cIdx]'(hpermLen.symm ▸ hc)]'hp1)
                  (rs2_2[r2][perm[cIdx]'(hpermLen.symm ▸ hc)]'hp2)) →
              ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length)
                (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
                P outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
            intro P cIdx hc hLeft hRight rIdx hr1 hr2 hc1 hc2
            by_cases hlt : rIdx < rs1_1.length
            · have hlt2 : rIdx < rs1_2.length := hlenR1 ▸ hlt
              have h1Eq : outRs1[rIdx]'hr1 = rs1_1[rIdx]'hlt := List.getElem_append_left hlt
              have h2Eq : outRs2[rIdx]'hr2 = rs1_2[rIdx]'hlt2 := List.getElem_append_left hlt2
              have hc1' : cIdx < (rs1_1[rIdx]'hlt).length := h1Eq ▸ hc1
              have hc2' : cIdx < (rs1_2[rIdx]'hlt2).length := h2Eq ▸ hc2
              have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1_1[rIdx]'hlt)[cIdx]'hc1' := by simp [h1Eq]
              have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs1_2[rIdx]'hlt2)[cIdx]'hc2' := by simp [h2Eq]
              rw [he1, he2]
              exact hLeft rIdx hlt hlt2 hc1' hc2'
            · have hge1 : rs1_1.length ≤ rIdx := Nat.le_of_not_lt hlt
              have hge2 : rs1_2.length ≤ rIdx := hlenR1 ▸ hge1
              let r2 := rIdx - rs1_1.length
              have hr2Eq : rIdx - rs1_2.length = r2 := by simp [r2, hlenR1]
              have hp1Lt : r2 < prs1.length := by simp [outRs1] at hr1; omega
              have hp2Lt : r2 < prs2.length := by simp [outRs2] at hr2; omega
              have hr2_1 : r2 < rs2_1.length := hprs1Len ▸ hp1Lt
              have hr2_2 : r2 < rs2_2.length := hprs2Len ▸ hp2Lt
              have h1Eq : outRs1[rIdx]'hr1 = prs1[r2]'hp1Lt := List.getElem_append_right hge1
              have h2Eq : outRs2[rIdx]'hr2 = prs2[r2]'hp2Lt := by
                have h0 := List.getElem_append_right (as := rs1_2) (bs := prs2) (i := rIdx) hge2 (h₂ := hr2)
                simpa [hr2Eq] using h0
              have hcPerm : cIdx < perm.length := hpermLen.symm ▸ hc
              have hc1P : cIdx < (prs1[r2]'hp1Lt).length := h1Eq ▸ hc1
              have hc2P : cIdx < (prs2[r2]'hp2Lt).length := h2Eq ▸ hc2
              have hg1 := (hprs1Get r2 hp1Lt hr2_1).2 cIdx hc1P hcPerm
              have hg2 := (hprs2Get r2 hp2Lt hr2_2).2 cIdx hc2P hcPerm
              have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (prs1[r2]'hp1Lt)[cIdx]'hc1P := by simp [h1Eq]
              have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (prs2[r2]'hp2Lt)[cIdx]'hc2P := by simp [h2Eq]
              rw [he1, he2, hg1, hg2]
              exact hRight r2 hr2_1 hr2_2
                ((htop2 r2 hr2_1 hr2_2).1 ▸ hpermBnd cIdx hcPerm)
                ((htop2 r2 hr2_1 hr2_2).2.1 ▸ hpermBnd cIdx hcPerm)
          obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
            (es := es) (tl := tl) (ord := ord) (cols := cols1) (rs1 := outRs1) (rs2 := outRs2)
            hidRel hdist1 (by simp [outRs1, outRs2, hlenR1, hprs1Len, hprs2Len, hlenR2])
            (fun rIdx hr1 hr2 => by
              have hl1 : outRs1[rIdx].length = cols1.length := by
                by_cases hlt : rIdx < rs1_1.length
                · rw [show outRs1[rIdx]'hr1 = rs1_1[rIdx]'hlt from List.getElem_append_left hlt]
                  exact (htop1 rIdx hlt (hlenR1 ▸ hlt)).1
                · have hge1 : rs1_1.length ≤ rIdx := Nat.le_of_not_lt hlt
                  have hp1Lt : rIdx - rs1_1.length < prs1.length := by simp [outRs1] at hr1; omega
                  rw [show outRs1[rIdx]'hr1 = prs1[rIdx - rs1_1.length]'hp1Lt from List.getElem_append_right hge1]
                  exact ((hprs1Get _ hp1Lt (hprs1Len ▸ hp1Lt)).1).trans hpermLen
              have hl2 : outRs2[rIdx].length = cols1.length := by
                by_cases hlt : rIdx < rs1_2.length
                · rw [show outRs2[rIdx]'hr2 = rs1_2[rIdx]'hlt from List.getElem_append_left hlt]
                  exact (htop1 rIdx (hlenR1.symm ▸ hlt) hlt).2.1
                · have hge2 : rs1_2.length ≤ rIdx := Nat.le_of_not_lt hlt
                  have hp2Lt : rIdx - rs1_2.length < prs2.length := by simp [outRs2] at hr2; omega
                  rw [show outRs2[rIdx]'hr2 = prs2[rIdx - rs1_2.length]'hp2Lt from List.getElem_append_right hge2]
                  exact ((hprs2Get _ hp2Lt (hprs2Len ▸ hp2Lt)).1).trans hpermLen
              refine ⟨hl1, hl2, fun cIdx hc1 hc2 => ?_⟩
              have hc : cIdx < cols1.length := hl1 ▸ hc1
              exact hsplitStack cIdx hc
                (fun r hr1' hr2' h1' h2' => (htop1 r hr1' hr2').2.2 cIdx h1' h2')
                (fun r2 hr2_1 hr2_2 hp1 hp2 => (htop2 r2 hr2_1 hr2_2).2.2 _ hp1 hp2)
                rIdx hr1 hr2 hc1 hc2)
            (fun ho => by
              obtain ⟨htlC, hcolsEq, hordCells1⟩ := hord1 ho
              refine ⟨htlC, hcolsEq, fun cIdx hc he => hsplitStack cIdx hc (hordCells1 cIdx hc he) ?_⟩
              intro r2 hr2_1 hr2_2 hp1 hp2
              obtain ⟨hj2, hcolPerm⟩ := hpermSpec cIdx (hpermLen.symm ▸ hc) hc
              have hcolAt : cols1[cIdx] = evalColKey ρK es[cIdx].1 := by simp [hcolsEq]
              have hsyn := lookupKeyFieldSyntax_of_getElem_pairwise henv hpw cIdx he
              obtain ⟨c2Idx, hc2Idx, hce2, hcells2⟩ := hexp2 (evalColKey ρK es[cIdx].1) es[cIdx].2 hsyn
              have hIdxEq : c2Idx = perm[cIdx]'(hpermLen.symm ▸ hc) :=
                distinctStrings_idx_unique hc2Idx hj2 hdist2 (hce2.trans (hcolAt.symm.trans hcolPerm.symm))
              subst hIdxEq
              exact hcells2 r2 hr2_1 hr2_2 hp1 hp2)
            (fun col ft hsyn => by
              obtain ⟨cIdx, hc, hce1, hcells1⟩ := hexp1 col ft hsyn
              refine ⟨cIdx, hc, hce1, hsplitStack cIdx hc hcells1 ?_⟩
              intro r2 hr2_1 hr2_2 hp1 hp2
              obtain ⟨hj2, hcolPerm⟩ := hpermSpec cIdx (hpermLen.symm ▸ hc) hc
              obtain ⟨c2Idx, hc2Idx, hce2, hcells2⟩ := hexp2 col ft hsyn
              have hIdxEq : c2Idx = perm[cIdx]'(hpermLen.symm ▸ hc) :=
                distinctStrings_idx_unique hc2Idx hj2 hdist2 (hce2.trans (hce1.symm.trans hcolPerm.symm))
              subst hIdxEq
              exact hcells2 r2 hr2_1 hr2_2 hp1 hp2)
            (by
              cases tl with
              | closed => exact htail1
              | slush ut =>
                intro cIdx hc hnone
                obtain ⟨hj2, hcolPerm⟩ := hpermSpec cIdx (hpermLen.symm ▸ hc) hc
                exact hsplitStack cIdx hc (htail1 cIdx hc hnone)
                  (fun r2 hr2_1 hr2_2 hp1 hp2 => htail2 _ hj2 (hcolPerm.symm ▸ hnone) r2 hr2_1 hr2_2 hp1 hp2)
              | rvar r =>
                dsimp only at htail1 htail2 ⊢
                cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                | none =>
                  rw [hmapR] at htail1; dsimp only at htail1
                  exact htail1
                | some rsRaw =>
                  rw [hmapR] at htail1 htail2; dsimp only at htail1 htail2
                  refine ⟨fun col rf hnone hrf => ?_, ?_⟩
                  · obtain ⟨cIdx, hc, hce1, hcells1⟩ := htail1.1 col rf hnone hrf
                    refine ⟨cIdx, hc, hce1, hsplitStack cIdx hc hcells1 ?_⟩
                    intro r2 hr2_1 hr2_2 hp1 hp2
                    obtain ⟨hj2, hcolPerm⟩ := hpermSpec cIdx (hpermLen.symm ▸ hc) hc
                    obtain ⟨c2Idx, hc2Idx, hce2, hcells2⟩ := htail2.1 col rf hnone hrf
                    have hIdxEq : c2Idx = perm[cIdx]'(hpermLen.symm ▸ hc) :=
                      distinctStrings_idx_unique hc2Idx hj2 hdist2 (hce2.trans (hce1.symm.trans hcolPerm.symm))
                    subst hIdxEq
                    exact hcells2 r2 hr2_1 hr2_2 hp1 hp2
                  · have htail1_2 := htail1.2
                    have htail2_2 := htail2.2
                    cases hrt : rsRaw.tail with
                    | closed =>
                      rw [hrt] at htail1_2; dsimp only at htail1_2
                      exact htail1_2
                    | slush rSlush =>
                      rw [hrt] at htail1_2 htail2_2; dsimp only at htail1_2 htail2_2
                      intro cIdx hc hnone hrawNone
                      obtain ⟨hj2, hcolPerm⟩ := hpermSpec cIdx (hpermLen.symm ▸ hc) hc
                      exact hsplitStack cIdx hc (htail1_2 cIdx hc hnone hrawNone)
                        (fun r2 hr2_1 hr2_2 hp1 hp2 =>
                          htail2_2 _ hj2 (hcolPerm.symm ▸ hnone) (hcolPerm.symm ▸ hrawNone) r2 hr2_1 hr2_2 hp1 hp2))
          have hev1 : evalDynTableStack cols1 rs1_1 cols2 rs2_1 = .ok outRs1 := by
            simp [evalDynTableStack, hcolNeF, hp, hpr1, outRs1]
          have hev2 : evalDynTableStack cols1 rs1_2 cols2 rs2_2 = .ok outRs2 := by
            simp [evalDynTableStack, hcolNeF, hp, hpr2, outRs2]
          have hst2 : dynStepFn Δ (wBase w).defs2 σ2 a2
              (.tableStack (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
              some (σ2, a2 + 1, .step (.tableLit (some a2) cols1 outRs2)) := by
            simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
          have hst1 : dynStepFn Δ (wBase w).defs1 σ1 a1
              (.tableStack (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
              some (σ1, a1 + 1, .step (.tableLit (some a1) cols1 outRs1)) := by
            simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
            (exprRelWith_val hVal1 hVal2 hOut)

theorem exprRel_tableStack {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {ty1_0 ty2_0 : Ty} {s1 s2 sOut : Schema} {t1_1 t1_2 t2_1 t2_2 : DynExpr}
    (hunf1 : unfoldRefineHead ty1_0 = .table s1)
    (hunf2 : unfoldRefineHead ty2_0 = .table s2)
    (hwfS1 : WfSubSchema Δ ΓK ΓR s1 = true)
    (hwfS2 : WfSubSchema Δ ΓK ΓR s2 = true)
    (hspec :
      (strictSubCheck subCheckFuel (.table s2) (.table s1) = true ∧ sOut = s1) ∨
      (strictSubCheck subCheckFuel (.table (s2.withOrdered false)) (.table (s1.withOrdered false)) = true ∧
        sOut = s1.withOrdered false))
    (ht1 : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] ty1_0).rel t1_1 t1_2)
    (ht2 : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] ty2_0).rel t2_1 t2_2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableStack t1_1 t2_1) (.tableStack t1_2 t2_2) := by
  refine exprRel_bind2 DynExpr.tableStack DynExpr.tableStack
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] ty1_0)
    (interpFam Δ R ρT ρK ρR γ1 [] ty2_0) ht1 ht2 ?_
  intro j hjk w2 vt1_1 vt1_2 vt2_1 vt2_2 _ hv1_1 hv1_2 hv2_1 hv2_2 h1Rel0 h2Rel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl1 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s1) w2 vt1_1 vt1_2 := by
    rw [← hunf1]; exact unfoldRefineHead_semSub h1Rel0
  have htbl2 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s2) w2 vt2_1 vt2_2 := by
    rw [← hunf2]; exact unfoldRefineHead_semSub h2Rel0
  rcases hspec with ⟨hsub, hsOutEq⟩ | ⟨hsubUnord, hsOutEq⟩
  · rw [hsOutEq]
    have hwfT1 : WfSubTy Δ ΓK ΓR (.table s1) = true := by cases s1; exact hwfS1
    have hwfT2 : WfSubTy Δ ΓK ΓR (.table s2) = true := by cases s2; exact hwfS2
    have htbl2' := strictSubCheck_semSub hwfΔ hwfK hwfT2 hwfT1 hsub henv hTj hRj htbl2
    exact exprRel_tableStack_same henv hwfS1 hv1_1 hv1_2 hv2_1 hv2_2 htbl1 htbl2'
  · rw [hsOutEq]
    have hwfS1U := wfSubSchema_withOrdered_false hwfS1
    have hwfS2U := wfSubSchema_withOrdered_false hwfS2
    have hwfT1U : WfSubTy Δ ΓK ΓR (.table (s1.withOrdered false)) = true := by cases s1; exact hwfS1U
    have hwfT2U : WfSubTy Δ ΓK ΓR (.table (s2.withOrdered false)) = true := by cases s2; exact hwfS2U
    have htbl1U := interpSlice_table_to_withOrdered_false htbl1
    have htbl2U := strictSubCheck_semSub hwfΔ hwfK hwfT2U hwfT1U hsubUnord henv hTj hRj
      (interpSlice_table_to_withOrdered_false htbl2)
    exact exprRel_tableStack_same henv hwfS1U hv1_1 hv1_2 hv2_1 hv2_2 htbl1U htbl2U

theorem exprRel_tableHConcat {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {ty1_0 ty2_0 : Ty} {s1 s2 sOut : Schema} {t1_1 t1_2 t2_1 t2_2 : DynExpr}
    (hunf1 : unfoldRefineHead ty1_0 = .table s1)
    (hunf2 : unfoldRefineHead ty2_0 = .table s2)
    (hwfS1 : WfSubSchema Δ ΓK ΓR s1 = true)
    (hwfS2 : WfSubSchema Δ ΓK ΓR s2 = true)
    (hspec :
      (∃ es2 ord2, s2 = .mk es2 .closed ord2 ∧
        isSlushTail s1.tail = false ∧
        es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) = true ∧
        sOut = .mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)) ∨
      (sOut = .mk s1.entries (.slush (joinTyList [schemaTailColsTy s1, schemaAllColsTy s2])) false))
    (ht1 : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] ty1_0).rel t1_1 t1_2)
    (ht2 : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] ty2_0).rel t2_1 t2_2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableHConcat t1_1 t2_1) (.tableHConcat t1_2 t2_2) := by
  refine exprRel_bind2 DynExpr.tableHConcat DynExpr.tableHConcat
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] ty1_0)
    (interpFam Δ R ρT ρK ρR γ1 [] ty2_0) ht1 ht2 ?_
  intro j hjk w2 vt1_1 vt1_2 vt2_1 vt2_2 _ hv1_1 hv1_2 hv2_1 hv2_2 h1Rel0 h2Rel0
  have htbl1 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s1) w2 vt1_1 vt1_2 := by
    rw [← hunf1]; exact unfoldRefineHead_semSub h1Rel0
  have htbl2 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s2) w2 vt2_1 vt2_2 := by
    rw [← hunf2]; exact unfoldRefineHead_semSub h2Rel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl1_0 := htbl1; have htbl2_0 := htbl2
    cases hs1Eq : s1 with
    | mk es1 tl1 ord1 =>
      cases hs2Eq : s2 with
      | mk es20 tl20 ord20 =>
        rw [hs1Eq] at htbl1_0; rw [hs2Eq] at htbl2_0
        dsimp only [interpSlice, interpFam] at htbl1_0 htbl2_0
        rw [rawInterp_table] at htbl1_0; rw [rawInterp_table] at htbl2_0
        rcases htbl1_0 with ⟨_, id1_1, id1_2, cols1, rs1_1, rs1_2, rfl, rfl, _, hlenR1_0, _, _, _, _⟩
        rcases htbl2_0 with ⟨_, id2_1, id2_2, cols2, rs2_1, rs2_2, rfl, rfl, _, hlenR2_0, _, _, _, _⟩
        have hvr1_1 : isDynValRows rs1_1 = true := hv1_1
        have hvr1_2 : isDynValRows rs1_2 = true := hv1_2
        have hvr2_1 : isDynValRows rs2_1 = true := hv2_1
        have hvr2_2 : isDynValRows rs2_2 = true := hv2_2
        by_cases hdisj : (cols2.all (fun c => !(cols1.contains c))) = true
        · by_cases hrowLen : rs1_1.length = rs2_1.length
          · have hrowLen2 : rs1_2.length = rs2_2.length := hlenR1_0.symm.trans (hrowLen.trans hlenR2_0)
            obtain ⟨outRs1, hhc1, houtLen1, houtGet1⟩ := hconcatDynRows_of_eq rs1_1 rs2_1 hrowLen
            obtain ⟨outRs2, hhc2, houtLen2, houtGet2⟩ := hconcatDynRows_of_eq rs1_2 rs2_2 hrowLen2
            obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
              stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            have ht1' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s1) w'
                (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id1_2) cols1 rs1_2) :=
              (interpFam Δ R ρT ρK ρR γ1 [] (.table s1)).mono hkeep'.1
                ((interpFam Δ R ρT ρK ρR γ1 [] (.table s1)).anti htbl1)
            have ht2' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s2) w'
                (.tableLit (some id2_1) cols2 rs2_1) (.tableLit (some id2_2) cols2 rs2_2) :=
              (interpFam Δ R ρT ρK ρR γ1 [] (.table s2)).mono hkeep'.1
                ((interpFam Δ R ρT ρK ρR γ1 [] (.table s2)).anti htbl2)
            have ht1Unp := hs1Eq ▸ ht1'; have ht2Unp := hs2Eq ▸ ht2'
            dsimp only [interpSlice, interpFam] at ht1Unp ht2Unp
            rw [rawInterp_table] at ht1Unp; rw [rawInterp_table] at ht2Unp
            rcases ht1Unp with ⟨_, _, _, c1', r11', r12', he11, he12, hdist1, hlenR1, htop1, hord1, hexp1, htail1⟩
            injection he11 with _ hc11 hr11; injection he12 with _ _ hr12
            subst hc11; subst hr11; subst hr12
            rcases ht2Unp with ⟨_, _, _, c2', r21', r22', he21, he22, hdist2, hlenR2, htop2, hord2, hexp2, htail2⟩
            injection he21 with _ hc21 hr21; injection he22 with _ _ hr22
            subst hc21; subst hr21; subst hr22
            have hdisjFn : ∀ x ∈ cols1, cols2.contains x = false := by
              intro x hx
              cases hc2 : cols2.contains x with
              | false => rfl
              | true =>
                have hnot1 := List.all_eq_true.mp hdisj x (List.contains_iff_mem.mp hc2)
                have h1 : cols1.contains x = true := List.contains_iff_mem.mpr hx
                rw [h1] at hnot1; cases hnot1
            have hdistOut : distinctStrings (cols1 ++ cols2) = true :=
              distinctStrings_append_disjoint_pstr hdist1 hdist2 hdisjFn
            have houtLenEq : outRs1.length = outRs2.length := houtLen1.trans (hlenR1.trans houtLen2.symm)
            have htopOut : ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length),
                outRs1[rIdx].length = (cols1 ++ cols2).length ∧
                outRs2[rIdx].length = (cols1 ++ cols2).length ∧
                ∀ (cIdx : Nat) (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
                  rawInterp Δ R j' [] [] [] [] [] .top w' outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
              intro rIdx hr1 hr2
              have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
              have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
              have hr2_1 : rIdx < rs2_1.length := hrowLen ▸ hr1_1
              have hr2_2 : rIdx < rs2_2.length := hrowLen2 ▸ hr1_2
              have hg1 := houtGet1 rIdx hr1 hr1_1 hr2_1
              have hg2 := houtGet2 rIdx hr2 hr1_2 hr2_2
              obtain ⟨hl1_1, hl1_2, htc1⟩ := htop1 rIdx hr1_1 hr1_2
              obtain ⟨hl2_1, hl2_2, htc2⟩ := htop2 rIdx hr2_1 hr2_2
              have hlenO1 : outRs1[rIdx].length = (cols1 ++ cols2).length := by simp [hg1, hl1_1, hl2_1]
              have hlenO2 : outRs2[rIdx].length = (cols1 ++ cols2).length := by simp [hg2, hl1_2, hl2_2]
              refine ⟨hlenO1, hlenO2, fun cIdx hc1 hc2 => ?_⟩
              by_cases hltC : cIdx < cols1.length
              · have hc1_1 : cIdx < rs1_1[rIdx].length := hl1_1.symm ▸ hltC
                have hc1_2 : cIdx < rs1_2[rIdx].length := hl1_2.symm ▸ hltC
                have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1_1[rIdx]'hr1_1)[cIdx]'hc1_1 := by
                  simp [hg1, List.getElem_append_left hc1_1]
                have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs1_2[rIdx]'hr1_2)[cIdx]'hc1_2 := by
                  simp [hg2, List.getElem_append_left hc1_2]
                rw [he1, he2]
                exact htc1 cIdx hc1_1 hc1_2
              · have hge1 : rs1_1[rIdx].length ≤ cIdx := hl1_1.symm ▸ Nat.le_of_not_lt hltC
                have hge2 : rs1_2[rIdx].length ≤ cIdx := hl1_2.symm ▸ Nat.le_of_not_lt hltC
                let c2 := cIdx - cols1.length
                have hc2_1 : c2 < rs2_1[rIdx].length := by simp at hlenO1; omega
                have hc2_2 : c2 < rs2_2[rIdx].length := by simp at hlenO2; omega
                have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs2_1[rIdx]'hr2_1)[c2]'hc2_1 := by
                  have h0 : ((rs1_1[rIdx]'hr1_1) ++ (rs2_1[rIdx]'hr2_1))[cIdx]'(hg1 ▸ hc1) =
                      (rs2_1[rIdx]'hr2_1)[cIdx - (rs1_1[rIdx]'hr1_1).length]'(by rw [hl1_1]; exact hc2_1) :=
                    List.getElem_append_right hge1
                  simpa [hg1, hl1_1, c2] using h0
                have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs2_2[rIdx]'hr2_2)[c2]'hc2_2 := by
                  have h0 : ((rs1_2[rIdx]'hr1_2) ++ (rs2_2[rIdx]'hr2_2))[cIdx]'(hg2 ▸ hc2) =
                      (rs2_2[rIdx]'hr2_2)[cIdx - (rs1_2[rIdx]'hr1_2).length]'(by rw [hl1_2]; exact hc2_2) :=
                    List.getElem_append_right hge2
                  simpa [hg2, hl1_2, c2] using h0
                rw [he1, he2]
                exact htc2 c2 hc2_1 hc2_2
            have hev1 : evalDynTableHConcat cols1 rs1_1 cols2 rs2_1 = .ok outRs1 := by
              unfold evalDynTableHConcat
              simp only [hdisj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhc1]
            have hev2 : evalDynTableHConcat cols1 rs1_2 cols2 rs2_2 = .ok outRs2 := by
              unfold evalDynTableHConcat
              simp only [hdisj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhc2]
            have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
                (.tableHConcat (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
                some (σ2, a2 + 1, .step (.tableLit (some a2) (cols1 ++ cols2) outRs2)) := by
              simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
            have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
                (.tableHConcat (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
                some (σ1, a1 + 1, .step (.tableLit (some a1) (cols1 ++ cols2) outRs1)) := by
              simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
            rcases hspec with ⟨es2, ord2, hs2Spec, hnotSl1, hapEs2, rfl⟩ | rfl
            · rw [hs2Eq] at hs2Spec
              injection hs2Spec with hes2Eq htl2Eq hord2Eq
              subst es20; subst tl20; subst ord20
              dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hs1Eq hnotSl1 hapEs2 ⊢
              rw [hs1Eq] at hapEs2 hnotSl1 ⊢
              dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hnotSl1 ⊢
              have hes2NoneOnLeft : ∀ (c1 : Nat) (hc1 : c1 < cols1.length),
                  lookupKeyFieldSyntax ρK es2 cols1[c1] = none := by
                intro c1 hc1
                cases hlk2 : lookupKeyFieldSyntax ρK es2 cols1[c1] with
                | none => rfl
                | some ft2 =>
                  obtain ⟨k2, hmemK2, hk2Ev⟩ := lookupKeyFieldSyntax_mem hlk2
                  have hapK2 := List.all_eq_true.mp hapEs2 (k2, ft2) hmemK2
                  have hnone1 : lookupKeyFieldSyntax ρK es1 cols1[c1] = none :=
                    hk2Ev ▸ henv.keyApartFromSchema_none hapK2
                  cases tl1 with
                  | slush _ => simp [isSlushTail] at hnotSl1
                  | closed =>
                    have his1 := htail1 c1 hc1
                    rw [hnone1] at his1; cases his1
                  | rvar r =>
                    dsimp only at htail1
                    cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                    | none =>
                      rw [hmapR] at htail1
                      have his1 := htail1 c1 hc1
                      rw [hnone1] at his1; cases his1
                    | some rsRaw =>
                      rw [hmapR] at htail1
                      rw [List.getElem?_map] at hmapR
                      obtain ⟨semRs, hrGet, rfl⟩ := Option.map_eq_some_iff.mp hmapR
                      dsimp only [KeyApartFromSchema, Schema.entries, Schema.tail] at hapK2
                      simp only [Bool.and_eq_true] at hapK2
                      have hsemAp := henv.rowApart_sem hapK2.2
                      simp only [List.getD, hrGet, Option.getD] at hsemAp
                      obtain ⟨hrawNone, hrawClosed⟩ := semKeyApart_lookupRawKey_none hsemAp
                      rw [hk2Ev] at hrawNone
                      have htail2Cl := htail1.2
                      rw [hrawClosed] at htail2Cl
                      have hdisjCl := htail2Cl c1 hc1
                      rw [hnone1, hrawNone] at hdisjCl
                      rcases hdisjCl with h1 | h2
                      · cases h1
                      · cases h2
              have hes1NoneOnEs2 : ∀ (col : PString) (ft2 : Ty),
                  lookupKeyFieldSyntax ρK es2 col = some ft2 →
                  lookupKeyFieldSyntax ρK es1 col = none ∧
                  ∀ (r : Nat) (semRs : SemSchema), tl1 = .rvar r → ρR[r]? = some semRs →
                    lookupRawKey semRs.toRaw.entries col = none ∧ semRs.toRaw.tail = .closed := by
                intro col ft2 hlk2
                obtain ⟨k2, hmemK2, hk2Ev⟩ := lookupKeyFieldSyntax_mem hlk2
                have hapK2 := List.all_eq_true.mp hapEs2 (k2, ft2) hmemK2
                refine ⟨hk2Ev ▸ henv.keyApartFromSchema_none hapK2, fun r semRs htlEq hrGet => ?_⟩
                subst htlEq
                dsimp only [KeyApartFromSchema, Schema.entries, Schema.tail] at hapK2
                simp only [Bool.and_eq_true] at hapK2
                have hsemAp := henv.rowApart_sem hapK2.2
                simp only [List.getD, hrGet, Option.getD] at hsemAp
                simpa [hk2Ev] using semKeyApart_lookupRawKey_none hsemAp
              obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
                (es := es1 ++ es2) (tl := tl1) (ord := ord1 && ord2)
                (cols := cols1 ++ cols2) (rs1 := outRs1) (rs2 := outRs2)
                hidRel hdistOut houtLenEq htopOut
                (fun ho => by
                  simp only [Bool.and_eq_true] at ho
                  obtain ⟨htl1C, hcols1Eq, hordC1⟩ := hord1 ho.1
                  obtain ⟨_, hcols2Eq, hordC2⟩ := hord2 ho.2
                  refine ⟨htl1C, by rw [hcols1Eq, hcols2Eq, ← List.map_append], fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
                  have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                  have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                  have hr2_1 : rIdx < rs2_1.length := hrowLen ▸ hr1_1
                  have hr2_2 : rIdx < rs2_2.length := hrowLen2 ▸ hr1_2
                  have hg1 := houtGet1 rIdx hr1 hr1_1 hr2_1
                  have hg2 := houtGet2 rIdx hr2 hr1_2 hr2_2
                  obtain ⟨hl1_1, hl1_2, _⟩ := htop1 rIdx hr1_1 hr1_2
                  obtain ⟨hl2_1, hl2_2, _⟩ := htop2 rIdx hr2_1 hr2_2
                  have hes1Len : cols1.length = es1.length := by simp [hcols1Eq]
                  by_cases hltC : cIdx < cols1.length
                  · have he1Idx : cIdx < es1.length := hes1Len ▸ hltC
                    have hc1_1 : cIdx < rs1_1[rIdx].length := hl1_1.symm ▸ hltC
                    have hc1_2 : cIdx < rs1_2[rIdx].length := hl1_2.symm ▸ hltC
                    have hesAt : ((es1 ++ es2)[cIdx]'he).2 = (es1[cIdx]'he1Idx).2 := by
                      rw [List.getElem_append_left he1Idx]
                    have hv1At : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1_1[rIdx]'hr1_1)[cIdx]'hc1_1 := by
                      simp [hg1, List.getElem_append_left hc1_1]
                    have hv2At : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs1_2[rIdx]'hr1_2)[cIdx]'hc1_2 := by
                      simp [hg2, List.getElem_append_left hc1_2]
                    rw [hesAt, hv1At, hv2At]
                    exact hordC1 cIdx hltC he1Idx rIdx hr1_1 hr1_2 hc1_1 hc1_2
                  · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                    have hgeEs : es1.length ≤ cIdx := hes1Len ▸ hgeC
                    let c2 := cIdx - cols1.length
                    have hc2Lt : c2 < cols2.length := by simp at hc; omega
                    have he2Lt : c2 < es2.length := by simp [hcols2Eq] at hc2Lt; exact hc2Lt
                    have hc2_1 : c2 < rs2_1[rIdx].length := hl2_1.symm ▸ hc2Lt
                    have hc2_2 : c2 < rs2_2[rIdx].length := hl2_2.symm ▸ hc2Lt
                    have hesAt : ((es1 ++ es2)[cIdx]'he).2 = (es2[c2]'he2Lt).2 := by
                      have h0 : (es1 ++ es2)[cIdx]'he = es2[cIdx - es1.length]'(by rw [← hes1Len]; exact he2Lt) :=
                        List.getElem_append_right hgeEs
                      simpa [hes1Len, c2] using congrArg Prod.snd h0
                    have hv1At : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs2_1[rIdx]'hr2_1)[c2]'hc2_1 := by
                      have h0 : ((rs1_1[rIdx]'hr1_1) ++ (rs2_1[rIdx]'hr2_1))[cIdx]'(hg1 ▸ hc1) =
                          (rs2_1[rIdx]'hr2_1)[cIdx - (rs1_1[rIdx]'hr1_1).length]'(by rw [hl1_1]; exact hc2_1) :=
                        List.getElem_append_right (hl1_1.symm ▸ hgeC)
                      simpa [hg1, hl1_1, c2] using h0
                    have hv2At : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs2_2[rIdx]'hr2_2)[c2]'hc2_2 := by
                      have h0 : ((rs1_2[rIdx]'hr1_2) ++ (rs2_2[rIdx]'hr2_2))[cIdx]'(hg2 ▸ hc2) =
                          (rs2_2[rIdx]'hr2_2)[cIdx - (rs1_2[rIdx]'hr1_2).length]'(by rw [hl1_2]; exact hc2_2) :=
                        List.getElem_append_right (hl1_2.symm ▸ hgeC)
                      simpa [hg2, hl1_2, c2] using h0
                    rw [hesAt, hv1At, hv2At]
                    exact hordC2 c2 hc2Lt he2Lt rIdx hr2_1 hr2_2 hc2_1 hc2_2)
                (fun col ft hsyn => by
                  rw [lookupKeyFieldSyntax_append] at hsyn
                  cases hsyn1 : lookupKeyFieldSyntax ρK es1 col with
                  | some ft1 =>
                    rw [hsyn1] at hsyn
                    injection hsyn with hftEq; subst hftEq
                    obtain ⟨c1, hc1, hce1, hcells1⟩ := hexp1 col ft1 hsyn1
                    have hcOut : c1 < (cols1 ++ cols2).length := by simp; omega
                    refine ⟨c1, hcOut, by rw [List.getElem_append_left hc1]; exact hce1, fun rIdx hr1 hr2 hc1' hc2' => ?_⟩
                    have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                    have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                    have hg1 := houtGet1 rIdx hr1 hr1_1 (hrowLen ▸ hr1_1)
                    have hg2 := houtGet2 rIdx hr2 hr1_2 (hrowLen2 ▸ hr1_2)
                    have hrc1 : c1 < rs1_1[rIdx].length := (htop1 rIdx hr1_1 hr1_2).1.symm ▸ hc1
                    have hrc2 : c1 < rs1_2[rIdx].length := (htop1 rIdx hr1_1 hr1_2).2.1.symm ▸ hc1
                    have hv1At : (outRs1[rIdx]'hr1)[c1]'hc1' = (rs1_1[rIdx]'hr1_1)[c1]'hrc1 := by
                      simp [hg1, List.getElem_append_left hrc1]
                    have hv2At : (outRs2[rIdx]'hr2)[c1]'hc2' = (rs1_2[rIdx]'hr1_2)[c1]'hrc2 := by
                      simp [hg2, List.getElem_append_left hrc2]
                    rw [hv1At, hv2At]
                    exact hcells1 rIdx hr1_1 hr1_2 hrc1 hrc2
                  | none =>
                    rw [hsyn1] at hsyn
                    dsimp only [Option.orElse] at hsyn
                    obtain ⟨c2, hc2, hce2, hcells2⟩ := hexp2 col ft hsyn
                    let cOut := cols1.length + c2
                    have hcOut : cOut < (cols1 ++ cols2).length := by simp [cOut]; omega
                    have hcolOut : (cols1 ++ cols2)[cOut]'hcOut = col := by
                      have h0 : (cols1 ++ cols2)[cOut]'hcOut = cols2[c2]'hc2 := by
                        dsimp only [cOut]
                        rw [List.getElem_append_right (Nat.le_add_right _ _)]
                        simp
                      exact h0.trans hce2
                    refine ⟨cOut, hcOut, hcolOut, fun rIdx hr1 hr2 hc1' hc2' => ?_⟩
                    have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                    have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                    have hr2_1 : rIdx < rs2_1.length := hrowLen ▸ hr1_1
                    have hr2_2 : rIdx < rs2_2.length := hrowLen2 ▸ hr1_2
                    have hg1 := houtGet1 rIdx hr1 hr1_1 hr2_1
                    have hg2 := houtGet2 rIdx hr2 hr1_2 hr2_2
                    obtain ⟨hl1_1, hl1_2, _⟩ := htop1 rIdx hr1_1 hr1_2
                    obtain ⟨hl2_1, hl2_2, _⟩ := htop2 rIdx hr2_1 hr2_2
                    have hrc1 : c2 < rs2_1[rIdx].length := hl2_1.symm ▸ hc2
                    have hrc2 : c2 < rs2_2[rIdx].length := hl2_2.symm ▸ hc2
                    have hv1At : (outRs1[rIdx]'hr1)[cOut]'hc1' = (rs2_1[rIdx]'hr2_1)[c2]'hrc1 := by
                      have h0 : ((rs1_1[rIdx]'hr1_1) ++ (rs2_1[rIdx]'hr2_1))[cOut]'(hg1 ▸ hc1') =
                          (rs2_1[rIdx]'hr2_1)[cOut - (rs1_1[rIdx]'hr1_1).length]'(by simp [hl1_1, cOut, hrc1]) :=
                        List.getElem_append_right (by simp [hl1_1, cOut])
                      simp [hg1, hl1_1, cOut] at h0 ⊢
                    have hv2At : (outRs2[rIdx]'hr2)[cOut]'hc2' = (rs2_2[rIdx]'hr2_2)[c2]'hrc2 := by
                      have h0 : ((rs1_2[rIdx]'hr1_2) ++ (rs2_2[rIdx]'hr2_2))[cOut]'(hg2 ▸ hc2') =
                          (rs2_2[rIdx]'hr2_2)[cOut - (rs1_2[rIdx]'hr1_2).length]'(by simp [hl1_2, cOut, hrc2]) :=
                        List.getElem_append_right (by simp [hl1_2, cOut])
                      simp [hg2, hl1_2, cOut] at h0 ⊢
                    rw [hv1At, hv2At]
                    exact hcells2 rIdx hr2_1 hr2_2 hrc1 hrc2)
                (by
                  have hrightIsSome : ∀ (c2 : Nat) (hc2 : c2 < cols2.length),
                      (lookupKeyFieldSyntax ρK (es1 ++ es2) cols2[c2]).isSome = true := by
                    intro c2 hc2
                    have his2 := htail2 c2 hc2
                    obtain ⟨ft2, hlk2⟩ := Option.isSome_iff_exists.mp his2
                    have hnone1 := (hes1NoneOnEs2 cols2[c2] ft2 hlk2).1
                    rw [lookupKeyFieldSyntax_append, hnone1, hlk2]; rfl
                  cases tl1 with
                  | slush _ => simp [isSlushTail] at hnotSl1
                  | closed =>
                    intro cIdx hc
                    by_cases hltC : cIdx < cols1.length
                    · rw [List.getElem_append_left hltC, lookupKeyFieldSyntax_append, hes2NoneOnLeft cIdx hltC]
                      cases hlk1 : lookupKeyFieldSyntax ρK es1 cols1[cIdx] with
                      | none => have h := htail1 cIdx hltC; rw [hlk1] at h; cases h
                      | some _ => rfl
                    · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                      have hc2 : cIdx - cols1.length < cols2.length := by simp at hc; omega
                      rw [List.getElem_append_right hgeC]
                      exact hrightIsSome (cIdx - cols1.length) hc2
                  | rvar r =>
                    dsimp only at htail1 ⊢
                    cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                    | none =>
                      rw [hmapR] at htail1; dsimp only at htail1
                      intro cIdx hc
                      by_cases hltC : cIdx < cols1.length
                      · rw [List.getElem_append_left hltC, lookupKeyFieldSyntax_append, hes2NoneOnLeft cIdx hltC]
                        cases hlk1 : lookupKeyFieldSyntax ρK es1 cols1[cIdx] with
                        | none => have h := htail1 cIdx hltC; rw [hlk1] at h; cases h
                        | some _ => rfl
                      · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                        have hc2 : cIdx - cols1.length < cols2.length := by simp at hc; omega
                        rw [List.getElem_append_right hgeC]
                        exact hrightIsSome (cIdx - cols1.length) hc2
                    | some rsRaw =>
                      rw [hmapR] at htail1; dsimp only at htail1
                      refine ⟨fun col rf hnoneApp hrf => ?_, ?_⟩
                      · rw [lookupKeyFieldSyntax_append] at hnoneApp
                        have hnone1 : lookupKeyFieldSyntax ρK es1 col = none := by
                          cases h1 : lookupKeyFieldSyntax ρK es1 col with
                          | none => rfl
                          | some _ => rw [h1] at hnoneApp; cases hnoneApp
                        obtain ⟨c1, hc1, hce1, hcells1⟩ := htail1.1 col rf hnone1 hrf
                        have hcOut : c1 < (cols1 ++ cols2).length := by simp; omega
                        refine ⟨c1, hcOut, by rw [List.getElem_append_left hc1]; exact hce1, fun rIdx hr1 hr2 hc1' hc2' => ?_⟩
                        have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                        have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                        have hg1 := houtGet1 rIdx hr1 hr1_1 (hrowLen ▸ hr1_1)
                        have hg2 := houtGet2 rIdx hr2 hr1_2 (hrowLen2 ▸ hr1_2)
                        have hrc1 : c1 < rs1_1[rIdx].length := (htop1 rIdx hr1_1 hr1_2).1.symm ▸ hc1
                        have hrc2 : c1 < rs1_2[rIdx].length := (htop1 rIdx hr1_1 hr1_2).2.1.symm ▸ hc1
                        have hv1At : (outRs1[rIdx]'hr1)[c1]'hc1' = (rs1_1[rIdx]'hr1_1)[c1]'hrc1 := by
                          simp [hg1, List.getElem_append_left hrc1]
                        have hv2At : (outRs2[rIdx]'hr2)[c1]'hc2' = (rs1_2[rIdx]'hr1_2)[c1]'hrc2 := by
                          simp [hg2, List.getElem_append_left hrc2]
                        rw [hv1At, hv2At]
                        exact hcells1 rIdx hr1_1 hr1_2 hrc1 hrc2
                      · have htail1_2 := htail1.2
                        cases hrt : rsRaw.tail with
                        | closed =>
                          rw [hrt] at htail1_2; dsimp only at htail1_2
                          intro cIdx hc
                          by_cases hltC : cIdx < cols1.length
                          · rw [List.getElem_append_left hltC, lookupKeyFieldSyntax_append, hes2NoneOnLeft cIdx hltC]
                            rcases htail1_2 cIdx hltC with h1 | h2
                            · refine Or.inl ?_
                              cases hlk1 : lookupKeyFieldSyntax ρK es1 cols1[cIdx] with
                              | none => rw [hlk1] at h1; cases h1
                              | some _ => rfl
                            · exact Or.inr h2
                          · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                            have hc2 : cIdx - cols1.length < cols2.length := by simp at hc; omega
                            rw [List.getElem_append_right hgeC]
                            exact Or.inl (hrightIsSome (cIdx - cols1.length) hc2)
                        | slush rSlush =>
                          rw [hrt] at htail1_2; dsimp only at htail1_2
                          intro cIdx hc hnoneApp hrawNone rIdx hr1 hr2 hc1' hc2'
                          by_cases hltC : cIdx < cols1.length
                          · rw [List.getElem_append_left hltC] at hnoneApp hrawNone
                            rw [lookupKeyFieldSyntax_append] at hnoneApp
                            have hnone1 : lookupKeyFieldSyntax ρK es1 cols1[cIdx] = none := by
                              cases h1 : lookupKeyFieldSyntax ρK es1 cols1[cIdx] with
                              | none => rfl
                              | some _ => rw [h1] at hnoneApp; cases hnoneApp
                            have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                            have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                            have hg1 := houtGet1 rIdx hr1 hr1_1 (hrowLen ▸ hr1_1)
                            have hg2 := houtGet2 rIdx hr2 hr1_2 (hrowLen2 ▸ hr1_2)
                            have hrc1 : cIdx < rs1_1[rIdx].length := (htop1 rIdx hr1_1 hr1_2).1.symm ▸ hltC
                            have hrc2 : cIdx < rs1_2[rIdx].length := (htop1 rIdx hr1_1 hr1_2).2.1.symm ▸ hltC
                            have hv1At : (outRs1[rIdx]'hr1)[cIdx]'hc1' = (rs1_1[rIdx]'hr1_1)[cIdx]'hrc1 := by
                              simp [hg1, List.getElem_append_left hrc1]
                            have hv2At : (outRs2[rIdx]'hr2)[cIdx]'hc2' = (rs1_2[rIdx]'hr1_2)[cIdx]'hrc2 := by
                              simp [hg2, List.getElem_append_left hrc2]
                            rw [hv1At, hv2At]
                            exact htail1_2 cIdx hltC hnone1 hrawNone rIdx hr1_1 hr1_2 hrc1 hrc2
                          · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                            have hc2 : cIdx - cols1.length < cols2.length := by simp at hc; omega
                            rw [List.getElem_append_right hgeC] at hnoneApp
                            have his := hrightIsSome (cIdx - cols1.length) hc2
                            rw [hnoneApp] at his; cases his)
              exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
                (exprRelWith_val hVal1 hVal2 hOut)
            · have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
                fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
              have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
                fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
              let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy s2]
              have hwfTail1 := wfSubTy_schemaTailColsTy hwfS1
              have hwfAll2 := wfSubTy_schemaAllColsTy hwfS2
              have hsepJoin : SepTyList ΓK ΓR [schemaTailColsTy s1, schemaAllColsTy s2] = true := by
                simp only [WfSubTy, Bool.and_eq_true] at hwfTail1 hwfAll2
                simp [SepTyList, hwfTail1.1, hwfAll2.1]
              have hexJoin : WfExtraList Δ [schemaTailColsTy s1, schemaAllColsTy s2] = true := by
                simp only [WfSubTy, WfExtraTy, Bool.and_eq_true] at hwfTail1 hwfAll2
                simp [WfExtraList, wfDataAritiesList, wfMuClosedList,
                  hwfTail1.2.1, hwfTail1.2.2, hwfAll2.2.1, hwfAll2.2.2]
              have hs1Ent : s1.entries = es1 := by rw [hs1Eq]; rfl
              rw [hs1Ent]
              obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
                (es := es1) (tl := .slush slushTy) (ord := false)
                (cols := cols1 ++ cols2) (rs1 := outRs1) (rs2 := outRs2)
                hidRel hdistOut houtLenEq htopOut
                (fun h => nomatch h)
                (fun col ft hsyn => by
                  obtain ⟨c1, hc1, hce1, hcells1⟩ := hexp1 col ft hsyn
                  have hcOut : c1 < (cols1 ++ cols2).length := by simp; omega
                  refine ⟨c1, hcOut, by rw [List.getElem_append_left hc1]; exact hce1, fun rIdx hr1 hr2 hc1' hc2' => ?_⟩
                  have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                  have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                  have hg1 := houtGet1 rIdx hr1 hr1_1 (hrowLen ▸ hr1_1)
                  have hg2 := houtGet2 rIdx hr2 hr1_2 (hrowLen2 ▸ hr1_2)
                  have hrc1 : c1 < rs1_1[rIdx].length := (htop1 rIdx hr1_1 hr1_2).1.symm ▸ hc1
                  have hrc2 : c1 < rs1_2[rIdx].length := (htop1 rIdx hr1_1 hr1_2).2.1.symm ▸ hc1
                  have hv1At : (outRs1[rIdx]'hr1)[c1]'hc1' = (rs1_1[rIdx]'hr1_1)[c1]'hrc1 := by
                    simp [hg1, List.getElem_append_left hrc1]
                  have hv2At : (outRs2[rIdx]'hr2)[c1]'hc2' = (rs1_2[rIdx]'hr1_2)[c1]'hrc2 := by
                    simp [hg2, List.getElem_append_left hrc2]
                  rw [hv1At, hv2At]
                  exact hcells1 rIdx hr1_1 hr1_2 hrc1 hrc2)
                (fun cIdx hc hnone rIdx hr1 hr2 hc1' hc2' => by
                  have hr1_1 : rIdx < rs1_1.length := houtLen1 ▸ hr1
                  have hr1_2 : rIdx < rs1_2.length := houtLen2 ▸ hr2
                  have hr2_1 : rIdx < rs2_1.length := hrowLen ▸ hr1_1
                  have hr2_2 : rIdx < rs2_2.length := hrowLen2 ▸ hr1_2
                  have hg1 := houtGet1 rIdx hr1 hr1_1 hr2_1
                  have hg2 := houtGet2 rIdx hr2 hr1_2 hr2_2
                  obtain ⟨hl1_1, hl1_2, _⟩ := htop1 rIdx hr1_1 hr1_2
                  obtain ⟨hl2_1, hl2_2, _⟩ := htop2 rIdx hr2_1 hr2_2
                  by_cases hltC : cIdx < cols1.length
                  · rw [List.getElem_append_left hltC] at hnone
                    have hrc1 : cIdx < rs1_1[rIdx].length := hl1_1.symm ▸ hltC
                    have hrc2 : cIdx < rs1_2[rIdx].length := hl1_2.symm ▸ hltC
                    have hv1At : (outRs1[rIdx]'hr1)[cIdx]'hc1' = (rs1_1[rIdx]'hr1_1)[cIdx]'hrc1 := by
                      simp [hg1, List.getElem_append_left hrc1]
                    have hv2At : (outRs2[rIdx]'hr2)[cIdx]'hc2' = (rs1_2[rIdx]'hr1_2)[cIdx]'hrc2 := by
                      simp [hg2, List.getElem_append_left hrc2]
                    rw [hv1At, hv2At]
                    have hnoneS1 : lookupKeyFieldSyntax ρK s1.entries cols1[cIdx] = none :=
                      hs1Ent ▸ hnone
                    have hTailCell := table_tailCell_schemaTailColsTy ht1' hltC hnoneS1 hr1_1 hr1_2 hrc1 hrc2
                    exact mem_joinTyList_semSub hwfΔ hwfK hsepJoin hexJoin List.mem_cons_self henv hTj' hRj' hTailCell
                  · have hgeC : cols1.length ≤ cIdx := Nat.le_of_not_lt hltC
                    let c2 := cIdx - cols1.length
                    have hc2Lt : c2 < cols2.length := by simp at hc; omega
                    have hrc1 : c2 < rs2_1[rIdx].length := hl2_1.symm ▸ hc2Lt
                    have hrc2 : c2 < rs2_2[rIdx].length := hl2_2.symm ▸ hc2Lt
                    have hv1At : (outRs1[rIdx]'hr1)[cIdx]'hc1' = (rs2_1[rIdx]'hr2_1)[c2]'hrc1 := by
                      have h0 : ((rs1_1[rIdx]'hr1_1) ++ (rs2_1[rIdx]'hr2_1))[cIdx]'(hg1 ▸ hc1') =
                          (rs2_1[rIdx]'hr2_1)[cIdx - (rs1_1[rIdx]'hr1_1).length]'(by rw [hl1_1]; exact hrc1) :=
                        List.getElem_append_right (hl1_1.symm ▸ hgeC)
                      simpa [hg1, hl1_1, c2] using h0
                    have hv2At : (outRs2[rIdx]'hr2)[cIdx]'hc2' = (rs2_2[rIdx]'hr2_2)[c2]'hrc2 := by
                      have h0 : ((rs1_2[rIdx]'hr1_2) ++ (rs2_2[rIdx]'hr2_2))[cIdx]'(hg2 ▸ hc2') =
                          (rs2_2[rIdx]'hr2_2)[cIdx - (rs1_2[rIdx]'hr1_2).length]'(by rw [hl1_2]; exact hrc2) :=
                        List.getElem_append_right (hl1_2.symm ▸ hgeC)
                      simpa [hg2, hl1_2, c2] using h0
                    rw [hv1At, hv2At]
                    have hAll2Cell := table_cell_schemaAllColsTy hwfΔ hwfK hwfS2 henv hTj' hRj' ht2' hc2Lt hr2_1 hr2_2 hrc1 hrc2
                    exact mem_joinTyList_semSub hwfΔ hwfK hsepJoin hexJoin
                      (List.mem_cons_of_mem _ List.mem_cons_self) henv hTj' hRj' hAll2Cell)
              exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
                (exprRelWith_val hVal1 hVal2 hOut)
          · have hrowLen2 : rs1_2.length ≠ rs2_2.length := by omega
            have hhc1 := hconcatDynRows_none_of_ne hrowLen
            have hhc2 := hconcatDynRows_none_of_ne hrowLen2
            have hev1 : evalDynTableHConcat cols1 rs1_1 cols2 rs2_1 = .error .domainError := by
              unfold evalDynTableHConcat
              simp only [hdisj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhc1]
            have hev2 : evalDynTableHConcat cols1 rs1_2 cols2 rs2_2 = .error .domainError := by
              unfold evalDynTableHConcat
              simp only [hdisj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhc2]
            have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
                (.tableHConcat (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
                some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
            have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
                (.tableHConcat (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
                some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
            exact stepSimWith_err_pair rfl rfl herr2 herr1
              (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
              (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        · have hdisjF : (cols2.all (fun c => !(cols1.contains c))) = false := Bool.eq_false_iff.mpr hdisj
          have hev1 : evalDynTableHConcat cols1 rs1_1 cols2 rs2_1 = .error .domainError := by
            unfold evalDynTableHConcat
            simp only [hdisjF, Bool.not_false, ↓reduceIte]
          have hev2 : evalDynTableHConcat cols1 rs1_2 cols2 rs2_2 = .error .domainError := by
            unfold evalDynTableHConcat
            simp only [hdisjF, Bool.not_false, ↓reduceIte]
          have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
              (.tableHConcat (.tableLit (some id1_2) cols1 rs1_2) (.tableLit (some id2_2) cols2 rs2_2)) =
              some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_2, hvr2_2, hev2]
          have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
              (.tableHConcat (.tableLit (some id1_1) cols1 rs1_1) (.tableLit (some id2_1) cols2 rs2_1)) =
              some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1_1, hvr2_1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial

theorem exprRel_tableReplaceCol {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 colTy valsTy0 : Ty} {s sv sOut : Schema}
    {t1 t2 c1 c2 vt1 vt2 : DynExpr}
    (hunfT : unfoldRefineHead tblTy0 = .table s)
    (hunfV : unfoldRefineHead valsTy0 = .table sv)
    (hwfS : WfSubSchema Δ ΓK ΓR s = true)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hwfSV : WfSubSchema Δ ΓK ΓR sv = true)
    (hspec :
      (∃ ck kv vTy ordV, colTy = .singStr ck ∧ sv = .mk [(kv, vTy)] .closed ordV ∧
        (lookupColKey s.entries ck).isSome = true ∧
        sOut = .mk (replaceColEntries ck vTy s.entries) s.tail s.ordered) ∨
      (∃ u, s.tail = .slush u ∧
        ((∃ ck, colTy = .singStr ck) ∨ strictSubCheck subCheckFuel colTy .str = true) ∧
        sOut = .mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false))
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2)
    (hv : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] valsTy0).rel vt1 vt2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableReplaceCol t1 c1 vt1) (.tableReplaceCol t2 c2 vt2) := by
  refine exprRel_bind3 DynExpr.tableReplaceCol DynExpr.tableReplaceCol
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] colTy)
    (interpFam Δ R ρT ρK ρR γ1 [] valsTy0) ht hc hv ?_
  intro j hjk w3 valT1 valT2 valC1 valC2 valV1 valV2 _ hvt1 hvt2 _ _ hvv1 hvv2 htRel0 hcRel hvRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w3 valT1 valT2 := by
    rw [← hunfT]; exact unfoldRefineHead_semSub htRel0
  have hvals : interpSlice Δ R j ρT ρK ρR γ1 [] (.table sv) w3 valV1 valV2 := by
    rw [← hunfV]; exact unfoldRefineHead_semSub hvRel0
  have hcolStr : ∃ colS, valC1 = .lit (.str colS) ∧ valC2 = .lit (.str colS) ∧
      (∀ ck, colTy = .singStr ck → colS = evalColKey ρK ck) := by
    rcases hspec with ⟨ck, _, _, _, rfl, _, _, _⟩ | ⟨_, _, hcolOr, _⟩
    · dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      exact ⟨evalColKey ρK ck, rfl, rfl, fun _ h => by injection h with h'; subst h'; rfl⟩
    · rcases hcolOr with ⟨ck, rfl⟩ | hsubStr
      · dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
        rcases hcRel with ⟨rfl, rfl⟩
        exact ⟨evalColKey ρK ck, rfl, rfl, fun _ h => by injection h with h'; subst h'; rfl⟩
      · have hstr := strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
        dsimp only [interpSlice, interpFam] at hstr; rw [rawInterp_str] at hstr
        rcases hstr with ⟨colS, rfl, rfl⟩
        refine ⟨colS, rfl, rfl, fun ck hck => ?_⟩
        subst hck
        dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
        injection hcRel.1 with h1; injection h1
  rcases hcolStr with ⟨colS, rfl, rfl, hcolSing⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl; have hvals0 := hvals
    cases hsEq : s with
    | mk es tl ord =>
      cases hsvEq : sv with
      | mk esV tlV ordV0 =>
        rw [hsEq] at htbl0; rw [hsvEq] at hvals0
        dsimp only [interpSlice, interpFam] at htbl0 hvals0
        rw [rawInterp_table] at htbl0; rw [rawInterp_table] at hvals0
        rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlenR_0, htopT_0, _, _, _⟩
        rcases hvals0 with ⟨_, vid1, vid2, vCols, vRs1, vRs2, rfl, rfl, _, hlenV_0, htopV_0, _, _, _⟩
        have hvr1 : isDynValRows rs1 = true := hvt1
        have hvr2 : isDynValRows rs2 = true := hvt2
        have hvvr1 : isDynValRows vRs1 = true := hvv1
        have hvvr2 : isDynValRows vRs2 = true := hvv2
        cases hf : findColIdx cols colS with
        | none =>
          have hev1 : evalDynTableReplaceCol cols rs1 colS vCols vRs1 = .error .columnNotFound := by
            simp [evalDynTableReplaceCol, hf]
          have hev2 : evalDynTableReplaceCol cols rs2 colS vCols vRs2 = .error .columnNotFound := by
            simp [evalDynTableReplaceCol, hf]
          have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
              (.tableReplaceCol (.tableLit (some id2) cols rs2) (.lit (.str colS)) (.tableLit (some vid2) vCols vRs2)) =
              some (σ2, a2, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr2, hvvr2, hev2]
          have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
              (.tableReplaceCol (.tableLit (some id1) cols rs1) (.lit (.str colS)) (.tableLit (some vid1) vCols vRs1)) =
              some (σ1, a1, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr1, hvvr1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        | some jCol =>
          obtain ⟨hjCol, hcolAtJ⟩ := findColIdx_some_spec hf
          by_cases hvColsNe : (vCols.length != 1) = true
          · have hev1 : evalDynTableReplaceCol cols rs1 colS vCols vRs1 = .error .domainError := by
              simp [evalDynTableReplaceCol, hf, hvColsNe]
            have hev2 : evalDynTableReplaceCol cols rs2 colS vCols vRs2 = .error .domainError := by
              simp [evalDynTableReplaceCol, hf, hvColsNe]
            have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
                (.tableReplaceCol (.tableLit (some id2) cols rs2) (.lit (.str colS)) (.tableLit (some vid2) vCols vRs2)) =
                some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr2, hvvr2, hev2]
            have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
                (.tableReplaceCol (.tableLit (some id1) cols rs1) (.lit (.str colS)) (.tableLit (some vid1) vCols vRs1)) =
                some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1, hvvr1, hev1]
            exact stepSimWith_err_pair rfl rfl herr2 herr1
              (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
              (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
          · have hvColsNeF : (vCols.length != 1) = false := Bool.eq_false_iff.mpr hvColsNe
            have hvColsLen1 : vCols.length = 1 := LawfulBEq.eq_of_beq (by simpa using hvColsNeF)
            by_cases hrowLen : rs1.length = vRs1.length
            · have hrowLen2 : rs2.length = vRs2.length := hlenR_0.symm.trans (hrowLen.trans hlenV_0)
              obtain ⟨outRs1, hrep1, houtLen1, houtGet1⟩ := replaceColInDynRows_of_eq hjCol rs1 vRs1 hrowLen
                (fun r hr => (htopT_0 r hr (hlenR_0 ▸ hr)).1)
                (fun r hv => ((htopV_0 r hv (hlenV_0 ▸ hv)).1).trans hvColsLen1)
              obtain ⟨outRs2, hrep2, houtLen2, houtGet2⟩ := replaceColInDynRows_of_eq hjCol rs2 vRs2 hrowLen2
                (fun r hr => (htopT_0 r (hlenR_0.symm ▸ hr) hr).2.1)
                (fun r hv => ((htopV_0 r (hlenV_0.symm ▸ hv) hv).2.1).trans hvColsLen1)
              obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
                stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
              have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s) w'
                  (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
                (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep'.1
                  ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).anti htbl)
              have hvals' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table sv) w'
                  (.tableLit (some vid1) vCols vRs1) (.tableLit (some vid2) vCols vRs2) :=
                (interpFam Δ R ρT ρK ρR γ1 [] (.table sv)).mono hkeep'.1
                  ((interpFam Δ R ρT ρK ρR γ1 [] (.table sv)).anti hvals)
              have htUnp := hsEq ▸ htbl'; have hvUnp := hsvEq ▸ hvals'
              dsimp only [interpSlice, interpFam] at htUnp hvUnp
              rw [rawInterp_table] at htUnp; rw [rawInterp_table] at hvUnp
              rcases htUnp with ⟨_, _, _, cT', rT1', rT2', heT1, heT2, hdist, hlenR, htopT, hordT, hexpT, htailT⟩
              injection heT1 with _ hcT1 hrT1; injection heT2 with _ _ hrT2
              subst hcT1; subst hrT1; subst hrT2
              rcases hvUnp with ⟨_, _, _, cV', rV1', rV2', heV1, heV2, _, hlenV, htopV, _, hexpV, htailV⟩
              injection heV1 with _ hcV1 hrV1; injection heV2 with _ _ hrV2
              subst hcV1; subst hrV1; subst hrV2
              have houtLenEq : outRs1.length = outRs2.length := houtLen1.trans (hlenR.trans houtLen2.symm)
              have h0V : 0 < vCols.length := by omega
              have htopOut : ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length),
                  outRs1[rIdx].length = cols.length ∧
                  outRs2[rIdx].length = cols.length ∧
                  ∀ (cIdx : Nat) (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
                    rawInterp Δ R j' [] [] [] [] [] .top w' outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
                intro rIdx hr1 hr2
                have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                have hrV1 : rIdx < vRs1.length := hrowLen ▸ hrT1
                have hrV2 : rIdx < vRs2.length := hrowLen2 ▸ hrT2
                obtain ⟨hlO1, hgO1⟩ := houtGet1 rIdx hr1 hrT1 hrV1
                obtain ⟨hlO2, hgO2⟩ := houtGet2 rIdx hr2 hrT2 hrV2
                obtain ⟨hlT1, hlT2, htcT⟩ := htopT rIdx hrT1 hrT2
                obtain ⟨hlV1, hlV2, htcV⟩ := htopV rIdx hrV1 hrV2
                refine ⟨hlO1, hlO2, fun cIdx hc1 hc2 => ?_⟩
                have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ (hlO1 ▸ hc1)
                have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ (hlO2 ▸ hc2)
                rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                by_cases hcj : cIdx = jCol
                · simp only [hcj, ↓reduceIte]
                  exact htcV 0 (hlV1.symm ▸ h0V) (hlV2.symm ▸ h0V)
                · simp only [hcj, ↓reduceIte]
                  exact htcT cIdx hcT1' hcT2'
              have hev1 : evalDynTableReplaceCol cols rs1 colS vCols vRs1 = .ok outRs1 := by
                simp [evalDynTableReplaceCol, hf, hvColsNeF, hrep1]
              have hev2 : evalDynTableReplaceCol cols rs2 colS vCols vRs2 = .ok outRs2 := by
                simp [evalDynTableReplaceCol, hf, hvColsNeF, hrep2]
              have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
                  (.tableReplaceCol (.tableLit (some id2) cols rs2) (.lit (.str colS)) (.tableLit (some vid2) vCols vRs2)) =
                  some (σ2, a2 + 1, .step (.tableLit (some a2) cols outRs2)) := by
                simp [dynStepFn, isDynVal, hvr2, hvvr2, hev2]
              have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
                  (.tableReplaceCol (.tableLit (some id1) cols rs1) (.lit (.str colS)) (.tableLit (some vid1) vCols vRs1)) =
                  some (σ1, a1 + 1, .step (.tableLit (some a1) cols outRs1)) := by
                simp [dynStepFn, isDynVal, hvr1, hvvr1, hev1]
              rcases hspec with ⟨ck, kv, vTy, ordV, hcolCk, hsvSpec, hlkCk, rfl⟩ | ⟨u, htlSl, _, rfl⟩
              · have hcolSEq := hcolSing ck hcolCk
                subst hcolSEq
                rw [hsvEq] at hsvSpec
                injection hsvSpec with hesVEq htlVEq _
                subst hesVEq; subst htlVEq
                dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkCk ⊢
                rw [hsEq] at hlkCk hwfS ⊢
                dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkCk ⊢
                have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
                  simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS; exact hwfS.1.1.1.1.1
                have hvCellTy : ∀ (rIdx : Nat) (hrV1 : rIdx < vRs1.length) (hrV2 : rIdx < vRs2.length)
                    (hcV1 : 0 < vRs1[rIdx].length) (hcV2 : 0 < vRs2[rIdx].length),
                    interpSlice Δ R j' ρT ρK ρR γ1 [] vTy w' vRs1[rIdx][0] vRs2[rIdx][0] := by
                  intro rIdx hrV1 hrV2 hcV1 hcV2
                  have hisV := htailV 0 h0V
                  obtain ⟨ftV, hlkV⟩ := Option.isSome_iff_exists.mp hisV
                  obtain ⟨cV, hcVLt, _, hcellsV⟩ := hexpV vCols[0] ftV hlkV
                  have hcV0 : cV = 0 := by omega
                  subst hcV0
                  dsimp only [lookupKeyFieldSyntax] at hlkV
                  split at hlkV <;> try cases hlkV
                  exact hcellsV rIdx hrV1 hrV2 hcV1 hcV2
                obtain ⟨ftOld, hlkCkEq⟩ := Option.isSome_iff_exists.mp hlkCk
                have hsynOld := henv.lookupColKey_to_syntax hpw hlkCkEq
                obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
                  (es := replaceColEntries ck vTy es) (tl := tl) (ord := ord)
                  (cols := cols) (rs1 := outRs1) (rs2 := outRs2)
                  hidRel hdist houtLenEq htopOut
                  (fun ho => by
                    obtain ⟨htlC, hcolsEq, hordC⟩ := hordT ho
                    refine ⟨htlC, by rw [replaceColEntries_map_eval, ← hcolsEq], fun cIdx hc heR rIdx hr1 hr2 hc1 hc2 => ?_⟩
                    have he : cIdx < es.length := (replaceColEntries_length ck vTy es) ▸ heR
                    have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                    have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                    have hrV1 : rIdx < vRs1.length := hrowLen ▸ hrT1
                    have hrV2 : rIdx < vRs2.length := hrowLen2 ▸ hrT2
                    obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 hrV1
                    obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 hrV2
                    obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                    obtain ⟨hlV1, hlV2, _⟩ := htopV rIdx hrV1 hrV2
                    have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                    have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                    rw [replaceColEntries_getElem_snd henv ck vTy hpw hlkCk cIdx heR he,
                      hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                    have hcolC : cols[cIdx] = evalColKey ρK es[cIdx].1 := by simp [hcolsEq]
                    by_cases hcj : cIdx = jCol
                    · subst hcj
                      simp only [↓reduceIte, ← hcolC, hcolAtJ]
                      exact hvCellTy rIdx hrV1 hrV2 (hlV1.symm ▸ h0V) (hlV2.symm ▸ h0V)
                    · have hneCol : evalColKey ρK es[cIdx].1 ≠ evalColKey ρK ck := by
                        rw [← hcolC, ← hcolAtJ]
                        exact fun heq => hcj (distinctStrings_idx_unique hc hjCol hdist heq)
                      simp only [hcj, hneCol, ↓reduceIte]
                      exact hordC cIdx hc he rIdx hrT1 hrT2 hcT1' hcT2')
                  (fun col ft hsynR => by
                    rw [lookupKeyFieldSyntax_replaceColEntries henv ck vTy col hpw hlkCk] at hsynR
                    by_cases hcolEq : col = evalColKey ρK ck
                    · simp only [hcolEq, ↓reduceIte, Option.some.injEq] at hsynR
                      subst hsynR
                      refine ⟨jCol, hjCol, hcolEq ▸ hcolAtJ, fun rIdx hr1 hr2 hc1 hc2 => ?_⟩
                      have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                      have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                      have hrV1 : rIdx < vRs1.length := hrowLen ▸ hrT1
                      have hrV2 : rIdx < vRs2.length := hrowLen2 ▸ hrT2
                      obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 hrV1
                      obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 hrV2
                      obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                      obtain ⟨hlV1, hlV2, _⟩ := htopV rIdx hrV1 hrV2
                      have hcT1' : jCol < rs1[rIdx].length := hlT1.symm ▸ hjCol
                      have hcT2' : jCol < rs2[rIdx].length := hlT2.symm ▸ hjCol
                      rw [hgO1 jCol hc1 hcT1', hgO2 jCol hc2 hcT2']
                      simp only [↓reduceIte]
                      exact hvCellTy rIdx hrV1 hrV2 (hlV1.symm ▸ h0V) (hlV2.symm ▸ h0V)
                    · simp only [hcolEq, ↓reduceIte] at hsynR
                      obtain ⟨cIdx, hc, hce, hcells⟩ := hexpT col ft hsynR
                      have hcj : cIdx ≠ jCol := fun heq => hcolEq (hce.symm.trans (heq ▸ hcolAtJ))
                      refine ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 => ?_⟩
                      have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                      have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                      have hrV1 : rIdx < vRs1.length := hrowLen ▸ hrT1
                      have hrV2 : rIdx < vRs2.length := hrowLen2 ▸ hrT2
                      obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 hrV1
                      obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 hrV2
                      obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                      have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                      have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                      rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                      simp only [hcj, ↓reduceIte]
                      exact hcells rIdx hrT1 hrT2 hcT1' hcT2')
                  (by
                    have hisSomeEq : ∀ col,
                        (lookupKeyFieldSyntax ρK (replaceColEntries ck vTy es) col).isSome =
                          (lookupKeyFieldSyntax ρK es col).isSome := by
                      intro col
                      rw [lookupKeyFieldSyntax_replaceColEntries henv ck vTy col hpw hlkCk]
                      by_cases hcolEq : col = evalColKey ρK ck
                      · simp [hcolEq, hsynOld]
                      · simp [hcolEq]
                    have hnoneToOrig : ∀ col,
                        lookupKeyFieldSyntax ρK (replaceColEntries ck vTy es) col = none →
                        col ≠ evalColKey ρK ck ∧ lookupKeyFieldSyntax ρK es col = none := by
                      intro col hnone
                      rw [lookupKeyFieldSyntax_replaceColEntries henv ck vTy col hpw hlkCk] at hnone
                      by_cases hcolEq : col = evalColKey ρK ck
                      · simp [hcolEq] at hnone
                      · simp only [hcolEq, ↓reduceIte] at hnone
                        exact ⟨hcolEq, hnone⟩
                    cases tl with
                    | closed =>
                      intro cIdx hc
                      rw [hisSomeEq]
                      exact htailT cIdx hc
                    | slush ut =>
                      intro cIdx hc hnoneR rIdx hr1 hr2 hc1 hc2
                      obtain ⟨hneCol, hnone⟩ := hnoneToOrig cols[cIdx] hnoneR
                      have hcj : cIdx ≠ jCol := fun heq => hneCol (heq ▸ hcolAtJ)
                      have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                      have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                      obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 (hrowLen ▸ hrT1)
                      obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 (hrowLen2 ▸ hrT2)
                      obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                      have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                      have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                      rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                      simp only [hcj, ↓reduceIte]
                      exact htailT cIdx hc hnone rIdx hrT1 hrT2 hcT1' hcT2'
                    | rvar r =>
                      dsimp only at htailT ⊢
                      cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                      | none =>
                        rw [hmapR] at htailT; dsimp only at htailT
                        intro cIdx hc
                        rw [hisSomeEq]
                        exact htailT cIdx hc
                      | some rsRaw =>
                        rw [hmapR] at htailT; dsimp only at htailT
                        refine ⟨fun col rf hnoneR hrf => ?_, ?_⟩
                        · obtain ⟨hneCol, hnone⟩ := hnoneToOrig col hnoneR
                          obtain ⟨cIdx, hc, hce, hcells⟩ := htailT.1 col rf hnone hrf
                          have hcj : cIdx ≠ jCol := fun heq => hneCol (hce.symm.trans (heq ▸ hcolAtJ))
                          refine ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 => ?_⟩
                          have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                          have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                          obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 (hrowLen ▸ hrT1)
                          obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 (hrowLen2 ▸ hrT2)
                          obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                          have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                          have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                          rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                          simp only [hcj, ↓reduceIte]
                          exact hcells rIdx hrT1 hrT2 hcT1' hcT2'
                        · have htailT2 := htailT.2
                          cases hrt : rsRaw.tail with
                          | closed =>
                            rw [hrt] at htailT2; dsimp only at htailT2
                            intro cIdx hc
                            rw [hisSomeEq]
                            exact htailT2 cIdx hc
                          | slush rSlush =>
                            rw [hrt] at htailT2; dsimp only at htailT2
                            intro cIdx hc hnoneR hrawNone rIdx hr1 hr2 hc1 hc2
                            obtain ⟨hneCol, hnone⟩ := hnoneToOrig cols[cIdx] hnoneR
                            have hcj : cIdx ≠ jCol := fun heq => hneCol (heq ▸ hcolAtJ)
                            have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                            have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                            obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 (hrowLen ▸ hrT1)
                            obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 (hrowLen2 ▸ hrT2)
                            obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                            have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                            have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                            rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                            simp only [hcj, ↓reduceIte]
                            exact htailT2 cIdx hc hnone hrawNone rIdx hrT1 hrT2 hcT1' hcT2')
                exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
                  (exprRelWith_val hVal1 hVal2 hOut)
              · have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
                  fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
                have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
                  fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
                have hwfU : WfSubTy Δ ΓK ΓR u = true := by
                  rw [hsEq] at htlSl hwfS
                  dsimp only [Schema.tail] at htlSl; subst htlSl
                  simp only [WfSubSchema, SepSchema, SepRowTail, WfExtraSchema, wfDataAritiesSchema,
                    wfDataAritiesRowTail, wfMuClosedSchema, wfMuClosedRowTail, Bool.and_eq_true] at hwfS
                  simp [WfSubTy, WfExtraTy, hwfS.1.1.2.1, hwfS.2.1.2, hwfS.2.2.2]
                have hwfAllS := wfSubTy_schemaAllColsTy hwfS
                have hwfAllSV := wfSubTy_schemaAllColsTy hwfSV
                have hsepJoin : SepTyList ΓK ΓR [u, schemaAllColsTy s, schemaAllColsTy sv] = true := by
                  simp only [WfSubTy, Bool.and_eq_true] at hwfU hwfAllS hwfAllSV
                  simp [SepTyList, hwfU.1, hwfAllS.1, hwfAllSV.1]
                have hexJoin : WfExtraList Δ [u, schemaAllColsTy s, schemaAllColsTy sv] = true := by
                  simp only [WfSubTy, WfExtraTy, Bool.and_eq_true] at hwfU hwfAllS hwfAllSV
                  simp [WfExtraList, wfDataAritiesList, wfMuClosedList,
                    hwfU.2.1, hwfU.2.2, hwfAllS.2.1, hwfAllS.2.2, hwfAllSV.2.1, hwfAllSV.2.2]
                obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_slush0
                  (slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])
                  (cols := cols) (rs1 := outRs1) (rs2 := outRs2)
                  hidRel hdist houtLenEq htopOut
                  (fun rIdx hr1 hr2 cIdx hc hc1 hc2 => by
                    have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                    have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                    have hrV1 : rIdx < vRs1.length := hrowLen ▸ hrT1
                    have hrV2 : rIdx < vRs2.length := hrowLen2 ▸ hrT2
                    obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1 hrV1
                    obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2 hrV2
                    obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                    obtain ⟨hlV1, hlV2, _⟩ := htopV rIdx hrV1 hrV2
                    have hcT1' : cIdx < rs1[rIdx].length := hlT1.symm ▸ hc
                    have hcT2' : cIdx < rs2[rIdx].length := hlT2.symm ▸ hc
                    rw [hgO1 cIdx hc1 hcT1', hgO2 cIdx hc2 hcT2']
                    by_cases hcj : cIdx = jCol
                    · simp only [hcj, ↓reduceIte]
                      have hVCell := table_cell_schemaAllColsTy hwfΔ hwfK hwfSV henv hTj' hRj' hvals'
                        h0V hrV1 hrV2 (hlV1.symm ▸ h0V) (hlV2.symm ▸ h0V)
                      exact mem_joinTyList_semSub hwfΔ hwfK hsepJoin hexJoin
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) henv hTj' hRj' hVCell
                    · simp only [hcj, ↓reduceIte]
                      have hSCell := table_cell_schemaAllColsTy hwfΔ hwfK hwfS henv hTj' hRj' htbl'
                        hc hrT1 hrT2 hcT1' hcT2'
                      exact mem_joinTyList_semSub hwfΔ hwfK hsepJoin hexJoin
                        (List.mem_cons_of_mem _ List.mem_cons_self) henv hTj' hRj' hSCell)
                exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
                  (exprRelWith_val hVal1 hVal2 hOut)
            · have hrowLen2 : rs2.length ≠ vRs2.length := by omega
              have hrep1 := replaceColInDynRows_none_of_ne jCol hrowLen
              have hrep2 := replaceColInDynRows_none_of_ne jCol hrowLen2
              have hev1 : evalDynTableReplaceCol cols rs1 colS vCols vRs1 = .error .domainError := by
                simp [evalDynTableReplaceCol, hf, hvColsNeF, hrep1]
              have hev2 : evalDynTableReplaceCol cols rs2 colS vCols vRs2 = .error .domainError := by
                simp [evalDynTableReplaceCol, hf, hvColsNeF, hrep2]
              have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
                  (.tableReplaceCol (.tableLit (some id2) cols rs2) (.lit (.str colS)) (.tableLit (some vid2) vCols vRs2)) =
                  some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr2, hvvr2, hev2]
              have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
                  (.tableReplaceCol (.tableLit (some id1) cols rs1) (.lit (.str colS)) (.tableLit (some vid1) vCols vRs1)) =
                  some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hvr1, hvvr1, hev1]
              exact stepSimWith_err_pair rfl rfl herr2 herr1
                (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
                (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial

theorem exprRel_tableDrop {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 colTy : Ty} {s sOut : Schema} {t1 t2 c1 c2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfS : WfSubSchema Δ ΓK ΓR s = true)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hspec :
      (∃ ck, colTy = .singStr ck ∧ (lookupColKey s.entries ck).isSome = true ∧
        sOut = .mk (dropColEntries ck s.entries) s.tail s.ordered) ∨
      (∃ u, s.tail = .slush u ∧
        ((∃ ck, colTy = .singStr ck) ∨ strictSubCheck subCheckFuel colTy .str = true) ∧
        sOut = .mk [] (.slush (schemaSlushRetTy s u)) false))
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableDrop t1 c1) (.tableDrop t2 c2) := by
  refine exprRel_bind2 DynExpr.tableDrop DynExpr.tableDrop
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] colTy) ht hc ?_
  intro j hjk w2 vt1 vt2 vc1 vc2 _ hvt1 hvt2 _ _ htRel0 hcRel
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w2 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hcolStr : ∃ colS, vc1 = .lit (.str colS) ∧ vc2 = .lit (.str colS) ∧
      (∀ ck, colTy = .singStr ck → colS = evalColKey ρK ck) := by
    rcases hspec with ⟨ck, rfl, _, _⟩ | ⟨_, _, hcolOr, _⟩
    · dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      exact ⟨evalColKey ρK ck, rfl, rfl, fun _ h => by injection h with h'; subst h'; rfl⟩
    · rcases hcolOr with ⟨ck, rfl⟩ | hsubStr
      · dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
        rcases hcRel with ⟨rfl, rfl⟩
        exact ⟨evalColKey ρK ck, rfl, rfl, fun _ h => by injection h with h'; subst h'; rfl⟩
      · have hstr := strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
        dsimp only [interpSlice, interpFam] at hstr; rw [rawInterp_str] at hstr
        rcases hstr with ⟨colS, rfl, rfl⟩
        refine ⟨colS, rfl, rfl, fun ck hck => ?_⟩
        subst hck
        dsimp only [interpFam] at hcRel; rw [rawInterp_singStr] at hcRel
        injection hcRel.1 with h1; injection h1
  rcases hcolStr with ⟨colS, rfl, rfl, hcolSing⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    cases hsEq : s with
    | mk es tl ord =>
      rw [hsEq] at htbl0
      dsimp only [interpSlice, interpFam] at htbl0
      rw [rawInterp_table] at htbl0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, _, _, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      cases hf : findColIdx cols colS with
      | none =>
        have hev1 : evalDynTableDrop cols rs1 colS = .error .columnNotFound := by simp [evalDynTableDrop, hf]
        have hev2 : evalDynTableDrop cols rs2 colS = .error .columnNotFound := by simp [evalDynTableDrop, hf]
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
            (.tableDrop (.tableLit (some id2) cols rs2) (.lit (.str colS))) =
            some (σ2, a2, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
            (.tableDrop (.tableLit (some id1) cols rs1) (.lit (.str colS))) =
            some (σ1, a1, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | some jCol =>
        obtain ⟨hjCol, hcolAtJ⟩ := findColIdx_some_spec hf
        obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
          stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s) w'
            (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
          (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep'.1
            ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).anti htbl)
        have htUnp := hsEq ▸ htbl'
        dsimp only [interpSlice, interpFam] at htUnp
        rw [rawInterp_table] at htUnp
        rcases htUnp with ⟨_, _, _, cols', rs1', rs2', he1, he2, hdist, hlenR, htopT, hordT, hexpT, htailT⟩
        injection he1 with _ hc1Eq hr1Eq; injection he2 with _ _ hr2Eq
        subst hc1Eq; subst hr1Eq; subst hr2Eq
        let outCols := dropIdxList jCol cols
        let outRs1 := rs1.map (dropIdxList jCol)
        let outRs2 := rs2.map (dropIdxList jCol)
        have houtColsLen : outCols.length = cols.length - 1 := dropIdxList_length hjCol
        have hdistOut : distinctStrings outCols = true := distinctStrings_dropIdxList jCol hdist
        let origIdx (i : Nat) : Nat := if i < jCol then i else i + 1
        have horigLt : ∀ {i : Nat}, i < outCols.length → origIdx i < cols.length := by
          intro i hi; dsimp only [origIdx]; split <;> omega
        have horigNe : ∀ (i : Nat), origIdx i ≠ jCol := by
          intro i; dsimp only [origIdx]; split <;> omega
        have houtColAt : ∀ (i : Nat) (hi : i < outCols.length),
            outCols[i] = cols[origIdx i]'(horigLt hi) :=
          fun i hi => dropIdxList_getElem hjCol i hi
        have htopOut : ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length),
            outRs1[rIdx].length = outCols.length ∧
            outRs2[rIdx].length = outCols.length ∧
            ∀ (cIdx : Nat) (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
              rawInterp Δ R j' [] [] [] [] [] .top w' outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
          intro rIdx hr1 hr2
          have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
          have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
          obtain ⟨hlT1, hlT2, htcT⟩ := htopT rIdx hrT1 hrT2
          have hlO1 : outRs1[rIdx].length = outCols.length := by
            simp only [outRs1, List.getElem_map]
            rw [dropIdxList_length (hlT1.symm ▸ hjCol), hlT1, houtColsLen]
          have hlO2 : outRs2[rIdx].length = outCols.length := by
            simp only [outRs2, List.getElem_map]
            rw [dropIdxList_length (hlT2.symm ▸ hjCol), hlT2, houtColsLen]
          refine ⟨hlO1, hlO2, fun cIdx hc1 hc2 => ?_⟩
          have hcOut : cIdx < outCols.length := hlO1 ▸ hc1
          have ho1 : origIdx cIdx < rs1[rIdx].length := hlT1.symm ▸ horigLt hcOut
          have ho2 : origIdx cIdx < rs2[rIdx].length := hlT2.symm ▸ horigLt hcOut
          have hg1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1[rIdx]'hrT1)[origIdx cIdx]'ho1 := by
            simp only [outRs1, List.getElem_map, origIdx]
            exact dropIdxList_getElem (hlT1.symm ▸ hjCol) cIdx (by simpa [outRs1] using hc1)
          have hg2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs2[rIdx]'hrT2)[origIdx cIdx]'ho2 := by
            simp only [outRs2, List.getElem_map, origIdx]
            exact dropIdxList_getElem (hlT2.symm ▸ hjCol) cIdx (by simpa [outRs2] using hc2)
          rw [hg1, hg2]
          exact htcT (origIdx cIdx) ho1 ho2
        have hev1 : evalDynTableDrop cols rs1 colS = .ok (outCols, outRs1) := by
          simp [evalDynTableDrop, hf, outCols, outRs1]
        have hev2 : evalDynTableDrop cols rs2 colS = .ok (outCols, outRs2) := by
          simp [evalDynTableDrop, hf, outCols, outRs2]
        have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
            (.tableDrop (.tableLit (some id2) cols rs2) (.lit (.str colS))) =
            some (σ2, a2 + 1, .step (.tableLit (some a2) outCols outRs2)) := by
          simp [dynStepFn, isDynVal, hvr2, hev2]
        have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
            (.tableDrop (.tableLit (some id1) cols rs1) (.lit (.str colS))) =
            some (σ1, a1 + 1, .step (.tableLit (some a1) outCols outRs1)) := by
          simp [dynStepFn, isDynVal, hvr1, hev1]
        rcases hspec with ⟨ck, hcolCk, hlkCk, rfl⟩ | ⟨u, htlSl, _, rfl⟩
        · have hcolSEq := hcolSing ck hcolCk
          subst hcolSEq
          dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkCk ⊢
          rw [hsEq] at hlkCk hwfS ⊢
          dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkCk ⊢
          have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
            simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS; exact hwfS.1.1.1.1.1
          have hfindDropped : ∀ (c : Nat) (hc : c < cols.length),
              c ≠ jCol → ∃ (i : Nat) (hi : i < outCols.length), origIdx i = c := by
            intro c hc hne
            by_cases hlt : c < jCol
            · have hi : c < outCols.length := by omega
              exact ⟨c, hi, by simp [origIdx, hlt]⟩
            · have hi : c - 1 < outCols.length := by omega
              have hnotLt : ¬ (c - 1 < jCol) := by omega
              exact ⟨c - 1, hi, by simp [origIdx, hnotLt]; omega⟩
          have hlkDropAt : ∀ (i : Nat) (hi : i < outCols.length),
              lookupKeyFieldSyntax ρK (dropColEntries ck es) outCols[i] =
                lookupKeyFieldSyntax ρK es (cols[origIdx i]'(horigLt hi)) := by
            intro i hi
            rw [houtColAt i hi, lookupKeyFieldSyntax_dropColEntries henv ck _ hpw hlkCk]
            have hneCol : cols[origIdx i]'(horigLt hi) ≠ evalColKey ρK ck := by
              rw [← hcolAtJ]
              exact fun heq => horigNe i (distinctStrings_idx_unique (horigLt hi) hjCol hdist heq)
            simp [hneCol]
          obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
            (es := dropColEntries ck es) (tl := tl) (ord := ord)
            (cols := outCols) (rs1 := outRs1) (rs2 := outRs2)
            hidRel hdistOut (by simp [outRs1, outRs2, hlenR]) htopOut
            (fun ho => by
              obtain ⟨htlC, hcolsEq, hordC⟩ := hordT ho
              have hjEs : jCol < es.length := by simpa [hcolsEq] using hjCol
              have hevEsJ : evalColKey ρK es[jCol].1 = evalColKey ρK ck := by
                rw [← hcolAtJ]; simp [hcolsEq]
              have hdropEq : dropColEntries ck es = dropIdxList jCol es :=
                dropColEntries_eq_dropIdxList henv ck hjEs hpw hlkCk hevEsJ
              have hmapDrop : ∀ {j : Nat} {xs : List (ColKey × Ty)},
                  (dropIdxList j xs).map (fun (ek, _) => evalColKey ρK ek) =
                    dropIdxList j (xs.map (fun (ek, _) => evalColKey ρK ek)) := by
                intro j xs
                induction xs generalizing j with
                | nil => cases j <;> rfl
                | cons _ xs ih =>
                  cases j with
                  | zero => rfl
                  | succ j0 => simp [dropIdxList, ih]
              refine ⟨htlC, by rw [hdropEq, hmapDrop, ← hcolsEq], fun cIdx hc heD rIdx hr1 hr2 hc1 hc2 => ?_⟩
              have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
              have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
              obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
              have hoEs : origIdx cIdx < es.length := by
                have := horigLt hc; simpa [hcolsEq] using this
              have ho1 : origIdx cIdx < rs1[rIdx].length := hlT1.symm ▸ horigLt hc
              have ho2 : origIdx cIdx < rs2[rIdx].length := hlT2.symm ▸ horigLt hc
              have hesAt : ((dropColEntries ck es)[cIdx]'heD).2 = (es[origIdx cIdx]'hoEs).2 := by
                have heDrop : cIdx < (dropIdxList jCol es).length := hdropEq ▸ heD
                have h0 := dropIdxList_getElem hjEs cIdx heDrop
                simpa [hdropEq, origIdx] using congrArg Prod.snd h0
              have hg1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1[rIdx]'hrT1)[origIdx cIdx]'ho1 := by
                simp only [outRs1, List.getElem_map, origIdx]
                exact dropIdxList_getElem (hlT1.symm ▸ hjCol) cIdx (by simpa [outRs1] using hc1)
              have hg2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs2[rIdx]'hrT2)[origIdx cIdx]'ho2 := by
                simp only [outRs2, List.getElem_map, origIdx]
                exact dropIdxList_getElem (hlT2.symm ▸ hjCol) cIdx (by simpa [outRs2] using hc2)
              rw [hesAt, hg1, hg2]
              exact hordC (origIdx cIdx) (horigLt hc) hoEs rIdx hrT1 hrT2 ho1 ho2)
            (fun col ft hsynD => by
              rw [lookupKeyFieldSyntax_dropColEntries henv ck col hpw hlkCk] at hsynD
              by_cases hcolEq : col = evalColKey ρK ck
              · simp [hcolEq] at hsynD
              · simp only [hcolEq, ↓reduceIte] at hsynD
                obtain ⟨cOrig, hcOrig, hceOrig, hcells⟩ := hexpT col ft hsynD
                have hcNe : cOrig ≠ jCol := fun heq => hcolEq (hceOrig.symm.trans (heq ▸ hcolAtJ))
                obtain ⟨iOut, hiOut, horigEq⟩ := hfindDropped cOrig hcOrig hcNe
                refine ⟨iOut, hiOut, by rw [houtColAt iOut hiOut]; simpa [horigEq] using hceOrig,
                  fun rIdx hr1 hr2 hc1 hc2 => ?_⟩
                have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
                have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
                obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                have ho1 : origIdx iOut < rs1[rIdx].length := hlT1.symm ▸ horigLt hiOut
                have ho2 : origIdx iOut < rs2[rIdx].length := hlT2.symm ▸ horigLt hiOut
                have hg1 : (outRs1[rIdx]'hr1)[iOut]'hc1 = (rs1[rIdx]'hrT1)[origIdx iOut]'ho1 := by
                  simp only [outRs1, List.getElem_map, origIdx]
                  exact dropIdxList_getElem (hlT1.symm ▸ hjCol) iOut (by simpa [outRs1] using hc1)
                have hg2 : (outRs2[rIdx]'hr2)[iOut]'hc2 = (rs2[rIdx]'hrT2)[origIdx iOut]'ho2 := by
                  simp only [outRs2, List.getElem_map, origIdx]
                  exact dropIdxList_getElem (hlT2.symm ▸ hjCol) iOut (by simpa [outRs2] using hc2)
                rw [hg1, hg2]
                dsimp only [interpSlice, interpFam]
                simpa [horigEq] using hcells rIdx hrT1 hrT2 (horigEq ▸ ho1) (horigEq ▸ ho2))
            (by
              cases tl with
              | closed =>
                intro i hi
                rw [hlkDropAt i hi]
                exact htailT (origIdx i) (horigLt hi)
              | slush ut =>
                intro i hi hnoneD rIdx hr1 hr2 hc1 hc2
                rw [hlkDropAt i hi] at hnoneD
                have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
                have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
                obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                have ho1 : origIdx i < rs1[rIdx].length := hlT1.symm ▸ horigLt hi
                have ho2 : origIdx i < rs2[rIdx].length := hlT2.symm ▸ horigLt hi
                have hg1 : (outRs1[rIdx]'hr1)[i]'hc1 = (rs1[rIdx]'hrT1)[origIdx i]'ho1 := by
                  simp only [outRs1, List.getElem_map, origIdx]
                  exact dropIdxList_getElem (hlT1.symm ▸ hjCol) i (by simpa [outRs1] using hc1)
                have hg2 : (outRs2[rIdx]'hr2)[i]'hc2 = (rs2[rIdx]'hrT2)[origIdx i]'ho2 := by
                  simp only [outRs2, List.getElem_map, origIdx]
                  exact dropIdxList_getElem (hlT2.symm ▸ hjCol) i (by simpa [outRs2] using hc2)
                rw [hg1, hg2]
                exact htailT (origIdx i) (horigLt hi) hnoneD rIdx hrT1 hrT2 ho1 ho2
              | rvar r =>
                dsimp only at htailT ⊢
                cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                | none =>
                  rw [hmapR] at htailT; dsimp only at htailT
                  intro i hi
                  rw [hlkDropAt i hi]
                  exact htailT (origIdx i) (horigLt hi)
                | some rsRaw =>
                  have hmapR0 := hmapR
                  rw [hmapR] at htailT; dsimp only at htailT
                  refine ⟨fun col rf hnoneD hrf => ?_, ?_⟩
                  · rw [List.getElem?_map] at hmapR0
                    obtain ⟨semRs, hrGet, rfl⟩ := Option.map_eq_some_iff.mp hmapR0
                    obtain ⟨ftCk, hlkCkEq⟩ := Option.isSome_iff_exists.mp hlkCk
                    have hmemCk := lookupColKey_mem hlkCkEq
                    have hrApCk : RowApart ΓR r ck = true := by
                      simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS
                      exact List.all_eq_true.mp hwfS.1.2.2 (ck, ftCk) hmemCk
                    have hsemAp := henv.rowApart_sem hrApCk
                    simp only [List.getD, hrGet, Option.getD] at hsemAp
                    have hrawCkNone := (semKeyApart_lookupRawKey_none hsemAp).1
                    have hcolNeCk : col ≠ evalColKey ρK ck := by
                      intro heq; subst heq; rw [hrawCkNone] at hrf; cases hrf
                    rw [lookupKeyFieldSyntax_dropColEntries henv ck col hpw hlkCk] at hnoneD
                    simp only [hcolNeCk, ↓reduceIte] at hnoneD
                    obtain ⟨cOrig, hcOrig, hceOrig, hcells⟩ := htailT.1 col rf hnoneD hrf
                    have hcNe : cOrig ≠ jCol := fun heq => hcolNeCk (hceOrig.symm.trans (heq ▸ hcolAtJ))
                    obtain ⟨iOut, hiOut, horigEq⟩ := hfindDropped cOrig hcOrig hcNe
                    refine ⟨iOut, hiOut, by rw [houtColAt iOut hiOut]; simpa [horigEq] using hceOrig,
                      fun rIdx hr1 hr2 hc1 hc2 => ?_⟩
                    have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
                    have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
                    obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                    have ho1 : origIdx iOut < rs1[rIdx].length := hlT1.symm ▸ horigLt hiOut
                    have ho2 : origIdx iOut < rs2[rIdx].length := hlT2.symm ▸ horigLt hiOut
                    have hg1 : (outRs1[rIdx]'hr1)[iOut]'hc1 = (rs1[rIdx]'hrT1)[origIdx iOut]'ho1 := by
                      simp only [outRs1, List.getElem_map, origIdx]
                      exact dropIdxList_getElem (hlT1.symm ▸ hjCol) iOut (by simpa [outRs1] using hc1)
                    have hg2 : (outRs2[rIdx]'hr2)[iOut]'hc2 = (rs2[rIdx]'hrT2)[origIdx iOut]'ho2 := by
                      simp only [outRs2, List.getElem_map, origIdx]
                      exact dropIdxList_getElem (hlT2.symm ▸ hjCol) iOut (by simpa [outRs2] using hc2)
                    rw [hg1, hg2]
                    simpa [horigEq] using hcells rIdx hrT1 hrT2 (horigEq ▸ ho1) (horigEq ▸ ho2)
                  · have htailT2 := htailT.2
                    cases hrt : rsRaw.tail with
                    | closed =>
                      rw [hrt] at htailT2; dsimp only at htailT2
                      intro i hi
                      rw [hlkDropAt i hi, houtColAt i hi]
                      exact htailT2 (origIdx i) (horigLt hi)
                    | slush rSlush =>
                      rw [hrt] at htailT2; dsimp only at htailT2
                      intro i hi hnoneD hrawNone rIdx hr1 hr2 hc1 hc2
                      rw [hlkDropAt i hi] at hnoneD
                      rw [houtColAt i hi] at hrawNone
                      have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
                      have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
                      obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                      have ho1 : origIdx i < rs1[rIdx].length := hlT1.symm ▸ horigLt hi
                      have ho2 : origIdx i < rs2[rIdx].length := hlT2.symm ▸ horigLt hi
                      have hg1 : (outRs1[rIdx]'hr1)[i]'hc1 = (rs1[rIdx]'hrT1)[origIdx i]'ho1 := by
                        simp only [outRs1, List.getElem_map, origIdx]
                        exact dropIdxList_getElem (hlT1.symm ▸ hjCol) i (by simpa [outRs1] using hc1)
                      have hg2 : (outRs2[rIdx]'hr2)[i]'hc2 = (rs2[rIdx]'hrT2)[origIdx i]'ho2 := by
                        simp only [outRs2, List.getElem_map, origIdx]
                        exact dropIdxList_getElem (hlT2.symm ▸ hjCol) i (by simpa [outRs2] using hc2)
                      rw [hg1, hg2]
                      exact htailT2 (origIdx i) (horigLt hi) hnoneD hrawNone rIdx hrT1 hrT2 ho1 ho2)
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
            (exprRelWith_val hVal1 hVal2 hOut)
        · have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
            fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
          have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
            fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
          rw [hsEq] at htlSl hwfS htbl' ⊢
          dsimp only [Schema.tail] at htlSl; subst htlSl
          obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_slush0
            (slushTy := schemaSlushRetTy (.mk es (.slush u) ord) u)
            (cols := outCols) (rs1 := outRs1) (rs2 := outRs2)
            hidRel hdistOut (by simp [outRs1, outRs2, hlenR]) htopOut
            (fun rIdx hr1 hr2 i hi hc1 hc2 => by
              have hrT1 : rIdx < rs1.length := by simpa [outRs1] using hr1
              have hrT2 : rIdx < rs2.length := by simpa [outRs2] using hr2
              obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
              have ho1 : origIdx i < rs1[rIdx].length := hlT1.symm ▸ horigLt hi
              have ho2 : origIdx i < rs2[rIdx].length := hlT2.symm ▸ horigLt hi
              have hg1 : (outRs1[rIdx]'hr1)[i]'hc1 = (rs1[rIdx]'hrT1)[origIdx i]'ho1 := by
                simp only [outRs1, List.getElem_map, origIdx]
                exact dropIdxList_getElem (hlT1.symm ▸ hjCol) i (by simpa [outRs1] using hc1)
              have hg2 : (outRs2[rIdx]'hr2)[i]'hc2 = (rs2[rIdx]'hrT2)[origIdx i]'ho2 := by
                simp only [outRs2, List.getElem_map, origIdx]
                exact dropIdxList_getElem (hlT2.symm ▸ hjCol) i (by simpa [outRs2] using hc2)
              rw [hg1, hg2]
              exact table_cell_schemaSlushRetTy hwfΔ hwfK hwfS henv hTj' hRj' htbl'
                (horigLt hi) hrT1 hrT2 ho1 ho2)
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
            (exprRelWith_val hVal1 hVal2 hOut)

theorem exprRel_tableRename {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 oldTy newTy : Ty} {s sOut : Schema}
    {t1 t2 oc1 oc2 nc1 nc2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfS : WfSubSchema Δ ΓK ΓR s = true)
    (hwfOld : WfSubTy Δ ΓK ΓR oldTy = true)
    (hwfNew : WfSubTy Δ ΓK ΓR newTy = true)
    (hspec :
      (∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew ∧
        (lookupColKey s.entries kOld).isSome = true ∧
        KeyApartFromSchema ΓK ΓR kNew s = true ∧
        sOut = .mk (renameColEntries kOld kNew s.entries) s.tail s.ordered) ∨
      (∃ u, s.tail = .slush u ∧
        ((∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew) ∨
          (strictSubCheck subCheckFuel oldTy .str = true ∧ strictSubCheck subCheckFuel newTy .str = true)) ∧
        sOut = .mk [] (.slush (schemaSlushRetTy s u)) false))
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hoc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] oldTy).rel oc1 oc2)
    (hnc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] newTy).rel nc1 nc2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableRename t1 oc1 nc1) (.tableRename t2 oc2 nc2) := by
  refine exprRel_bind3 DynExpr.tableRename DynExpr.tableRename
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] oldTy)
    (interpFam Δ R ρT ρK ρR γ1 [] newTy) ht hoc hnc ?_
  intro j hjk w3 vt1 vt2 voc1 voc2 vnc1 vnc2 _ hvt1 hvt2 _ _ _ _ htRel0 hocRel hncRel
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w3 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hcolsStr : ∃ sOld sNew, voc1 = .lit (.str sOld) ∧ voc2 = .lit (.str sOld) ∧
      vnc1 = .lit (.str sNew) ∧ vnc2 = .lit (.str sNew) ∧
      (∀ kOld kNew, oldTy = .singStr kOld → newTy = .singStr kNew →
        sOld = evalColKey ρK kOld ∧ sNew = evalColKey ρK kNew) := by
    rcases hspec with ⟨kOld, kNew, rfl, rfl, _, _, _⟩ | ⟨_, _, hcolOr, _⟩
    · dsimp only [interpFam] at hocRel hncRel
      rw [rawInterp_singStr] at hocRel; rw [rawInterp_singStr] at hncRel
      rcases hocRel with ⟨rfl, rfl⟩; rcases hncRel with ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ _ h1 h2 => by
        injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact ⟨rfl, rfl⟩⟩
    · rcases hcolOr with ⟨kOld, kNew, rfl, rfl⟩ | ⟨hsubO, hsubN⟩
      · dsimp only [interpFam] at hocRel hncRel
        rw [rawInterp_singStr] at hocRel; rw [rawInterp_singStr] at hncRel
        rcases hocRel with ⟨rfl, rfl⟩; rcases hncRel with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ _ h1 h2 => by
          injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact ⟨rfl, rfl⟩⟩
      · have hstrO := strictSubCheck_semSub hwfΔ hwfK hwfOld rfl hsubO henv hTj hRj hocRel
        have hstrN := strictSubCheck_semSub hwfΔ hwfK hwfNew rfl hsubN henv hTj hRj hncRel
        dsimp only [interpSlice, interpFam] at hstrO hstrN
        rw [rawInterp_str] at hstrO; rw [rawInterp_str] at hstrN
        rcases hstrO with ⟨sOld, rfl, rfl⟩; rcases hstrN with ⟨sNew, rfl, rfl⟩
        refine ⟨sOld, sNew, rfl, rfl, rfl, rfl, fun kOld kNew ho hn => ?_⟩
        subst ho; subst hn
        dsimp only [interpFam] at hocRel hncRel
        rw [rawInterp_singStr] at hocRel; rw [rawInterp_singStr] at hncRel
        injection hocRel.1 with h1; injection h1 with h1'
        injection hncRel.1 with h2; injection h2 with h2'
        exact ⟨h1', h2'⟩
  rcases hcolsStr with ⟨sOld, sNew, rfl, rfl, rfl, rfl, hsingEq⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    cases hsEq : s with
    | mk es tl ord =>
      rw [hsEq] at htbl0
      dsimp only [interpSlice, interpFam] at htbl0
      rw [rawInterp_table] at htbl0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, _, _, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      cases hev : evalTableRename cols sOld sNew with
      | error err =>
        have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
            (.tableRename (.tableLit (some id2) cols rs2) (.lit (.str sOld)) (.lit (.str sNew))) =
            some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev]
        have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
            (.tableRename (.tableLit (some id1) cols rs1) (.lit (.str sOld)) (.lit (.str sNew))) =
            some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | ok outCols =>
        have hrenUnp : cols.contains sOld = true ∧ cols.contains sNew = false ∧
            outCols = renameColNames sOld sNew cols := by
          unfold evalTableRename at hev
          cases hcOld : cols.contains sOld with
          | false => simp only [hcOld, Bool.not_false, ↓reduceIte] at hev; nomatch hev
          | true =>
            cases hcNew : cols.contains sNew with
            | true => simp only [hcOld, hcNew, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev; nomatch hev
            | false =>
              simp only [hcOld, hcNew, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hev
              exact ⟨rfl, rfl, hev.symm⟩
        rcases hrenUnp with ⟨hhasOld, hnotNew, rfl⟩
        obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
          stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s) w'
            (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
          (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep'.1
            ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).anti htbl)
        have htUnp := hsEq ▸ htbl'
        dsimp only [interpSlice, interpFam] at htUnp
        rw [rawInterp_table] at htUnp
        rcases htUnp with ⟨_, _, _, cols', rs1', rs2', he1, he2, hdist, hlenR, htopT, hordT, hexpT, htailT⟩
        injection he1 with _ hc1Eq hr1Eq; injection he2 with _ _ hr2Eq
        subst hc1Eq; subst hr1Eq; subst hr2Eq
        let outCols := renameColNames sOld sNew cols
        have houtColsLen : outCols.length = cols.length := renameColNames_length sOld sNew cols
        have hdistOut : distinctStrings outCols = true :=
          distinctStrings_renameColNames sOld sNew hdist hnotNew
        have htopOut : ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
            rs1[rIdx].length = outCols.length ∧
            rs2[rIdx].length = outCols.length ∧
            ∀ (cIdx : Nat) (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
              rawInterp Δ R j' [] [] [] [] [] .top w' rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
          intro rIdx hr1 hr2
          obtain ⟨hl1, hl2, htc⟩ := htopT rIdx hr1 hr2
          exact ⟨hl1.trans houtColsLen.symm, hl2.trans houtColsLen.symm, htc⟩
        have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
            (.tableRename (.tableLit (some id2) cols rs2) (.lit (.str sOld)) (.lit (.str sNew))) =
            some (σ2, a2 + 1, .step (.tableLit (some a2) outCols rs2)) := by
          simp [dynStepFn, isDynVal, hvr2, hev, outCols]
        have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
            (.tableRename (.tableLit (some id1) cols rs1) (.lit (.str sOld)) (.lit (.str sNew))) =
            some (σ1, a1 + 1, .step (.tableLit (some a1) outCols rs1)) := by
          simp [dynStepFn, isDynVal, hvr1, hev, outCols]
        rcases hspec with ⟨kOld, kNew, hOldCk, hNewCk, hlkOld, hapNew, rfl⟩ | ⟨u, htlSl, _, rfl⟩
        · obtain ⟨hsOldEq, hsNewEq⟩ := hsingEq kOld kNew hOldCk hNewCk
          subst hsOldEq; subst hsNewEq
          dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkOld ⊢
          rw [hsEq] at hlkOld hapNew hwfS ⊢
          dsimp only [Schema.entries, Schema.tail, Schema.ordered] at hlkOld ⊢
          have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
            simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS; exact hwfS.1.1.1.1.1
          have hapNewEs : es.all (fun (ek, _) => KeyApart ΓK kNew ek) = true := by
            dsimp only [KeyApartFromSchema, Schema.entries] at hapNew
            simp only [Bool.and_eq_true] at hapNew
            exact hapNew.1
          obtain ⟨ftOld, hlkOldEq⟩ := Option.isSome_iff_exists.mp hlkOld
          have hmemOld := lookupColKey_mem hlkOldEq
          have hneNewOld : evalColKey ρK kNew ≠ evalColKey ρK kOld :=
            henv.keyApart_ne (List.all_eq_true.mp hapNewEs (kOld, ftOld) hmemOld)
          have hsynNewNone : lookupKeyFieldSyntax ρK es (evalColKey ρK kNew) = none :=
            henv.keyApartFromSchema_none hapNew
          have hlkRenAt : ∀ (cIdx : Nat) (ho : cIdx < outCols.length) (hc : cIdx < cols.length),
              lookupKeyFieldSyntax ρK (renameColEntries kOld kNew es) (outCols[cIdx]'ho) =
                lookupKeyFieldSyntax ρK es (cols[cIdx]'hc) := by
            intro cIdx ho hc
            have hg := renameColNames_getElem (evalColKey ρK kOld) (evalColKey ρK kNew) cols cIdx ho hc
            change lookupKeyFieldSyntax ρK (renameColEntries kOld kNew es)
                ((renameColNames (evalColKey ρK kOld) (evalColKey ρK kNew) cols)[cIdx]'ho) = _
            rw [hg, lookupKeyFieldSyntax_renameColEntries henv kOld kNew _ hpw hlkOld hapNewEs]
            by_cases hcOld : (cols[cIdx]'hc == evalColKey ρK kOld) = true
            · have hcEq : cols[cIdx]'hc = evalColKey ρK kOld := LawfulBEq.eq_of_beq hcOld
              simp [hcEq]
            · have hcNeOld : cols[cIdx]'hc ≠ evalColKey ρK kOld :=
                fun heq => by simp [heq] at hcOld
              have hcNeNew : cols[cIdx]'hc ≠ evalColKey ρK kNew :=
                getElem_ne_of_contains_false hnotNew hc
              simp [hcOld, hcNeOld, hcNeNew]
          obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
            (es := renameColEntries kOld kNew es) (tl := tl) (ord := ord)
            (cols := outCols) (rs1 := rs1) (rs2 := rs2)
            hidRel hdistOut hlenR htopOut
            (fun ho => by
              obtain ⟨htlC, hcolsEq, hordC⟩ := hordT ho
              refine ⟨htlC, by rw [renameColEntries_map_eval henv kOld kNew hpw hlkOld, ← hcolsEq],
                fun cIdx hcO heR rIdx hr1 hr2 hc1 hc2 => ?_⟩
              have hc : cIdx < cols.length := houtColsLen ▸ hcO
              have he : cIdx < es.length := (renameColEntries_length kOld kNew es) ▸ heR
              rw [renameColEntries_getElem_snd kOld kNew es cIdx heR he]
              exact hordC cIdx hc he rIdx hr1 hr2 hc1 hc2)
            (fun col ft hsynR => by
              rw [lookupKeyFieldSyntax_renameColEntries henv kOld kNew col hpw hlkOld hapNewEs] at hsynR
              by_cases hcNew : col = evalColKey ρK kNew
              · simp only [hcNew, ↓reduceIte] at hsynR
                obtain ⟨cIdx, hc, hceOld, hcells⟩ := hexpT (evalColKey ρK kOld) ft hsynR
                have hcO : cIdx < outCols.length := houtColsLen.symm ▸ hc
                have houtAt : outCols[cIdx]'hcO = col := by
                  have hg := renameColNames_getElem (evalColKey ρK kOld) (evalColKey ρK kNew) cols cIdx hcO hc
                  change (renameColNames _ _ cols)[cIdx]'hcO = col
                  rw [hg, hceOld]; simp [hcNew]
                exact ⟨cIdx, hcO, houtAt, hcells⟩
              · simp only [hcNew, ↓reduceIte] at hsynR
                by_cases hcOld : col = evalColKey ρK kOld
                · simp [hcOld] at hsynR
                · simp only [hcOld, ↓reduceIte] at hsynR
                  obtain ⟨cIdx, hc, hce, hcells⟩ := hexpT col ft hsynR
                  have hcO : cIdx < outCols.length := houtColsLen.symm ▸ hc
                  have houtAt : outCols[cIdx]'hcO = col := by
                    have hg := renameColNames_getElem (evalColKey ρK kOld) (evalColKey ρK kNew) cols cIdx hcO hc
                    change (renameColNames _ _ cols)[cIdx]'hcO = col
                    rw [hg, hce, beq_eq_false_iff_ne.mpr hcOld]; simp
                  exact ⟨cIdx, hcO, houtAt, hcells⟩)
            (by
              cases tl with
              | closed =>
                intro cIdx hcO
                rw [hlkRenAt cIdx hcO (houtColsLen ▸ hcO)]
                exact htailT cIdx (houtColsLen ▸ hcO)
              | slush ut =>
                intro cIdx hcO hnoneR
                rw [hlkRenAt cIdx hcO (houtColsLen ▸ hcO)] at hnoneR
                exact htailT cIdx (houtColsLen ▸ hcO) hnoneR
              | rvar r =>
                dsimp only at htailT ⊢
                cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
                | none =>
                  rw [hmapR] at htailT; dsimp only at htailT
                  intro cIdx hcO
                  rw [hlkRenAt cIdx hcO (houtColsLen ▸ hcO)]
                  exact htailT cIdx (houtColsLen ▸ hcO)
                | some rsRaw =>
                  have hmapR0 := hmapR
                  rw [hmapR] at htailT; dsimp only at htailT
                  rw [List.getElem?_map] at hmapR0
                  obtain ⟨semRs, hrGet, rfl⟩ := Option.map_eq_some_iff.mp hmapR0
                  have hrApOld : RowApart ΓR r kOld = true := by
                    simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS
                    exact List.all_eq_true.mp hwfS.1.2.2 (kOld, ftOld) hmemOld
                  have hrApNew : RowApart ΓR r kNew = true := by
                    dsimp only [KeyApartFromSchema, Schema.tail] at hapNew
                    simp only [Bool.and_eq_true] at hapNew
                    exact hapNew.2
                  have hsemApOld := henv.rowApart_sem hrApOld
                  have hsemApNew := henv.rowApart_sem hrApNew
                  simp only [List.getD, hrGet, Option.getD] at hsemApOld hsemApNew
                  have hrawOldNone := (semKeyApart_lookupRawKey_none hsemApOld).1
                  have hrawNewNone := (semKeyApart_lookupRawKey_none hsemApNew).1
                  have hrawRenAt : ∀ (cIdx : Nat) (ho : cIdx < outCols.length) (hc : cIdx < cols.length),
                      lookupRawKey semRs.toRaw.entries (outCols[cIdx]'ho) =
                        lookupRawKey semRs.toRaw.entries (cols[cIdx]'hc) := by
                    intro cIdx ho hc
                    have hg := renameColNames_getElem (evalColKey ρK kOld) (evalColKey ρK kNew) cols cIdx ho hc
                    change lookupRawKey _ ((renameColNames _ _ cols)[cIdx]'ho) = _
                    rw [hg]
                    by_cases hb : (cols[cIdx]'hc == evalColKey ρK kOld) = true
                    · have hce : cols[cIdx]'hc = evalColKey ρK kOld := LawfulBEq.eq_of_beq hb
                      simp [hce, hrawNewNone, hrawOldNone]
                    · simp [hb]
                  refine ⟨fun col rf hnoneR hrf => ?_, ?_⟩
                  · have hcNeOld : col ≠ evalColKey ρK kOld := by
                      intro heq; subst heq; rw [hrawOldNone] at hrf; cases hrf
                    have hcNeNew : col ≠ evalColKey ρK kNew := by
                      intro heq; subst heq; rw [hrawNewNone] at hrf; cases hrf
                    rw [lookupKeyFieldSyntax_renameColEntries henv kOld kNew col hpw hlkOld hapNewEs] at hnoneR
                    simp only [hcNeNew, hcNeOld, ↓reduceIte] at hnoneR
                    obtain ⟨cIdx, hc, hce, hcells⟩ := htailT.1 col rf hnoneR hrf
                    have hcO : cIdx < outCols.length := houtColsLen.symm ▸ hc
                    have houtAt : outCols[cIdx]'hcO = col := by
                      have hg := renameColNames_getElem (evalColKey ρK kOld) (evalColKey ρK kNew) cols cIdx hcO hc
                      change (renameColNames _ _ cols)[cIdx]'hcO = col
                      rw [hg, hce, beq_eq_false_iff_ne.mpr hcNeOld]; simp
                    exact ⟨cIdx, hcO, houtAt, hcells⟩
                  · have htailT2 := htailT.2
                    cases hrt : semRs.toRaw.tail with
                    | closed =>
                      rw [hrt] at htailT2; dsimp only at htailT2
                      intro cIdx hcO
                      rw [hlkRenAt cIdx hcO (houtColsLen ▸ hcO), hrawRenAt cIdx hcO (houtColsLen ▸ hcO)]
                      exact htailT2 cIdx (houtColsLen ▸ hcO)
                    | slush rSlush =>
                      rw [hrt] at htailT2; dsimp only at htailT2
                      intro cIdx hcO hnoneR hrawNone
                      rw [hlkRenAt cIdx hcO (houtColsLen ▸ hcO)] at hnoneR
                      rw [hrawRenAt cIdx hcO (houtColsLen ▸ hcO)] at hrawNone
                      exact htailT2 cIdx (houtColsLen ▸ hcO) hnoneR hrawNone)
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
            (exprRelWith_val hVal1 hVal2 hOut)
        · have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
            fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
          have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
            fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
          rw [hsEq] at htlSl hwfS htbl' ⊢
          dsimp only [Schema.tail] at htlSl; subst htlSl
          obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_slush0
            (slushTy := schemaSlushRetTy (.mk es (.slush u) ord) u)
            (cols := outCols) (rs1 := rs1) (rs2 := rs2)
            hidRel hdistOut hlenR htopOut
            (fun rIdx hr1 hr2 cIdx hcO hc1 hc2 =>
              table_cell_schemaSlushRetTy hwfΔ hwfK hwfS henv hTj' hRj' htbl'
                (houtColsLen ▸ hcO) hr1 hr2 hc1 hc2)
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
            (exprRelWith_val hVal1 hVal2 hOut)

def tableSelectTblCtx (Δ : Adts) (colsExprs : List DynExpr) : DynEvalCtx Δ where
  K := fun t => .tableSelect t colsExprs
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def tableSelectColsCtx (Δ : Adts) (vt : DynExpr) (hvt : isDynVal vt = true) : ArgListCtx Δ where
  K := DynExpr.tableSelect vt
  nonVal := fun _ => rfl
  mapStep := fun _ _ hs => by simp [dynStepFn, hvt, hs]
  mapErr := fun _ _ hs => by simp [dynStepFn, hvt, hs]

theorem exprRel_tableSelect {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 : Ty} {colTys : List Ty} {s sOut : Schema}
    {t1 t2 : DynExpr} {cs1 cs2 : List DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfS : WfSubSchema Δ ΓK ΓR s = true)
    (hwfColTys : ∀ ct ∈ colTys, WfSubTy Δ ΓK ΓR ct = true)
    (hspec :
      (∃ ks outEs, extractSingKeys colTys = some ks ∧ selectLookupCols s.entries ks = some outEs ∧
        sOut = .mk outEs .closed true) ∨
      (∃ u, s.tail = .slush u ∧
        ((∃ ks, extractSingKeys colTys = some ks) ∨ allSubStr colTys = true) ∧
        sOut = .mk [] (.slush (schemaSlushRetTy s u)) false))
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hlen1 : cs1.length = colTys.length)
    (hlen2 : cs2.length = colTys.length)
    (hcs : ∀ (i : Nat) (ht : i < colTys.length) (h1 : i < cs1.length) (h2 : i < cs2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTys[i]).rel cs1[i] cs2[i]) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table sOut) wj u1 u2)
      (.tableSelect t1 cs1) (.tableSelect t2 cs2) := by
  refine exprRelWith_bind (tableSelectTblCtx Δ cs1) (tableSelectTblCtx Δ cs2) ht ?_
  intro j hjk w1 vt1 vt2 hkeep1 hvt1 hvt2 htRel0
  dsimp only [tableSelectTblCtx]
  let Rs : List SemTypeFam := colTys.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs.length = colTys.length := List.length_map _
  refine exprRel_argList (tableSelectColsCtx Δ vt1 hvt1) (tableSelectColsCtx Δ vt2 hvt2) Rs
    (hlen1.trans hRsLen.symm) (hlen2.trans hRsLen.symm)
    (fun i hi h1 h2 m hmj w2 hkeep2 => by
      have htI : i < colTys.length := hRsLen ▸ hi
      have hRsEq : Rs[i]'hi = interpFam Δ R ρT ρK ρR γ1 [] colTys[i] := by simp [Rs]
      rw [hRsEq]
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hcs i htI h1 h2 m (Nat.le_trans hmj hjk) w2 hkeepTot) ?_
  intro m hmj w2 vs1 vs2 hkeep2 hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  dsimp only [tableSelectColsCtx]
  have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
    fun F hF => (hT F hF).mono_le (Nat.le_trans hmj hjk)
  have hRm : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m rs :=
    fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hmj hjk)
  have htbl0 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w1 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have htbl : interpSlice Δ R m ρT ρK ρR γ1 [] (.table s) w2 vt1 vt2 :=
    (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep2.1
      ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).antiLe hmj htbl0)
  have hallStr : ∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
      ∃ strVal, vs1[i]'h1 = .lit (.str strVal) ∧ vs2[i]'h2 = .lit (.str strVal) := by
    intro i h1 h2
    have hiRs : i < Rs.length := hvs1Len ▸ h1
    have htI : i < colTys.length := hRsLen ▸ hiRs
    have h0 := hvsRel i hiRs h1 h2
    have hRsEq : Rs[i]'hiRs = interpFam Δ R ρT ρK ρR γ1 [] colTys[i] := by simp [Rs]
    rw [hRsEq] at h0
    rcases hspec with ⟨ks, _, hexKs, _, _⟩ | ⟨_, _, hcolOr, _⟩
    · obtain ⟨hksLen, hksAt⟩ := extractSingKeys_spec hexKs
      have hkI : i < ks.length := hksLen.symm ▸ htI
      rw [hksAt i htI hkI] at h0
      dsimp only [interpFam] at h0; rw [rawInterp_singStr] at h0
      exact ⟨evalColKey ρK (ks[i]'hkI), h0.1, h0.2⟩
    · rcases hcolOr with ⟨ks, hexKs⟩ | hsubAll
      · obtain ⟨hksLen, hksAt⟩ := extractSingKeys_spec hexKs
        have hkI : i < ks.length := hksLen.symm ▸ htI
        rw [hksAt i htI hkI] at h0
        dsimp only [interpFam] at h0; rw [rawInterp_singStr] at h0
        exact ⟨evalColKey ρK (ks[i]'hkI), h0.1, h0.2⟩
      · have hsubI := allSubStr_getElem hsubAll i htI
        have hwfI := hwfColTys colTys[i] (List.getElem_mem htI)
        have hstr := strictSubCheck_semSub hwfΔ hwfK hwfI rfl hsubI henv hTm hRm h0
        dsimp only [interpSlice, interpFam] at hstr; rw [rawInterp_str] at hstr
        exact hstr
  obtain ⟨selCols, hvsEq, hexStr, hselLen, hselAt⟩ :=
    extractDynStrList_of_all_str (hvs1Len.trans hvs2Len.symm) hallStr
  subst hvsEq
  cases m with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ m' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hall1 := dynStepArgList_allVals (Δ := Δ) (D := (wBase w2).defs1) (σ := σ1) (a := a1) hvs1Val
    have hall2 := dynStepArgList_allVals (Δ := Δ) (D := (wBase w2).defs2) (σ := σ2) (a := a2) hvs2Val
    have htblUnp0 := htbl
    cases hsEq : s with
    | mk es tl ord =>
      rw [hsEq] at htblUnp0
      dsimp only [interpSlice, interpFam] at htblUnp0
      rw [rawInterp_table] at htblUnp0
      rcases htblUnp0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlenR_0, htopT_0, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      by_cases hbadSel : (selCols.isEmpty || !(distinctStrings selCols)) = true
      · have hev1 : evalDynTableSelect cols rs1 vs1 = .error .domainError := by
          simp [evalDynTableSelect, hexStr, hbadSel]
        have hev2 : evalDynTableSelect cols rs2 vs1 = .error .domainError := by
          simp [evalDynTableSelect, hexStr, hbadSel]
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableSelect (.tableLit (some id2) cols rs2) vs1) =
            some (σ2, a2, .err .domainError none) := by simp [dynStepFn, isDynVal, hall2, hvr2, hev2]
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableSelect (.tableLit (some id1) cols rs1) vs1) =
            some (σ1, a1, .err .domainError none) := by simp [dynStepFn, isDynVal, hall1, hvr1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl m' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      · have hbadSelF : (selCols.isEmpty || !(distinctStrings selCols)) = false := Bool.eq_false_iff.mpr hbadSel
        have hdistSel : distinctStrings selCols = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbadSelF
          exact hbadSelF.2
        cases hid : evalTableColIdxs cols selCols with
        | none =>
          have hev1 : evalDynTableSelect cols rs1 vs1 = .error .columnNotFound := by
            simp [evalDynTableSelect, hexStr, hbadSelF, hid]
          have hev2 : evalDynTableSelect cols rs2 vs1 = .error .columnNotFound := by
            simp [evalDynTableSelect, hexStr, hbadSelF, hid]
          have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableSelect (.tableLit (some id2) cols rs2) vs1) =
              some (σ2, a2, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hall2, hvr2, hev2]
          have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableSelect (.tableLit (some id1) cols rs1) vs1) =
              some (σ1, a1, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hall1, hvr1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl m' (trunc1 w2)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        | some idxs =>
          obtain ⟨hidxsLen, hidxsSpec⟩ := evalTableColIdxs_spec hid
          have hidxsBnd : ∀ (i : Nat) (hi : i < idxs.length), idxs[i] < cols.length :=
            fun i hi => (hidxsSpec i hi (hidxsLen ▸ hi)).1
          obtain ⟨outRs1, hpr1, houtLen1, houtGet1⟩ := projectDynRows_of_bounds rs1 idxs
            (fun r hr => (htopT_0 r hr (hlenR_0 ▸ hr)).1) hidxsBnd
          obtain ⟨outRs2, hpr2, houtLen2, houtGet2⟩ := projectDynRows_of_bounds rs2 idxs
            (fun r hr => (htopT_0 r (hlenR_0.symm ▸ hr) hr).2.1) hidxsBnd
          obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
            stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
          have htbl' : interpSlice Δ R m' ρT ρK ρR γ1 [] (.table s) w'
              (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
            (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep'.1
              ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).anti htbl)
          have htUnp := hsEq ▸ htbl'
          dsimp only [interpSlice, interpFam] at htUnp
          rw [rawInterp_table] at htUnp
          rcases htUnp with ⟨_, _, _, cols', rs1', rs2', he1, he2, hdist, hlenR, htopT, _, hexpT, _⟩
          injection he1 with _ hc1Eq hr1Eq; injection he2 with _ _ hr2Eq
          subst hc1Eq; subst hr1Eq; subst hr2Eq
          have houtLenEq : outRs1.length = outRs2.length := houtLen1.trans (hlenR.trans houtLen2.symm)
          have htopOut : ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length),
              outRs1[rIdx].length = selCols.length ∧
              outRs2[rIdx].length = selCols.length ∧
              ∀ (cIdx : Nat) (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
                rawInterp Δ R m' [] [] [] [] [] .top w' outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
            intro rIdx hr1 hr2
            have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
            have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
            obtain ⟨hlO1, hgO1⟩ := houtGet1 rIdx hr1 hrT1
            obtain ⟨hlO2, hgO2⟩ := houtGet2 rIdx hr2 hrT2
            obtain ⟨hlT1, hlT2, htcT⟩ := htopT rIdx hrT1 hrT2
            refine ⟨hlO1.trans hidxsLen, hlO2.trans hidxsLen, fun cIdx hc1 hc2 => ?_⟩
            have hiIdx : cIdx < idxs.length := hlO1 ▸ hc1
            rw [hgO1 cIdx hc1 hiIdx, hgO2 cIdx hc2 hiIdx]
            exact htcT idxs[cIdx] (hlT1.symm ▸ hidxsBnd cIdx hiIdx) (hlT2.symm ▸ hidxsBnd cIdx hiIdx)
          have hev1 : evalDynTableSelect cols rs1 vs1 = .ok (selCols, outRs1) := by
            simp [evalDynTableSelect, hexStr, hbadSelF, hid, hpr1]
          have hev2 : evalDynTableSelect cols rs2 vs1 = .ok (selCols, outRs2) := by
            simp [evalDynTableSelect, hexStr, hbadSelF, hid, hpr2]
          have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableSelect (.tableLit (some id2) cols rs2) vs1) =
              some (σ2, a2 + 1, .step (.tableLit (some a2) selCols outRs2)) := by
            simp [dynStepFn, isDynVal, hall2, hvr2, hev2]
          have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableSelect (.tableLit (some id1) cols rs1) vs1) =
              some (σ1, a1 + 1, .step (.tableLit (some a1) selCols outRs1)) := by
            simp [dynStepFn, isDynVal, hall1, hvr1, hev1]
          rcases hspec with ⟨ks, outEs, hexKs, hselLk, rfl⟩ | ⟨u, htlSl, _, rfl⟩
          · rw [hsEq] at hselLk hwfS
            dsimp only [Schema.entries] at hselLk
            have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
              simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfS; exact hwfS.1.1.1.1.1
            obtain ⟨hksLen, hksAt⟩ := extractSingKeys_spec hexKs
            obtain ⟨houtEsLen, houtEsFst, houtEsLk⟩ := selectLookupCols_spec es hselLk
            have hselColsEq : selCols = ks.map (evalColKey ρK) := by
              apply List.ext_getElem
              · simp [hselLen, hvs1Len, hRsLen, hksLen]
              · intro i hi1 hi2
                have hvI : i < vs1.length := hselLen ▸ hi1
                have hiRs : i < Rs.length := hvs1Len ▸ hvI
                have htI : i < colTys.length := hRsLen ▸ hiRs
                have hkI : i < ks.length := by simpa using hi2
                have h0 := hvsRel i hiRs hvI hvI
                have hRsEq : Rs[i]'hiRs = interpFam Δ R ρT ρK ρR γ1 [] colTys[i] := by simp [Rs]
                rw [hRsEq, hksAt i htI hkI] at h0
                dsimp only [interpFam] at h0; rw [rawInterp_singStr] at h0
                have hlit := (hselAt i hi1 hvI).symm.trans h0.1
                injection hlit with hstrEq
                injection hstrEq with hsEq'
                simpa using hsEq'
            have houtEsMapEval : outEs.map (fun (ck, _) => evalColKey ρK ck) = selCols := by
              rw [hselColsEq, ← houtEsFst, List.map_map]; rfl
            have hcellOutEs : ∀ (cIdx : Nat) (hc : cIdx < selCols.length) (ho : cIdx < outEs.length)
                (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length)
                (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
                interpSlice Δ R m' ρT ρK ρR γ1 [] (outEs[cIdx]'ho).2 w' outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
              intro cIdx hc ho rIdx hr1 hr2 hc1 hc2
              have hkI : cIdx < ks.length := houtEsLen ▸ ho
              have hlkCk := houtEsLk cIdx ho hkI
              have hsyn := henv.lookupColKey_to_syntax hpw hlkCk
              obtain ⟨cOrig, hcOrig, hceOrig, hcells⟩ := hexpT (evalColKey ρK ks[cIdx]) (outEs[cIdx]'ho).2 hsyn
              have hiIdx : cIdx < idxs.length := hidxsLen.symm ▸ hc
              obtain ⟨hjIdx, hcolIdx⟩ := hidxsSpec cIdx hiIdx hc
              have hselC : selCols[cIdx]'hc = evalColKey ρK ks[cIdx] := by simp [hselColsEq]
              have hIdxEq : cOrig = idxs[cIdx]'hiIdx :=
                distinctStrings_idx_unique hcOrig hjIdx hdist (hceOrig.trans (hselC.symm.trans hcolIdx.symm))
              subst hIdxEq
              have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
              have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
              obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1
              obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2
              obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
              rw [hgO1 cIdx hc1 hiIdx, hgO2 cIdx hc2 hiIdx]
              exact hcells rIdx hrT1 hrT2 (hlT1.symm ▸ hjIdx) (hlT2.symm ▸ hjIdx)
            have hlkOutEs : ∀ {es' : List (ColKey × Ty)} {col : PString} {ft : Ty},
                distinctStrings (es'.map (fun (ck, _) => evalColKey ρK ck)) = true →
                lookupKeyFieldSyntax ρK es' col = some ft →
                ∃ (i : Nat) (hi : i < es'.length), evalColKey ρK es'[i].1 = col ∧ es'[i].2 = ft := by
              intro es'
              induction es' with
              | nil => intro _ _ _ h; cases h
              | cons p rest ih =>
                rcases p with ⟨ek, et⟩
                intro col ft hd hlk
                simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd
                dsimp only [lookupKeyFieldSyntax] at hlk
                by_cases hb : (evalColKey ρK ek == col) = true
                · simp only [hb, ↓reduceIte, Option.some.injEq] at hlk
                  subst hlk
                  exact ⟨0, Nat.zero_lt_succ _, LawfulBEq.eq_of_beq hb, rfl⟩
                · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlk
                  obtain ⟨i0, hi0, he0, ht0⟩ := ih hd.2 hlk
                  exact ⟨i0 + 1, Nat.succ_lt_succ hi0, he0, ht0⟩
            have hlkOutEsAt : ∀ {es' : List (ColKey × Ty)} (i : Nat) (hi : i < es'.length),
                distinctStrings (es'.map (fun (ck, _) => evalColKey ρK ck)) = true →
                (lookupKeyFieldSyntax ρK es' (evalColKey ρK es'[i].1)).isSome = true := by
              intro es'
              induction es' with
              | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
              | cons p rest ih =>
                rcases p with ⟨ek, et⟩
                intro i hi hd
                simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd
                cases i with
                | zero => simp [lookupKeyFieldSyntax]
                | succ i0 =>
                  have hi' : i0 < rest.length := Nat.lt_of_succ_lt_succ hi
                  dsimp only [List.getElem_cons_succ, lookupKeyFieldSyntax]
                  by_cases hb : (evalColKey ρK ek == evalColKey ρK (rest[i0]'hi').1) = true
                  · simp [hb]
                  · simp [hb, ih i0 hi' hd.2]
            obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
              (es := outEs) (tl := .closed) (ord := true)
              (cols := selCols) (rs1 := outRs1) (rs2 := outRs2)
              hidRel hdistSel houtLenEq htopOut
              (fun _ => ⟨rfl, houtEsMapEval.symm, hcellOutEs⟩)
              (fun col ft hsynOut => by
                obtain ⟨cIdx, ho, hevC, hftEq⟩ := hlkOutEs (houtEsMapEval.symm ▸ hdistSel) hsynOut
                subst hftEq
                have hc : cIdx < selCols.length := by
                  have := congrArg List.length houtEsMapEval; simp at this; omega
                have hselC : selCols[cIdx]'hc = col := by
                  rw [← hevC]; simp [← houtEsMapEval]
                exact ⟨cIdx, hc, hselC, hcellOutEs cIdx hc ho⟩)
              (fun cIdx hc => by
                have ho : cIdx < outEs.length := by
                  have := congrArg List.length houtEsMapEval; simp at this; omega
                have hselC : selCols[cIdx]'hc = evalColKey ρK (outEs[cIdx]'ho).1 := by
                  simp [← houtEsMapEval]
                rw [hselC]
                exact hlkOutEsAt cIdx ho (houtEsMapEval.symm ▸ hdistSel))
            exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
              (exprRelWith_val hVal1 hVal2 hOut)
          · have hTm' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m' F :=
              fun F hF => (hTm F hF).mono_le (Nat.le_succ m')
            have hRm' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m' rs :=
              fun rs hrs => (hRm rs hrs).mono_le (Nat.le_succ m')
            rw [hsEq] at htlSl hwfS htbl' ⊢
            dsimp only [Schema.tail] at htlSl; subst htlSl
            obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_slush0
              (slushTy := schemaSlushRetTy (.mk es (.slush u) ord) u)
              (cols := selCols) (rs1 := outRs1) (rs2 := outRs2)
              hidRel hdistSel houtLenEq htopOut
              (fun rIdx hr1 hr2 cIdx hc hc1 hc2 => by
                have hrT1 : rIdx < rs1.length := houtLen1 ▸ hr1
                have hrT2 : rIdx < rs2.length := houtLen2 ▸ hr2
                obtain ⟨_, hgO1⟩ := houtGet1 rIdx hr1 hrT1
                obtain ⟨_, hgO2⟩ := houtGet2 rIdx hr2 hrT2
                obtain ⟨hlT1, hlT2, _⟩ := htopT rIdx hrT1 hrT2
                have hiIdx : cIdx < idxs.length := hidxsLen.symm ▸ hc
                have hjIdx := hidxsBnd cIdx hiIdx
                rw [hgO1 cIdx hc1 hiIdx, hgO2 cIdx hc2 hiIdx]
                exact table_cell_schemaSlushRetTy hwfΔ hwfK hwfS henv hTm' hRm' htbl'
                  hjIdx hrT1 hrT2 (hlT1.symm ▸ hjIdx) (hlT2.symm ▸ hjIdx))
            exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
              (exprRelWith_val hVal1 hVal2 hOut)
  where
    dynStepArgList_allVals {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat} :
        ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → dynStepArgList Δ D σ a vs = .allVals
      | [], _ => rfl
      | v :: rest, h => by
        simp [dynStepArgList, h v List.mem_cons_self,
          dynStepArgList_allVals (fun u hu => h u (List.mem_cons_of_mem _ hu))]

end StaticPyretVerify
