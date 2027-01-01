import StaticPyretVerify.VerifiedElisionCompatData

namespace StaticPyretVerify

open StaticPyret

private theorem stepArgList_vals {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat} :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ a vs = .allVals
  | [], _ => rfl
  | v :: vs, hvs => by
    simp [dynStepArgList, hvs v List.mem_cons_self,
      stepArgList_vals (fun u hu => hvs u (List.mem_cons_of_mem _ hu))]

private theorem zip_map_snd_eq :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by simp [zip_map_snd_eq xs ys (Nat.succ.inj h)]

private theorem forall2_getElem_lt {Rel : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ Rel xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), Rel (xs[i]'hx) (ys[i]'hy)
  | _, _, .nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons h0 _, 0, _, _ => h0
  | _ :: _, _ :: _, .cons _ hrest, i + 1, hx, hy =>
    forall2_getElem_lt hrest i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem forall2_of_getElem {Rel : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (_ : xs.length = ys.length),
      (∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), Rel (xs[i]'hx) (ys[i]'hy)) →
      List.Forall₂ Rel xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, h =>
    .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall2_of_getElem (Nat.succ.inj hlen) (fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

private theorem forall2_imp {P Q : α → β → Prop} (f : ∀ a b, P a b → Q a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → List.Forall₂ Q xs ys
  | _, _, .nil => .nil
  | _, _, .cons h0 hrest => .cons (f _ _ h0) (forall2_imp f hrest)

private theorem forall2_append {Rel : α → β → Prop} :
    ∀ {xs1 ys1 xs2 ys2}, List.Forall₂ Rel xs1 ys1 → List.Forall₂ Rel xs2 ys2 →
      List.Forall₂ Rel (xs1 ++ xs2) (ys1 ++ ys2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h0 hrest, h2 => .cons h0 (forall2_append hrest h2)

private theorem prefix_getElem?_some {xs ys : List α}
    (hpre : xs <+: ys) {i : Nat} {x : α} (h : xs[i]? = some x) :
    ys[i]? = some x := by
  rcases hpre with ⟨zs, rfl⟩
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]
  exact h

private theorem trunc1_eq_truncLe {k : Nat} (w : World (k + 1)) :
    trunc1 w = truncLe (Nat.le_succ k) w := by
  have h := truncLe_succ_right (Nat.le_refl k) w
  rw [truncLe_refl] at h
  exact h.symm

private theorem noFreeArrowParamVars_zip_tvars :
    ∀ (vs : List Variance) (idxs : List Nat),
      noFreeArrowParamVars 0 (vs.zip (idxs.map Ty.tvar)) = true
  | [], _ => rfl
  | _, [] => by simp [noFreeArrowParamVars]
  | _ :: vs, _ :: idxs => by
    dsimp [List.map, List.zip, List.zipWith, noFreeArrowParamVars, noFreeArrowParam]
    exact noFreeArrowParamVars_zip_tvars vs idxs

private theorem extractDynListPairs_nil_eq {adtId id1 id2 : Nat} {abij : PartialBij}
    (hid : abij.Rel id1 id2) :
    extractDynListPairs adtId abij (.adtCtor adtId 0 (some id1) []) (.adtCtor adtId 0 (some id2) []) =
      some [] := by
  have hm : (id1, id2) ∈ abij.pairs := hid
  simp [extractDynListPairs, hm]

private theorem extractDynListPairs_cons_eq {adtId id1 id2 : Nat} {abij : PartialBij}
    {h1 t1 h2 t2 : DynExpr} {rest : List (DynExpr × DynExpr)}
    (hid : abij.Rel id1 id2)
    (htl : extractDynListPairs adtId abij t1 t2 = some rest) :
    extractDynListPairs adtId abij (.adtCtor adtId 1 (some id1) [h1, t1])
      (.adtCtor adtId 1 (some id2) [h2, t2]) = some ((h1, h2) :: rest) := by
  have hm : (id1, id2) ∈ abij.pairs := hid
  simp [extractDynListPairs, hm, htl]

theorem checkAdtWf_of_getElem {Δ : Adts} {adtId : Nat} {adt : AdtDecl}
    (hwfΔ : WfAdts Δ) (hadt : Δ[adtId]? = some adt) :
    checkAdtWf Δ adt = true :=
  List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)

theorem checkVariantWf_of_getElem {Δ : Adts} {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    (hwfΔ : WfAdts Δ) (hadt : Δ[adtId]? = some adt) (hvar : adt.variants[varIdx]? = some vdecl) :
    checkVariantWf Δ adt.variances vdecl = true := by
  have hadtWf := checkAdtWf_of_getElem hwfΔ hadt
  simp only [checkAdtWf, Bool.and_eq_true] at hadtWf
  exact List.all_eq_true.mp hadtWf.1.2 vdecl (List.mem_of_getElem? hvar)

theorem singleton_variant_fields_nil {Δ : Adts} {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    (hwfΔ : WfAdts Δ) (hadt : Δ[adtId]? = some adt) (hvar : adt.variants[varIdx]? = some vdecl)
    (hsing : vdecl.isSingleton = true) :
    vdecl.fields = [] := by
  have hvwf := checkVariantWf_of_getElem hwfΔ hadt hvar
  simp only [checkVariantWf, Bool.and_eq_true] at hvwf
  have h0 := hvwf.1.2
  simp [hsing] at h0
  exact h0

private theorem isListLikeAdt_inv {Δ : Adts} {adtId : Nat} {adt : AdtDecl}
    (hwfΔ : WfAdts Δ) (hadt : Δ[adtId]? = some adt) (hll : isListLikeAdt Δ adtId = true) :
    ∃ vr v0 v1 nm0 nm1,
      adt.variances = [vr] ∧
      adt.variants = [v0, v1] ∧
      v0.fields = [] ∧
      v1.fields = [(nm0, .tvar 0), (nm1, .data adtId [(vr, .tvar 0)])] := by
  dsimp only [isListLikeAdt] at hll
  rw [hadt] at hll
  dsimp only at hll
  rcases hvars : adt.variances with _ | ⟨vr, _ | _⟩ <;> rw [hvars] at hll
  · simp at hll
  · simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hll
    rcases hvts : adt.variants with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> (rw [hvts] at hll; try cases hll)
    dsimp only at hll
    cases hf0 : v0.fields with
    | cons _ _ => rw [hf0] at hll; cases v1.fields <;> cases hll
    | nil =>
      rw [hf0] at hll
      cases hf1 : v1.fields with
      | nil => rw [hf1] at hll; cases hll
      | cons p0 rest1 =>
        rcases p0 with ⟨nm0, ft0⟩
        cases rest1 with
        | nil => rw [hf1] at hll; cases ft0 <;> simp at hll
        | cons p1 rest2 =>
          rcases p1 with ⟨nm1, ft1⟩
          cases rest2 with
          | cons _ _ => rw [hf1] at hll; cases ft0 <;> simp at hll
          | nil =>
            rw [hf1] at hll
            cases ft0 <;> try cases hll
            rename_i tv0
            cases tv0 <;> try cases hll
            cases ft1 <;> try cases hll
            rename_i aid dargs
            cases dargs with
            | nil => cases hll
            | cons dp drest =>
              rcases dp with ⟨vr', dt0⟩
              cases drest with
              | cons _ _ => cases dt0 <;> simp at hll
              | nil =>
                cases dt0 <;> try cases hll
                rename_i tv1
                cases tv1 <;> try cases hll
                have haid : aid = adtId := LawfulBEq.eq_of_beq hll
                subst haid
                have hvwf1 := checkVariantWf_of_getElem hwfΔ hadt (varIdx := 1) (vdecl := v1) (by simp [hvts])
                simp only [checkVariantWf, Bool.and_eq_true] at hvwf1
                have hfldWf := List.all_eq_true.mp hvwf1.2 (nm1, .data aid [(vr', .tvar 0)]) (by simp [hf1])
                simp only [Bool.and_eq_true] at hfldWf
                have hwfTail : WfTy Δ 1 [] [] (.data aid [(vr', .tvar 0)]) = true := by simpa [hvars] using hfldWf.1.1
                simp only [WfTy, hadt, hvars, List.map, Bool.and_eq_true] at hwfTail
                have hvrEq : [vr] = [vr'] := (LawfulBEq.eq_of_beq hwfTail.1).symm
                injection hvrEq with hve; subst hve
                exact ⟨vr, v0, v1, nm0, nm1, rfl, rfl, hf0, hf1⟩
  · simp at hll

theorem interpSlice_adtCtor_singleton {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl} {tyArgs : List Ty}
    (hadt : Δ[adtId]? = some adt)
    (hvar : adt.variants[varIdx]? = some vdecl)
    (hsing : vdecl.isSingleton = true) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.data adtId (adt.variances.zip tyArgs)) w
      (.adtCtor adtId varIdx (some 0) []) (.adtCtor adtId varIdx (some 0) []) := by
  have hfnil : vdecl.fields = [] := singleton_variant_fields_nil hwfΔ hadt hvar hsing
  have hzero : (wBase w).allocBij.Rel 0 0 := (wBase w).hZeroAlloc
  have hsh : ValShapeSim (wBase w).allocBij (wBase w).locBij
      (.adtCtor adtId varIdx (some 0) []) (.adtCtor adtId varIdx (some 0) []) :=
    .adtCtor adtId varIdx hzero .nil
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_data]
  refine ⟨hsh, adt, varIdx, 0, 0, vdecl, [], [], hadt, hvar, rfl, rfl,
    by simp [hfnil], by simp [hfnil], ?_, ?_⟩
  · split
    · rintro ⟨hll, _⟩
      obtain ⟨_, v0, v1, _, _, _, hvts, _, hf1⟩ := isListLikeAdt_inv hwfΔ hadt hll
      rw [hvts] at hvar
      cases varIdx with
      | zero =>
        exact ⟨[], extractDynListPairs_nil_eq hzero, (fun _ hm => nomatch hm)⟩
      | succ vi =>
        cases vi with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvar
          subst hvar; rw [hfnil] at hf1; cases hf1
        | succ _ => simp at hvar
    · trivial
  · cases k with
    | zero => trivial
    | succ k' =>
      refine ⟨fun _ hf _ _ => by simp [hfnil] at hf,
        List.replicate adt.variances.length (topFam Δ R), List.length_replicate,
        fun Rf hmem j _ wj u1 u2 hr => by
          rw [List.mem_replicate.mp hmem |>.2] at hr; exact hr,
        fun _ hf _ _ => by simp [hfnil] at hf⟩

def adtCtorArgCtx (Δ : Adts) (adtId varIdx : Nat) : ArgListCtx Δ where
  K := DynExpr.adtCtor adtId varIdx none
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

private theorem noSurfaceMeth_of_noSurfaceMethList :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → ∀ t ∈ ts, noSurfaceMeth t = true
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    simp only [noSurfaceMethList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact noSurfaceMeth_of_noSurfaceMethList h.2 _ htl

private theorem noFreeArrowParam_of_wfRefineTyList {R : Refines} {D : Defs} {vd : Nat} {au : Bool} :
    ∀ {ts : List Ty}, WfRefineTyList R D vd [] au ts = true → ∀ t ∈ ts, noFreeArrowParam 0 t = true
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    simp only [WfRefineTyList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact wfRefineTy_noFreeArrowParam _ h.1
    · exact noFreeArrowParam_of_wfRefineTyList h.2 _ htl

theorem adtField_wf_and_noLocal {Δ : Adts} {R : Refines} {D : Defs}
    {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D = true)
    (hadt : Δ[adtId]? = some adt)
    (hvar : adt.variants[varIdx]? = some vdecl)
    (i : Nat) (hf : i < vdecl.fields.length) :
    WfTy Δ adt.variances.length [] [] (vdecl.fields[i]'hf).2 = true ∧
    noSurfaceMeth (vdecl.fields[i]'hf).2 = true ∧
    noLocalValIdx (vdecl.fields[i]'hf).2 = true := by
  have hvwf := checkVariantWf_of_getElem hwfΔ hadt hvar
  simp only [checkVariantWf, Bool.and_eq_true] at hvwf
  have hfWf := List.all_eq_true.mp hvwf.2 (vdecl.fields[i]'hf) (List.getElem_mem hf)
  simp only [Bool.and_eq_true] at hfWf
  simp only [checkWfRefinesFull, Bool.and_eq_true] at hwfRefFull
  have hadtRef := List.all_eq_true.mp hwfRefFull.2.2 adt (List.mem_of_getElem? hadt)
  have hvarRef := List.all_eq_true.mp hadtRef vdecl (List.mem_of_getElem? hvar)
  have hfRef := List.all_eq_true.mp hvarRef (vdecl.fields[i]'hf) (List.getElem_mem hf)
  exact ⟨hfWf.1.1, hfWf.1.2, wfRefineTy_zero_noLocalValIdx hfRef⟩

theorem exprRel_adtCtor {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D = true)
    {valDepth : Nat}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty} {alloc : Option Nat} {es1 es2 : List DynExpr}
    (hadt : Δ[adtId]? = some adt)
    (hvar : adt.variants[varIdx]? = some vdecl)
    (hlenTy : tyArgs.length = adt.variances.length)
    (hrefArgs : WfRefineTyList R D valDepth [] true tyArgs = true)
    (hnmArgs : noSurfaceMethList tyArgs = true)
    (halloc : alloc = none ∨ (alloc = some 0 ∧ es1 = [] ∧ es2 = [] ∧ vdecl.isSingleton = true))
    (hlen1 : es1.length = (instantiateVariantFields vdecl tyArgs).length)
    (hlen2 : es2.length = (instantiateVariantFields vdecl tyArgs).length)
    (hes : ∀ (i : Nat) (ht : i < (instantiateVariantFields vdecl tyArgs).length)
      (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1
        (interpFam Δ R ρT ρK ρR γ1 [] ((instantiateVariantFields vdecl tyArgs)[i]'ht)).rel
        (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.data adtId (adt.variances.zip tyArgs)) wj u1 u2)
      (.adtCtor adtId varIdx alloc es1) (.adtCtor adtId varIdx alloc es2) := by
  rcases halloc with rfl | ⟨rfl, rfl, rfl, hsing⟩
  · let instTys := instantiateVariantFields vdecl tyArgs
    let Rs_arg := instTys.map (interpFam Δ R ρT ρK ρR γ1 [])
    have hRsLen : Rs_arg.length = instTys.length := List.length_map _
    have hInstLen : instTys.length = vdecl.fields.length := by simp [instTys, instantiateVariantFields]
    refine exprRel_argList (adtCtorArgCtx Δ adtId varIdx) (adtCtorArgCtx Δ adtId varIdx) Rs_arg
      (hlen1.trans hRsLen.symm) (hlen2.trans hRsLen.symm)
      (fun i hi h1 h2 j hjk w1 hkeep1 => by
        have ht : i < instTys.length := hRsLen ▸ hi
        simpa [Rs_arg] using hes i ht h1 h2 j hjk w1 hkeep1) ?_
    intro j hjk w1 vs1 vs2 _ hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
        stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.adtCtor adtId varIdx none vs1) =
          some (σ1, a1 + 1, .step (.adtCtor adtId varIdx (some a1) vs1)) := by
        simp [dynStepFn, stepArgList_vals hvs1Val]
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.adtCtor adtId varIdx none vs2) =
          some (σ2, a2 + 1, .step (.adtCtor adtId varIdx (some a2) vs2)) := by
        simp [dynStepFn, stepArgList_vals hvs2Val]
      refine ⟨σ2, a2 + 1, .adtCtor adtId varIdx (some a2) vs2,
        σ1, a1 + 1, .adtCtor adtId varIdx (some a1) vs1, w',
        hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
      refine exprRelWith_val (by simp [isDynVal, isDynValList_of_forall hvs1Val])
        (by simp [isDynVal, isDynValList_of_forall hvs2Val]) ?_
      have hl1 : vs1.length = vdecl.fields.length := hvs1Len.trans (hRsLen.trans hInstLen)
      have hl2 : vs2.length = vdecl.fields.length := hvs2Len.trans (hRsLen.trans hInstLen)
      have hElemRel : ∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          interpSlice Δ R j' ρT ρK ρR γ1 [] (substTyList tyArgs (vdecl.fields[i]'hf).2) w' (vs1[i]'h1) (vs2[i]'h2) := by
        intro i hf h1 h2
        have ht : i < instTys.length := hInstLen.symm ▸ hf
        have hiR : i < Rs_arg.length := hRsLen.symm ▸ ht
        have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (instTys[i]'ht)).rel (j' + 1) w1 (vs1[i]'h1) (vs2[i]'h2) := by
          simpa [Rs_arg] using hvsRel i hiR h1 h2
        have hEqTy : instTys[i]'ht = substTyList tyArgs (vdecl.fields[i]'hf).2 := by
          simp [instTys, instantiateVariantFields]
        rw [hEqTy] at h0
        exact (interpFam Δ R ρT ρK ρR γ1 [] (substTyList tyArgs (vdecl.fields[i]'hf).2)).mono hkeep'.1
          ((interpFam Δ R ρT ρK ρR γ1 [] (substTyList tyArgs (vdecl.fields[i]'hf).2)).anti h0)
      have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
          (.adtCtor adtId varIdx (some a1) vs1) (.adtCtor adtId varIdx (some a2) vs2) :=
        .adtCtor adtId varIdx hidRel (valShapeSimList_of_getElem (hl1.trans hl2.symm)
          (fun i h1 h2 => (interpFam Δ R ρT ρK ρR γ1 [] (substTyList tyArgs (vdecl.fields[i]'(hl1 ▸ h1)).2)).shape
            (hElemRel i (hl1 ▸ h1) h1 h2)))
      dsimp only [interpSlice, interpFam]
      rw [rawInterp_data]
      refine ⟨hsh, adt, varIdx, a1, a2, vdecl, vs1, vs2, hadt, hvar, rfl, rfl, hl1, hl2, ?_, ?_⟩
      · cases hzip : adt.variances.zip tyArgs with
        | nil => trivial
        | cons p restZ =>
          cases restZ with
          | cons _ _ => trivial
          | nil =>
            rcases p with ⟨vr, elemTy⟩
            rintro ⟨hll, hvrCov⟩
            obtain ⟨vr0, v0, v1, nm0, nm1, hvarsEq, hvtsEq, hf0, hf1⟩ := isListLikeAdt_inv hwfΔ hadt hll
            have htyEq : tyArgs = [elemTy] ∧ vr0 = vr := by
              rw [hvarsEq] at hzip hlenTy
              cases tyArgs with
              | nil => simp at hlenTy
              | cons t0 ts0 =>
                cases ts0 with
                | cons _ _ => simp at hlenTy
                | nil =>
                  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons.injEq, Prod.mk.injEq] at hzip
                  exact ⟨by rw [hzip.1.2], hzip.1.1⟩
            rcases htyEq with ⟨rfl, hvrEq⟩
            rw [hvrEq] at hf1
            rw [hvtsEq] at hvar
            cases varIdx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hvar
              subst hvar
              cases vs1 with
              | cons _ _ => simp [hf0] at hl1
              | nil =>
                cases vs2 with
                | cons _ _ => simp [hf0] at hl2
                | nil =>
                  exact ⟨[], extractDynListPairs_nil_eq hidRel, (fun _ hm => nomatch hm)⟩
            | succ vi =>
              cases vi with
              | zero =>
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvar
                subst hvar
                rcases vs1 with _ | ⟨vh1, _ | ⟨vt1, _ | _⟩⟩ <;> try (simp [hf1] at hl1)
                rcases vs2 with _ | ⟨vh2, _ | ⟨vt2, _ | _⟩⟩ <;> try (simp [hf1] at hl2)
                have hHead0 := hElemRel 0 (by simp [hf1]) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                have hTail0 := hElemRel 1 (by simp [hf1]) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                  (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                have hsub0 : substTyList [elemTy] (v1.fields[0]'(by simp [hf1])).2 = elemTy := by
                  simp [hf1, substTyList, substTy, substAll]
                have hsub1 : substTyList [elemTy] (v1.fields[1]'(by simp [hf1])).2 = .data adtId [(vr, elemTy)] := by
                  simp [hf1, substTyList, substTy, substAll, substAllVarList]
                rw [hsub0] at hHead0
                rw [hsub1] at hTail0
                dsimp only [interpSlice, interpFam] at hHead0 hTail0
                rw [rawInterp_data] at hTail0
                rcases hTail0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlistCl, _⟩
                obtain ⟨tailPairs, htailEx, htailAll⟩ := hlistCl ⟨hll, hvrCov⟩
                refine ⟨(vh1, vh2) :: tailPairs, extractDynListPairs_cons_eq hidRel htailEx, ?_⟩
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | hqTl
                  · exact hHead0
                  · exact htailAll q hqTl
              | succ _ => simp at hvar
      · cases j' with
        | zero => trivial
        | succ m =>
          dsimp only
          let Rs := tyArgs.map (interpFam Δ R ρT ρK ρR γ1 [])
          have hRsBnd : ∀ Rf ∈ Rs, ∀ (n : Nat), n ≤ m → ∀ (wn : World n) (u1 u2 : DynExpr),
              Rf.rel n wn u1 u2 → rawInterp Δ R n [] [] [] [] [] .top wn u1 u2 := by
            intro Rf hRf
            rcases List.mem_map.mp hRf with ⟨argTy, hmemArg, rfl⟩
            have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
              fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ m) (Nat.le_of_lt hjk))
            exact noSurfaceMeth_bounded (noSurfaceMeth_of_noSurfaceMethList hnmArgs argTy hmemArg) hTm
          have hnfArgs := noFreeArrowParam_of_wfRefineTyList hrefArgs
          have hFieldsRs : ∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              rawInterp Δ R m (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w') vs1[i] vs2[i] := by
            intro i hf h1 h2
            obtain ⟨hwfFt, _, hnlFt⟩ := adtField_wf_and_noLocal hwfΔ hwfRefFull hadt hvar i hf
            have hElM := (interpFam Δ R ρT ρK ρR γ1 [] (substTyList tyArgs (vdecl.fields[i]'hf).2)).anti
              (hElemRel i hf h1 h2)
            exact (interpSlice_adtField_substTyList_iff (hlenTy.symm ▸ hwfFt) hnlFt hnfArgs).mp hElM
          have hZipSnd : (adt.variances.zip tyArgs).map Prod.snd = tyArgs :=
            zip_map_snd_eq adt.variances tyArgs hlenTy
          have hEnvEq : RawEnvEqUpTo m
              ((adt.variances.zip tyArgs).map (fun (_, argTy) =>
                fun n wn u1 u2 =>
                  if _ : n < m + 1 then rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] argTy wn u1 u2 else False))
              (Rs.map SemTypeFam.rel) := by
            let fRaw : Ty → RawFam := fun argTy n wn u1 u2 =>
              if _ : n < m + 1 then rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] argTy wn u1 u2 else False
            have hmapEq : (adt.variances.zip tyArgs).map (fun (_, argTy) => fRaw argTy) =
                tyArgs.map fRaw := by
              have hfn : (fun ((_, argTy) : Variance × Ty) => fRaw argTy) = fRaw ∘ Prod.snd := by
                funext ⟨_, _⟩; rfl
              rw [hfn, ← List.map_map, hZipSnd]
            rw [hmapEq]
            intro idx
            by_cases hidx : idx < tyArgs.length
            · have hlt1 : idx < (tyArgs.map fRaw).length := by simp [hidx]
              have hlt2 : idx < (Rs.map SemTypeFam.rel).length := by simp [Rs, hidx]
              simp only [List.getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD,
                List.getElem_map, Rs, interpFam, fRaw]
              intro n hn wn u1 u2
              have hnLt : n < m + 1 := Nat.lt_succ_of_le hn
              simp [hnLt]
            · have hge1 : (tyArgs.map fRaw).length ≤ idx := by simp; omega
              have hge2 : (Rs.map SemTypeFam.rel).length ≤ idx := by simp [Rs]; omega
              simp only [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, Option.getD]
              exact RawFamEqUpTo.refl m botRawFam
          refine ⟨fun i hf h1 h2 =>
              (rawInterp_congr_env hEnvEq (RawRowEnvEqUpTo.refl m [])).mpr (hFieldsRs i hf h1 h2),
            Rs, (List.length_map _).trans hlenTy, hRsBnd, hFieldsRs⟩
  · exact exprRelWith_val (errRel := fun m wm => topSlice Δ R m wm)
      rfl rfl (interpSlice_adtCtor_singleton hwfΔ hadt hvar hsing)

def isAdtCtx (Δ : Adts) (adtId : Nat) : DynEvalCtx Δ where
  K := DynExpr.isAdt adtId
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def isVariantCtx (Δ : Adts) (adtId varIdx : Nat) : DynEvalCtx Δ where
  K := DynExpr.isVariant adtId varIdx
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def asTagCtx (Δ : Adts) (tag : GroundTag) (elseE : DynExpr) : DynEvalCtx Δ where
  K := fun s => .asTag tag s elseE
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

private theorem isDynAdtMatch_congr (adtId : Nat) {abij lbij : PartialBij} {v1 v2 : DynExpr}
    (hsh : ValShapeSim abij lbij v1 v2) :
    isDynAdtMatch adtId v1 = isDynAdtMatch adtId v2 := by
  cases hsh <;> rfl

private theorem isDynVariantMatch_congr (adtId varIdx : Nat) {abij lbij : PartialBij} {v1 v2 : DynExpr}
    (hsh : ValShapeSim abij lbij v1 v2) :
    isDynVariantMatch adtId varIdx v1 = isDynVariantMatch adtId varIdx v2 := by
  cases hsh <;> rfl

theorem exprRel_isAdt {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy : Ty} (adtId : Nat) {e1 e2 : DynExpr}
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bool wj u1 u2)
      (.isAdt adtId e1) (.isAdt adtId e2) := by
  refine exprRelWith_bind (isAdtCtx Δ adtId) (isAdtCtx Δ adtId) he ?_
  intro j _ w1 v1 v2 _ hv1 hv2 hvRel
  dsimp only [isAdtCtx]
  have hEq := isDynAdtMatch_congr adtId ((interpFam Δ R ρT ρK ρR γ1 [] eTy).shape hvRel)
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.isAdt adtId v2) =
        some (σ2, a2, .step (.lit (.bool (isDynAdtMatch adtId v1)))) := by
      rw [hEq]; simp [dynStepFn, hv2]
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.isAdt adtId v1) =
        some (σ1, a1, .step (.lit (.bool (isDynAdtMatch adtId v1)))) := by
      simp [dynStepFn, hv1]
    exact stepSimWith_step_pair rfl hs2 (.single rfl hs1)
      (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
      (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      (exprRelWith_val rfl rfl
        (by dsimp [interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨isDynAdtMatch adtId v1, rfl, rfl⟩))

theorem exprRel_isVariant {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy : Ty} (adtId varIdx : Nat) {e1 e2 : DynExpr}
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bool wj u1 u2)
      (.isVariant adtId varIdx e1) (.isVariant adtId varIdx e2) := by
  refine exprRelWith_bind (isVariantCtx Δ adtId varIdx) (isVariantCtx Δ adtId varIdx) he ?_
  intro j _ w1 v1 v2 _ hv1 hv2 hvRel
  dsimp only [isVariantCtx]
  have hEq := isDynVariantMatch_congr adtId varIdx ((interpFam Δ R ρT ρK ρR γ1 [] eTy).shape hvRel)
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.isVariant adtId varIdx v2) =
        some (σ2, a2, .step (.lit (.bool (isDynVariantMatch adtId varIdx v1)))) := by
      rw [hEq]; simp [dynStepFn, hv2]
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.isVariant adtId varIdx v1) =
        some (σ1, a1, .step (.lit (.bool (isDynVariantMatch adtId varIdx v1)))) := by
      simp [dynStepFn, hv1]
    exact stepSimWith_step_pair rfl hs2 (.single rfl hs1)
      (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
      (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      (exprRelWith_val rfl rfl
        (by dsimp [interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨isDynVariantMatch adtId varIdx v1, rfl, rfl⟩))

private theorem wfSubTy_groundTag {Δ : Adts} {ΓK ΓR : List (List ColKey)} {tag : GroundTag}
    (hv : validGroundTag Δ tag = true) :
    WfSubTy Δ ΓK ΓR tag.toTy = true := by
  cases tag with
  | num | str | bool | nothing => rfl
  | adt0 adtId =>
    dsimp only [validGroundTag] at hv
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at hv
    | some adt =>
      simp only [hadt] at hv
      have hvars : adt.variances = [] := by
        cases hv0 : adt.variances with
        | nil => rfl
        | cons _ _ => simp [hv0] at hv
      simp [GroundTag.toTy, WfSubTy, SepTy, SepTyVars, WfExtraTy, wfDataArities, wfDataAritiesVars,
        wfMuClosed, wfMuClosedVars, hadt, hvars]

theorem exprRel_asTag {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tag : GroundTag} {sTy eTy : Ty} {s1 s2 elseE1 elseE2 : DynExpr}
    (hvalid : validGroundTag Δ tag = true)
    (hnmS : noSurfaceMeth sTy = true)
    (hwfE : WfSubTy Δ ΓK ΓR eTy = true)
    (hsubE : strictSubCheck subCheckFuel eTy tag.toTy = true)
    (hs : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] sTy).rel s1 s2)
    (helse : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] eTy).rel elseE1 elseE2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] tag.toTy wj u1 u2)
      (.asTag tag s1 elseE1) (.asTag tag s2 elseE2) := by
  refine exprRelWith_bind (asTagCtx Δ tag elseE1) (asTagCtx Δ tag elseE2) hs ?_
  intro j hjk w1 vs1 vs2 hkeep1 hvs1 hvs2 hsRel
  dsimp only [asTagCtx]
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R (j' + 1) F := fun F hF => (hT F hF).mono_le hjk
    have htop := noSurfaceMeth_semTop hnmS hTj hsRel
    have hsh : ValShapeSim (wBase w1).allocBij (wBase w1).locBij vs1 vs2 :=
      (topFam Δ R).shape htop
    have hMiss : extractDynGroundVal tag vs1 = none → extractDynGroundVal tag vs2 = none →
        stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
          (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] tag.toTy wm u1 u2)
          σ1 σ2 a1 a2 (.asTag tag vs1 elseE1) (.asTag tag vs2 elseE2) := by
      intro hm1 hm2
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag tag vs2 elseE2) =
          some (σ2, a2, .step elseE2) := by simp [dynStepFn, hvs2, hm2]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag tag vs1 elseE1) =
          some (σ1, a1, .step elseE1) := by simp [dynStepFn, hvs1, hm1]
      have hkeepTr : WExtKeepDefs j' (truncLe (Nat.le_of_lt hjk) w) (trunc1 w1) := by
        have hEq : truncLe (Nat.le_of_lt hjk) w = trunc1 (truncLe hjk w) := by
          have h1 := truncLe_succ_right (Nat.le_refl j') (truncLe hjk w)
          rw [truncLe_refl] at h1
          rw [← h1, truncLe_trans]
        rw [hEq]
        exact trunc1_mono_keepDefs hkeep1
      have helseRel := helse j' (Nat.le_of_lt hjk) (trunc1 w1) hkeepTr
      have helseSub : exprRel Δ R j' (trunc1 w1)
          (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] tag.toTy wm u1 u2) elseE1 elseE2 :=
        exprRelWith_congr_full (fun _ _ _ _ _ h => h)
          (fun m hmj' _ _ _ hv =>
            strictSubCheck_semSub hwfΔ hwfK hwfE (wfSubTy_groundTag hvalid) hsubE henv
              (fun F hF => (hT F hF).mono_le (Nat.le_trans hmj' (Nat.le_of_lt hjk)))
              (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hmj' (Nat.le_of_lt hjk))) hv)
          helseRel
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) helseSub
    cases tag with
    | num =>
      cases hsh with
      | lit l =>
        cases l with
        | num nv =>
          have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag .num (.lit (.num nv)) elseE2) =
              some (σ2, a2, .step (.lit (.num nv))) := rfl
          have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag .num (.lit (.num nv)) elseE1) =
              some (σ1, a1, .step (.lit (.num nv))) := rfl
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val rfl rfl (by dsimp [GroundTag.toTy, interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨nv, rfl, rfl⟩))
        | _ => exact hMiss rfl rfl
      | _ => exact hMiss rfl rfl
    | str =>
      cases hsh with
      | lit l =>
        cases l with
        | str s =>
          have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag .str (.lit (.str s)) elseE2) =
              some (σ2, a2, .step (.lit (.str s))) := rfl
          have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag .str (.lit (.str s)) elseE1) =
              some (σ1, a1, .step (.lit (.str s))) := rfl
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val rfl rfl (by dsimp [GroundTag.toTy, interpSlice, interpFam]; rw [rawInterp_str]; exact ⟨s, rfl, rfl⟩))
        | _ => exact hMiss rfl rfl
      | _ => exact hMiss rfl rfl
    | bool =>
      cases hsh with
      | lit l =>
        cases l with
        | bool b =>
          have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag .bool (.lit (.bool b)) elseE2) =
              some (σ2, a2, .step (.lit (.bool b))) := rfl
          have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag .bool (.lit (.bool b)) elseE1) =
              some (σ1, a1, .step (.lit (.bool b))) := rfl
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val rfl rfl (by dsimp [GroundTag.toTy, interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨b, rfl, rfl⟩))
        | _ => exact hMiss rfl rfl
      | _ => exact hMiss rfl rfl
    | nothing =>
      cases hsh with
      | lit l =>
        cases l with
        | nothing =>
          have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag .nothing (.lit .nothing) elseE2) =
              some (σ2, a2, .step (.lit .nothing)) := rfl
          have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag .nothing (.lit .nothing) elseE1) =
              some (σ1, a1, .step (.lit .nothing)) := rfl
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val rfl rfl (by dsimp [GroundTag.toTy, interpSlice, interpFam]; rw [rawInterp_nothing]; exact ⟨rfl, rfl⟩))
        | _ => exact hMiss rfl rfl
      | _ => exact hMiss rfl rfl
    | adt0 adtId =>
      cases hsh with
      | @adtCtor a c id1 id2 fvs1 fvs2 hid hfsh =>
        by_cases haEq : (a == adtId) = true
        · have ha : a = adtId := LawfulBEq.eq_of_beq haEq
          subst ha
          have hex1 : extractDynGroundVal (.adt0 a) (.adtCtor a c (some id1) fvs1) =
              some (.adtCtor a c (some id1) fvs1) := by simp [extractDynGroundVal]
          have hex2 : extractDynGroundVal (.adt0 a) (.adtCtor a c (some id2) fvs2) =
              some (.adtCtor a c (some id2) fvs2) := by simp [extractDynGroundVal]
          have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.asTag (.adt0 a) (.adtCtor a c (some id2) fvs2) elseE2) =
              some (σ2, a2, .step (.adtCtor a c (some id2) fvs2)) := by simp [dynStepFn, hvs2, hex2]
          have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.asTag (.adt0 a) (.adtCtor a c (some id1) fvs1) elseE1) =
              some (σ1, a1, .step (.adtCtor a c (some id1) fvs1)) := by simp [dynStepFn, hvs1, hex1]
          dsimp only [validGroundTag] at hvalid
          cases hadt : Δ[a]? with
          | none => simp [hadt] at hvalid
          | some adt =>
            simp only [hadt] at hvalid
            have hvarsNil : adt.variances = [] := by
              cases hv0 : adt.variances with
              | nil => rfl
              | cons _ _ => simp [hv0] at hvalid
            unfold topSlice at htop
            rw [rawInterp.eq_def] at htop
            rcases htop.2.2.2 with ⟨_, _, adt', vdecl, Rs, hadt', hvar, hRsLen, hl1, hl2, _, hfieldsJ⟩
            rw [hadt] at hadt'; injection hadt' with hadtEq; subst hadtEq
            have hRsNil : Rs = [] := by
              cases Rs with
              | nil => rfl
              | cons _ _ => simp [hvarsNil] at hRsLen
            subst hRsNil
            have hshTr : ValShapeSim (wBase (trunc1 w1)).allocBij (wBase (trunc1 w1)).locBij
                (.adtCtor a c (some id1) fvs1) (.adtCtor a c (some id2) fvs2) := by
              rw [wBase_trunc1]; exact .adtCtor a c hid hfsh
            have hClosedData : interpSlice Δ R j' [] [] [] [] [] (.data a []) (trunc1 w1)
                (.adtCtor a c (some id1) fvs1) (.adtCtor a c (some id2) fvs2) := by
              dsimp only [interpSlice, interpFam]
              rw [rawInterp_data]
              refine ⟨hshTr, adt, c, id1, id2, vdecl, fvs1, fvs2, hadt, hvar, rfl, rfl, hl1, hl2, trivial, ?_⟩
              cases j' with
              | zero => trivial
              | succ m =>
                dsimp only
                have hfM : ∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < fvs1.length) (h2 : i < fvs2.length),
                    rawInterp Δ R m [] [] [] [] [] vdecl.fields[i].2 (trunc1 (trunc1 w1)) fvs1[i] fvs2[i] :=
                  fun i hf h1 h2 => (interpFam Δ R [] [] [] [] [] vdecl.fields[i].2).anti (hfieldsJ i hf h1 h2)
                exact ⟨hfM, [], by simp [hvarsNil], (fun _ hm => nomatch hm), hfM⟩
            have hData : interpSlice Δ R j' ρT ρK ρR γ1 [] (.data a []) (trunc1 w1)
                (.adtCtor a c (some id1) fvs1) (.adtCtor a c (some id2) fvs2) :=
              (interpSlice_closed_ty_iff rfl rfl rfl).mp hClosedData
            exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
              (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
              (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
              (exprRelWith_val hvs1 hvs2 hData)
        · exact hMiss (by simp [extractDynGroundVal, haEq]) (by simp [extractDynGroundVal, haEq])
      | _ => exact hMiss rfl rfl

def primAppArgCtx (Δ : Adts) (p : Prim) : ArgListCtx Δ where
  K := DynExpr.primApp p
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

private theorem primArgMatch_of_interpSlice {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {v1 v2 : DynExpr}
    (hv1 : isDynVal v1 = true) :
    ∀ {pt : Ty},
      (pt = .num ∨ pt = .str ∨ pt = .bool ∨ pt = .record [] ∨ pt = .top) →
      interpSlice Δ R k ρT ρK ρR γ1 [] pt w v1 v2 →
      PrimArgMatch v1 pt
  | _, Or.inl rfl, h => by
    dsimp only [interpSlice, interpFam] at h; rw [rawInterp_num] at h
    rcases h with ⟨nv, rfl, _⟩; exact .num nv
  | _, Or.inr (Or.inl rfl), h => by
    dsimp only [interpSlice, interpFam] at h; rw [rawInterp_str] at h
    rcases h with ⟨s, rfl, _⟩; exact .str s
  | _, Or.inr (Or.inr (Or.inl rfl)), h => by
    dsimp only [interpSlice, interpFam] at h; rw [rawInterp_bool] at h
    rcases h with ⟨b, rfl, _⟩; exact .bool b
  | _, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h => by
    dsimp only [interpSlice, interpFam] at h; rw [rawInterp_record] at h
    rcases h with ⟨_, id1, _, vfs1, _, rfl, _, _⟩
    exact .recEmpty hv1
  | _, Or.inr (Or.inr (Or.inr (Or.inr rfl))), _ => .top hv1

private theorem delta_ty_arg_cases (p : Prim) :
    ∀ pt ∈ (δ_ty p).1, pt = .num ∨ pt = .str ∨ pt = .bool ∨ pt = .record [] ∨ pt = .top := by
  cases p <;> simp [δ_ty]

private theorem interpSlice_of_primRetMatch (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (w : World k) {v' : DynExpr} {rt : Ty}
    (hm : PrimRetMatch v' rt) :
    interpSlice Δ R k ρT ρK ρR γ1 [] rt w v' v' := by
  cases hm with
  | num nv => dsimp [interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨nv, rfl, rfl⟩
  | str s => dsimp [interpSlice, interpFam]; rw [rawInterp_str]; exact ⟨s, rfl, rfl⟩
  | bool b => dsimp [interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨b, rfl, rfl⟩
  | nothing => dsimp [interpSlice, interpFam]; rw [rawInterp_nothing]; exact ⟨rfl, rfl⟩

theorem exprRel_primApp_of_fams {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (p : Prim) (Rs : List SemTypeFam) {es1 es2 : List DynExpr}
    (hlen1 : es1.length = Rs.length)
    (hlen2 : es2.length = Rs.length)
    (hRsLen : Rs.length = (δ_ty p).1.length)
    (hMatch : ∀ (j : Nat) (wj : World j) (i : Nat) (hi : i < Rs.length) (hp : i < (δ_ty p).1.length)
      (u1 u2 : DynExpr),
      isDynVal u1 = true →
      (Rs[i]'hi).rel j wj u1 u2 →
      PrimArgMatch u1 ((δ_ty p).1[i]'hp))
    (hes : ∀ (i : Nat) (hi : i < Rs.length) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (Rs[i]'hi).rel (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (δ_ty p).2 wj u1 u2)
      (.primApp p es1) (.primApp p es2) := by
  refine exprRel_argList (primAppArgCtx Δ p) (primAppArgCtx Δ p) Rs hlen1 hlen2 hes ?_
  intro j _ w1 vs1 vs2 _ hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  dsimp only [primAppArgCtx]
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hShapes : List.Forall₂ (ValShapeSim (wBase w1).allocBij (wBase w1).locBij) vs1 vs2 := by
      refine valShapeSimList_iff_forall2.mp (valShapeSimList_of_getElem (hvs1Len.trans hvs2Len.symm) ?_)
      intro i h1 h2
      have hiR : i < Rs.length := hvs1Len ▸ h1
      exact (Rs[i]'hiR).shape (hvsRel i hiR h1 h2)
    have hArgMatch : List.Forall₂ PrimArgMatch vs1 (δ_ty p).1 := by
      have hl : vs1.length = (δ_ty p).1.length := hvs1Len.trans hRsLen
      refine forall2_of_getElem hl (fun i h1 hp => ?_)
      have hiR : i < Rs.length := hvs1Len ▸ h1
      have h2 : i < vs2.length := hvs2Len.symm ▸ hiR
      exact hMatch (j' + 1) w1 i hiR hp (vs1[i]'h1) (vs2[i]'h2)
        (hvs1Val _ (List.getElem_mem h1)) (hvsRel i hiR h1 h2)
    obtain ⟨res, hstep1, hokSpec⟩ := δ_step_typed Δ σ1 p hArgMatch
    have hstep2 : δ_step Δ σ2 p vs2 = some res :=
      (delta_step_congr_shape Δ hsat.shape p hShapes).symm.trans hstep1
    have hall1 : dynStepArgList Δ (wBase w1).defs1 σ1 a1 vs1 = .allVals := stepArgList_vals hvs1Val
    have hall2 : dynStepArgList Δ (wBase w1).defs2 σ2 a2 vs2 = .allVals := stepArgList_vals hvs2Val
    cases res with
    | ok v' =>
      obtain ⟨hv', hretM⟩ := hokSpec v' rfl
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.primApp p vs2) = some (σ2, a2, .step v') := by
        simp [dynStepFn, hall2, hstep2]
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.primApp p vs1) = some (σ1, a1, .step v') := by
        simp [dynStepFn, hall1, hstep1]
      exact stepSimWith_step_pair rfl hs2 (.single rfl hs1)
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val hv' hv' (interpSlice_of_primRetMatch Δ R j' ρT ρK ρR γ1 (trunc1 w1) hretM))
    | error err =>
      have herr2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.primApp p vs2) = some (σ2, a2, .err err none) := by
        simp [dynStepFn, hall2, hstep2]
      have herr1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.primApp p vs1) = some (σ1, a1, .err err none) := by
        simp [dynStepFn, hall1, hstep1]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial

theorem exprRel_primApp_std {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (p : Prim) {es1 es2 : List DynExpr}
    (hlen1 : es1.length = (δ_ty p).1.length)
    (hlen2 : es2.length = (δ_ty p).1.length)
    (hes : ∀ (i : Nat) (hp : i < (δ_ty p).1.length) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] ((δ_ty p).1[i]'hp)).rel (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (δ_ty p).2 wj u1 u2)
      (.primApp p es1) (.primApp p es2) := by
  let Rs := (δ_ty p).1.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs.length = (δ_ty p).1.length := List.length_map _
  refine exprRel_primApp_of_fams p Rs (hlen1.trans hRsLen.symm) (hlen2.trans hRsLen.symm) hRsLen
    (fun j wj i hi hp u1 u2 hu1 hrel => ?_)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      have hp : i < (δ_ty p).1.length := hRsLen ▸ hi
      simpa [Rs] using hes i hp h1 h2 j hjk w1 hkeep1)
  have h0 : interpSlice Δ R j ρT ρK ρR γ1 [] ((δ_ty p).1[i]'hp) wj u1 u2 := by simpa [Rs] using hrel
  exact primArgMatch_of_interpSlice hu1 (delta_ty_arg_cases p _ (List.getElem_mem hp)) h0

theorem exprRel_primApp_structEq2 {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {p : Prim} {isNow : Bool} {t1 t2 : Ty} {x1 x2 y1 y2 : DynExpr}
    (hp : isStructEq2Prim p = some isNow)
    (hx : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] t1).rel x1 x2)
    (hy : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] t2).rel y1 y2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bool wj u1 u2)
      (.primApp p [x1, y1]) (.primApp p [x2, y2]) := by
  have hd : δ_ty p = ([.top, .top], .bool) := by
    cases p <;> simp [isStructEq2Prim] at hp <;> rfl
  let Rs := [interpFam Δ R ρT ρK ρR γ1 [] t1, interpFam Δ R ρT ρK ρR γ1 [] t2]
  have hres := exprRel_primApp_of_fams (ρT := ρT) (ρK := ρK) (ρR := ρR) (γ1 := γ1)
    (es1 := [x1, y1]) (es2 := [x2, y2]) p Rs
    rfl rfl (by simp [Rs, hd])
    (fun _ _ i hi _ u1 _ hu1 _ => by
      have hlenRs : Rs.length = 2 := rfl
      cases i with
      | zero => simp only [hd, List.getElem_cons_zero]; exact .top hu1
      | succ i' =>
        cases i' with
        | zero => simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]; exact .top hu1
        | succ _ => omega)
    (fun i hi _ _ j hjk w1 hkeep1 => by
      have hlenRs : Rs.length = 2 := rfl
      cases i with
      | zero => exact hx j hjk w1 hkeep1
      | succ i' =>
        cases i' with
        | zero => exact hy j hjk w1 hkeep1
        | succ _ => omega)
  simpa [hd] using hres

theorem exprRel_primApp_structWithin3 {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {p : Prim} {isNow : Bool} {tolTy t1 t2 : Ty} {tol1 tol2 x1 x2 y1 y2 : DynExpr}
    (hp : isStructWithin3Prim p = some isNow)
    (hwfTol : WfSubTy Δ ΓK ΓR tolTy = true)
    (hsubTol : strictSubCheck subCheckFuel tolTy .num = true)
    (htol : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] tolTy).rel tol1 tol2)
    (hx : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] t1).rel x1 x2)
    (hy : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] t2).rel y1 y2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bool wj u1 u2)
      (.primApp p [tol1, x1, y1]) (.primApp p [tol2, x2, y2]) := by
  have hd : δ_ty p = ([.num, .top, .top], .bool) := by
    cases p <;> simp [isStructWithin3Prim] at hp <;> rfl
  let Rs := [interpFam Δ R ρT ρK ρR γ1 [] .num,
    interpFam Δ R ρT ρK ρR γ1 [] t1, interpFam Δ R ρT ρK ρR γ1 [] t2]
  have hres := exprRel_primApp_of_fams (ρT := ρT) (ρK := ρK) (ρR := ρR) (γ1 := γ1)
    (es1 := [tol1, x1, y1]) (es2 := [tol2, x2, y2]) p Rs
    rfl rfl (by simp [Rs, hd])
    (fun _ _ i hi _ u1 _ hu1 hrel => by
      have hlenRs : Rs.length = 3 := rfl
      cases i with
      | zero =>
        simp only [hd, List.getElem_cons_zero]
        dsimp only [Rs, List.getElem_cons_zero, interpFam] at hrel
        rw [rawInterp_num] at hrel
        rcases hrel with ⟨nv, rfl, _⟩; exact .num nv
      | succ i' =>
        cases i' with
        | zero => simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]; exact .top hu1
        | succ i'' =>
          cases i'' with
          | zero => simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]; exact .top hu1
          | succ _ => omega)
    (fun i hi _ _ j hjk w1 hkeep1 => by
      have hlenRs : Rs.length = 3 := rfl
      cases i with
      | zero =>
        exact exprRelWith_congr_full (fun _ _ _ _ _ h => h)
          (fun m hmj _ _ _ hv =>
            strictSubCheck_semSub hwfΔ hwfK hwfTol rfl hsubTol henv
              (fun F hF => (hT F hF).mono_le (Nat.le_trans hmj hjk))
              (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hmj hjk)) hv)
          (htol j hjk w1 hkeep1)
      | succ i' =>
        cases i' with
        | zero => exact hx j hjk w1 hkeep1
        | succ i'' =>
          cases i'' with
          | zero => exact hy j hjk w1 hkeep1
          | succ _ => omega)
  simpa [hd] using hres

def eqStepArgCtx (Δ : Adts) (sId rId mId : Nat) : ArgListCtx Δ where
  K := DynExpr.eqStep sId rId mId
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

private theorem lookupExprField_eq_lookupDynFieldExpr :
    ∀ (fs : List (PString × DynExpr)) (k : PString),
      lookupExprField fs k = lookupDynFieldExpr fs k
  | [], _ => rfl
  | (k', _) :: rest, k => by
    dsimp only [lookupExprField, lookupDynFieldExpr]
    by_cases h : (k' == k) = true <;> simp [h, lookupExprField_eq_lookupDynFieldExpr rest k]

private def MethOrTop (Δ : Adts) (R : Refines) (k : Nat) (w : World k) (u1 u2 : DynExpr) : Prop :=
  ValShapeSim (wBase w).allocBij (wBase w).locBij u1 u2 ∧
  (isDynMethVal u1 = true ∨ topSlice Δ R k w u1 u2)

private theorem methOrTop_of_top {Δ : Adts} {R : Refines} {k : Nat} {w : World k} {u1 u2 : DynExpr}
    (h : topSlice Δ R k w u1 u2) : MethOrTop Δ R k w u1 u2 :=
  ⟨(topFam Δ R).shape h, Or.inr h⟩

private theorem topSlice_lit_bool (Δ : Adts) (R : Refines) (k : Nat) (w : World k) (b : Bool) :
    topSlice Δ R k w (.lit (.bool b)) (.lit (.bool b)) :=
  noSurfaceMeth_semTop (ρT := []) (ρK := []) (ρR := []) (γ1 := []) (α1 := []) (t := .bool)
    rfl (fun _ h => nomatch h)
    (by dsimp [interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨b, rfl, rfl⟩)

private theorem sanitizeDynChildPairs_rel {Δ : Adts} {R : Refines} {k : Nat} {w : World k} :
    ∀ {pairs1 pairs2 : List (DynExpr × DynExpr)},
      List.Forall₂ (fun p1 p2 => MethOrTop Δ R k w p1.1 p2.1 ∧ MethOrTop Δ R k w p1.2 p2.2) pairs1 pairs2 →
      (sanitizeDynChildPairs pairs1).1 = (sanitizeDynChildPairs pairs2).1 ∧
      List.Forall₂ (topSlice Δ R k w) (sanitizeDynChildPairs pairs1).2.1 (sanitizeDynChildPairs pairs2).2.1 ∧
      List.Forall₂ (topSlice Δ R k w) (sanitizeDynChildPairs pairs1).2.2 (sanitizeDynChildPairs pairs2).2.2
  | [], [], .nil => ⟨rfl, .nil, .nil⟩
  | (a1, b1) :: _, (a2, b2) :: _, .cons ⟨⟨hshA, hdisA⟩, ⟨hshB, hdisB⟩⟩ hrest => by
    obtain ⟨hunk, hls, hrs⟩ := sanitizeDynChildPairs_rel hrest
    have hrel := ValShapeSim.purePrimRel (wBase w).allocBij (wBase w).locBij
    have hfa := hrel.isDynFuncVal_eq hshA
    have hfb := hrel.isDynFuncVal_eq hshB
    have hma := hrel.isDynMethVal_eq hshA
    have hmb := hrel.isDynMethVal_eq hshB
    dsimp only [sanitizeDynChildPairs]
    rw [hfa, hfb, hma, hmb, hunk]
    by_cases h1 : (isDynFuncVal a2 && isDynFuncVal b2) = true
    · simp only [h1, ↓reduceIte]; exact ⟨trivial, hls, hrs⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (isDynMethVal a2 && isDynMethVal b2) = true
      · simp only [h2, ↓reduceIte]; exact ⟨trivial, hls, hrs⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (isDynFuncVal a2 || isDynFuncVal b2 || isDynMethVal a2 || isDynMethVal b2) = true
        · simp only [h3, ↓reduceIte]
          exact ⟨trivial, .cons (topSlice_lit_bool Δ R k w true) hls,
            .cons (topSlice_lit_bool Δ R k w false) hrs⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h3
          have hma1 : isDynMethVal a1 = false := hma.trans h3.1.2
          have hmb1 : isDynMethVal b1 = false := hmb.trans h3.2
          have htopA : topSlice Δ R k w a1 a2 := by
            rcases hdisA with hm | ht
            · rw [hma1] at hm; cases hm
            · exact ht
          have htopB : topSlice Δ R k w b1 b2 := by
            rcases hdisB with hm | ht
            · rw [hmb1] at hm; cases hm
            · exact ht
          exact ⟨trivial, .cons htopA hls, .cons htopB hrs⟩

private theorem sameRecordKeySet_congr {fs1 fs1' fs2 fs2' : List (PString × DynExpr)}
    (hk1 : fs1.map Prod.fst = fs1'.map Prod.fst)
    (hk2 : fs2.map Prod.fst = fs2'.map Prod.fst) :
    sameRecordKeySet fs1 fs2 = sameRecordKeySet fs1' fs2' := by
  have hl1 : fs1.length = fs1'.length := by have := congrArg List.length hk1; simpa using this
  have hl2 : fs2.length = fs2'.length := by have := congrArg List.length hk2; simpa using this
  have hallEq : ∀ {xs xs' ys ys' : List (PString × DynExpr)},
      xs.map Prod.fst = xs'.map Prod.fst →
      ys.map Prod.fst = ys'.map Prod.fst →
      xs.all (fun (k, _) => (lookupExprField ys k).isSome) =
        xs'.all (fun (k, _) => (lookupExprField ys' k).isSome) := by
    intro xs xs' ys ys' hx hy
    induction xs generalizing xs' with
    | nil => cases xs' <;> simp at hx ⊢
    | cons p rest ih =>
      cases xs' with
      | nil => simp at hx
      | cons p' rest' =>
        rcases p with ⟨k, _⟩; rcases p' with ⟨k', _⟩
        injection hx with hkEq hrEq; subst hkEq
        dsimp only [List.all]
        rw [lookupExprField_eq_lookupDynFieldExpr, lookupExprField_eq_lookupDynFieldExpr,
          lookupDynFieldExpr_isSome_eq_of_same_keys k hy, ih hrEq]
  unfold sameRecordKeySet
  rw [hl1, hl2, hallEq hk1 hk2, hallEq hk2 hk1]

private theorem alignDynRecordChildPairs_rel {Δ : Adts} {R : Refines} {k : Nat} {w : World k}
    {fy1 fy2 : List (PString × DynExpr)}
    (hshY : ValShapeSimFields (wBase w).allocBij (wBase w).locBij fy1 fy2)
    (hkeysY : fy1.map Prod.fst = fy2.map Prod.fst)
    (htopY : ∀ (i : Nat) (h1 : i < fy1.length) (h2 : i < fy2.length),
      isDynMethVal fy1[i].2 = true ∨ topSlice Δ R k w fy1[i].2 fy2[i].2) :
    ∀ {fx1 fx2 : List (PString × DynExpr)},
      ValShapeSimFields (wBase w).allocBij (wBase w).locBij fx1 fx2 →
      (∀ (i : Nat) (h1 : i < fx1.length) (h2 : i < fx2.length),
        isDynMethVal fx1[i].2 = true ∨ topSlice Δ R k w fx1[i].2 fx2[i].2) →
      match alignDynRecordChildPairs fy1 fx1, alignDynRecordChildPairs fy2 fx2 with
      | none, none => True
      | some ps1, some ps2 =>
        List.Forall₂ (fun p1 p2 => MethOrTop Δ R k w p1.1 p2.1 ∧ MethOrTop Δ R k w p1.2 p2.2) ps1 ps2
      | _, _ => False
  | _, _, .nil, _ => .nil
  | _, _, .cons col hshA hrestX, htopX => by
    dsimp only [alignDynRecordChildPairs]
    rw [lookupExprField_eq_lookupDynFieldExpr, lookupExprField_eq_lookupDynFieldExpr]
    have hisY := lookupDynFieldExpr_isSome_eq_of_same_keys col hkeysY
    have ih := alignDynRecordChildPairs_rel hshY hkeysY htopY hrestX
      (fun i h1 h2 => htopX (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    cases hlk1 : lookupDynFieldExpr fy1 col <;> cases hlk2 : lookupDynFieldExpr fy2 col
    · trivial
    · rw [hlk1, hlk2] at hisY; cases hisY
    · rw [hlk1, hlk2] at hisY; cases hisY
    · rename_i b1 b2
      obtain ⟨j, hj1, hj2, _, hb1Eq, hb2Eq⟩ := lookupDynFieldExpr_of_same_keys hkeysY hlk1 hlk2
      have hshB : ValShapeSim (wBase w).allocBij (wBase w).locBij b1 b2 := by
        rw [← hb1Eq, ← hb2Eq]
        have hf2 := valShapeSimFields_iff_forall2.mp hshY
        exact (forall2_getElem_lt hf2 j hj1 hj2).2
      have hmtB : MethOrTop Δ R k w b1 b2 := ⟨hshB, by rw [← hb1Eq, ← hb2Eq]; exact htopY j hj1 hj2⟩
      have hmtA : MethOrTop Δ R k w _ _ := ⟨hshA, htopX 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)⟩
      cases hrec1 : alignDynRecordChildPairs fy1 _ <;> cases hrec2 : alignDynRecordChildPairs fy2 _ <;>
        rw [hrec1, hrec2] at ih
      · trivial
      · exact ih
      · exact ih
      · exact .cons ⟨hmtA, hmtB⟩ ih

private theorem forall2_zip_methOrTop {Δ : Adts} {R : Refines} {k : Nat} {w : World k}
    {xs1 xs2 ys1 ys2 : List DynExpr}
    (hx : List.Forall₂ (MethOrTop Δ R k w) xs1 xs2)
    (hy : List.Forall₂ (MethOrTop Δ R k w) ys1 ys2) :
    List.Forall₂ (fun p1 p2 => MethOrTop Δ R k w p1.1 p2.1 ∧ MethOrTop Δ R k w p1.2 p2.2)
      (xs1.zip ys1) (xs2.zip ys2) := by
  induction hx generalizing ys1 ys2 with
  | nil => cases hy <;> exact .nil
  | cons h0 _ ih =>
    cases hy with
    | nil => exact .nil
    | cons hy0 hyr => exact .cons ⟨h0, hy0⟩ (ih hyr)

private theorem flattenDynTableChildPairs_rel {Δ : Adts} {R : Refines} {k : Nat} {w : World k} :
    ∀ {rx1 rx2 ry1 ry2 : List (List DynExpr)},
      rx1.length = rx2.length →
      ry1.length = ry2.length →
      (∀ (r : Nat) (hr1 : r < rx1.length) (hr2 : r < rx2.length),
        rx1[r].length = rx2[r].length ∧
        ∀ (c : Nat) (hc1 : c < rx1[r].length) (hc2 : c < rx2[r].length),
          topSlice Δ R k w rx1[r][c] rx2[r][c]) →
      (∀ (r : Nat) (hr1 : r < ry1.length) (hr2 : r < ry2.length),
        ry1[r].length = ry2[r].length ∧
        ∀ (c : Nat) (hc1 : c < ry1[r].length) (hc2 : c < ry2[r].length),
          topSlice Δ R k w ry1[r][c] ry2[r][c]) →
      match flattenDynTableChildPairs rx1 ry1, flattenDynTableChildPairs rx2 ry2 with
      | none, none => True
      | some ps1, some ps2 =>
        List.Forall₂ (fun p1 p2 => MethOrTop Δ R k w p1.1 p2.1 ∧ MethOrTop Δ R k w p1.2 p2.2) ps1 ps2
      | _, _ => False
  | [], [], [], [], _, _, _, _ => .nil
  | [], [], _ :: _, _ :: _, _, _, _, _ => trivial
  | _ :: _, _ :: _, [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, hx, _, _, _ | _ :: _, [], _, _, hx, _, _, _ => by simp at hx
  | _, _, [], _ :: _, _, hy, _, _ | _, _, _ :: _, [], _, hy, _, _ => by simp at hy
  | r1x :: rs1x, r2x :: rs2x, r1y :: rs1y, r2y :: rs2y, hlx, hly, hrx, hry => by
    obtain ⟨hrx0Len, hrx0Cells⟩ := hrx 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    obtain ⟨hry0Len, hry0Cells⟩ := hry 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at hrx0Len hry0Len hrx0Cells hry0Cells
    dsimp only [flattenDynTableChildPairs]
    rw [hrx0Len, hry0Len]
    by_cases hne : (r2x.length != r2y.length) = true
    · simp [hne]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ih := flattenDynTableChildPairs_rel (Nat.succ.inj hlx) (Nat.succ.inj hly)
        (fun r h1 h2 => hrx (r + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (fun r h1 h2 => hry (r + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      cases hrec1 : flattenDynTableChildPairs rs1x rs1y <;>
        cases hrec2 : flattenDynTableChildPairs rs2x rs2y <;>
        rw [hrec1, hrec2] at ih
      · trivial
      · exact ih
      · exact ih
      · have hRowX : List.Forall₂ (MethOrTop Δ R k w) r1x r2x :=
          forall2_of_getElem hrx0Len (fun c hc1 hc2 => methOrTop_of_top (hrx0Cells c hc1 hc2))
        have hRowY : List.Forall₂ (MethOrTop Δ R k w) r1y r2y :=
          forall2_of_getElem hry0Len (fun c hc1 hc2 => methOrTop_of_top (hry0Cells c hc1 hc2))
        exact forall2_append (forall2_zip_methOrTop hRowX hRowY) ih

private theorem isEqResAdt_inv {Δ : Adts} {rId : Nat} (h : isEqResAdt Δ rId = true) :
    ∃ rAdt rv0 rv1 rv2,
      Δ[rId]? = some rAdt ∧
      rAdt.variances = [] ∧
      rAdt.variants = [rv0, rv1, rv2] ∧
      rv0.isSingleton = true ∧
      rv0.fields = [] ∧
      rv1.fields.map Prod.snd = [.str, .top, .top] ∧
      rv2.fields.map Prod.snd = [.str, .top, .top] := by
  dsimp only [isEqResAdt] at h
  cases hadt : Δ[rId]? with
  | none => rw [hadt] at h; cases h
  | some rAdt =>
    rw [hadt] at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at h
    rcases h with ⟨hv, _, hvtMatch⟩
    rcases hvt : rAdt.variants with _ | ⟨rv0, _ | ⟨rv1, _ | ⟨rv2, _ | _⟩⟩⟩ <;>
      (rw [hvt] at hvtMatch; try cases hvtMatch)
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hvtMatch
    rcases hvtMatch with ⟨hrv0Sing, hf0, _, hrv1Eq, _, hrv2Eq⟩
    exact ⟨rAdt, rv0, rv1, rv2, rfl, hv, hvt, hrv0Sing, hf0,
      tyEqList_sound hrv1Eq, tyEqList_sound hrv2Eq⟩

private theorem isEqStepAdt_inv {Δ : Adts} {sId rId mId : Nat} (h : isEqStepAdt Δ sId rId mId = true) :
    isEqResAdt Δ rId = true ∧
    isEqModeAdt Δ mId = true ∧
    ∃ sAdt sv0 sv1 sv2,
      Δ[sId]? = some sAdt ∧
      sAdt.variances = [] ∧
      sAdt.variants = [sv0, sv1, sv2] ∧
      sv0.fields.map Prod.snd = [.data rId []] ∧
      sv1.fields.map Prod.snd = [.bool, .str, .rawArray .top, .rawArray .top] ∧
      sv2.fields.map Prod.snd = [.arrow [.arrow [.top, .top] (.data rId []), .data mId []] (.data rId [])] := by
  dsimp only [isEqStepAdt] at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hRes, hMode, hBody⟩
  refine ⟨hRes, hMode, ?_⟩
  cases hadt : Δ[sId]? with
  | none => rw [hadt] at hBody; cases hBody
  | some sAdt =>
    rw [hadt] at hBody
    dsimp only at hBody
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hBody
    rcases hBody with ⟨hv, _, hvtMatch⟩
    rcases hvt : sAdt.variants with _ | ⟨sv0, _ | ⟨sv1, _ | ⟨sv2, _ | _⟩⟩⟩ <;>
      (rw [hvt] at hvtMatch; try cases hvtMatch)
    simp only [Bool.and_eq_true, and_assoc] at hvtMatch
    rcases hvtMatch with ⟨_, hsv0Eq, _, hsv1Eq, _, hsv2Eq⟩
    exact ⟨sAdt, sv0, sv1, sv2, rfl, hv, hvt,
      tyEqList_sound hsv0Eq, tyEqList_sound hsv1Eq, tyEqList_sound hsv2Eq⟩

private theorem rawInterp_eqStep_doneEqual {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {sId rId mId : Nat} (heqAdt : isEqStepAdt Δ sId rId mId = true)
    {j' : Nat} {w' : World j'} {a1 a2 : Nat}
    (hidRel : (wBase w').allocBij.Rel a1 a2) :
    interpSlice Δ R j' [] [] [] [] [] (.data sId []) w'
      (.adtCtor sId 0 (some a1) [.adtCtor rId 0 (some 0) []])
      (.adtCtor sId 0 (some a2) [.adtCtor rId 0 (some 0) []]) := by
  obtain ⟨hresAdt, _, sAdt, sv0, sv1, sv2, hsAdt, hsVars, hsVts, hsv0F, _, _⟩ := isEqStepAdt_inv heqAdt
  obtain ⟨rAdt, rv0, _, _, hrAdt, hrVars, hrVts, hrv0Sing, _, _, _⟩ := isEqResAdt_inv hresAdt
  have hrv0Get : rAdt.variants[0]? = some rv0 := by simp [hrVts]
  have hsv0Get : sAdt.variants[0]? = some sv0 := by simp [hsVts]
  have hsv0Len : sv0.fields.length = 1 := by
    have := congrArg List.length hsv0F; simpa using this
  have h0lt : 0 < sv0.fields.length := by omega
  have hsv0Ty : (sv0.fields[0]'h0lt).2 = .data rId [] := by
    have := congrArg (·[0]?) hsv0F
    simp [List.getElem?_map, List.getElem?_eq_getElem h0lt] at this
    exact this
  have hInnerJ : interpSlice Δ R j' [] [] [] [] [] (.data rId []) w'
      (.adtCtor rId 0 (some 0) []) (.adtCtor rId 0 (some 0) []) := by
    have h0 := interpSlice_adtCtor_singleton (R := R) (ρT := []) (ρK := []) (ρR := []) (γ1 := []) (tyArgs := [])
      hwfΔ hrAdt hrv0Get hrv0Sing (w := w')
    simpa [hrVars] using h0
  have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
      (.adtCtor sId 0 (some a1) [.adtCtor rId 0 (some 0) []])
      (.adtCtor sId 0 (some a2) [.adtCtor rId 0 (some 0) []]) :=
    .adtCtor sId 0 hidRel (.cons ((interpFam Δ R [] [] [] [] [] (.data rId [])).shape hInnerJ) .nil)
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_data]
  refine ⟨hsh, sAdt, 0, a1, a2, sv0, [_], [_], hsAdt, hsv0Get, rfl, rfl,
    hsv0Len.symm, hsv0Len.symm, trivial, ?_⟩
  cases j' with
  | zero => trivial
  | succ m =>
    dsimp only
    have hInnerM : rawInterp Δ R m [] [] [] [] [] (.data rId []) (trunc1 w')
        (.adtCtor rId 0 (some 0) []) (.adtCtor rId 0 (some 0) []) :=
      (interpFam Δ R [] [] [] [] [] (.data rId [])).anti hInnerJ
    have hfM : ∀ (i : Nat) (hf : i < sv0.fields.length) (h1 : i < 1) (h2 : i < 1),
        rawInterp Δ R m [] [] [] [] [] sv0.fields[i].2 (trunc1 w')
          ([DynExpr.adtCtor rId 0 (some 0) []][i]'h1)
          ([DynExpr.adtCtor rId 0 (some 0) []][i]'h2) := by
      intro i hf h1 h2
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [hsv0Ty] using hInnerM
    exact ⟨hfM, [], by simp [hsVars], (fun _ hm => nomatch hm), hfM⟩

private theorem rawInterp_eqStep_doneReason {Δ : Adts} {R : Refines}
    {sId rId mId : Nat} (heqAdt : isEqStepAdt Δ sId rId mId = true)
    {j' : Nat} {w1 : World (j' + 1)} {w' : World j'}
    (hwExt : WExt j' (trunc1 w1) w')
    {rVarIdx a1 a2 : Nat} (hrVar : rVarIdx = 1 ∨ rVarIdx = 2)
    (hidR : (wBase w').allocBij.Rel a1 a2)
    (hidS : (wBase w').allocBij.Rel (a1 + 1) (a2 + 1))
    (rsn : PString) {x1 x2 y1 y2 : DynExpr}
    (hx : topSlice Δ R (j' + 1) w1 x1 x2)
    (hy : topSlice Δ R (j' + 1) w1 y1 y2) :
    interpSlice Δ R j' [] [] [] [] [] (.data sId []) w'
      (.adtCtor sId 0 (some (a1 + 1)) [.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1]])
      (.adtCtor sId 0 (some (a2 + 1)) [.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]]) := by
  obtain ⟨hresAdt, _, sAdt, sv0, _, _, hsAdt, hsVars, hsVts, hsv0F, _, _⟩ := isEqStepAdt_inv heqAdt
  obtain ⟨rAdt, _, rv1, rv2, hrAdt, hrVars, hrVts, _, _, hrv1F, hrv2F⟩ := isEqResAdt_inv hresAdt
  have hsv0Get : sAdt.variants[0]? = some sv0 := by simp [hsVts]
  have hsv0Len : sv0.fields.length = 1 := by have := congrArg List.length hsv0F; simpa using this
  have h0lt : 0 < sv0.fields.length := by omega
  have hsv0Ty : (sv0.fields[0]'h0lt).2 = .data rId [] := by
    have := congrArg (·[0]?) hsv0F
    simp [List.getElem?_map, List.getElem?_eq_getElem h0lt] at this
    exact this
  have hrvSpec : ∃ rv, rAdt.variants[rVarIdx]? = some rv ∧ rv.fields.map Prod.snd = [.str, .top, .top] := by
    rcases hrVar with rfl | rfl
    · exact ⟨rv1, by simp [hrVts], hrv1F⟩
    · exact ⟨rv2, by simp [hrVts], hrv2F⟩
  obtain ⟨rv, hrvGet, hrvF⟩ := hrvSpec
  have hrvLen : rv.fields.length = 3 := by have := congrArg List.length hrvF; simpa using this
  have hxJ : topSlice Δ R j' w' x1 x2 := (topFam Δ R).mono hwExt ((topFam Δ R).anti hx)
  have hyJ : topSlice Δ R j' w' y1 y2 := (topFam Δ R).mono hwExt ((topFam Δ R).anti hy)
  have hshR : ValShapeSim (wBase w').allocBij (wBase w').locBij
      (.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1])
      (.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]) :=
    .adtCtor rId rVarIdx hidR (.cons (.lit (.str rsn)) (.cons ((topFam Δ R).shape hxJ) (.cons ((topFam Δ R).shape hyJ) .nil)))
  have hshS : ValShapeSim (wBase w').allocBij (wBase w').locBij
      (.adtCtor sId 0 (some (a1 + 1)) [.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1]])
      (.adtCtor sId 0 (some (a2 + 1)) [.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]]) :=
    .adtCtor sId 0 hidS (.cons hshR .nil)
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_data]
  refine ⟨hshS, sAdt, 0, a1 + 1, a2 + 1, sv0, [_], [_], hsAdt, hsv0Get, rfl, rfl,
    hsv0Len.symm, hsv0Len.symm, trivial, ?_⟩
  cases j' with
  | zero => trivial
  | succ m =>
    dsimp only
    have hInnerM : rawInterp Δ R m [] [] [] [] [] (.data rId []) (trunc1 w')
        (.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1])
        (.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]) := by
      rw [rawInterp_data]
      refine ⟨by simpa [wBase_trunc1] using hshR, rAdt, rVarIdx, a1, a2, rv,
        [.lit (.str rsn), x1, y1], [.lit (.str rsn), x2, y2],
        hrAdt, hrvGet, rfl, rfl, hrvLen.symm, hrvLen.symm, trivial, ?_⟩
      cases m with
      | zero => trivial
      | succ n =>
        dsimp only
        have hfN : ∀ (i : Nat) (hf : i < rv.fields.length) (h1 : i < 3) (h2 : i < 3),
            rawInterp Δ R n [] [] [] [] [] rv.fields[i].2 (trunc1 (trunc1 w'))
              ([DynExpr.lit (.str rsn), x1, y1][i]'h1)
              ([DynExpr.lit (.str rsn), x2, y2][i]'h2) := by
          intro i hf h1 h2
          rcases i with _ | _ | _ | _
          · have hft : (rv.fields[0]'hf).2 = .str := by
              have := congrArg (·[0]?) hrvF; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
            rw [hft]; dsimp only [List.getElem_cons_zero]; rw [rawInterp_str]; exact ⟨rsn, rfl, rfl⟩
          · have hft : (rv.fields[1]'hf).2 = .top := by
              have := congrArg (·[1]?) hrvF; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
            rw [hft]; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact (topFam Δ R).anti ((topFam Δ R).anti hxJ)
          · have hft : (rv.fields[2]'hf).2 = .top := by
              have := congrArg (·[2]?) hrvF; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
            rw [hft]; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact (topFam Δ R).anti ((topFam Δ R).anti hyJ)
          · omega
        exact ⟨hfN, [], by simp [hrVars], (fun _ hm => nomatch hm), hfN⟩
    have hfM : ∀ (i : Nat) (hf : i < sv0.fields.length) (h1 : i < 1) (h2 : i < 1),
        rawInterp Δ R m [] [] [] [] [] sv0.fields[i].2 (trunc1 w')
          ([DynExpr.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1]][i]'h1)
          ([DynExpr.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]][i]'h2) := by
      intro i hf h1 h2
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [hsv0Ty] using hInnerM
    exact ⟨hfM, [], by simp [hsVars], (fun _ hm => nomatch hm), hfM⟩

private theorem rawInterp_eqStep_children {Δ : Adts} {R : Refines}
    {sId rId mId : Nat} (heqAdt : isEqStepAdt Δ sId rId mId = true)
    {j' : Nat} {w' : World j'}
    {a1 a2 locL1 locL2 locR1 locR2 : Nat}
    (hidS : (wBase w').allocBij.Rel a1 a2)
    (harrL : HasArrInv j' w' locL1 locL2 (topFam Δ R))
    (harrR : HasArrInv j' w' locR1 locR2 (topFam Δ R))
    (trackCycle : Bool) (postUnk : PString) :
    interpSlice Δ R j' [] [] [] [] [] (.data sId []) w'
      (.adtCtor sId 1 (some a1) [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL1, .arrVal locR1])
      (.adtCtor sId 1 (some a2) [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL2, .arrVal locR2]) := by
  obtain ⟨_, _, sAdt, _, sv1, _, hsAdt, hsVars, hsVts, _, hsv1F, _⟩ := isEqStepAdt_inv heqAdt
  have hsv1Get : sAdt.variants[1]? = some sv1 := by simp [hsVts]
  have hsv1Len : sv1.fields.length = 4 := by have := congrArg List.length hsv1F; simpa using this
  have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
      (.adtCtor sId 1 (some a1) [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL1, .arrVal locR1])
      (.adtCtor sId 1 (some a2) [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL2, .arrVal locR2]) :=
    .adtCtor sId 1 hidS (.cons (.lit (.bool trackCycle)) (.cons (.lit (.str postUnk))
      (.cons (.arrVal harrL.locRel) (.cons (.arrVal harrR.locRel) .nil))))
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_data]
  refine ⟨hsh, sAdt, 1, a1, a2, sv1,
    [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL1, .arrVal locR1],
    [.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL2, .arrVal locR2],
    hsAdt, hsv1Get, rfl, rfl, hsv1Len.symm, hsv1Len.symm, trivial, ?_⟩
  cases j' with
  | zero => trivial
  | succ m =>
    dsimp only
    have hfM : ∀ (i : Nat) (hf : i < sv1.fields.length) (h1 : i < 4) (h2 : i < 4),
        rawInterp Δ R m [] [] [] [] [] sv1.fields[i].2 (trunc1 w')
          ([DynExpr.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL1, .arrVal locR1][i]'h1)
          ([DynExpr.lit (.bool trackCycle), .lit (.str postUnk), .arrVal locL2, .arrVal locR2][i]'h2) := by
      intro i hf h1 h2
      rcases i with _ | _ | _ | _ | _
      · have hft : (sv1.fields[0]'hf).2 = .bool := by
          have := congrArg (·[0]?) hsv1F; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
        rw [hft]; dsimp only [List.getElem_cons_zero]; rw [rawInterp_bool]; exact ⟨trackCycle, rfl, rfl⟩
      · have hft : (sv1.fields[1]'hf).2 = .str := by
          have := congrArg (·[1]?) hsv1F; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
        rw [hft]; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [rawInterp_str]; exact ⟨postUnk, rfl, rfl⟩
      · have hft : (sv1.fields[2]'hf).2 = .rawArray .top := by
          have := congrArg (·[2]?) hsv1F; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
        rw [hft]; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact interpSlice_of_hasArrInv (ρT := []) (ρK := []) (ρR := []) (γ1 := [])
          rfl (fun _ h => nomatch h) harrL.anti
      · have hft : (sv1.fields[3]'hf).2 = .rawArray .top := by
          have := congrArg (·[3]?) hsv1F; simp [List.getElem?_map, List.getElem?_eq_getElem hf] at this; exact this
        rw [hft]; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact interpSlice_of_hasArrInv (ρT := []) (ρK := []) (ρR := []) (γ1 := [])
          rfl (fun _ h => nomatch h) harrR.anti
      · omega
    exact ⟨hfM, [], by simp [hsVars], (fun _ hm => nomatch hm), hfM⟩

private theorem stepSim_eqStep_mkChildren {Δ : Adts} {R : Refines}
    {sId rId mId : Nat} (heqAdt : isEqStepAdt Δ sId rId mId = true)
    {j' : Nat} {w1 : World (j' + 1)} {σ1 σ2 : DynStore} {a1 a2 : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema} {γ1 : List DynExpr}
    {vs1 vs2 : List DynExpr} {trackCycle : Bool} {pairs1 pairs2 : List (DynExpr × DynExpr)}
    (hvs1Val : ∀ v ∈ vs1, isDynVal v = true)
    (hvs2Val : ∀ v ∈ vs2, isDynVal v = true)
    (hsat : StoreSat (j' + 1) w1 σ1 σ2)
    (ha1 : (wBase w1).alloc1 ≤ a1)
    (ha2 : (wBase w1).alloc2 ≤ a2)
    (hev1 : evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId vs1 =
      some (let (postUnk, lefts, rights) := sanitizeDynChildPairs pairs1
            .ok (σ1 ++ [.arrCell lefts, .arrCell rights], a1 + 1,
              .adtCtor sId 1 (some a1) [.lit (.bool trackCycle), .lit (.str postUnk),
                .arrVal σ1.length, .arrVal (σ1.length + 1)])))
    (hev2 : evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId vs2 =
      some (let (postUnk, lefts, rights) := sanitizeDynChildPairs pairs2
            .ok (σ2 ++ [.arrCell lefts, .arrCell rights], a2 + 1,
              .adtCtor sId 1 (some a2) [.lit (.bool trackCycle), .lit (.str postUnk),
                .arrVal σ2.length, .arrVal (σ2.length + 1)])))
    (hpairs : List.Forall₂ (fun p1 p2 =>
        MethOrTop Δ R j' (trunc1 w1) p1.1 p2.1 ∧ MethOrTop Δ R j' (trunc1 w1) p1.2 p2.2)
      pairs1 pairs2) :
    stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
      (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] (.data sId []) wm u1 u2)
      σ1 σ2 a1 a2 (.eqStep sId rId mId vs1) (.eqStep sId rId mId vs2) := by
  obtain ⟨hunkEq, hlsRel, hrsRel⟩ := sanitizeDynChildPairs_rel hpairs
  let postUnk := (sanitizeDynChildPairs pairs1).1
  let ls1 := (sanitizeDynChildPairs pairs1).2.1
  let rs1 := (sanitizeDynChildPairs pairs1).2.2
  let ls2 := (sanitizeDynChildPairs pairs2).2.1
  let rs2 := (sanitizeDynChildPairs pairs2).2.2
  obtain ⟨wL, hkeepL, hsatL, ha1L, ha2L, harrL0⟩ :=
    stepAllocArrKeep (topFam Δ R) hsat hlsRel
  have hrsRelL : List.Forall₂ ((topFam Δ R).rel j' (trunc1 wL)) rs1 rs2 :=
    forall2_imp (fun _ _ h => (topFam Δ R).mono (trunc1_mono hkeepL.1) h) hrsRel
  obtain ⟨wR, hkeepR, hsatR, ha1R, ha2R, harrR0⟩ :=
    stepAllocArr (topFam Δ R) hsatL hrsRelL
  have hsatR_assoc : StoreSat j' wR (σ1 ++ [.arrCell ls1, .arrCell rs1]) (σ2 ++ [.arrCell ls2, .arrCell rs2]) := by
    simpa [List.append_assoc] using hsatR
  obtain ⟨w', hkeepP, hsat', _, _, hidS⟩ :=
    stepAllocPair hsatR_assoc
      (by rw [ha1R, ha1L]; exact ha1)
      (by rw [ha2R, ha2L]; exact ha2)
  have hkeepTot : WExtKeepDefs j' (trunc1 w1) w' :=
    ((trunc1_mono_keepDefs hkeepL).trans hkeepR).trans hkeepP
  have harrL : HasArrInv j' w' σ1.length σ2.length (topFam Δ R) :=
    (harrL0.anti.mono hkeepR.1).mono hkeepP.1
  have harrR : HasArrInv j' w' (σ1.length + 1) (σ2.length + 1) (topFam Δ R) := by
    simpa using harrR0.mono hkeepP.1
  have hClosed := rawInterp_eqStep_children heqAdt hidS harrL harrR trackCycle postUnk
  have hOut : interpSlice Δ R j' ρT ρK ρR γ1 [] (.data sId []) w' _ _ :=
    (interpSlice_closed_ty_iff rfl rfl rfl).mp hClosed
  have hall1 : dynStepArgList Δ (wBase w1).defs1 σ1 a1 vs1 = .allVals := stepArgList_vals hvs1Val
  have hall2 : dynStepArgList Δ (wBase w1).defs2 σ2 a2 vs2 = .allVals := stepArgList_vals hvs2Val
  have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.eqStep sId rId mId vs2) =
      some (σ2 ++ [.arrCell ls2, .arrCell rs2], a2 + 1,
        .step (.adtCtor sId 1 (some a2) [.lit (.bool trackCycle), .lit (.str postUnk),
          .arrVal σ2.length, .arrVal (σ2.length + 1)])) := by
    have heqU : (sanitizeDynChildPairs pairs2).1 = postUnk := hunkEq.symm
    simp [dynStepFn, hall2, evalDynEqStep, hev2, heqU, ls2, rs2]
  have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.eqStep sId rId mId vs1) =
      some (σ1 ++ [.arrCell ls1, .arrCell rs1], a1 + 1,
        .step (.adtCtor sId 1 (some a1) [.lit (.bool trackCycle), .lit (.str postUnk),
          .arrVal σ1.length, .arrVal (σ1.length + 1)])) := by
    simp [dynStepFn, hall1, evalDynEqStep, hev1, postUnk, ls1, rs1]
  have hshOut := (interpFam Δ R ρT ρK ρR γ1 [] (.data sId [])).shape hOut
  exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeepTot hsat'
    (by omega) (by omega) (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hOut)

private theorem rawInterp_wrapForall_inst {Δ : Adts} {R : Refines} {k : Nat}
    {w : World k} {v1 v2 : DynExpr} :
    ∀ (Fams : List SemTypeFam) (ρT : List RawFam) (body : Ty),
      (∀ Rf ∈ Fams, BoundedByTopUpTo Δ R k Rf) →
      rawInterp Δ R k ρT [] [] [] [] (wrapForall Fams.length body) w v1 v2 →
      rawInterp Δ R k ((Fams.reverse.map SemTypeFam.rel) ++ ρT) [] [] [] [] body w v1 v2
  | [], _, body, _, h => by simpa [wrapForall, wrapPolyBinders] using h
  | Rf :: rest, ρT, body, hbnd, h => by
    dsimp only [List.length_cons, wrapForall, List.replicate_succ, wrapPolyBinders] at h
    rw [rawInterp_forall] at h
    have h1 := h.2 Rf (hbnd Rf List.mem_cons_self)
    have h2 := rawInterp_wrapForall_inst rest (Rf.rel :: ρT) body
      (fun F hF => hbnd F (List.mem_cons_of_mem _ hF)) h1
    simpa [List.map_append, List.append_assoc] using h2

private theorem dynSubstList_pair_dynRename2 (Δ : Adts) (u0 u1 v : DynExpr) :
    dynSubstList Δ [u0, u1] (dynRename Δ (fun i => i + 2) v) = v := by
  unfold dynSubstList
  rw [dynSubst_dynRename]
  refine (dynSubst_congr Δ (σ₂ := DynExpr.bvar) (fun i => ?_) v).trans (dynSubst_bvar_id Δ v)
  dsimp only [dynSubstEnv]
  split
  · rename_i hlt; simp at hlt; omega
  · exact congrArg DynExpr.bvar (by simp)

private theorem topAdt_to_hookArg {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ax c id1 id2 : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    {args1 args2 : List DynExpr} {Rs : List SemTypeFam}
    {j' q : Nat} {w1 : World (j' + 1)} {wq : World q}
    (hq : q + 1 ≤ j')
    (hwq : WExt q (truncLe (Nat.le_trans (Nat.le_succ q) hq) (trunc1 w1)) wq)
    (hadt : Δ[ax]? = some adt)
    (hvar : adt.variants[c]? = some vdecl)
    (hRsLen : Rs.length = adt.variances.length)
    (hl1 : args1.length = vdecl.fields.length)
    (hl2 : args2.length = vdecl.fields.length)
    (hsh : ValShapeSim (wBase w1).allocBij (wBase w1).locBij
      (.adtCtor ax c (some id1) args1) (.adtCtor ax c (some id2) args2))
    (hRsBnd : ∀ Rf ∈ Rs, ∀ (n : Nat), n ≤ j' → ∀ (wn : World n) (u1 u2 : DynExpr),
      Rf.rel n wn u1 u2 → rawInterp Δ R n [] [] [] [] [] .top wn u1 u2)
    (hFields : ∀ (i : Nat) (hi : i < vdecl.fields.length) (h1 : i < args1.length) (h2 : i < args2.length),
      rawInterp Δ R j' (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w1) args1[i] args2[i])
    {ρT_hook : List RawFam} {tvarIdxs : List Nat}
    (hIdxsLen : tvarIdxs.length = adt.variances.length)
    (hLookup : ∀ (idx : Nat) (hi : idx < adt.variances.length),
      ρT_hook.getD (tvarIdxs[idx]'(hIdxsLen.symm ▸ hi)) botRawFam = (Rs[idx]'(hRsLen.symm ▸ hi)).rel) :
    rawInterp Δ R q ρT_hook [] [] [] []
      (.data ax (adt.variances.zip (tvarIdxs.map Ty.tvar))) wq
      (.adtCtor ax c (some id1) args1) (.adtCtor ax c (some id2) args2) := by
  have hBaseEq : wBase (truncLe (Nat.le_trans (Nat.le_succ q) hq) (trunc1 w1)) = wBase w1 := by
    rw [wBase_truncLe, wBase_trunc1]
  have hsubAbij : (wBase w1).allocBij.Sub (wBase wq).allocBij := by
    rw [← hBaseEq]; exact fun h => hwq.base.allocSub h
  have hsubLbij : (wBase w1).locBij.Sub (wBase wq).locBij := by
    rw [← hBaseEq]; exact fun h => hwq.base.locSub h
  have hshQ := hsh.mono hsubAbij hsubLbij
  have hidQ : (wBase wq).allocBij.Rel id1 id2 := by
    cases hshQ with | adtCtor _ _ hid _ => exact hid
  rw [rawInterp_data]
  refine ⟨hshQ, adt, c, id1, id2, vdecl, args1, args2, hadt, hvar, rfl, rfl, hl1, hl2, ?_, ?_⟩
  · cases hzip : adt.variances.zip (tvarIdxs.map Ty.tvar) with
    | nil => trivial
    | cons p restZ =>
      cases restZ with
      | cons _ _ => trivial
      | nil =>
        rcases p with ⟨vr, tvTy⟩
        rintro ⟨hll, hvrCov⟩
        obtain ⟨vr0, v0, v1, nm0, nm1, hvarsEq, hvtsEq, hf0, hf1⟩ := isListLikeAdt_inv hwfΔ hadt hll
        have h1Var : adt.variances.length = 1 := by simp [hvarsEq]
        rcases tvarIdxs with _ | ⟨tIdx0, _ | _⟩ <;> try (simp [h1Var] at hIdxsLen)
        rcases Rs with _ | ⟨Rf0, _ | _⟩ <;> try (simp [h1Var] at hRsLen)
        simp only [hvarsEq, List.map, List.zip_cons_cons, List.zip_nil_left, List.cons.injEq, Prod.mk.injEq] at hzip
        rcases hzip with ⟨⟨rfl, rfl⟩, _⟩
        have hget0 : ρT_hook.getD tIdx0 botRawFam = Rf0.rel := by
          simpa using hLookup 0 (by simp [hvarsEq])
        rw [hvtsEq] at hvar
        cases c with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hvar
          subst hvar
          cases args1 with
          | cons _ _ => simp [hf0] at hl1
          | nil =>
            cases args2 with
            | cons _ _ => simp [hf0] at hl2
            | nil => exact ⟨[], extractDynListPairs_nil_eq hidQ, (fun _ hm => nomatch hm)⟩
        | succ ci =>
          cases ci with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvar
            subst hvar
            rcases args1 with _ | ⟨vh1, _ | ⟨vt1, _ | _⟩⟩ <;> try (simp [hf1] at hl1)
            rcases args2 with _ | ⟨vh2, _ | ⟨vt2, _ | _⟩⟩ <;> try (simp [hf1] at hl2)
            have hf0Rel := hFields 0 (by simp [hf1]) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            have hf1Rel := hFields 1 (by simp [hf1]) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (Nat.succ_lt_succ (Nat.zero_lt_succ _))
            simp only [hf1, List.getElem_cons_zero, List.getElem_cons_succ, List.map] at hf0Rel hf1Rel
            rw [rawInterp_tvar] at hf0Rel
            dsimp only [List.getD, List.getElem?_cons_zero, Option.getD] at hf0Rel
            rw [rawInterp_data] at hf1Rel
            rcases hf1Rel with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlistCl, _⟩
            obtain ⟨tailPairs, htailEx, htailAll⟩ := hlistCl ⟨hll, hvrCov⟩
            have htailExQ : extractDynListPairs ax (wBase wq).allocBij vt1 vt2 = some tailPairs :=
              extractDynListPairs_mono (by rw [wBase_trunc1]; exact hsubAbij) htailEx
            refine ⟨(vh1, vh2) :: tailPairs, extractDynListPairs_cons_eq hidQ htailExQ, ?_⟩
            intro qp hqp
            rw [rawInterp_tvar, hget0]
            rcases List.mem_cons.mp hqp with rfl | htlP
            · exact Rf0.mono hwq (Rf0.antiLe (Nat.le_trans (Nat.le_succ q) hq) hf0Rel)
            · have hp0 := htailAll qp htlP
              rw [rawInterp_tvar] at hp0
              dsimp only [List.getD, List.getElem?_cons_zero, Option.getD] at hp0
              exact Rf0.mono hwq (Rf0.antiLe (Nat.le_trans (Nat.le_succ q) hq) hp0)
          | succ _ => simp at hvar
  · cases q with
    | zero => trivial
    | succ r =>
      dsimp only
      have hRsBndR : ∀ Rf ∈ Rs, ∀ (n : Nat), n ≤ r → ∀ (wn : World n) (u1 u2 : DynExpr),
          Rf.rel n wn u1 u2 → rawInterp Δ R n [] [] [] [] [] .top wn u1 u2 :=
        fun Rf hRf n hnr => hRsBnd Rf hRf n (Nat.le_trans hnr (Nat.le_trans (Nat.le_succ r) (Nat.le_of_lt hq)))
      have hrLe : r ≤ j' := Nat.le_trans (Nat.le_succ r) (Nat.le_of_lt hq)
      have hwrExt : WExt r (truncLe hrLe (trunc1 w1)) (trunc1 wq) := by
        have h1 : truncLe hrLe (trunc1 w1) = trunc1 (truncLe (Nat.le_trans (Nat.le_succ (r + 1)) hq) (trunc1 w1)) := by
          have hs := truncLe_succ_right (Nat.le_refl r) (truncLe (Nat.le_trans (Nat.le_succ (r + 1)) hq) (trunc1 w1))
          rw [truncLe_refl] at hs
          rw [← hs, truncLe_trans]
        rw [h1]
        exact trunc1_mono hwq
      have hFieldsR : ∀ (i : Nat) (hi : i < vdecl.fields.length) (h1 : i < args1.length) (h2 : i < args2.length),
          rawInterp Δ R r (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 wq) args1[i] args2[i] := by
        intro i hi h1 h2
        let hfam := interpFam Δ R Rs [] [] [] [] vdecl.fields[i].2
        exact hfam.mono hwrExt (hfam.antiLe hrLe (hFields i hi h1 h2))
      have hZipSnd : (adt.variances.zip (tvarIdxs.map Ty.tvar)).map Prod.snd = tvarIdxs.map Ty.tvar :=
        zip_map_snd_eq adt.variances (tvarIdxs.map Ty.tvar) (by simp [hIdxsLen])
      have hEnvEq : RawEnvEqUpTo r
          ((adt.variances.zip (tvarIdxs.map Ty.tvar)).map (fun (_, argTy) =>
            fun m wm u1 u2 => if _ : m < r + 1 then rawInterp Δ R m ρT_hook [] [] [] [] argTy wm u1 u2 else False))
          (Rs.map SemTypeFam.rel) := by
        let fTvar : Nat → RawFam :=
          fun tIdx m wm u1 u2 => if _ : m < r + 1 then rawInterp Δ R m ρT_hook [] [] [] [] (.tvar tIdx) wm u1 u2 else False
        have hmapEq : (adt.variances.zip (tvarIdxs.map Ty.tvar)).map (fun (_, argTy) =>
            fun m wm u1 u2 => if _ : m < r + 1 then rawInterp Δ R m ρT_hook [] [] [] [] argTy wm u1 u2 else False) =
          tvarIdxs.map fTvar := by
          have hfn : (fun ((_, argTy) : Variance × Ty) =>
              fun m wm u1 u2 => if _ : m < r + 1 then rawInterp Δ R m ρT_hook [] [] [] [] argTy wm u1 u2 else False) =
            (fun argTy =>
              fun m wm u1 u2 => if _ : m < r + 1 then rawInterp Δ R m ρT_hook [] [] [] [] argTy wm u1 u2 else False) ∘ Prod.snd := by
            funext ⟨_, _⟩; rfl
          rw [hfn, ← List.map_map, hZipSnd, List.map_map]; rfl
        rw [hmapEq]
        intro idx
        by_cases hidx : idx < adt.variances.length
        · have hlt1 : idx < (tvarIdxs.map fTvar).length := by simp [hIdxsLen, hidx]
          have hlt2 : idx < (Rs.map SemTypeFam.rel).length := by simp [hRsLen, hidx]
          simp only [List.getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
            Option.getD, List.getElem_map]
          intro m hm wm u1 u2
          have hmLt : m < r + 1 := Nat.lt_succ_of_le hm
          simp only [fTvar, hmLt, ↓reduceDIte, rawInterp_tvar, hLookup idx hidx]
        · have hge1 : (tvarIdxs.map fTvar).length ≤ idx := by simp [hIdxsLen]; omega
          have hge2 : (Rs.map SemTypeFam.rel).length ≤ idx := by simp [hRsLen]; omega
          simp only [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, Option.getD]
          exact RawFamEqUpTo.refl r botRawFam
      exact ⟨fun i hi h1 h2 =>
          (rawInterp_congr_env hEnvEq (RawRowEnvEqUpTo.refl r [])).mpr (hFieldsR i hi h1 h2),
        Rs, hRsLen, hRsBndR, hFieldsR⟩

private theorem rawInterp_eqStep_hook {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {sId rId mId : Nat} (heqAdt : isEqStepAdt Δ sId rId mId = true)
    {j' : Nat} {w1 : World (j' + 1)} {w' : World j'}
    (hkeep' : WExtKeepDefs j' (trunc1 w1) w')
    {a1 a2 ax cx cy idx1 idx2 idy1 idy2 : Nat}
    {adt : AdtDecl} {vdeclX vdeclY : VariantDecl} {hk : AdtEqualsHook}
    {argsx1 argsx2 argsy1 argsy2 : List DynExpr}
    {RsX RsY : List SemTypeFam}
    (hidS : (wBase w').allocBij.Rel a1 a2)
    (hadt : Δ[ax]? = some adt)
    (hhook : adt.equalsHook = some hk)
    (hrIdEq : hk.eqResAdtId = rId)
    (hmIdEq : hk.eqModeAdtId = mId)
    (hvarX : adt.variants[cx]? = some vdeclX)
    (hvarY : adt.variants[cy]? = some vdeclY)
    (hRsXLen : RsX.length = adt.variances.length)
    (hRsYLen : RsY.length = adt.variances.length)
    (hlx1 : argsx1.length = vdeclX.fields.length)
    (hlx2 : argsx2.length = vdeclX.fields.length)
    (hly1 : argsy1.length = vdeclY.fields.length)
    (hly2 : argsy2.length = vdeclY.fields.length)
    (hshX : ValShapeSim (wBase w1).allocBij (wBase w1).locBij
      (.adtCtor ax cx (some idx1) argsx1) (.adtCtor ax cx (some idx2) argsx2))
    (hshY : ValShapeSim (wBase w1).allocBij (wBase w1).locBij
      (.adtCtor ax cy (some idy1) argsy1) (.adtCtor ax cy (some idy2) argsy2))
    (hRsXBnd : ∀ Rf ∈ RsX, ∀ (n : Nat), n ≤ j' → ∀ (wn : World n) (u1 u2 : DynExpr),
      Rf.rel n wn u1 u2 → rawInterp Δ R n [] [] [] [] [] .top wn u1 u2)
    (hRsYBnd : ∀ Rf ∈ RsY, ∀ (n : Nat), n ≤ j' → ∀ (wn : World n) (u1 u2 : DynExpr),
      Rf.rel n wn u1 u2 → rawInterp Δ R n [] [] [] [] [] .top wn u1 u2)
    (hFieldsX : ∀ (i : Nat) (hi : i < vdeclX.fields.length) (h1 : i < argsx1.length) (h2 : i < argsx2.length),
      rawInterp Δ R j' (RsX.map SemTypeFam.rel) [] [] [] [] vdeclX.fields[i].2 (trunc1 w1) argsx1[i] argsx2[i])
    (hFieldsY : ∀ (i : Nat) (hi : i < vdeclY.fields.length) (h1 : i < argsy1.length) (h2 : i < argsy2.length),
      rawInterp Δ R j' (RsY.map SemTypeFam.rel) [] [] [] [] vdeclY.fields[i].2 (trunc1 w1) argsy1[i] argsy2[i])
    (hd1Some : ((wBase w1).defs1[hk.defIdx]?).isSome = true) :
    let x1 := DynExpr.adtCtor ax cx (some idx1) argsx1
    let x2 := DynExpr.adtCtor ax cx (some idx2) argsx2
    let y1 := DynExpr.adtCtor ax cy (some idy1) argsy1
    let y2 := DynExpr.adtCtor ax cy (some idy2) argsy2
    let lam1 := DynExpr.lam 2 (.app (.gvar hk.defIdx)
      [dynRename Δ (· + 2) x1, dynRename Δ (· + 2) y1, .bvar 0, .bvar 1])
    let lam2 := DynExpr.lam 2 (.app (.gvar hk.defIdx)
      [dynRename Δ (· + 2) x2, dynRename Δ (· + 2) y2, .bvar 0, .bvar 1])
    interpSlice Δ R j' [] [] [] [] [] (.data sId []) w'
      (.adtCtor sId 2 (some a1) [lam1])
      (.adtCtor sId 2 (some a2) [lam2]) := by
  intro x1 x2 y1 y2 lam1 lam2
  obtain ⟨_, _, sAdt, _, _, sv2, hsAdt, hsVars, hsVts, _, _, hsv2F⟩ := isEqStepAdt_inv heqAdt
  have hsv2Get : sAdt.variants[2]? = some sv2 := by simp [hsVts]
  have hsv2Len : sv2.fields.length = 1 := by have := congrArg List.length hsv2F; simpa using this
  have h0lt : 0 < sv2.fields.length := by omega
  let fnTy : Ty := .arrow [.arrow [.top, .top] (.data rId []), .data mId []] (.data rId [])
  have hsv2Ty : (sv2.fields[0]'h0lt).2 = fnTy := by
    have := congrArg (·[0]?) hsv2F
    simp [List.getElem?_map, List.getElem?_eq_getElem h0lt] at this
    exact this
  have hshOut : ValShapeSim (wBase w').allocBij (wBase w').locBij
      (.adtCtor sId 2 (some a1) [lam1]) (.adtCtor sId 2 (some a2) [lam2]) :=
    .adtCtor sId 2 hidS (.cons (.lam 2 _ _) .nil)
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_data]
  refine ⟨hshOut, sAdt, 2, a1, a2, sv2, [lam1], [lam2], hsAdt, hsv2Get, rfl, rfl,
    hsv2Len.symm, hsv2Len.symm, trivial, ?_⟩
  cases j' with
  | zero => trivial
  | succ m =>
    dsimp only
    have hLamM : rawInterp Δ R m [] [] [] [] [] fnTy (trunc1 w') lam1 lam2 := by
      rw [rawInterp_arrow]
      refine ⟨.lam 2 _ _, rfl, rfl, ?_⟩
      cases m with
      | zero => trivial
      | succ n =>
        intro n' hn' wn hwnExt hwfDefsWn cArgs1 cArgs2 hc1Len hc2Len hcArgsRel
        rcases cArgs1 with _ | ⟨eqFn1, _ | ⟨mode1, _ | _⟩⟩ <;> try (simp at hc1Len)
        rcases cArgs2 with _ | ⟨eqFn2, _ | ⟨mode2, _ | _⟩⟩ <;> try (simp at hc2Len)
        have hEqFnRel := hcArgsRel 0 (by simp) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hModeRel := hcArgsRel 1 (by simp) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          (Nat.succ_lt_succ (Nat.zero_lt_succ _))
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEqFnRel hModeRel
        have hEqFnRel0 : rawInterp Δ R n' [] [] [] [] [] (.arrow [.top, .top] (.data rId [])) (trunc1 wn) eqFn1 eqFn2 :=
          (rawInterp_alpha_indep [[eqFn1, mode1]] [] rfl).mp hEqFnRel
        have hModeRel0 : rawInterp Δ R n' [] [] [] [] [] (.data mId []) (trunc1 wn) mode1 mode2 :=
          (rawInterp_alpha_indep [[eqFn1, mode1]] [] rfl).mp hModeRel
        have heqFnSh := (interpFam Δ R [] [] [] [] [] (.arrow [.top, .top] (.data rId []))).shape hEqFnRel0
        have hmodeSh := (interpFam Δ R [] [] [] [] [] (.data mId [])).shape hModeRel0
        have hxVal := hshX.isDynVal_both
        have hyVal := hshY.isDynVal_both
        have hsub1 : dynSubstList Δ [eqFn1, mode1]
            (.app (.gvar hk.defIdx) [dynRename Δ (· + 2) x1, dynRename Δ (· + 2) y1, .bvar 0, .bvar 1]) =
            .app (.gvar hk.defIdx) [x1, y1, eqFn1, mode1] := by
          simp only [dynSubstList, dynSubst, dynSubstExprs,
            show dynSubst Δ (dynSubstEnv [eqFn1, mode1]) (dynRename Δ (· + 2) x1) = x1 from
              dynSubstList_pair_dynRename2 Δ eqFn1 mode1 x1,
            show dynSubst Δ (dynSubstEnv [eqFn1, mode1]) (dynRename Δ (· + 2) y1) = y1 from
              dynSubstList_pair_dynRename2 Δ eqFn1 mode1 y1]
          rfl
        have hsub2 : dynSubstList Δ [eqFn2, mode2]
            (.app (.gvar hk.defIdx) [dynRename Δ (· + 2) x2, dynRename Δ (· + 2) y2, .bvar 0, .bvar 1]) =
            .app (.gvar hk.defIdx) [x2, y2, eqFn2, mode2] := by
          simp only [dynSubstList, dynSubst, dynSubstExprs,
            show dynSubst Δ (dynSubstEnv [eqFn2, mode2]) (dynRename Δ (· + 2) x2) = x2 from
              dynSubstList_pair_dynRename2 Δ eqFn2 mode2 x2,
            show dynSubst Δ (dynSubstEnv [eqFn2, mode2]) (dynRename Δ (· + 2) y2) = y2 from
              dynSubstList_pair_dynRename2 Δ eqFn2 mode2 y2]
          rfl
        intro σ1 σ2 a1_c a2_c hsat_c ha1_c ha2_c
        have hAppStep2 : dynStepFn Δ (wBase wn).defs2 σ2 a2_c (.app lam2 [eqFn2, mode2]) =
            some (σ2, a2_c, .step (.app (.gvar hk.defIdx) [x2, y2, eqFn2, mode2])) := by
          have hall2 := stepArgList_vals (Δ := Δ) (D := (wBase wn).defs2) (σ := σ2) (a := a2_c) (vs := [eqFn2, mode2])
            (by simp [heqFnSh.isDynVal_right, hmodeSh.isDynVal_right])
          simp [lam2, dynStepFn, isDynVal, hall2, hsub2]
        have hAppStep1 : dynStepFn Δ (wBase wn).defs1 σ1 a1_c (.app lam1 [eqFn1, mode1]) =
            some (σ1, a1_c, .step (.app (.gvar hk.defIdx) [x1, y1, eqFn1, mode1])) := by
          have hall1 := stepArgList_vals (Δ := Δ) (D := (wBase wn).defs1) (σ := σ1) (a := a1_c) (vs := [eqFn1, mode1])
            (by simp [heqFnSh.isDynVal_left, hmodeSh.isDynVal_left])
          simp [lam1, dynStepFn, isDynVal, hall1, hsub1]
        refine stepSimWith_step_pair rfl hAppStep2 (.single rfl hAppStep1)
          (WExtKeepDefs.refl n' (trunc1 wn)) hsat_c.trunc1
          (by simpa [wBase_trunc1] using ha1_c) (by simpa [wBase_trunc1] using ha2_c) ?_
        cases n' with
        | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
        | succ q =>
          obtain ⟨d1_0, hd1_0⟩ := Option.isSome_iff_exists.mp hd1Some
          have hpreDefs1 : (wBase w1).defs1 <+: (wBase (trunc1 wn)).defs1 := by
            have hp1 : (wBase (trunc1 w1)).defs1 <+: (wBase (trunc1 w')).defs1 := by
              simpa [wBase_trunc1] using hkeep'.1.base.defs1Pre
            have hp2 : (wBase (trunc1 w')).defs1 <+: (wBase wn).defs1 := by
              simpa [wBase_truncLe] using hwnExt.base.defs1Pre
            simpa [wBase_trunc1] using hp1.trans hp2
          have hd1Wn : (wBase (trunc1 wn)).defs1[hk.defIdx]? = some d1_0 :=
            prefix_getElem?_some hpreDefs1 hd1_0
          obtain ⟨d2_0, hd2Wn, hHookRel⟩ := hwfDefsWn.2.2.2.1 ax adt hk hadt hhook d1_0 hd1Wn
          rw [hrIdEq, hmIdEq] at hHookRel
          have hd1WnBase : (wBase wn).defs1[hk.defIdx]? = some d1_0 := by simpa [wBase_trunc1] using hd1Wn
          have hd2WnBase : (wBase wn).defs2[hk.defIdx]? = some d2_0 := by simpa [wBase_trunc1] using hd2Wn
          intro σ1' σ2' a1' a2' hsat' ha1' ha2'
          have hGvarStep2 : dynStepFn Δ (wBase (trunc1 wn)).defs2 σ2' a2'
              (.app (.gvar hk.defIdx) [x2, y2, eqFn2, mode2]) =
              some (σ2', a2', .step (.app d2_0 [x2, y2, eqFn2, mode2])) := by
            simp [dynStepFn, isDynVal, hd2WnBase]
          have hGvarStep1 : dynStepFn Δ (wBase (trunc1 wn)).defs1 σ1' a1'
              (.app (.gvar hk.defIdx) [x1, y1, eqFn1, mode1]) =
              some (σ1', a1', .step (.app d1_0 [x1, y1, eqFn1, mode1])) := by
            simp [dynStepFn, isDynVal, hd1WnBase]
          refine stepSimWith_step_pair rfl hGvarStep2 (.single rfl hGvarStep1)
            (WExtKeepDefs.refl q (trunc1 (trunc1 wn))) hsat'.trunc1
            (by simpa [wBase_trunc1] using ha1') (by simpa [wBase_trunc1] using ha2') ?_
          cases q with
          | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
          | succ p =>
            let wCall := trunc1 (trunc1 wn)
            have hHookP : rawInterp Δ R (p + 1) [] [] [] [] []
                (expectedEqualsHookTy ax adt rId mId) wCall d1_0 d2_0 :=
              (interpFam Δ R [] [] [] [] [] (expectedEqualsHookTy ax adt rId mId)).anti hHookRel
            let Fams := RsX ++ RsY
            have hFamsLen : Fams.length = 2 * adt.variances.length := by
              simp [Fams, hRsXLen, hRsYLen, Nat.two_mul]
            have hFamsBnd : ∀ Rf ∈ Fams, BoundedByTopUpTo Δ R (p + 1) Rf := by
              intro Rf hRf n0 hn0
              rcases List.mem_append.mp hRf with hxM | hyM
              · exact hRsXBnd Rf hxM n0 (by omega)
              · exact hRsYBnd Rf hyM n0 (by omega)
            unfold expectedEqualsHookTy at hHookP
            dsimp only at hHookP
            rw [← hFamsLen] at hHookP
            have hArrowP := rawInterp_wrapForall_inst Fams [] _ hFamsBnd hHookP
            simp only [List.append_nil] at hArrowP
            rw [rawInterp_arrow] at hArrowP
            let ρT_hook := Fams.reverse.map SemTypeFam.rel
            let wArg := trunc1 wCall
            have hpJ : p + 1 ≤ n + 2 := by omega
            have hwArgExt : WExt p (truncLe (Nat.le_trans (Nat.le_succ p) hpJ) (trunc1 w1)) wArg := by
              have h1 : WExt (n + 2) (trunc1 w1) w' := hkeep'.1
              have h2 : WExt (n + 1) (trunc1 (trunc1 w1)) (trunc1 w') := trunc1_mono h1
              have h3 : WExt (p + 3) (truncLe (Nat.succ_le_succ hn') (trunc1 w')) wn := hwnExt
              have h2tr : WExt (p + 3) (truncLe (Nat.succ_le_succ hn') (trunc1 (trunc1 w1)))
                  (truncLe (Nat.succ_le_succ hn') (trunc1 w')) := truncLe_mono _ h2
              have h4 : WExt (p + 3) (truncLe (Nat.succ_le_succ hn') (trunc1 (trunc1 w1))) wn := h2tr.trans h3
              have h5 : WExt p (trunc1 (trunc1 (trunc1 (truncLe (Nat.succ_le_succ hn') (trunc1 (trunc1 w1)))))) wArg :=
                trunc1_mono (trunc1_mono (trunc1_mono h4))
              have hEqTr : trunc1 (trunc1 (trunc1 (truncLe (Nat.succ_le_succ hn') (trunc1 (trunc1 w1))))) =
                  truncLe (Nat.le_trans (Nat.le_succ p) hpJ) (trunc1 w1) := by
                simp only [trunc1_eq_truncLe, truncLe_trans]
              rwa [hEqTr] at h5
            have hSelfRel : rawInterp Δ R p ρT_hook [] [] [] []
                (.data ax (adt.variances.zip ((List.range adt.variances.length).map (fun i => .tvar (Fams.length - 1 - i)))))
                wArg x1 x2 := by
              have hMapEq : (List.range adt.variances.length).map (fun i => Ty.tvar (Fams.length - 1 - i)) =
                  ((List.range adt.variances.length).map (fun i => Fams.length - 1 - i)).map Ty.tvar := by
                rw [List.map_map]; rfl
              rw [hMapEq]
              refine topAdt_to_hookArg hwfΔ hpJ hwArgExt hadt hvarX hRsXLen hlx1 hlx2 hshX hRsXBnd hFieldsX
                (by simp) (fun idx hi => ?_)
              have hRevLen : ρT_hook.length = Fams.length := by simp [ρT_hook]
              have hPosLt : Fams.length - 1 - idx < ρT_hook.length := by omega
              have hSubEq : Fams.length - 1 - (Fams.length - 1 - idx) = idx := by omega
              simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hPosLt,
                Option.getD, ρT_hook, List.getElem_reverse, hSubEq]
              have hIdxX : idx < RsX.length := hRsXLen.symm ▸ hi
              simp [Fams, List.getElem_append_left hIdxX]
            have hOtherRel : rawInterp Δ R p ρT_hook [] [] [] []
                (.data ax (adt.variances.zip ((List.range adt.variances.length).map (fun i => .tvar (adt.variances.length - 1 - i)))))
                wArg y1 y2 := by
              have hMapEq : (List.range adt.variances.length).map (fun i => Ty.tvar (adt.variances.length - 1 - i)) =
                  ((List.range adt.variances.length).map (fun i => adt.variances.length - 1 - i)).map Ty.tvar := by
                rw [List.map_map]; rfl
              rw [hMapEq]
              refine topAdt_to_hookArg hwfΔ hpJ hwArgExt hadt hvarY hRsYLen hly1 hly2 hshY hRsYBnd hFieldsY
                (by simp) (fun idx hi => ?_)
              have hRevLen : ρT_hook.length = 2 * adt.variances.length := by simp [ρT_hook, hFamsLen]
              have hPosLt : adt.variances.length - 1 - idx < ρT_hook.length := by omega
              have hSubEq : Fams.length - 1 - (adt.variances.length - 1 - idx) = adt.variances.length + idx := by omega
              simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hPosLt,
                Option.getD, ρT_hook, List.getElem_reverse, hSubEq]
              have hGeX : RsX.length ≤ adt.variances.length + idx := by omega
              simp [Fams, List.getElem_append_right hGeX, hRsXLen]
            have hEqFnP : rawInterp Δ R p ρT_hook [] [] [] [[x1, y1, eqFn1, mode1]]
                (.arrow [.top, .top] (.data rId [])) wArg eqFn1 eqFn2 := by
              have h0 := (interpFam Δ R [] [] [] [] [] (.arrow [.top, .top] (.data rId []))).anti
                ((interpFam Δ R [] [] [] [] [] (.arrow [.top, .top] (.data rId []))).anti hEqFnRel0)
              have h1 := (rawInterp_freeFrom_env_iff (ρT2 := ρT_hook) (ρK2 := []) (ρR2 := [])
                rfl rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))).mp h0
              exact (rawInterp_alpha_indep [] [[x1, y1, eqFn1, mode1]] rfl).mp h1
            have hModeP : rawInterp Δ R p ρT_hook [] [] [] [[x1, y1, eqFn1, mode1]]
                (.data mId []) wArg mode1 mode2 := by
              have h0 := (interpFam Δ R [] [] [] [] [] (.data mId [])).anti
                ((interpFam Δ R [] [] [] [] [] (.data mId [])).anti hModeRel0)
              have h1 := (rawInterp_freeFrom_env_iff (ρT2 := ρT_hook) (ρK2 := []) (ρR2 := [])
                rfl rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))).mp h0
              exact (rawInterp_alpha_indep [] [[x1, y1, eqFn1, mode1]] rfl).mp h1
            have hCall := hArrowP.2.2.2 p (Nat.le_refl p) wCall
              (by simpa using WExt.refl (p + 1) wCall)
              hwfDefsWn.anti.anti
              [x1, y1, eqFn1, mode1] [x2, y2, eqFn2, mode2] rfl rfl
              (fun idx hp4 h1_4 h2_4 => by
                dsimp only [List.length_cons, List.length_nil] at hp4
                rcases idx with _ | _ | _ | _ | _
                · dsimp only [List.getElem_cons_zero]
                  have hnfSelf : noFreeArrowParam 0
                      (.data ax (adt.variances.zip ((List.range adt.variances.length).map (fun i => .tvar (Fams.length - 1 - i))))) = true := by
                    have hme : (List.range adt.variances.length).map (fun i => Ty.tvar (Fams.length - 1 - i)) =
                        ((List.range adt.variances.length).map (fun i => Fams.length - 1 - i)).map Ty.tvar := by
                      rw [List.map_map]; rfl
                    rw [hme]
                    exact noFreeArrowParamVars_zip_tvars adt.variances _
                  exact (rawInterp_alpha_indep [] [[x1, y1, eqFn1, mode1]] hnfSelf).mp hSelfRel
                · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  have hnfOther : noFreeArrowParam 0
                      (.data ax (adt.variances.zip ((List.range adt.variances.length).map (fun i => .tvar (adt.variances.length - 1 - i))))) = true := by
                    have hme : (List.range adt.variances.length).map (fun i => Ty.tvar (adt.variances.length - 1 - i)) =
                        ((List.range adt.variances.length).map (fun i => adt.variances.length - 1 - i)).map Ty.tvar := by
                      rw [List.map_map]; rfl
                    rw [hme]
                    exact noFreeArrowParamVars_zip_tvars adt.variances _
                  exact (rawInterp_alpha_indep [] [[x1, y1, eqFn1, mode1]] hnfOther).mp hOtherRel
                · exact hEqFnP
                · exact hModeP
                · omega)
            refine exprRelWith_congr_full
              (fun m0 hm0 wm0 u1 u2 he => by
                have hmLt : m0 < p + 1 := hm0
                simp only [hmLt, ↓reduceDIte] at he
                have hmLtN : m0 < n + 1 := by omega
                simp [hmLtN, he])
              (fun m0 hm0 wm0 u1 u2 hr => by
                simp only [hm0, ↓reduceDIte] at hr
                have hmLeN : m0 ≤ n + 1 := by omega
                simp only [hmLeN, ↓reduceDIte]
                have hr1 := (rawInterp_alpha_indep [[x1, y1, eqFn1, mode1]] [[eqFn1, mode1]]
                  (t := .data rId []) rfl).mp hr
                exact (rawInterp_freeFrom_env_iff (ρT2 := []) (ρK2 := []) (ρR2 := [])
                  rfl rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))).mp hr1)
              hCall
    have hfM : ∀ (i : Nat) (hf : i < sv2.fields.length) (h1 : i < 1) (h2 : i < 1),
        rawInterp Δ R m [] [] [] [] [] sv2.fields[i].2 (trunc1 w') ([lam1][i]'h1) ([lam2][i]'h2) := by
      intro i hf h1 h2
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [hsv2Ty] using hLamM
    exact ⟨hfM, [], by simp [hsVars], (fun _ hm => nomatch hm), hfM⟩

private theorem evalDynEqStepCore_adtCtor_same (Δ : Adts) (D : DynDefs) (σ : DynStore) (a sId rId mId : Nat)
    {ax cx cy idx idy : Nat} {argsx argsy : List DynExpr}
    {isNow : Bool} {nkVal tolVal : NumVal} {nk : Int}
    (hxVal : isDynVal (.adtCtor ax cx (some idx) argsx) = true)
    (hyVal : isDynVal (.adtCtor ax cy (some idy) argsy) = true)
    (hnk : exactInt? nkVal = some nk)
    (hdom : ¬ (nk < 0 || nk > 3) = true)
    (hneg : ¬ (nk != 0 && numIsNeg tolVal) = true) :
    evalDynEqStepCore Δ D σ a sId rId mId
      [.adtCtor ax cx (some idx) argsx, .adtCtor ax cy (some idy) argsy,
       .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)] =
    let isSing1 := ((Δ[ax]?.bind (fun d => d.variants[cx]?)).map (·.isSingleton)) == some true
    if (cx == cy && (isSing1 || idx == idy)) = true then
      some (.ok (σ, a + 1, .adtCtor sId 0 (some a) [.adtCtor rId 0 (some 0) []]))
    else
      match Δ[ax]? with
      | some adt =>
        match adt.equalsHook with
        | some hk =>
          if (hk.eqResAdtId == rId && hk.eqModeAdtId == mId && (D[hk.defIdx]?).isSome) = true then
            some (.ok (σ, a + 1, .adtCtor sId 2 (some a)
              [.lam 2 (.app (.gvar hk.defIdx)
                [dynRename Δ (· + 2) (.adtCtor ax cx (some idx) argsx),
                 dynRename Δ (· + 2) (.adtCtor ax cy (some idy) argsy), .bvar 0, .bvar 1])]))
          else
            if cx != cy || argsx.length != argsy.length then
              some (.ok (σ, a + 2, .adtCtor sId 0 (some (a + 1))
                [.adtCtor rId 1 (some a) [.lit (.str ""),
                  .adtCtor ax cx (some idx) argsx, .adtCtor ax cy (some idy) argsy]]))
            else
              some (let (postUnk, lefts, rights) := sanitizeDynChildPairs (argsx.zip argsy)
                    .ok (σ ++ [.arrCell lefts, .arrCell rights], a + 1,
                      .adtCtor sId 1 (some a) [.lit (.bool false), .lit (.str postUnk),
                        .arrVal σ.length, .arrVal (σ.length + 1)]))
        | none =>
          if cx != cy || argsx.length != argsy.length then
            some (.ok (σ, a + 2, .adtCtor sId 0 (some (a + 1))
              [.adtCtor rId 1 (some a) [.lit (.str ""),
                .adtCtor ax cx (some idx) argsx, .adtCtor ax cy (some idy) argsy]]))
          else
            some (let (postUnk, lefts, rights) := sanitizeDynChildPairs (argsx.zip argsy)
                  .ok (σ ++ [.arrCell lefts, .arrCell rights], a + 1,
                    .adtCtor sId 1 (some a) [.lit (.bool false), .lit (.str postUnk),
                      .arrVal σ.length, .arrVal (σ.length + 1)]))
      | none =>
        if cx != cy || argsx.length != argsy.length then
          some (.ok (σ, a + 2, .adtCtor sId 0 (some (a + 1))
            [.adtCtor rId 1 (some a) [.lit (.str ""),
              .adtCtor ax cx (some idx) argsx, .adtCtor ax cy (some idy) argsy]]))
        else
          some (let (postUnk, lefts, rights) := sanitizeDynChildPairs (argsx.zip argsy)
                .ok (σ ++ [.arrCell lefts, .arrCell rights], a + 1,
                  .adtCtor sId 1 (some a) [.lit (.bool false), .lit (.str postUnk),
                    .arrVal σ.length, .arrVal (σ.length + 1)])) := by
  unfold evalDynEqStepCore
  dsimp only [isDynFuncVal, isDynMethVal]
  rw [hxVal, hyVal, hnk]
  simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hdom, hneg, bne_self_eq_false]
  rfl

theorem exprRel_eqStep {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hdefsWf : WorldDefsWf Δ R k w)
    {sId rId mId : Nat} {es1 es2 : List DynExpr}
    (heqAdt : isEqStepAdt Δ sId rId mId = true)
    (hlen1 : es1.length = 5)
    (hlen2 : es2.length = 5)
    (hes : ∀ (i : Nat) (ht : i < ([Ty.top, .top, .bool, .num, .num] : List Ty).length)
      (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1
        (interpFam Δ R ρT ρK ρR γ1 [] (([Ty.top, .top, .bool, .num, .num] : List Ty)[i]'ht)).rel
        (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.data sId []) wj u1 u2)
      (.eqStep sId rId mId es1) (.eqStep sId rId mId es2) := by
  let paramTys : List Ty := [.top, .top, .bool, .num, .num]
  let Rs := paramTys.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs.length = 5 := rfl
  refine exprRel_argList (eqStepArgCtx Δ sId rId mId) (eqStepArgCtx Δ sId rId mId) Rs
    (hlen1.trans hRsLen.symm) (hlen2.trans hRsLen.symm)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      have ht : i < paramTys.length := by simpa [Rs] using hi
      have hge : Rs[i]'hi = interpFam Δ R ρT ρK ρR γ1 [] (paramTys[i]'ht) := List.getElem_map _
      rw [hge]
      exact hes i ht h1 h2 j hjk w1 hkeep1) ?_
  intro j hjk w1 vs1 vs2 hkeep1 hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  dsimp only [eqStepArgCtx]
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    rcases vs1 with _ | ⟨x1, _ | ⟨y1, _ | ⟨b1E, _ | ⟨nk1E, _ | ⟨tol1E, _ | _⟩⟩⟩⟩⟩ <;> try (simp [hRsLen] at hvs1Len)
    rcases vs2 with _ | ⟨x2, _ | ⟨y2, _ | ⟨b2E, _ | ⟨nk2E, _ | ⟨tol2E, _ | _⟩⟩⟩⟩⟩ <;> try (simp [hRsLen] at hvs2Len)
    have hx0 := hvsRel 0 (by simp [hRsLen]) (by simp) (by simp)
    have hy0 := hvsRel 1 (by simp [hRsLen]) (by simp) (by simp)
    have hb0 := hvsRel 2 (by simp [hRsLen]) (by simp) (by simp)
    have hnk0 := hvsRel 3 (by simp [hRsLen]) (by simp) (by simp)
    have htol0 := hvsRel 4 (by simp [hRsLen]) (by simp) (by simp)
    dsimp only [Rs, paramTys, List.map, List.getElem_cons_zero, List.getElem_cons_succ, interpFam] at hx0 hy0 hb0 hnk0 htol0
    rw [rawInterp_top_env] at hx0 hy0
    rw [rawInterp_bool] at hb0
    rw [rawInterp_num] at hnk0 htol0
    rcases hb0 with ⟨isNow, rfl, rfl⟩
    rcases hnk0 with ⟨nkVal, rfl, rfl⟩
    rcases htol0 with ⟨tolVal, rfl, rfl⟩
    have hx : topSlice Δ R (j' + 1) w1 x1 x2 := hx0
    have hy : topSlice Δ R (j' + 1) w1 y1 y2 := hy0
    have hxVal1 : isDynVal x1 = true := hvs1Val x1 (by simp)
    have hxVal2 : isDynVal x2 = true := hvs2Val x2 (by simp)
    have hyVal1 : isDynVal y1 = true := hvs1Val y1 (by simp)
    have hyVal2 : isDynVal y2 = true := hvs2Val y2 (by simp)
    have hshX : ValShapeSim (wBase w1).allocBij (wBase w1).locBij x1 x2 := (topFam Δ R).shape hx
    have hshY : ValShapeSim (wBase w1).allocBij (wBase w1).locBij y1 y2 := (topFam Δ R).shape hy
    have hdefsW1 : WorldDefsWf Δ R (j' + 1) w1 := (hdefsWf.antiLe hjk).mono_keepDefs hkeep1
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    let args1 : List DynExpr := [x1, y1, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)]
    let args2 : List DynExpr := [x2, y2, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)]
    have hall1 : dynStepArgList Δ (wBase w1).defs1 σ1 a1 args1 = .allVals := stepArgList_vals hvs1Val
    have hall2 : dynStepArgList Δ (wBase w1).defs2 σ2 a2 args2 = .allVals := stepArgList_vals hvs2Val
    have hErr : ∀ (err : DynErr),
        evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 = some (.error err) →
        evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId args2 = some (.error err) →
        stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
          (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] (.data sId []) wm u1 u2)
          σ1 σ2 a1 a2 (.eqStep sId rId mId args1) (.eqStep sId rId mId args2) := by
      intro err he1 he2
      have herr2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.eqStep sId rId mId args2) = some (σ2, a2, .err err none) := by
        simp [dynStepFn, args2, hall2, evalDynEqStep, he2]
      have herr1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.eqStep sId rId mId args1) = some (σ1, a1, .err err none) := by
        simp [dynStepFn, args1, hall1, evalDynEqStep, he1]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
    have hDoneEq :
        evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 =
          some (.ok (σ1, a1 + 1, .adtCtor sId 0 (some a1) [.adtCtor rId 0 (some 0) []])) →
        evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId args2 =
          some (.ok (σ2, a2 + 1, .adtCtor sId 0 (some a2) [.adtCtor rId 0 (some 0) []])) →
        stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
          (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] (.data sId []) wm u1 u2)
          σ1 σ2 a1 a2 (.eqStep sId rId mId args1) (.eqStep sId rId mId args2) := by
      intro he1 he2
      obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
        stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.eqStep sId rId mId args2) =
          some (σ2, a2 + 1, .step (.adtCtor sId 0 (some a2) [.adtCtor rId 0 (some 0) []])) := by
        simp [dynStepFn, args2, hall2, evalDynEqStep, he2]
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.eqStep sId rId mId args1) =
          some (σ1, a1 + 1, .step (.adtCtor sId 0 (some a1) [.adtCtor rId 0 (some 0) []])) := by
        simp [dynStepFn, args1, hall1, evalDynEqStep, he1]
      have hOut : interpSlice Δ R j' ρT ρK ρR γ1 [] (.data sId []) w' _ _ :=
        (interpSlice_closed_ty_iff rfl rfl rfl).mp (rawInterp_eqStep_doneEqual hwfΔ heqAdt hidRel)
      have hshOut := (interpFam Δ R ρT ρK ρR γ1 [] (.data sId [])).shape hOut
      exact stepSimWith_step_pair rfl hs2 (.single rfl hs1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hOut)
    have hDoneRsn : ∀ (rVarIdx : Nat) (_ : rVarIdx = 1 ∨ rVarIdx = 2) (rsn : PString),
        evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 =
          some (.ok (σ1, a1 + 2, .adtCtor sId 0 (some (a1 + 1)) [.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1]])) →
        evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId args2 =
          some (.ok (σ2, a2 + 2, .adtCtor sId 0 (some (a2 + 1)) [.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]])) →
        stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
          (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] (.data sId []) wm u1 u2)
          σ1 σ2 a1 a2 (.eqStep sId rId mId args1) (.eqStep sId rId mId args2) := by
      intro rVarIdx hrVar rsn he1 he2
      obtain ⟨wa, hkeepA, hsatA, ha1A, ha2A, hidR⟩ :=
        stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      obtain ⟨w', hkeepB, hsat', _, _, hidS⟩ :=
        stepAllocPair (a1 := a1 + 1) (a2 := a2 + 1) hsatA (by omega) (by omega)
      have hidR' : (wBase w').allocBij.Rel a1 a2 := hkeepB.1.base.allocSub hidR
      have hkeep' : WExtKeepDefs j' (trunc1 w1) w' := hkeepA.trans hkeepB
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.eqStep sId rId mId args2) =
          some (σ2, a2 + 2, .step (.adtCtor sId 0 (some (a2 + 1)) [.adtCtor rId rVarIdx (some a2) [.lit (.str rsn), x2, y2]])) := by
        simp [dynStepFn, args2, hall2, evalDynEqStep, he2]
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.eqStep sId rId mId args1) =
          some (σ1, a1 + 2, .step (.adtCtor sId 0 (some (a1 + 1)) [.adtCtor rId rVarIdx (some a1) [.lit (.str rsn), x1, y1]])) := by
        simp [dynStepFn, args1, hall1, evalDynEqStep, he1]
      have hOut : interpSlice Δ R j' ρT ρK ρR γ1 [] (.data sId []) w' _ _ :=
        (interpSlice_closed_ty_iff rfl rfl rfl).mp
          (rawInterp_eqStep_doneReason heqAdt hkeep'.1 hrVar hidR' hidS rsn hx hy)
      have hshOut := (interpFam Δ R ρT ρK ρR γ1 [] (.data sId [])).shape hOut
      exact stepSimWith_step_pair rfl hs2 (.single rfl hs1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hOut)
    cases hnk : exactInt? nkVal with
    | none =>
      exact hErr .nonInteger
        (by simp [evalDynEqStepCore, args1, hxVal1, hyVal1, hnk])
        (by simp [evalDynEqStepCore, args2, hxVal2, hyVal2, hnk])
    | some nk =>
      by_cases hdom : (nk < 0 || nk > 3) = true
      · exact hErr .domainError
          (by simp [evalDynEqStepCore, args1, hxVal1, hyVal1, hnk, hdom])
          (by simp [evalDynEqStepCore, args2, hxVal2, hyVal2, hnk, hdom])
      · by_cases hneg : (nk != 0 && numIsNeg tolVal) = true
        · exact hErr .negativeTolerance
            (by simp [evalDynEqStepCore, args1, hxVal1, hyVal1, hnk, hdom, hneg])
            (by simp [evalDynEqStepCore, args2, hxVal2, hyVal2, hnk, hdom, hneg])
        · have hrelP := ValShapeSim.purePrimRel (wBase w1).allocBij (wBase w1).locBij
          have hfx := hrelP.isDynFuncVal_eq hshX
          have hfy := hrelP.isDynFuncVal_eq hshY
          have hmx := hrelP.isDynMethVal_eq hshX
          have hmy := hrelP.isDynMethVal_eq hshY
          by_cases hfn : (isDynFuncVal x2 && isDynFuncVal y2) = true
          · have hfn1 : (isDynFuncVal x1 && isDynFuncVal y1) = true := by rwa [hfx, hfy]
            exact hDoneRsn 2 (Or.inr rfl) "Functions cannot be compared for equality"
              (by simp [evalDynEqStepCore, args1, hxVal1, hyVal1, hnk, hdom, hneg, hfn1])
              (by simp [evalDynEqStepCore, args2, hxVal2, hyVal2, hnk, hdom, hneg, hfn])
          · have hfn1 : (isDynFuncVal x1 && isDynFuncVal y1) = false := by
              rw [hfx, hfy]; exact Bool.eq_false_iff.mpr hfn
            by_cases hmt : (isDynMethVal x2 && isDynMethVal y2) = true
            · have hmt1 : (isDynMethVal x1 && isDynMethVal y1) = true := by rwa [hmx, hmy]
              exact hDoneRsn 2 (Or.inr rfl) "Methods cannot be compared for equality"
                (by simp [evalDynEqStepCore, args1, hxVal1, hyVal1, hnk, hdom, hneg, hfn1, hmt1])
                (by simp [evalDynEqStepCore, args2, hxVal2, hyVal2, hnk, hdom, hneg, hfn, hmt])
            · have hmt1 : (isDynMethVal x1 && isDynMethVal y1) = false := by
                rw [hmx, hmy]; exact Bool.eq_false_iff.mpr hmt
              have hCore1 : evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 =
                  (evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1) := rfl
              cases hshX with
              | lit lx =>
                cases hshY with
                | lit ly =>
                  cases lx <;> cases ly
                  · rename_i nx ny
                    cases hleaf : eqStepNumLeaf nk tolVal nx ny with
                    | error err =>
                      exact hErr err
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hleaf])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hleaf])
                    | ok pair =>
                      rcases pair with ⟨ans, rsn⟩
                      cases ans
                      · exact hDoneEq
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hleaf])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hleaf])
                      · exact hDoneRsn 1 (Or.inl rfl) rsn
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hleaf])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hleaf])
                      · exact hDoneRsn 2 (Or.inr rfl) rsn
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hleaf])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hleaf])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · rename_i sx sy
                    by_cases hsEq : (sx == sy) = true
                    · exact hDoneEq
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hsEq])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hsEq])
                    · exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hsEq])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hsEq])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · rename_i bx by_
                    by_cases hbEq : (bx == by_) = true
                    · exact hDoneEq
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hbEq])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hbEq])
                    · exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hbEq])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hbEq])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                  · exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                | _ =>
                  cases lx <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | lam _ _ _ =>
                cases hshY with
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                | lam _ _ _ => simp [isDynFuncVal] at hfn
                | recLam _ _ _ _ => simp [isDynFuncVal] at hfn
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | recLam _ _ _ _ =>
                cases hshY with
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                | lam _ _ _ => simp [isDynFuncVal] at hfn
                | recLam _ _ _ _ => simp [isDynFuncVal] at hfn
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | methVal _ _ =>
                unfold topSlice at hx; rw [rawInterp.eq_def] at hx; cases hx.2.1
              | @refVal lx1 lx2 hlx =>
                cases hshY with
                | @refVal ly1 ly2 hly =>
                  have hbeq := (wBase w1).locBij.beq_eq hlx hly
                  by_cases hlEq : (lx2 == ly2) = true
                  · have hlEq1 : (lx1 == ly1) = true := hbeq.trans hlEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq])
                  · have hlEq1 : (lx1 == ly1) = false := hbeq.trans (Bool.eq_false_iff.mpr hlEq)
                    cases isNow with
                    | false =>
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq])
                    | true =>
                      unfold topSlice at hx hy
                      rw [rawInterp.eq_def] at hx hy
                      rcases hx.2.2.2 with ⟨Rfx, hRfxBnd, hrefX⟩
                      rcases hy.2.2.2 with ⟨Rfy, hRfyBnd, hrefY⟩
                      rcases hrefX.deref hsat with ⟨hsx1, hsx2⟩ | ⟨ax1, ax2, hsx1, hsx2, haxRel⟩
                      · exact hErr .uninitialized
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1, hsx1])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq, hsx2])
                      · rcases hrefY.deref hsat with ⟨hsy1, hsy2⟩ | ⟨ay1, ay2, hsy1, hsy2, hayRel⟩
                        · exact hErr .uninitialized
                            (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1, hsx1, hsy1])
                            (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq, hsx2, hsy2])
                        · refine stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                            (pairs1 := [(ax1, ay1)]) (pairs2 := [(ax2, ay2)]) (trackCycle := true)
                            (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, hnk, hdom, hneg, hlEq1, hsx1, hsy1])
                            (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, hnk, hdom, hneg, hlEq, hsx2, hsy2])
                            (.cons ⟨methOrTop_of_top (hRfxBnd j' (Nat.le_refl j') (trunc1 w1) ax1 ax2 haxRel),
                              methOrTop_of_top (hRfyBnd j' (Nat.le_refl j') (trunc1 w1) ay1 ay2 hayRel)⟩ .nil)
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @arrVal lx1 lx2 hlx =>
                cases hshY with
                | @arrVal ly1 ly2 hly =>
                  have hbeq := (wBase w1).locBij.beq_eq hlx hly
                  by_cases hlEq : (lx2 == ly2) = true
                  · have hlEq1 : (lx1 == ly1) = true := hbeq.trans hlEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1])
                      (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq])
                  · have hlEq1 : (lx1 == ly1) = false := hbeq.trans (Bool.eq_false_iff.mpr hlEq)
                    cases isNow with
                    | false =>
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1])
                        (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq])
                    | true =>
                      unfold topSlice at hx hy
                      rw [rawInterp.eq_def] at hx hy
                      rcases hx.2.2.2 with ⟨Rfx, hRfxBnd, harrX⟩
                      rcases hy.2.2.2 with ⟨Rfy, hRfyBnd, harrY⟩
                      obtain ⟨ex1, ex2, hsx1, hsx2, hexRel⟩ := harrX.getCell hsat
                      obtain ⟨ey1, ey2, hsy1, hsy2, heyRel⟩ := harrY.getCell hsat
                      have hlxEq : ex1.length = ex2.length := hexRel.length_eq
                      have hlyEq : ey1.length = ey2.length := heyRel.length_eq
                      by_cases hlenNe : (ex2.length != ey2.length) = true
                      · have hlenNe1 : (ex1.length != ey1.length) = true := by rwa [hlxEq, hlyEq]
                        exact hDoneRsn 1 (Or.inl rfl) ""
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg, hlEq1, hsx1, hsy1, hlenNe1])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg, hlEq, hsx2, hsy2, hlenNe])
                      · have hlenNe1 : (ex1.length != ey1.length) = false := by
                          rw [hlxEq, hlyEq]; exact Bool.eq_false_iff.mpr hlenNe
                        have hmtX : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) ex1 ex2 :=
                          forall2_imp (fun u1 u2 h => methOrTop_of_top (hRfxBnd j' (Nat.le_refl j') (trunc1 w1) u1 u2 h)) hexRel
                        have hmtY : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) ey1 ey2 :=
                          forall2_imp (fun u1 u2 h => methOrTop_of_top (hRfyBnd j' (Nat.le_refl j') (trunc1 w1) u1 u2 h)) heyRel
                        exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                          (pairs1 := ex1.zip ey1) (pairs2 := ex2.zip ey2) (trackCycle := true)
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, hnk, hdom, hneg, hlEq1, hsx1, hsy1, hlenNe1])
                          (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, hnk, hdom, hneg, hlEq, hsx2, hsy2, hlenNe])
                          (forall2_zip_methOrTop hmtX hmtY)
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynVal, isDynFuncVal, isDynMethVal, args2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @tuple idx1 idx2 ex1 ex2 hidx hshEx =>
                cases hshY with
                | @tuple idy1 idy2 ey1 ey2 hidy hshEy =>
                  have hbeq := (wBase w1).allocBij.beq_eq hidx hidy
                  by_cases hidEq : (idx2 == idy2) = true
                  · have hidEq1 : (idx1 == idy1) = true := hbeq.trans hidEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1])
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq])
                  · have hidEq1 : (idx1 == idy1) = false := hbeq.trans (Bool.eq_false_iff.mpr hidEq)
                    unfold topSlice at hx hy
                    rw [rawInterp.eq_def] at hx hy
                    rcases hx.2.2.2 with ⟨hlxEq, htopEx⟩
                    rcases hy.2.2.2 with ⟨hlyEq, htopEy⟩
                    by_cases hlenNe : (ex2.length != ey2.length) = true
                    · have hlenNe1 : (ex1.length != ey1.length) = true := by rwa [hlxEq, hlyEq]
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hlenNe1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hlenNe])
                    · have hlenNe1 : (ex1.length != ey1.length) = false := by
                        rw [hlxEq, hlyEq]; exact Bool.eq_false_iff.mpr hlenNe
                      have hf2Ex := valShapeSimList_iff_forall2.mp hshEx
                      have hf2Ey := valShapeSimList_iff_forall2.mp hshEy
                      have hmtX : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) ex1 ex2 :=
                        forall2_of_getElem hlxEq (fun i h1 h2 =>
                          ⟨by simpa [wBase_trunc1] using forall2_getElem_lt hf2Ex i h1 h2, htopEx i h1 h2⟩)
                      have hmtY : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) ey1 ey2 :=
                        forall2_of_getElem hlyEq (fun i h1 h2 =>
                          ⟨by simpa [wBase_trunc1] using forall2_getElem_lt hf2Ey i h1 h2, htopEy i h1 h2⟩)
                      exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                        (pairs1 := ex1.zip ey1) (pairs2 := ex2.zip ey2) (trackCycle := false)
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hlenNe1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hlenNe])
                        (forall2_zip_methOrTop hmtX hmtY)
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @record idx1 idx2 fx1 fx2 hidx hshFx =>
                cases hshY with
                | @record idy1 idy2 fy1 fy2 hidy hshFy =>
                  have hbeq := (wBase w1).allocBij.beq_eq hidx hidy
                  by_cases hidEq : (idx2 == idy2) = true
                  · have hidEq1 : (idx1 == idy1) = true := hbeq.trans hidEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1])
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq])
                  · have hidEq1 : (idx1 == idy1) = false := hbeq.trans (Bool.eq_false_iff.mpr hidEq)
                    unfold topSlice at hx hy
                    rw [rawInterp.eq_def] at hx hy
                    rcases hx.2.2.2 with ⟨_, hkeysX, htopFx⟩
                    rcases hy.2.2.2 with ⟨_, hkeysY, htopFy⟩
                    have hsameEq := sameRecordKeySet_congr hkeysX hkeysY
                    by_cases hnotSame : (!sameRecordKeySet fx2 fy2) = true
                    · have hnotSame1 : (!sameRecordKeySet fx1 fy1) = true := by rwa [hsameEq]
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hnotSame1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hnotSame])
                    · have hnotSame1 : (!sameRecordKeySet fx1 fy1) = false := by
                        rw [hsameEq]; exact Bool.eq_false_iff.mpr hnotSame
                      have halign := alignDynRecordChildPairs_rel
                        (by simpa [wBase_trunc1] using hshFy) hkeysY htopFy
                        (by simpa [wBase_trunc1] using hshFx) htopFx
                      cases ha1P : alignDynRecordChildPairs fy1 fx1 <;>
                        cases ha2P : alignDynRecordChildPairs fy2 fx2
                      · exact hDoneRsn 1 (Or.inl rfl) ""
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hnotSame1, ha1P])
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hnotSame, ha2P])
                      · rw [ha1P, ha2P] at halign; exact False.elim halign
                      · rw [ha1P, ha2P] at halign; exact False.elim halign
                      · rename_i ps1 ps2
                        rw [ha1P, ha2P] at halign
                        exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                          (pairs1 := ps1) (pairs2 := ps2) (trackCycle := false)
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hnotSame1, ha1P])
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hnotSame, ha2P])
                          halign
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @rowLit idx1 idx2 fx1 fx2 hidx _ =>
                cases hshY with
                | @rowLit idy1 idy2 fy1 fy2 hidy _ =>
                  have hbeq := (wBase w1).allocBij.beq_eq hidx hidy
                  by_cases hidEq : (idx2 == idy2) = true
                  · have hidEq1 : (idx1 == idy1) = true := hbeq.trans hidEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1])
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq])
                  · have hidEq1 : (idx1 == idy1) = false := hbeq.trans (Bool.eq_false_iff.mpr hidEq)
                    unfold topSlice at hx hy
                    rw [rawInterp.eq_def] at hx hy
                    rcases hx.2.2.2 with ⟨_, hkeysX, htopFx⟩
                    rcases hy.2.2.2 with ⟨_, hkeysY, htopFy⟩
                    have hlxEq : fx1.length = fx2.length := by have := congrArg List.length hkeysX; simpa using this
                    have hlyEq : fy1.length = fy2.length := by have := congrArg List.length hkeysY; simpa using this
                    by_cases hkeysNe : (fx2.map Prod.fst != fy2.map Prod.fst) = true
                    · have hkeysNe1 : (fx1.map Prod.fst != fy1.map Prod.fst) = true := by rwa [hkeysX, hkeysY]
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hkeysNe1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hkeysNe])
                    · have hkeysNe1 : (fx1.map Prod.fst != fy1.map Prod.fst) = false := by
                        rw [hkeysX, hkeysY]; exact Bool.eq_false_iff.mpr hkeysNe
                      have hmtX : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) (fx1.map Prod.snd) (fx2.map Prod.snd) :=
                        forall2_of_getElem (by simp [hlxEq]) (fun i h1 h2 => by
                          simp only [List.length_map] at h1 h2
                          simpa using methOrTop_of_top (htopFx i h1 h2))
                      have hmtY : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) (fy1.map Prod.snd) (fy2.map Prod.snd) :=
                        forall2_of_getElem (by simp [hlyEq]) (fun i h1 h2 => by
                          simp only [List.length_map] at h1 h2
                          simpa using methOrTop_of_top (htopFy i h1 h2))
                      exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                        (pairs1 := (fx1.map Prod.snd).zip (fy1.map Prod.snd))
                        (pairs2 := (fx2.map Prod.snd).zip (fy2.map Prod.snd))
                        (trackCycle := false)
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hkeysNe1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hkeysNe])
                        (forall2_zip_methOrTop hmtX hmtY)
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @tableLit idx1 idx2 colsX rx1 rx2 hidx _ =>
                cases hshY with
                | @tableLit idy1 idy2 colsY ry1 ry2 hidy _ =>
                  have hbeq := (wBase w1).allocBij.beq_eq hidx hidy
                  by_cases hidEq : (idx2 == idy2) = true
                  · have hidEq1 : (idx1 == idy1) = true := hbeq.trans hidEq
                    exact hDoneEq
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1])
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq])
                  · have hidEq1 : (idx1 == idy1) = false := hbeq.trans (Bool.eq_false_iff.mpr hidEq)
                    unfold topSlice at hx hy
                    rw [rawInterp.eq_def] at hx hy
                    rcases hx.2.2.2 with ⟨_, _, hrxLen, hrxCells⟩
                    rcases hy.2.2.2 with ⟨_, _, hryLen, hryCells⟩
                    by_cases hhdrNe : (colsX != colsY || rx2.length != ry2.length) = true
                    · have hhdrNe1 : (colsX != colsY || rx1.length != ry1.length) = true := by rwa [hrxLen, hryLen]
                      exact hDoneRsn 1 (Or.inl rfl) ""
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hhdrNe1])
                        (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hhdrNe])
                    · have hhdrNe1 : (colsX != colsY || rx1.length != ry1.length) = false := by
                        rw [hrxLen, hryLen]; exact Bool.eq_false_iff.mpr hhdrNe
                      have hflat := flattenDynTableChildPairs_rel hrxLen hryLen
                        (fun r h1 h2 => ⟨(hrxCells r h1 h2).1.trans (hrxCells r h1 h2).2.1.symm, (hrxCells r h1 h2).2.2⟩)
                        (fun r h1 h2 => ⟨(hryCells r h1 h2).1.trans (hryCells r h1 h2).2.1.symm, (hryCells r h1 h2).2.2⟩)
                      cases hf1P : flattenDynTableChildPairs rx1 ry1 <;>
                        cases hf2P : flattenDynTableChildPairs rx2 ry2
                      · exact hDoneRsn 1 (Or.inl rfl) ""
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hhdrNe1, hf1P])
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hhdrNe, hf2P])
                      · rw [hf1P, hf2P] at hflat; exact False.elim hflat
                      · rw [hf1P, hf2P] at hflat; exact False.elim hflat
                      · rename_i ps1 ps2
                        rw [hf1P, hf2P] at hflat
                        exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                          (pairs1 := ps1) (pairs2 := ps2) (trackCycle := false)
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal1, hyVal1, hnk, hdom, hneg, hidEq1, hhdrNe1, hf1P])
                          (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, hxVal2, hyVal2, hnk, hdom, hneg, hidEq, hhdrNe, hf2P])
                          hflat
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
              | @adtCtor ax cx idx1 idx2 argsx1 argsx2 hidx hshAx =>
                cases hshY with
                | @adtCtor ay cy idy1 idy2 argsy1 argsy2 hidy hshAy =>
                  by_cases haNe : (ax != ay) = true
                  · exact hDoneRsn 1 (Or.inl rfl) ""
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg, haNe])
                      (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg, haNe])
                  · have haEq : ax = ay := by
                      cases hb : (ax == ay)
                      · simp [bne, hb] at haNe
                      · exact LawfulBEq.eq_of_beq hb
                    subst haEq
                    have hbeq := (wBase w1).allocBij.beq_eq hidx hidy
                    let isSing1 := ((Δ[ax]?.bind (fun d => d.variants[cx]?)).map (·.isSingleton)) == some true
                    by_cases hfast : (cx == cy && (isSing1 || idx2 == idy2)) = true
                    · have hfast1 : (cx == cy && (isSing1 || idx1 == idy1)) = true := by rwa [hbeq]
                      dsimp only [isSing1] at hfast hfast1
                      exact hDoneEq
                        (by dsimp only [args1]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal1 hyVal1 hnk hdom hneg]; dsimp only; simp only [hfast1, ↓reduceIte])
                        (by dsimp only [args2]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal2 hyVal2 hnk hdom hneg]; dsimp only; simp only [hfast, ↓reduceIte])
                    · have hfast1 : (cx == cy && (isSing1 || idx1 == idy1)) = false := by
                        rw [hbeq]; exact Bool.eq_false_iff.mpr hfast
                      have hfast2 : (cx == cy && (isSing1 || idx2 == idy2)) = false :=
                        Bool.eq_false_iff.mpr hfast
                      dsimp only [isSing1] at hfast1 hfast2
                      have hxTop0 := hx; have hyTop0 := hy
                      unfold topSlice at hxTop0 hyTop0
                      rw [rawInterp.eq_def] at hxTop0 hyTop0
                      rcases hxTop0.2.2.2 with ⟨_, _, adtX, vdeclX, RsX, hadtX, hvarX, hRsXLen, hlx1, hlx2, hRsXBnd, hFieldsX⟩
                      rcases hyTop0.2.2.2 with ⟨_, _, adtY, vdeclY, RsY, hadtY, hvarY, hRsYLen, hly1, hly2, hRsYBnd, hFieldsY⟩
                      rw [hadtX] at hadtY; injection hadtY with hAdtEq; subst hAdtEq
                      have hFallthrough :
                          (evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 =
                            if cx != cy || argsx1.length != argsy1.length then
                              some (.ok (σ1, a1 + 2, .adtCtor sId 0 (some (a1 + 1))
                                [.adtCtor rId 1 (some a1) [.lit (.str ""),
                                  .adtCtor ax cx (some idx1) argsx1, .adtCtor ax cy (some idy1) argsy1]]))
                            else
                              some (let (postUnk, lefts, rights) := sanitizeDynChildPairs (argsx1.zip argsy1)
                                    .ok (σ1 ++ [.arrCell lefts, .arrCell rights], a1 + 1,
                                      .adtCtor sId 1 (some a1) [.lit (.bool false), .lit (.str postUnk),
                                        .arrVal σ1.length, .arrVal (σ1.length + 1)]))) →
                          (evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId args2 =
                            if cx != cy || argsx2.length != argsy2.length then
                              some (.ok (σ2, a2 + 2, .adtCtor sId 0 (some (a2 + 1))
                                [.adtCtor rId 1 (some a2) [.lit (.str ""),
                                  .adtCtor ax cx (some idx2) argsx2, .adtCtor ax cy (some idy2) argsy2]]))
                            else
                              some (let (postUnk, lefts, rights) := sanitizeDynChildPairs (argsx2.zip argsy2)
                                    .ok (σ2 ++ [.arrCell lefts, .arrCell rights], a2 + 1,
                                      .adtCtor sId 1 (some a2) [.lit (.bool false), .lit (.str postUnk),
                                        .arrVal σ2.length, .arrVal (σ2.length + 1)]))) →
                          stepSimWith (fun m wm => topSlice Δ R m wm) Δ (j' + 1) w1
                            (fun m wm u1 u2 => interpSlice Δ R m ρT ρK ρR γ1 [] (.data sId []) wm u1 u2)
                            σ1 σ2 a1 a2 (.eqStep sId rId mId args1) (.eqStep sId rId mId args2) := by
                        intro hft1 hft2
                        have hlxEq : argsx1.length = argsx2.length := hlx1.trans hlx2.symm
                        have hlyEq : argsy1.length = argsy2.length := hly1.trans hly2.symm
                        by_cases hmis : (cx != cy || argsx2.length != argsy2.length) = true
                        · have hmis1 : (cx != cy || argsx1.length != argsy1.length) = true := by rwa [hlxEq, hlyEq]
                          simp only [hmis1, ↓reduceIte] at hft1
                          simp only [hmis, ↓reduceIte] at hft2
                          exact hDoneRsn 1 (Or.inl rfl) "" hft1 hft2
                        · have hmis1 : (cx != cy || argsx1.length != argsy1.length) = false := by
                            rw [hlxEq, hlyEq]; exact Bool.eq_false_iff.mpr hmis
                          simp only [hmis1, Bool.false_eq_true, ↓reduceIte] at hft1
                          simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hft2
                          have hmtX : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) argsx1 argsx2 := by
                            refine forall2_of_getElem hlxEq (fun i h1 h2 => methOrTop_of_top ?_)
                            have hfX : i < vdeclX.fields.length := hlx1 ▸ h1
                            have hvwfX := checkVariantWf_of_getElem hwfΔ hadtX hvarX
                            simp only [checkVariantWf, Bool.and_eq_true] at hvwfX
                            have hfldX := List.all_eq_true.mp hvwfX.2 _ (List.getElem_mem hfX)
                            simp only [Bool.and_eq_true] at hfldX
                            exact noSurfaceMeth_semTop (ρT := RsX) (ρK := []) (ρR := []) (γ1 := []) (α1 := [])
                              hfldX.1.2 (fun F hF => hRsXBnd F hF) (hFieldsX i hfX h1 h2)
                          have hmtY : List.Forall₂ (MethOrTop Δ R j' (trunc1 w1)) argsy1 argsy2 := by
                            refine forall2_of_getElem hlyEq (fun i h1 h2 => methOrTop_of_top ?_)
                            have hfY : i < vdeclY.fields.length := hly1 ▸ h1
                            have hvwfY := checkVariantWf_of_getElem hwfΔ hadtX hvarY
                            simp only [checkVariantWf, Bool.and_eq_true] at hvwfY
                            have hfldY := List.all_eq_true.mp hvwfY.2 _ (List.getElem_mem hfY)
                            simp only [Bool.and_eq_true] at hfldY
                            exact noSurfaceMeth_semTop (ρT := RsY) (ρK := []) (ρR := []) (γ1 := []) (α1 := [])
                              hfldY.1.2 (fun F hF => hRsYBnd F hF) (hFieldsY i hfY h1 h2)
                          exact stepSim_eqStep_mkChildren heqAdt hvs1Val hvs2Val hsat ha1 ha2
                            hft1 hft2 (forall2_zip_methOrTop hmtX hmtY)
                      cases hhk : adtX.equalsHook with
                      | none =>
                        exact hFallthrough
                          (by dsimp only [args1]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal1 hyVal1 hnk hdom hneg]; dsimp only; simp only [hfast1, Bool.false_eq_true, ↓reduceIte]; simp only [hadtX, hhk])
                          (by dsimp only [args2]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal2 hyVal2 hnk hdom hneg]; dsimp only; simp only [hfast2, Bool.false_eq_true, ↓reduceIte]; simp only [hadtX, hhk])
                      | some hk =>
                        have hdSomeEq : ((wBase w1).defs1[hk.defIdx]?).isSome = ((wBase w1).defs2[hk.defIdx]?).isSome := by
                          by_cases hlt : hk.defIdx < (wBase w1).defs1.length
                          · have hlt2 : hk.defIdx < (wBase w1).defs2.length := hdefsW1.1 ▸ hlt
                            simp [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
                          · have hge1 : (wBase w1).defs1.length ≤ hk.defIdx := Nat.le_of_not_lt hlt
                            have hge2 : (wBase w1).defs2.length ≤ hk.defIdx := hdefsW1.1 ▸ hge1
                            simp [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
                        by_cases hhkCond : (hk.eqResAdtId == rId && hk.eqModeAdtId == mId && ((wBase w1).defs2[hk.defIdx]?).isSome) = true
                        · have hhkCond1 : (hk.eqResAdtId == rId && hk.eqModeAdtId == mId && ((wBase w1).defs1[hk.defIdx]?).isSome) = true := by
                            rwa [hdSomeEq]
                          have hhkUnp := hhkCond1
                          simp only [Bool.and_eq_true] at hhkUnp
                          obtain ⟨w', hkeep', hsat', _, _, hidS⟩ :=
                            stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
                          have hClosed := rawInterp_eqStep_hook hwfΔ heqAdt hkeep' hidS hadtX hhk
                            (LawfulBEq.eq_of_beq hhkUnp.1.1) (LawfulBEq.eq_of_beq hhkUnp.1.2)
                            hvarX hvarY hRsXLen hRsYLen hlx1 hlx2 hly1 hly2
                            (.adtCtor ax cx hidx hshAx) (.adtCtor ax cy hidy hshAy)
                            hRsXBnd hRsYBnd hFieldsX hFieldsY hhkUnp.2
                          have hOut : interpSlice Δ R j' ρT ρK ρR γ1 [] (.data sId []) w' _ _ :=
                            (interpSlice_closed_ty_iff rfl rfl rfl).mp hClosed
                          have hev2 : evalDynEqStepCore Δ (wBase w1).defs2 σ2 a2 sId rId mId args2 =
                              some (.ok (σ2, a2 + 1, .adtCtor sId 2 (some a2)
                                [.lam 2 (.app (.gvar hk.defIdx)
                                  [dynRename Δ (· + 2) (.adtCtor ax cx (some idx2) argsx2),
                                   dynRename Δ (· + 2) (.adtCtor ax cy (some idy2) argsy2), .bvar 0, .bvar 1])])) := by
                            dsimp only [args2]
                            rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal2 hyVal2 hnk hdom hneg]
                            dsimp only
                            simp only [hfast2, Bool.false_eq_true, ↓reduceIte]
                            simp only [hadtX, hhk, hhkCond, ↓reduceIte]
                          have hev1 : evalDynEqStepCore Δ (wBase w1).defs1 σ1 a1 sId rId mId args1 =
                              some (.ok (σ1, a1 + 1, .adtCtor sId 2 (some a1)
                                [.lam 2 (.app (.gvar hk.defIdx)
                                  [dynRename Δ (· + 2) (.adtCtor ax cx (some idx1) argsx1),
                                   dynRename Δ (· + 2) (.adtCtor ax cy (some idy1) argsy1), .bvar 0, .bvar 1])])) := by
                            dsimp only [args1]
                            rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal1 hyVal1 hnk hdom hneg]
                            dsimp only
                            simp only [hfast1, Bool.false_eq_true, ↓reduceIte]
                            simp only [hadtX, hhk, hhkCond1, ↓reduceIte]
                          have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.eqStep sId rId mId args2) =
                              some (σ2, a2 + 1, .step (.adtCtor sId 2 (some a2)
                                [.lam 2 (.app (.gvar hk.defIdx)
                                  [dynRename Δ (· + 2) (.adtCtor ax cx (some idx2) argsx2),
                                   dynRename Δ (· + 2) (.adtCtor ax cy (some idy2) argsy2), .bvar 0, .bvar 1])])) := by
                            simp [dynStepFn, hall2, evalDynEqStep, hev2]
                          have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.eqStep sId rId mId args1) =
                              some (σ1, a1 + 1, .step (.adtCtor sId 2 (some a1)
                                [.lam 2 (.app (.gvar hk.defIdx)
                                  [dynRename Δ (· + 2) (.adtCtor ax cx (some idx1) argsx1),
                                   dynRename Δ (· + 2) (.adtCtor ax cy (some idy1) argsy1), .bvar 0, .bvar 1])])) := by
                            simp [dynStepFn, hall1, evalDynEqStep, hev1]
                          have hshOut := (interpFam Δ R ρT ρK ρR γ1 [] (.data sId [])).shape hOut
                          exact stepSimWith_step_pair rfl hs2 (.single rfl hs1) hkeep' hsat' (by omega) (by omega)
                            (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hOut)
                        · have hhkCond1 : (hk.eqResAdtId == rId && hk.eqModeAdtId == mId && ((wBase w1).defs1[hk.defIdx]?).isSome) = false := by
                            rw [hdSomeEq]; exact Bool.eq_false_iff.mpr hhkCond
                          have hhkCond2 : (hk.eqResAdtId == rId && hk.eqModeAdtId == mId && ((wBase w1).defs2[hk.defIdx]?).isSome) = false :=
                            Bool.eq_false_iff.mpr hhkCond
                          exact hFallthrough
                            (by dsimp only [args1]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal1 hyVal1 hnk hdom hneg]; dsimp only; simp only [hfast1, Bool.false_eq_true, ↓reduceIte]; simp only [hadtX, hhk, hhkCond1, Bool.false_eq_true, ↓reduceIte])
                            (by dsimp only [args2]; rw [evalDynEqStepCore_adtCtor_same _ _ _ _ _ _ _ hxVal2 hyVal2 hnk hdom hneg]; dsimp only; simp only [hfast2, Bool.false_eq_true, ↓reduceIte]; simp only [hadtX, hhk, hhkCond2, Bool.false_eq_true, ↓reduceIte])
                | lit ly =>
                  cases ly <;> exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])
                | _ =>
                  exact hDoneRsn 1 (Or.inl rfl) ""
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args1, hxVal1, hyVal1, hnk, hdom, hneg])
                    (by simp [evalDynEqStepCore, isDynFuncVal, isDynMethVal, args2, hxVal2, hyVal2, hnk, hdom, hneg])

end StaticPyretVerify
