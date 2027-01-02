import StaticPyretVerify.VerifiedElisionCast

namespace StaticPyretVerify

open StaticPyret

theorem BoundedByTopUpTo.mono_le {Δ : Adts} {R : Refines} {j k : Nat} (hj : j ≤ k)
    {Rf : SemTypeFam} (h : BoundedByTopUpTo Δ R k Rf) :
    BoundedByTopUpTo Δ R j Rf :=
  fun m hm => h m (Nat.le_trans hm hj)

theorem WfSemSchemaUpTo.mono_le {Δ : Adts} {R : Refines} {j k : Nat} (hj : j ≤ k)
    {rs : SemSchema} (h : WfSemSchemaUpTo Δ R k rs) :
    WfSemSchemaUpTo Δ R j rs :=
  ⟨h.1, h.2.1,
    fun p hp => (h.2.2.1 p hp).mono_le hj,
    fun Rt hrt => (h.2.2.2 Rt hrt).mono_le hj⟩

theorem isDynValList_of_forall :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → isDynValList vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp [isDynValList, h v List.mem_cons_self,
      isDynValList_of_forall (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem isDynVal_of_isDynValList :
    ∀ {vs : List DynExpr}, isDynValList vs = true → ∀ v ∈ vs, isDynVal v = true
  | [], _, _, hm => nomatch hm
  | _ :: _, h, _, hm => by
    simp only [isDynValList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact isDynVal_of_isDynValList h.2 _ htl

theorem isDynValFields_of_forall :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) → isDynValFields vfs = true
  | [], _ => rfl
  | (k, v) :: vfs, h => by
    simp [isDynValFields, h (k, v) List.mem_cons_self,
      isDynValFields_of_forall (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem isDynVal_of_isDynValFields :
    ∀ {vfs : List (PString × DynExpr)}, isDynValFields vfs = true → ∀ p ∈ vfs, isDynVal p.2 = true
  | [], _, _, hm => nomatch hm
  | (_, _) :: _, h, _, hm => by
    simp only [isDynValFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact isDynVal_of_isDynValFields h.2 _ htl

theorem isDynVal_of_lookupDynFieldExpr :
    ∀ {vfs : List (PString × DynExpr)} {col : PString} {fv : DynExpr},
      isDynValFields vfs = true →
      lookupDynFieldExpr vfs col = some fv →
      isDynVal fv = true
  | [], _, _, _, hlk => by cases hlk
  | (k, _) :: rest, col, fv, hvfs, hlk => by
    simp only [isDynValFields, Bool.and_eq_true] at hvfs
    dsimp only [lookupDynFieldExpr] at hlk
    by_cases heq : (k == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact hvfs.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact isDynVal_of_lookupDynFieldExpr hvfs.2 hlk

theorem valShapeSimList_of_getElem {abij lbij : PartialBij} :
    ∀ {xs ys : List DynExpr},
      xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        ValShapeSim abij lbij (xs[i]'h1) (ys[i]'h2)) →
      ValShapeSimList abij lbij xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | _ :: rest1, _ :: rest2, hlen, hv =>
    .cons (hv 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (valShapeSimList_of_getElem (Nat.succ.inj hlen)
        (fun i h1 h2 => hv (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

theorem valShapeSimFields_of_idx {abij lbij : PartialBij} :
    ∀ {xs ys : List (PString × DynExpr)},
      xs.map Prod.fst = ys.map Prod.fst →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        ValShapeSim abij lbij (xs[i]'h1).2 (ys[i]'h2).2) →
      ValShapeSimFields abij lbij xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by cases h
  | (k1, _) :: _, (k2, _) :: _, hkeys, hv => by
    injection hkeys with hk hr
    subst hk
    exact .cons k1 (hv 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (valShapeSimFields_of_idx hr
        (fun i h1 h2 => hv (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

theorem distinctStrings_append_disjoint_pstr :
    ∀ {xs ys : List PString},
      distinctStrings xs = true →
      distinctStrings ys = true →
      (∀ x ∈ xs, ys.contains x = false) →
      distinctStrings (xs ++ ys) = true
  | [], _, _, hy, _ => hy
  | x :: rest, ys, hx, hy, hdisj => by
    simp only [List.cons_append, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    refine ⟨?_, distinctStrings_append_disjoint_pstr hx.2 hy (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))⟩
    rw [List.contains_append, hx.1, hdisj x List.mem_cons_self]
    rfl

private theorem map_fst_evalColKey_pairs {α β : Type} (f : ColKey → α) (g : Ty → β) :
    ∀ (es : List (ColKey × Ty)),
      (es.map (fun (ck, t) => (f ck, g t))).map Prod.fst = (es.map Prod.fst).map f
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (map_fst_evalColKey_pairs f g rest)

private theorem map_fst_pair_keep {α β γ : Type} (g : β → γ) :
    ∀ (fs : List (α × β)),
      (fs.map (fun (nm, ft) => (nm, g ft))).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (map_fst_pair_keep g rest)

private theorem lookupSemKey_isSome_of_mem {col : PString} :
    ∀ {entries : List (PString × SemTypeFam)} {v : SemTypeFam},
      (col, v) ∈ entries → (lookupSemKey entries col).isSome = true
  | [], _, hm => nomatch hm
  | (qk, _) :: rest, _, hm => by
    dsimp only [lookupSemKey]
    by_cases hq : (qk == col) = true
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with heqQ | htlQ
      · injection heqQ with hkEq _; subst hkEq; simp at hq
      · exact lookupSemKey_isSome_of_mem htlQ

theorem evalSemSchema_wf {Δ : Adts} {R : Refines} {k : Nat}
    {ΓK ΓR : List (List ColKey)}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {sch : Schema}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hsep : SepSchema ΓK ΓR sch = true)
    (hordF : sch.ordered = false) :
    WfSemSchemaUpTo Δ R k (evalSemSchema Δ R ρT ρK ρR γ1 α1 sch) := by
  cases sch with
  | mk es tl ord =>
    dsimp only [Schema.ordered] at hordF
    subst hordF
    simp only [SepSchema, Bool.and_eq_true] at hsep
    have hpw := hsep.1.1.1.1
    have hnmEs := hsep.1.1.1.2
    let esSem := es.map (fun (ck, t) => (evalColKey ρK ck, interpFam Δ R ρT ρK ρR γ1 α1 t))
    have hfstEs : esSem.map Prod.fst = (es.map Prod.fst).map (evalColKey ρK) :=
      map_fst_evalColKey_pairs (evalColKey ρK) (interpFam Δ R ρT ρK ρR γ1 α1) es
    have hdistEs : distinctStrings (esSem.map Prod.fst) = true := by
      rw [hfstEs]; exact henv.pairwise_distinctStrings hpw
    have hbndEs : ∀ p ∈ esSem, BoundedByTopUpTo Δ R k p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨ck, ft⟩, hm, rfl⟩
      exact noSurfaceMeth_bounded (noSurfaceMeth_of_mem_keyFields hnmEs hm) hT
    cases tl with
    | closed =>
      exact ⟨rfl, hdistEs, hbndEs, fun _ h => nomatch h⟩
    | slush ut =>
      simp only [SepRowTail, Bool.and_eq_true] at hsep
      refine ⟨rfl, hdistEs, hbndEs, fun Rt hrt => ?_⟩
      dsimp only [evalSemSchema] at hrt
      injection hrt with hEq
      subst hEq
      exact noSurfaceMeth_bounded hsep.1.2.2 hT
    | rvar r =>
      simp only [Bool.and_eq_true] at hsep
      dsimp only [evalSemSchema]
      cases hr : ρR[r]? with
      | none => exact ⟨rfl, hdistEs, hbndEs, fun _ h => nomatch h⟩
      | some rs =>
        have hrsWf := hR_env rs (List.mem_of_getElem? hr)
        have hdisj : ∀ x ∈ esSem.map Prod.fst, (rs.entries.map Prod.fst).contains x = false := by
          intro x hx
          rw [hfstEs] at hx
          rcases List.mem_map.mp hx with ⟨ck, hck, rfl⟩
          rcases List.mem_map.mp hck with ⟨⟨ck0, ft0⟩, hm0, rfl⟩
          have hap := List.all_eq_true.mp hsep.2.2 (ck0, ft0) hm0
          have hsemAp := henv.rowApart_sem hap
          simp only [List.getD, hr, Option.getD] at hsemAp
          obtain ⟨hlkNone, _⟩ := semKeyApart_lookupSemKey_none hsemAp
          cases hc : (rs.entries.map Prod.fst).contains (evalColKey ρK ck0) with
          | false => rfl
          | true =>
            rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨⟨ek, ev⟩, hmemR, hek⟩
            dsimp only at hek; subst hek
            have his : (lookupSemKey rs.entries (evalColKey ρK ck0)).isSome = true :=
              lookupSemKey_isSome_of_mem hmemR
            rw [hlkNone] at his; cases his
        refine ⟨rfl, ?_, ?_, hrsWf.2.2.2⟩
        · rw [List.map_append]
          exact distinctStrings_append_disjoint_pstr hdistEs hrsWf.2.1 hdisj
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hbndEs p h1
          · exact hrsWf.2.2.1 p h2

private theorem rawEnvEqUpTo_of_getD {k : Nat} (xs ys : List RawFam)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → RawFamEqUpTo k (xs.getD i botRawFam) (ys.getD i botRawFam)) :
    RawEnvEqUpTo k xs ys := by
  intro i
  by_cases hi : i < xs.length
  · exact hget i hi
  · have hx : xs.getD i botRawFam = botRawFam := by
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    have hy : ys.getD i botRawFam = botRawFam := by
      simp [List.getD, List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)]
    rw [hx, hy]
    exact RawFamEqUpTo.refl k botRawFam

private theorem list_take_pad_botRawFam (ρ : List RawFam) (nt : Nat) :
    ∃ ρ' : List RawFam,
      ρ'.length = nt ∧
      ∀ i, ρ'.getD i botRawFam = if i < nt then ρ.getD i botRawFam else botRawFam := by
  refine ⟨(List.range nt).map (fun i => ρ.getD i botRawFam), by simp, fun i => ?_⟩
  by_cases hi : i < nt
  · simp [List.getD, hi]
  · simp [List.getD, hi]

theorem rawInterp_freeFrom_env_iff {Δ : Adts} {R : Refines} {k nt : Nat}
    {ρT1 ρT2 : List RawFam} {ρK1 ρK2 : List PString} {ρR1 ρR2 : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hf : freeFrom nt 0 0 t = true)
    (hT : ∀ i, i < nt →
      RawFamEqUpTo k (ρT1.getD i botRawFam) (ρT2.getD i botRawFam)) :
    rawInterp Δ R k ρT1 ρK1 ρR1 γ1 α1 t w v1 v2 ↔
      rawInterp Δ R k ρT2 ρK2 ρR2 γ1 α1 t w v1 v2 := by
  let σT : Nat → Ty := fun i => if i < nt then .tvar i else .bot
  let σK : Nat → ColKey := fun _ => .lit ""
  let σR : Nat → Schema := fun _ => .mk [] .closed false
  have heq : substAll σT σK σR t = t := by
    have h1 := substAll_eq_of_freeFrom (σT1 := σT) (σT2 := Ty.tvar)
      (σK1 := σK) (σK2 := ColKey.kvar) (σR1 := σR) (σR2 := idRowSubst) hf
      (fun i hi => by simp [σT, hi])
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rwa [substAll_id] at h1
  obtain ⟨ρ1', hlen1, hget1⟩ := list_take_pad_botRawFam ρT1 nt
  obtain ⟨ρ2', hlen2, hget2⟩ := list_take_pad_botRawFam ρT2 nt
  have hsub1 : rawInterp Δ R k ρT1 ρK1 ρR1 γ1 α1 (substAll σT σK σR t) w v1 v2 ↔
      rawInterp Δ R k ρ1' [] [] γ1 α1 t w v1 v2 := by
    refine rawInterp_substAll_iff k t hord (fun _ i m _ wm x1 x2 => ?_)
      (fun _ => rfl)
      (fun _ _ => by
        dsimp only [σR, evalRawSchema, evalRawKeyFields, List.getD]
        simp only [List.getElem?_nil, Option.getD]
        exact RawSchemaEqUpTo.refl k _)
    rw [hget1 i]
    by_cases hi : i < nt
    · simp only [σT, hi, ↓reduceIte, rawInterp_tvar]
    · simp only [σT, hi, ↓reduceIte, rawInterp_bot]; exact Iff.rfl
  have hsub2 : rawInterp Δ R k ρT2 ρK2 ρR2 γ1 α1 (substAll σT σK σR t) w v1 v2 ↔
      rawInterp Δ R k ρ2' [] [] γ1 α1 t w v1 v2 := by
    refine rawInterp_substAll_iff k t hord (fun _ i m _ wm x1 x2 => ?_)
      (fun _ => rfl)
      (fun _ _ => by
        dsimp only [σR, evalRawSchema, evalRawKeyFields, List.getD]
        simp only [List.getElem?_nil, Option.getD]
        exact RawSchemaEqUpTo.refl k _)
    rw [hget2 i]
    by_cases hi : i < nt
    · simp only [σT, hi, ↓reduceIte, rawInterp_tvar]
    · simp only [σT, hi, ↓reduceIte, rawInterp_bot]; exact Iff.rfl
  rw [heq] at hsub1 hsub2
  have hEnvEq : RawEnvEqUpTo k ρ1' ρ2' := by
    refine rawEnvEqUpTo_of_getD ρ1' ρ2' (hlen1.trans hlen2.symm) (fun i hi => ?_)
    have hint : i < nt := hlen1 ▸ hi
    rw [hget1 i, hget2 i]
    simp only [hint, ↓reduceIte]
    exact hT i hint
  exact hsub1.trans ((rawInterp_congr_env hEnvEq (RawRowEnvEqUpTo.refl k [])).trans hsub2.symm)

theorem interpSlice_closed_ty_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hf : freeFrom 0 0 0 t = true)
    (hnl : noLocalValIdx t = true) :
    interpSlice Δ R k [] [] [] [] [] t w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 [] t w v1 v2 := by
  dsimp only [interpSlice, interpFam]
  exact (rawInterp_gamma_indep k [] γ1 t hnl).trans
    (rawInterp_freeFrom_env_iff hord hf (fun _ hi => absurd hi (Nat.not_lt_zero _)))

private theorem noOrderedRvar_substTy0 {argTy b : Ty}
    (harg : noOrderedRvar argTy = true) (hb : noOrderedRvar b = true) :
    noOrderedRvar (substTy0 argTy b) = true := by
  refine noOrderedRvar_substAll (fun i => ?_) (fun _ => rfl) b hb
  cases i with
  | zero => exact harg
  | succ _ => rfl

private theorem noOrderedRvar_substKey0 (ck : ColKey) {b : Ty}
    (hb : noOrderedRvar b = true) :
    noOrderedRvar (substKey0 ck b) = true :=
  noOrderedRvar_substAll (fun _ => rfl) (fun _ => rfl) b hb

private theorem noOrderedRvar_substRow0 {sch : Schema} {b : Ty}
    (hsch : noOrderedRvarSchema sch = true)
    (hordF : sch.ordered = false)
    (hb : noOrderedRvar b = true) :
    noOrderedRvar (substRow0 sch b) = true := by
  refine noOrderedRvar_substAll (fun _ => rfl) (fun r => ?_) b hb
  cases r with
  | zero =>
    cases sch with
    | mk es tl ord =>
      dsimp only [Schema.ordered] at hordF
      subst hordF
      exact hsch
  | succ _ => rfl

theorem interpSlice_applyPolyArgs {Δ : Adts} {R : Refines} {D : Defs}
    {tvars valDepth : Nat} {allowUnres : Bool}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {v1 v2 : DynExpr}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) :
    ∀ {pArgs : List PolyArg} {u res : Ty},
      noOrderedRvar u = true →
      WfRefinePolyArgs R D valDepth [] allowUnres pArgs = true →
      applyPolyArgs Δ tvars ΓK ΓR pArgs u = some res →
      interpSlice Δ R k ρT ρK ρR γ1 [] u w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 [] res w v1 v2
  | [], _, _, _, _, happ, hu => by
    injection happ with hEq; subst hEq; exact hu
  | .ty argTy :: rest, u, _, hord, href, happ, hu => by
    cases u <;> simp only [applyPolyArgs] at happ <;> try cases happ
    rename_i b
    split at happ
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [WfRefinePolyArgs, Bool.and_eq_true] at href
      dsimp only [noOrderedRvar] at hord
      dsimp only [interpSlice, interpFam] at hu
      rw [rawInterp_forall] at hu
      have hbnd := noSurfaceMeth_bounded (ρK := ρK) (ρR := ρR) (γ1 := γ1) (α1 := []) hc.2 hT
      have hinst : interpSlice Δ R k (interpFam Δ R ρT ρK ρR γ1 [] argTy :: ρT) ρK ρR γ1 [] b w v1 v2 :=
        hu.2 (interpFam Δ R ρT ρK ρR γ1 [] argTy) hbnd
      have hnf : noFreeArrowParam 0 argTy = true := wfRefineTy_noFreeArrowParam argTy href.1
      have hsub : interpSlice Δ R k ρT ρK ρR γ1 [] (substTy0 argTy b) w v1 v2 :=
        (interpSlice_substTy0_iff hord hnf).mpr hinst
      have hord' := noOrderedRvar_substTy0 (wfTy_noOrderedRvar hc.1) hord
      exact interpSlice_applyPolyArgs henv hT hR_env hord' href.2 happ hsub
    · cases happ
  | .key ck :: rest, u, _, hord, href, happ, hu => by
    cases u <;> simp only [applyPolyArgs] at happ <;> try cases happ
    rename_i avoid b
    split at happ
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [WfRefinePolyArgs] at href
      dsimp only [noOrderedRvar] at hord
      dsimp only [interpSlice, interpFam] at hu
      rw [rawInterp_forallKey] at hu
      have hapSem : (evalColKeyList ρK avoid).all (fun ak => evalColKey ρK ck != ak) = true := by
        rw [List.all_eq_true]
        intro ak hak
        rcases List.mem_map.mp hak with ⟨ck0, hmem0, rfl⟩
        exact bne_iff_ne.mpr (henv.keyApart_ne (List.all_eq_true.mp hc.2 ck0 hmem0))
      have hinst : interpSlice Δ R k ρT (evalColKey ρK ck :: ρK) ρR γ1 [] b w v1 v2 :=
        hu.2 (evalColKey ρK ck) hapSem
      have hsub : interpSlice Δ R k ρT ρK ρR γ1 [] (substKey0 ck b) w v1 v2 :=
        (interpSlice_substKey0_iff hord).mpr hinst
      exact interpSlice_applyPolyArgs henv hT hR_env (noOrderedRvar_substKey0 ck hord) href happ hsub
    · cases happ
  | .row sch :: rest, u, _, hord, href, happ, hu => by
    cases u <;> simp only [applyPolyArgs] at happ <;> try cases happ
    rename_i avoid b
    split at happ
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [WfRefinePolyArgs, Bool.and_eq_true] at href
      dsimp only [noOrderedRvar] at hord
      dsimp only [interpSlice, interpFam] at hu
      rw [rawInterp_forallRow] at hu
      have hordF : sch.ordered = false := by
        have h0 := hc.1.2; cases hso : sch.ordered <;> simp [hso] at h0 ⊢
      have hwithEq : sch.withOrdered false = sch := by
        cases sch with | mk es tl ord => dsimp only [Schema.ordered] at hordF; subst hordF; rfl
      have hsepSch := wfSchema_to_sepSchema hc.1.1
      let rs := evalSemSchema Δ R ρT ρK ρR γ1 [] (sch.withOrdered false)
      have hrsWf : WfSemSchemaUpTo Δ R k rs := by
        dsimp only [rs]; rw [hwithEq]
        exact evalSemSchema_wf henv hT hR_env hsepSch hordF
      have hapSem : (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true := by
        rw [List.all_eq_true]
        intro ak hak
        rcases List.mem_map.mp hak with ⟨ck0, hmem0, rfl⟩
        dsimp only [rs]; rw [hwithEq]
        exact henv.keyApartFromSchema_sem Δ R ρT γ1 [] (List.all_eq_true.mp hc.2 ck0 hmem0)
      have hinst : interpSlice Δ R k ρT ρK (rs :: ρR) γ1 [] b w v1 v2 :=
        hu.2 rs hrsWf.1 hrsWf.2.1 hapSem hrsWf.2.2.1 hrsWf.2.2.2
      have hnfSch : noFreeArrowParamSchema 0 sch = true := wfRefineSchema_noFreeArrowParam sch href.1
      have hsub : interpSlice Δ R k ρT ρK ρR γ1 [] (substRow0 sch b) w v1 v2 :=
        (interpSlice_substRow0_iff hord hnfSch).mpr hinst
      have hord' := noOrderedRvar_substRow0 (sepSchema_noOrderedRvar sch hsepSch) hordF hord
      exact interpSlice_applyPolyArgs henv hT hR_env hord' href.2 happ hsub
    · cases happ

theorem interpSlice_adtField_substTyList_iff {Δ : Adts} {R : Refines}
    {m : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {tyArgs : List Ty} {ft : Ty}
    {wm : World m} {u1 u2 : DynExpr}
    (hwfFt : WfTy Δ tyArgs.length [] [] ft = true)
    (hnlFt : noLocalValIdx ft = true)
    (hnfArgs : ∀ u ∈ tyArgs, noFreeArrowParam 0 u = true) :
    interpSlice Δ R m ρT ρK ρR γ1 [] (substTyList tyArgs ft) wm u1 u2 ↔
      rawInterp Δ R m ((tyArgs.map (interpFam Δ R ρT ρK ρR γ1 [])).map SemTypeFam.rel)
        [] [] [] [] ft wm u1 u2 := by
  have hordFt : noOrderedRvar ft = true := wfTy_noOrderedRvar hwfFt
  have hfFt : freeFrom tyArgs.length 0 0 ft = true := wfTy_to_freeFrom hwfFt
  refine (interpSlice_substTyList_iff hordFt hnfArgs).trans ?_
  dsimp only [interpSlice, interpFam]
  refine (rawInterp_gamma_indep m γ1 [] ft hnlFt).trans ?_
  refine rawInterp_freeFrom_env_iff hordFt hfFt (fun i hi => ?_)
  have hi' : i < ((tyArgs.map (interpFam Δ R ρT ρK ρR γ1 [])).map SemTypeFam.rel).length := by
    simp [hi]
  rw [List.map_append]
  dsimp only [List.getD]
  rw [List.getElem?_append_left hi']
  exact RawFamEqUpTo.refl m _

theorem hasRefInv_of_interpSlice {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {elemTy : Ty} {w : World k} {v1 v2 : DynExpr}
    (h : interpSlice Δ R k ρT ρK ρR γ1 [] (.ref elemTy) w v1 v2) :
    ∃ l1 l2,
      v1 = .refVal l1 ∧
      v2 = .refVal l2 ∧
      HasRefInv k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy) := by
  dsimp only [interpSlice, interpFam] at h
  rw [rawInterp_ref] at h
  rcases h with ⟨l1, l2, rfl, rfl, hrefRaw, _⟩
  refine ⟨l1, l2, rfl, rfl, ?_⟩
  rw [← HasRefInvRaw_sem]
  refine hrefRaw.congr (fun j hj wj u1 u2 => ?_)
  simp [hj, interpFam]

theorem interpSlice_of_hasRefInv {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {elemTy : Ty} {w : World k} {l1 l2 : Nat}
    (hnm : noSurfaceMeth elemTy = true)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (href : HasRefInv k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy)) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.ref elemTy) w (.refVal l1) (.refVal l2) := by
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_ref]
  have hrefRaw : HasRefInvRaw k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy).rel := by
    rwa [HasRefInvRaw_sem]
  refine ⟨l1, l2, rfl, rfl, hrefRaw.congr (fun j hj wj u1 u2 => by simp [hj, interpFam]), ?_⟩
  cases k with
  | zero => trivial
  | succ k' =>
    exact ⟨interpFam Δ R ρT ρK ρR γ1 [] elemTy,
      fun j hj => noSurfaceMeth_bounded hnm hT j (Nat.le_succ_of_le hj), href⟩

theorem hasArrInv_of_interpSlice {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {elemTy : Ty} {w : World k} {v1 v2 : DynExpr}
    (h : interpSlice Δ R k ρT ρK ρR γ1 [] (.rawArray elemTy) w v1 v2) :
    ∃ l1 l2,
      v1 = .arrVal l1 ∧
      v2 = .arrVal l2 ∧
      HasArrInv k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy) := by
  dsimp only [interpSlice, interpFam] at h
  rw [rawInterp_rawArray] at h
  rcases h with ⟨l1, l2, rfl, rfl, harrRaw, _⟩
  refine ⟨l1, l2, rfl, rfl, ?_⟩
  rw [← HasArrInvRaw_sem]
  refine harrRaw.congr (fun j hj wj u1 u2 => ?_)
  simp [hj, interpFam]

theorem interpSlice_of_hasArrInv {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {elemTy : Ty} {w : World k} {l1 l2 : Nat}
    (hnm : noSurfaceMeth elemTy = true)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (harr : HasArrInv k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy)) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.rawArray elemTy) w (.arrVal l1) (.arrVal l2) := by
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_rawArray]
  have harrRaw : HasArrInvRaw k w l1 l2 (interpFam Δ R ρT ρK ρR γ1 [] elemTy).rel := by
    rwa [HasArrInvRaw_sem]
  refine ⟨l1, l2, rfl, rfl, harrRaw.congr (fun j hj wj u1 u2 => by simp [hj, interpFam]), ?_⟩
  cases k with
  | zero => trivial
  | succ k' =>
    exact ⟨interpFam Δ R ρT ρK ρR γ1 [] elemTy,
      fun j hj => noSurfaceMeth_bounded hnm hT j (Nat.le_succ_of_le hj), harr⟩

theorem exprRel_bind2 {Δ : Adts} {R : Refines}
    (F1 F2 : DynExpr → DynExpr → DynExpr)
    (hF1_nv : ∀ x y, isDynVal (F1 x y) = false)
    (hF2_nv : ∀ x y, isDynVal (F2 x y) = false)
    (hF1_l_step : ∀ {D σ σ' a a' x x' y},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .step x') →
      dynStepFn Δ D σ a (F1 x y) = some (σ', a', .step (F1 x' y)))
    (hF1_l_err : ∀ {D σ σ' a a' x y err optV},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F1 x y) = some (σ', a', .err err optV))
    (hF2_l_step : ∀ {D σ σ' a a' x x' y},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .step x') →
      dynStepFn Δ D σ a (F2 x y) = some (σ', a', .step (F2 x' y)))
    (hF2_l_err : ∀ {D σ σ' a a' x y err optV},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F2 x y) = some (σ', a', .err err optV))
    (hF1_r_step : ∀ {D σ σ' a a' v y y'},
      isDynVal v = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .step y') →
      dynStepFn Δ D σ a (F1 v y) = some (σ', a', .step (F1 v y')))
    (hF1_r_err : ∀ {D σ σ' a a' v y err optV},
      isDynVal v = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F1 v y) = some (σ', a', .err err optV))
    (hF2_r_step : ∀ {D σ σ' a a' v y y'},
      isDynVal v = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .step y') →
      dynStepFn Δ D σ a (F2 v y) = some (σ', a', .step (F2 v y')))
    (hF2_r_err : ∀ {D σ σ' a a' v y err optV},
      isDynVal v = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F2 v y) = some (σ', a', .err err optV))
    {k : Nat} {w : World k}
    (P1 P2 : SemTypeFam)
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {x1 x2 y1 y2 : DynExpr}
    (hx : exprRel Δ R k w P1.rel x1 x2)
    (hy : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 P2.rel y1 y2)
    (hcont : ∀ (j : Nat) (hjk : j ≤ k) (w2 : World j) (vx1 vx2 vy1 vy2 : DynExpr),
      WExtKeepDefs j (truncLe hjk w) w2 →
      isDynVal vx1 = true →
      isDynVal vx2 = true →
      isDynVal vy1 = true →
      isDynVal vy2 = true →
      P1.rel j w2 vx1 vx2 →
      P2.rel j w2 vy1 vy2 →
      exprRel Δ R j w2 Q (F1 vx1 vy1) (F2 vx2 vy2)) :
    exprRel Δ R k w Q (F1 x1 y1) (F2 x2 y2) := by
  let CL1 : DynEvalCtx Δ :=
    { K := fun x => F1 x y1
      nonVal := fun _ => hF1_nv _ _
      mapStep := hF1_l_step
      mapErr := hF1_l_err }
  let CL2 : DynEvalCtx Δ :=
    { K := fun x => F2 x y2
      nonVal := fun _ => hF2_nv _ _
      mapStep := hF2_l_step
      mapErr := hF2_l_err }
  refine exprRelWith_bind CL1 CL2 hx ?_
  intro j hjk w1 vx1 vx2 hkeep1 hvx1 hvx2 hxRel
  let CR1 : DynEvalCtx Δ :=
    { K := fun y => F1 vx1 y
      nonVal := fun _ => hF1_nv _ _
      mapStep := hF1_r_step hvx1
      mapErr := hF1_r_err hvx1 }
  let CR2 : DynEvalCtx Δ :=
    { K := fun y => F2 vx2 y
      nonVal := fun _ => hF2_nv _ _
      mapStep := hF2_r_step hvx2
      mapErr := hF2_r_err hvx2 }
  refine exprRelWith_bind CR1 CR2 (hy j hjk w1 hkeep1) ?_
  intro m hmj w2 vy1 vy2 hkeep2 hvy1 hvy2 hyRel
  have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
    rw [← truncLe_trans hmj hjk w]
    exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
  exact hcont m (Nat.le_trans hmj hjk) w2 vx1 vx2 vy1 vy2 hkeepTot
    hvx1 hvx2 hvy1 hvy2 (P1.mono hkeep2.1 (P1.antiLe hmj hxRel)) hyRel

theorem exprRel_bind3 {Δ : Adts} {R : Refines}
    (F1 F2 : DynExpr → DynExpr → DynExpr → DynExpr)
    (hF1_nv : ∀ x y z, isDynVal (F1 x y z) = false)
    (hF2_nv : ∀ x y z, isDynVal (F2 x y z) = false)
    (hF1_1_step : ∀ {D σ σ' a a' x x' y z},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .step x') →
      dynStepFn Δ D σ a (F1 x y z) = some (σ', a', .step (F1 x' y z)))
    (hF1_1_err : ∀ {D σ σ' a a' x y z err optV},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F1 x y z) = some (σ', a', .err err optV))
    (hF2_1_step : ∀ {D σ σ' a a' x x' y z},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .step x') →
      dynStepFn Δ D σ a (F2 x y z) = some (σ', a', .step (F2 x' y z)))
    (hF2_1_err : ∀ {D σ σ' a a' x y z err optV},
      isDynVal x = false →
      dynStepFn Δ D σ a x = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F2 x y z) = some (σ', a', .err err optV))
    (hF1_2_step : ∀ {D σ σ' a a' vx y y' z},
      isDynVal vx = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .step y') →
      dynStepFn Δ D σ a (F1 vx y z) = some (σ', a', .step (F1 vx y' z)))
    (hF1_2_err : ∀ {D σ σ' a a' vx y z err optV},
      isDynVal vx = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F1 vx y z) = some (σ', a', .err err optV))
    (hF2_2_step : ∀ {D σ σ' a a' vx y y' z},
      isDynVal vx = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .step y') →
      dynStepFn Δ D σ a (F2 vx y z) = some (σ', a', .step (F2 vx y' z)))
    (hF2_2_err : ∀ {D σ σ' a a' vx y z err optV},
      isDynVal vx = true →
      isDynVal y = false →
      dynStepFn Δ D σ a y = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F2 vx y z) = some (σ', a', .err err optV))
    (hF1_3_step : ∀ {D σ σ' a a' vx vy z z'},
      isDynVal vx = true →
      isDynVal vy = true →
      isDynVal z = false →
      dynStepFn Δ D σ a z = some (σ', a', .step z') →
      dynStepFn Δ D σ a (F1 vx vy z) = some (σ', a', .step (F1 vx vy z')))
    (hF1_3_err : ∀ {D σ σ' a a' vx vy z err optV},
      isDynVal vx = true →
      isDynVal vy = true →
      isDynVal z = false →
      dynStepFn Δ D σ a z = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F1 vx vy z) = some (σ', a', .err err optV))
    (hF2_3_step : ∀ {D σ σ' a a' vx vy z z'},
      isDynVal vx = true →
      isDynVal vy = true →
      isDynVal z = false →
      dynStepFn Δ D σ a z = some (σ', a', .step z') →
      dynStepFn Δ D σ a (F2 vx vy z) = some (σ', a', .step (F2 vx vy z')))
    (hF2_3_err : ∀ {D σ σ' a a' vx vy z err optV},
      isDynVal vx = true →
      isDynVal vy = true →
      isDynVal z = false →
      dynStepFn Δ D σ a z = some (σ', a', .err err optV) →
      dynStepFn Δ D σ a (F2 vx vy z) = some (σ', a', .err err optV))
    {k : Nat} {w : World k}
    (P1 P2 P3 : SemTypeFam)
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {x1 x2 y1 y2 z1 z2 : DynExpr}
    (hx : exprRel Δ R k w P1.rel x1 x2)
    (hy : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 P2.rel y1 y2)
    (hz : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 P3.rel z1 z2)
    (hcont : ∀ (j : Nat) (hjk : j ≤ k) (w3 : World j) (vx1 vx2 vy1 vy2 vz1 vz2 : DynExpr),
      WExtKeepDefs j (truncLe hjk w) w3 →
      isDynVal vx1 = true →
      isDynVal vx2 = true →
      isDynVal vy1 = true →
      isDynVal vy2 = true →
      isDynVal vz1 = true →
      isDynVal vz2 = true →
      P1.rel j w3 vx1 vx2 →
      P2.rel j w3 vy1 vy2 →
      P3.rel j w3 vz1 vz2 →
      exprRel Δ R j w3 Q (F1 vx1 vy1 vz1) (F2 vx2 vy2 vz2)) :
    exprRel Δ R k w Q (F1 x1 y1 z1) (F2 x2 y2 z2) := by
  let C1_1 : DynEvalCtx Δ :=
    { K := fun x => F1 x y1 z1
      nonVal := fun _ => hF1_nv _ _ _
      mapStep := hF1_1_step
      mapErr := hF1_1_err }
  let C1_2 : DynEvalCtx Δ :=
    { K := fun x => F2 x y2 z2
      nonVal := fun _ => hF2_nv _ _ _
      mapStep := hF2_1_step
      mapErr := hF2_1_err }
  refine exprRelWith_bind C1_1 C1_2 hx ?_
  intro j hjk w1 vx1 vx2 hkeep1 hvx1 hvx2 hxRel
  refine exprRel_bind2 (F1 vx1) (F2 vx2)
    (fun y z => hF1_nv vx1 y z) (fun y z => hF2_nv vx2 y z)
    (hF1_2_step hvx1) (hF1_2_err hvx1) (hF2_2_step hvx2) (hF2_2_err hvx2)
    (hF1_3_step hvx1) (hF1_3_err hvx1) (hF2_3_step hvx2) (hF2_3_err hvx2)
    P2 P3 (hy j hjk w1 hkeep1)
    (fun m hmj w2 hkeep2 => by
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hz m (Nat.le_trans hmj hjk) w2 hkeepTot) ?_
  intro m hmj w3 vy1 vy2 vz1 vz2 hkeep23 hvy1 hvy2 hvz1 hvz2 hyRel hzRel
  have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w3 := by
    rw [← truncLe_trans hmj hjk w]
    exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep23
  exact hcont m (Nat.le_trans hmj hjk) w3 vx1 vx2 vy1 vy2 vz1 vz2 hkeepTot
    hvx1 hvx2 hvy1 hvy2 hvz1 hvz2 (P1.mono hkeep23.1 (P1.antiLe hmj hxRel)) hyRel hzRel

private theorem dynStepArgList_allVals_forall (Δ : Adts) (D : DynDefs) (σ : DynStore) (a : Nat) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ a vs = .allVals
  | [], _ => rfl
  | v :: vs, hvs => by
    simp [dynStepArgList, hvs v List.mem_cons_self,
      dynStepArgList_allVals_forall Δ D σ a (fun u hu => hvs u (List.mem_cons_of_mem _ hu))]

private theorem dynStepFieldList_allVals_forall (Δ : Adts) (D : DynDefs) (σ : DynStore) (a : Nat) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) →
      dynStepFieldList Δ D σ a vfs = .allVals
  | [], _ => rfl
  | (k, v) :: vfs, hvfs => by
    simp [dynStepFieldList, hvfs (k, v) List.mem_cons_self,
      dynStepFieldList_allVals_forall Δ D σ a (fun p hp => hvfs p (List.mem_cons_of_mem _ hp))]

def tupleArgCtx (Δ : Adts) : ArgListCtx Δ where
  K := DynExpr.tuple none
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

theorem exprRel_tuple {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {ts : List Ty} {es1 es2 : List DynExpr}
    (hlen1 : es1.length = ts.length)
    (hlen2 : es2.length = ts.length)
    (hes : ∀ (i : Nat) (ht : i < ts.length) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'ht)).rel (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.tuple ts) wj u1 u2)
      (.tuple none es1) (.tuple none es2) := by
  let Rs := ts.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hlenR : Rs.length = ts.length := List.length_map _
  refine exprRel_argList (tupleArgCtx Δ) (tupleArgCtx Δ) Rs
    (hlen1.trans hlenR.symm) (hlen2.trans hlenR.symm)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      have ht : i < ts.length := hlenR ▸ hi
      simpa [Rs] using hes i ht h1 h2 j hjk w1 hkeep1) ?_
  intro j _ w1 vs1 vs2 _ hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tuple none vs1) =
        some (σ1, a1 + 1, .step (.tuple (some a1) vs1)) := by
      simp [dynStepFn, dynStepArgList_allVals_forall Δ _ σ1 a1 hvs1Val]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tuple none vs2) =
        some (σ2, a2 + 1, .step (.tuple (some a2) vs2)) := by
      simp [dynStepFn, dynStepArgList_allVals_forall Δ _ σ2 a2 hvs2Val]
    refine ⟨σ2, a2 + 1, .tuple (some a2) vs2, σ1, a1 + 1, .tuple (some a1) vs1, w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
    refine exprRelWith_val (by simp [isDynVal, isDynValList_of_forall hvs1Val])
      (by simp [isDynVal, isDynValList_of_forall hvs2Val]) ?_
    have hl1 : vs1.length = ts.length := hvs1Len.trans hlenR
    have hl2 : vs2.length = ts.length := hvs2Len.trans hlenR
    have hElemRel : ∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT ρK ρR γ1 [] (ts[i]'ht) w' (vs1[i]'h1) (vs2[i]'h2) := by
      intro i ht h1 h2
      have hiR : i < Rs.length := hlenR.symm ▸ ht
      have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'ht)).rel (j' + 1) w1 (vs1[i]'h1) (vs2[i]'h2) := by
        simpa [Rs] using hvsRel i hiR h1 h2
      exact (interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'ht)).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'ht)).anti h0)
    have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
        (.tuple (some a1) vs1) (.tuple (some a2) vs2) :=
      .tuple hidRel (valShapeSimList_of_getElem (hl1.trans hl2.symm)
        (fun i h1 h2 => (interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'(hl1 ▸ h1))).shape
          (hElemRel i (hl1 ▸ h1) h1 h2)))
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_tuple]
    exact ⟨hsh, a1, a2, vs1, vs2, rfl, rfl, hl1, hl2, hElemRel⟩

def tupleGetCtx (Δ : Adts) (idx : Nat) : DynEvalCtx Δ where
  K := fun e => .tupleGet e idx
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tupleGet {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy0 t : Ty} {ts : List Ty} {idx : Nat} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .tuple ts)
    (hidx : ts[idx]? = some t)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] t wj u1 u2)
      (.tupleGet e1 idx) (.tupleGet e2 idx) := by
  refine exprRelWith_bind (tupleGetCtx Δ idx) (tupleGetCtx Δ idx) he ?_
  intro j _ w1 v1 v2 _ hv1 hv2 hvRel
  have htup : interpSlice Δ R j ρT ρK ρR γ1 [] (.tuple ts) w1 v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvRel
  dsimp only [interpSlice, interpFam] at htup
  rw [rawInterp_tuple] at htup
  rcases htup with ⟨_, id1, id2, vs1, vs2, rfl, rfl, hl1, hl2, helems⟩
  have hlt : idx < ts.length := (List.getElem?_eq_some_iff.mp hidx).1
  have htEq : ts[idx]'hlt = t := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hidx)
  have h1 : idx < vs1.length := hl1.symm ▸ hlt
  have h2 : idx < vs2.length := hl2.symm ▸ hlt
  have hvl1 : isDynValList vs1 = true := hv1
  have hvl2 : isDynValList vs2 = true := hv2
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tupleGet (.tuple (some id1) vs1) idx) =
        some (σ1, a1, .step (vs1[idx]'h1)) := by
      simp [dynStepFn, isDynVal, hvl1, List.getElem?_eq_getElem h1]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tupleGet (.tuple (some id2) vs2) idx) =
        some (σ2, a2, .step (vs2[idx]'h2)) := by
      simp [dynStepFn, isDynVal, hvl2, List.getElem?_eq_getElem h2]
    refine ⟨σ2, a2, vs2[idx]'h2, σ1, a1, vs1[idx]'h1, trunc1 w1,
      hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, ?_⟩
    have hvElem1 := isDynVal_of_isDynValList hvl1 (vs1[idx]'h1) (List.getElem_mem h1)
    have hvElem2 := isDynVal_of_isDynValList hvl2 (vs2[idx]'h2) (List.getElem_mem h2)
    refine exprRelWith_val hvElem1 hvElem2 ?_
    have hEl := helems idx hlt h1 h2
    rw [htEq] at hEl
    exact (interpFam Δ R ρT ρK ρR γ1 [] t).anti hEl

private theorem lookupField_getElem_of_distinct :
    ∀ {fts : List (PString × Ty)} (i : Nat) (hi : i < fts.length),
      distinctStrings (fts.map Prod.fst) = true →
      lookupField fts (fts[i]'hi).1 = some (fts[i]'hi).2
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => by simp [lookupField]
  | (k, _) :: rest, i + 1, hi, hdist => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hmem : (rest[i]'hi').1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[i]'hi', List.getElem_mem hi', rfl⟩
    have hne : (k == (rest[i]'hi').1) = false := by
      cases hb : (k == (rest[i]'hi').1) with
      | false => rfl
      | true =>
        have hk := LawfulBEq.eq_of_beq hb
        rw [← hk] at hmem
        rw [List.contains_iff_mem.mpr hmem] at hdist; cases hdist.1
    dsimp only [List.getElem_cons_succ, lookupField]
    simp [hne, lookupField_getElem_of_distinct i hi' hdist.2]

private theorem lookupField_to_idx :
    ∀ {fts : List (PString × Ty)} {col : PString} {t : Ty},
      lookupField fts col = some t →
      ∃ (i : Nat) (hi : i < fts.length), fts[i]'hi = (col, t)
  | [], _, _, h => by cases h
  | (k, u) :: rest, col, t, h => by
    dsimp only [lookupField] at h
    by_cases heq : (k == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨0, Nat.zero_lt_succ _, Prod.ext (LawfulBEq.eq_of_beq heq) rfl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi, heqI⟩ := lookupField_to_idx h
      exact ⟨i + 1, Nat.succ_lt_succ hi, heqI⟩

def recordFieldCtx (Δ : Adts) : FieldListCtx Δ where
  K := DynExpr.record none
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

theorem exprRel_record {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {fts : List (PString × Ty)} {fs1 fs2 : List (PString × DynExpr)}
    (hdist : distinctStrings (fts.map Prod.fst) = true)
    (hfst1 : fs1.map Prod.fst = fts.map Prod.fst)
    (hfst2 : fs2.map Prod.fst = fts.map Prod.fst)
    (hfs : ∀ (i : Nat) (ht : i < fts.length) (h1 : i < fs1.length) (h2 : i < fs2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).rel (fs1[i]'h1).2 (fs2[i]'h2).2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.record fts) wj u1 u2)
      (.record none fs1) (.record none fs2) := by
  let Rs := fts.map (fun (nm, ft) => (nm, interpFam Δ R ρT ρK ρR γ1 [] ft))
  have hRsFst : Rs.map Prod.fst = fts.map Prod.fst :=
    map_fst_pair_keep (interpFam Δ R ρT ρK ρR γ1 []) fts
  have hRsLen : Rs.length = fts.length := List.length_map _
  refine exprRel_fieldList (recordFieldCtx Δ) (recordFieldCtx Δ) Rs
    (hfst1.trans hRsFst.symm) (hfst2.trans hRsFst.symm)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      have ht : i < fts.length := hRsLen ▸ hi
      simpa [Rs] using hfs i ht h1 h2 j hjk w1 hkeep1) ?_
  intro j hjk w1 vfs1 vfs2 _ hvFst1 hvFst2 hvVal1 hvVal2 hvRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.record none vfs1) =
        some (σ1, a1 + 1, .step (.record (some a1) vfs1)) := by
      simp [dynStepFn, dynStepFieldList_allVals_forall Δ _ σ1 a1 hvVal1]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.record none vfs2) =
        some (σ2, a2 + 1, .step (.record (some a2) vfs2)) := by
      simp [dynStepFn, dynStepFieldList_allVals_forall Δ _ σ2 a2 hvVal2]
    refine ⟨σ2, a2 + 1, .record (some a2) vfs2, σ1, a1 + 1, .record (some a1) vfs1, w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
    refine exprRelWith_val (by simp [isDynVal, isDynValFields_of_forall hvVal1])
      (by simp [isDynVal, isDynValFields_of_forall hvVal2]) ?_
    have hvf1 : vfs1.map Prod.fst = fts.map Prod.fst := hvFst1.trans hRsFst
    have hvf2 : vfs2.map Prod.fst = fts.map Prod.fst := hvFst2.trans hRsFst
    have hkeys : vfs1.map Prod.fst = vfs2.map Prod.fst := hvf1.trans hvf2.symm
    have hl1 : vfs1.length = fts.length := by have := congrArg List.length hvf1; simpa using this
    have hl2 : vfs2.length = fts.length := by have := congrArg List.length hvf2; simpa using this
    have hIdxRel : ∀ (i : Nat) (ht : i < fts.length) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
        interpSlice Δ R j' ρT ρK ρR γ1 [] (fts[i]'ht).2 w' (vfs1[i]'h1).2 (vfs2[i]'h2).2 := by
      intro i ht h1 h2
      have hiR : i < Rs.length := hRsLen.symm ▸ ht
      have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).rel (j' + 1) w1 (vfs1[i]'h1).2 (vfs2[i]'h2).2 := by
        simpa [Rs] using hvRel i hiR h1 h2
      exact (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).anti h0)
    have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
        (.record (some a1) vfs1) (.record (some a2) vfs2) :=
      .record hidRel (valShapeSimFields_of_idx hkeys
        (fun i h1 h2 => (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'(hl1 ▸ h1)).2).shape
          (hIdxRel i (hl1 ▸ h1) h1 h2)))
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_record]
    refine ⟨hsh, a1, a2, vfs1, vfs2, rfl, rfl, hvf1.symm ▸ hdist, hkeys, ?_, ?_⟩
    · cases j' with
      | zero => trivial
      | succ m =>
        intro i h1 h2
        have ht : i < fts.length := hl1 ▸ h1
        have hEl := (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).anti (hIdxRel i ht h1 h2)
        have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
          fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt hjk))
        rcases interpSlice_meth_or_top m (fts[i]'ht).2 hTm hEl with ⟨hmv, _⟩ | htop
        · exact Or.inl hmv
        · exact Or.inr htop
    · intro col ft hlkFt
      obtain ⟨i, ht, hftEq⟩ := lookupField_to_idx hlkFt
      have h1 : i < vfs1.length := hl1.symm ▸ ht
      have h2 : i < vfs2.length := hl2.symm ▸ ht
      have hk1 : (vfs1[i]'h1).1 = col := by
        have := congrArg (·[i]?) hvf1
        simp [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem ht, hftEq] at this
        exact this
      have hk2 : (vfs2[i]'h2).1 = col := by
        have := congrArg (·[i]?) hvf2
        simp [List.getElem?_map, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem ht, hftEq] at this
        exact this
      have hlk1 := lookupDynFieldExpr_getElem_of_distinct i h1 (hvf1.symm ▸ hdist)
      have hlk2 := lookupDynFieldExpr_getElem_of_distinct i h2 (hvf2.symm ▸ hdist)
      rw [hk1] at hlk1
      rw [hk2] at hlk2
      have hRel := hIdxRel i ht h1 h2
      rw [hftEq] at hRel
      exact ⟨(vfs1[i]'h1).2, (vfs2[i]'h2).2, hlk1, hlk2, hRel⟩

def recExtendBaseCtx (Δ : Adts) (updates : List (PString × DynExpr)) : DynEvalCtx Δ where
  K := fun b => .recExtend b updates
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def recExtendUpdCtx (Δ : Adts) {base : DynExpr} (hb : isDynVal base = true) : FieldListCtx Δ where
  K := fun u => .recExtend base u
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, hb, h]
  mapErr := fun _ _ h => by simp [dynStepFn, hb, h]

private theorem lookupField_append_ty :
    ∀ (xs ys : List (PString × Ty)) (col : PString),
      lookupField (xs ++ ys) col =
        match lookupField xs col with
        | some t => some t
        | none => lookupField ys col
  | [], _, _ => rfl
  | (k, t) :: rest, ys, col => by
    dsimp only [List.cons_append, lookupField]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupField_append_ty rest ys col]

private theorem lookupField_replaceRecordFields (updTys : List (PString × Ty)) :
    ∀ (baseFs : List (PString × Ty)) (col : PString),
      lookupField (replaceRecordFields updTys baseFs) col =
        match lookupField baseFs col with
        | none => none
        | some t =>
          match lookupField updTys col with
          | some u => some u
          | none => some t
  | [], _ => rfl
  | (k, t) :: rest, col => by
    dsimp only [replaceRecordFields]
    cases hu : lookupField updTys k <;>
    · dsimp only [lookupField]
      by_cases heq : (k == col) = true
      · have hkc := LawfulBEq.eq_of_beq heq; subst hkc
        simp [hu]
      · simp [heq, lookupField_replaceRecordFields updTys rest col]

private theorem lookupField_appendNewRecordFields (baseFs : List (PString × Ty)) :
    ∀ (updTys : List (PString × Ty)) (col : PString),
      lookupField baseFs col = none →
      lookupField (appendNewRecordFields baseFs updTys) col = lookupField updTys col
  | [], _, _ => rfl
  | (k, u) :: rest, col, hnone => by
    dsimp only [appendNewRecordFields]
    cases hb : lookupField baseFs k with
    | some _ =>
      have hne : (k == col) = false := by
        cases hc : (k == col) with
        | false => rfl
        | true => have hkc := LawfulBEq.eq_of_beq hc; subst hkc; rw [hnone] at hb; cases hb
      dsimp only [lookupField]
      simp [hne, lookupField_appendNewRecordFields baseFs rest col hnone]
    | none =>
      dsimp only [lookupField]
      by_cases heq : (k == col) = true
      · simp [heq]
      · simp [heq, lookupField_appendNewRecordFields baseFs rest col hnone]

private theorem lookupField_recExtendFields (baseFs updTys : List (PString × Ty)) (col : PString) :
    lookupField (recExtendFields baseFs updTys) col =
      match lookupField updTys col with
      | some u => some u
      | none => lookupField baseFs col := by
  unfold recExtendFields
  rw [lookupField_append_ty, lookupField_replaceRecordFields]
  cases hb : lookupField baseFs col with
  | some t =>
    cases lookupField updTys col <;> rfl
  | none =>
    rw [lookupField_appendNewRecordFields baseFs updTys col hb]
    cases lookupField updTys col <;> rfl

private theorem lookupDynFieldExpr_mergeDynRecExtend
    {vfs uvs : List (PString × DynExpr)} (col : PString)
    (hdistV : distinctStrings (vfs.map Prod.fst) = true) :
    lookupDynFieldExpr (mergeDynRecExtend vfs uvs) col =
      match lookupDynFieldExpr uvs col with
      | some uv => some uv
      | none => lookupDynFieldExpr vfs col := by
  unfold mergeDynRecExtend
  rw [lookupDynFieldExpr_append_fields, lookupDynFieldExpr_replace uvs vfs col hdistV]
  cases hv : lookupDynFieldExpr vfs col with
  | some fv =>
    cases lookupDynFieldExpr uvs col with
    | some _ => rfl
    | none => rfl
  | none =>
    rw [lookupDynFieldExpr_appendDynRecExtendFields vfs uvs col hv]
    cases lookupDynFieldExpr uvs col <;> rfl

private theorem distinctStrings_mergeDynRecExtend
    {vfs uvs : List (PString × DynExpr)}
    (hdV : distinctStrings (vfs.map Prod.fst) = true)
    (hdU : distinctStrings (uvs.map Prod.fst) = true) :
    distinctStrings ((mergeDynRecExtend vfs uvs).map Prod.fst) = true := by
  unfold mergeDynRecExtend
  rw [List.map_append, replaceDynRecExtendFields_map_fst]
  refine distinctStrings_append_disjoint_pstr hdV
    (distinctStrings_appendDynRecExtendFields vfs hdU) ?_
  intro k hk
  rcases List.mem_map.mp hk with ⟨⟨k0, v0⟩, hmemV, rfl⟩
  dsimp only
  have hsome : ∃ fv, lookupDynFieldExpr vfs k0 = some fv := by
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hmemV
    have hlk := lookupDynFieldExpr_getElem_of_distinct i hi hdV
    rw [hEq] at hlk
    exact ⟨v0, hlk⟩
  obtain ⟨fv, hfv⟩ := hsome
  have hnone := lookupDynFieldExpr_appendDynRecExtendFields_none_of_some vfs uvs k0 fv hfv
  cases hc : ((appendDynRecExtendFields vfs uvs).map Prod.fst).contains k0 with
  | false => rfl
  | true =>
    rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨⟨ek, ev⟩, hmA, hek⟩
    dsimp only at hek; subst hek
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hmA
    have hlkA := lookupDynFieldExpr_getElem_of_distinct i hi
      (distinctStrings_appendDynRecExtendFields vfs hdU)
    rw [hEq] at hlkA
    dsimp only at hlkA
    rw [hnone] at hlkA; cases hlkA

theorem exprRel_recExtend_record {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {baseTy0 : Ty} {baseFs updTys : List (PString × Ty)}
    {b1 b2 : DynExpr} {u1 u2 : List (PString × DynExpr)}
    (hunf : unfoldRefineHead baseTy0 = .record baseFs)
    (hdistU : distinctStrings (updTys.map Prod.fst) = true)
    (hfst1 : u1.map Prod.fst = updTys.map Prod.fst)
    (hfst2 : u2.map Prod.fst = updTys.map Prod.fst)
    (hb : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] baseTy0).rel b1 b2)
    (hu : ∀ (i : Nat) (ht : i < updTys.length) (h1 : i < u1.length) (h2 : i < u2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).rel (u1[i]'h1).2 (u2[i]'h2).2) :
    exprRel Δ R k w
      (fun j wj x1 x2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.record (recExtendFields baseFs updTys)) wj x1 x2)
      (.recExtend b1 u1) (.recExtend b2 u2) := by
  refine exprRelWith_bind (recExtendBaseCtx Δ u1) (recExtendBaseCtx Δ u2) hb ?_
  intro j hjk w1 vb1 vb2 hkeep1 hvb1 hvb2 hbRel0
  let Rs := updTys.map (fun (nm, ft) => (nm, interpFam Δ R ρT ρK ρR γ1 [] ft))
  have hRsFst : Rs.map Prod.fst = updTys.map Prod.fst :=
    map_fst_pair_keep (interpFam Δ R ρT ρK ρR γ1 []) updTys
  have hRsLen : Rs.length = updTys.length := List.length_map _
  refine exprRel_fieldList (recExtendUpdCtx Δ hvb1) (recExtendUpdCtx Δ hvb2) Rs
    (hfst1.trans hRsFst.symm) (hfst2.trans hRsFst.symm)
    (fun i hi h1 h2 m hmj w2 hkeep2 => by
      have ht : i < updTys.length := hRsLen ▸ hi
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      simpa [Rs] using hu i ht h1 h2 m (Nat.le_trans hmj hjk) w2 hkeepTot) ?_
  intro m hmj w2 uvs1 uvs2 hkeep2 huvFst1 huvFst2 huvVal1 huvVal2 huvRel
  have hbRec : interpSlice Δ R m ρT ρK ρR γ1 [] (.record baseFs) w2 vb1 vb2 := by
    rw [← hunf]
    exact unfoldRefineHead_semSub
      ((interpFam Δ R ρT ρK ρR γ1 [] baseTy0).mono hkeep2.1
        ((interpFam Δ R ρT ρK ρR γ1 [] baseTy0).antiLe hmj hbRel0))
  dsimp only [interpSlice, interpFam] at hbRec
  rw [rawInterp_record] at hbRec
  rcases hbRec with ⟨hbSh, id1, id2, vfs1, vfs2, rfl, rfl, hdistV, hkeysV, htopV, hfieldsV⟩
  have hvfVal1 : isDynValFields vfs1 = true := hvb1
  have hvfVal2 : isDynValFields vfs2 = true := hvb2
  cases m with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ m' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hmEq σ1 σ2 a1 a2; cases hmEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.recExtend (.record (some id1) vfs1) uvs1) =
        some (σ1, a1 + 1, .step (.record (some a1) (mergeDynRecExtend vfs1 uvs1))) := by
      simp [dynStepFn, isDynVal, hvfVal1, dynStepFieldList_allVals_forall Δ _ σ1 a1 huvVal1]
    have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.recExtend (.record (some id2) vfs2) uvs2) =
        some (σ2, a2 + 1, .step (.record (some a2) (mergeDynRecExtend vfs2 uvs2))) := by
      simp [dynStepFn, isDynVal, hvfVal2, dynStepFieldList_allVals_forall Δ _ σ2 a2 huvVal2]
    refine ⟨σ2, a2 + 1, .record (some a2) (mergeDynRecExtend vfs2 uvs2),
      σ1, a1 + 1, .record (some a1) (mergeDynRecExtend vfs1 uvs1), w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
    have huvf1 : uvs1.map Prod.fst = updTys.map Prod.fst := huvFst1.trans hRsFst
    have huvf2 : uvs2.map Prod.fst = updTys.map Prod.fst := huvFst2.trans hRsFst
    have hkeysU : uvs1.map Prod.fst = uvs2.map Prod.fst := huvf1.trans huvf2.symm
    have hul1 : uvs1.length = updTys.length := by have := congrArg List.length huvf1; simpa using this
    have hul2 : uvs2.length = updTys.length := by have := congrArg List.length huvf2; simpa using this
    have huIdxRel : ∀ (i : Nat) (ht : i < updTys.length) (h1 : i < uvs1.length) (h2 : i < uvs2.length),
        interpSlice Δ R m' ρT ρK ρR γ1 [] (updTys[i]'ht).2 w' (uvs1[i]'h1).2 (uvs2[i]'h2).2 := by
      intro i ht h1 h2
      have hiR : i < Rs.length := hRsLen.symm ▸ ht
      have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).rel (m' + 1) w2 (uvs1[i]'h1).2 (uvs2[i]'h2).2 := by
        simpa [Rs] using huvRel i hiR h1 h2
      exact (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).anti h0)
    have hshV : ValShapeSimFields (wBase w').allocBij (wBase w').locBij vfs1 vfs2 := by
      cases hbSh with | record _ hf =>
        exact ValShapeSimFields.mono hkeep'.1.base.allocSub hkeep'.1.base.locSub
          (by simpa [wBase_trunc1] using hf)
    have hshU : ValShapeSimFields (wBase w').allocBij (wBase w').locBij uvs1 uvs2 :=
      valShapeSimFields_of_idx hkeysU (fun i h1 h2 =>
        (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'(hul1 ▸ h1)).2).shape (huIdxRel i (hul1 ▸ h1) h1 h2))
    have hshM : ValShapeSimFields (wBase w').allocBij (wBase w').locBij
        (mergeDynRecExtend vfs1 uvs1) (mergeDynRecExtend vfs2 uvs2) :=
      valShapeSimFields_append (valShapeSimFields_replace hshU hshV)
        (valShapeSimFields_append_ext hkeysV hshU)
    have hshRec : ValShapeSim (wBase w').allocBij (wBase w').locBij
        (.record (some a1) (mergeDynRecExtend vfs1 uvs1))
        (.record (some a2) (mergeDynRecExtend vfs2 uvs2)) :=
      .record hidRel hshM
    refine exprRelWith_val hshRec.isDynVal_left hshRec.isDynVal_right ?_
    have hdistM := distinctStrings_mergeDynRecExtend hdistV (huvf1.symm ▸ hdistU)
    have hkeysM : (mergeDynRecExtend vfs1 uvs1).map Prod.fst =
        (mergeDynRecExtend vfs2 uvs2).map Prod.fst := valShapeSimFields_map_fst_eq hshM
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_record]
    refine ⟨hshRec, a1, a2, mergeDynRecExtend vfs1 uvs1, mergeDynRecExtend vfs2 uvs2,
      rfl, rfl, hdistM, hkeysM, ?_, ?_⟩
    · cases m' with
      | zero => trivial
      | succ n =>
        intro i h1 h2
        have hlkM1 := lookupDynFieldExpr_getElem_of_distinct i h1 hdistM
        have hlkM2 := lookupDynFieldExpr_getElem_of_distinct i h2 (hkeysM ▸ hdistM)
        have hk12 : ((mergeDynRecExtend vfs1 uvs1)[i]'h1).1 = ((mergeDynRecExtend vfs2 uvs2)[i]'h2).1 := by
          have := congrArg (·[i]?) hkeysM
          simp [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
          exact this
        rw [← hk12] at hlkM2
        rw [lookupDynFieldExpr_mergeDynRecExtend _ hdistV] at hlkM1
        rw [lookupDynFieldExpr_mergeDynRecExtend _ (hkeysV ▸ hdistV)] at hlkM2
        have hisU := lookupDynFieldExpr_isSome_eq_of_same_keys ((mergeDynRecExtend vfs1 uvs1)[i]'h1).1 hkeysU
        cases hu1 : lookupDynFieldExpr uvs1 ((mergeDynRecExtend vfs1 uvs1)[i]'h1).1 <;>
          cases hu2 : lookupDynFieldExpr uvs2 ((mergeDynRecExtend vfs1 uvs1)[i]'h1).1
        · rw [hu1] at hlkM1; rw [hu2] at hlkM2
          dsimp only at hlkM1 hlkM2
          obtain ⟨vIdx, hvIdx1, hvIdx2, _, hve1, hve2⟩ :=
            lookupDynFieldExpr_of_same_keys hkeysV hlkM1 hlkM2
          rw [← hve1, ← hve2]
          rcases htopV vIdx hvIdx1 hvIdx2 with hmv | htop0
          · exact Or.inl hmv
          · exact Or.inr ((topFam Δ R).mono (trunc1_mono hkeep'.1) ((topFam Δ R).anti htop0))
        · rw [hu1, hu2] at hisU; cases hisU
        · rw [hu1, hu2] at hisU; cases hisU
        · rename_i uv1 uv2
          rw [hu1] at hlkM1; rw [hu2] at hlkM2
          rcases Option.some.inj hlkM1 with h1Eq
          rcases Option.some.inj hlkM2 with h2Eq
          rw [← h1Eq, ← h2Eq]
          obtain ⟨uIdx, huIdx1, huIdx2, _, hue1, hue2⟩ :=
            lookupDynFieldExpr_of_same_keys hkeysU hu1 hu2
          rw [← hue1, ← hue2]
          have ht : uIdx < updTys.length := hul1 ▸ huIdx1
          have hEl := (interpFam Δ R ρT ρK ρR γ1 [] (updTys[uIdx]'ht).2).anti (huIdxRel uIdx ht huIdx1 huIdx2)
          have hTn : ∀ F ∈ ρT, BoundedByTopUpTo Δ R n F :=
            fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_lt hmj) hjk))
          rcases interpSlice_meth_or_top n (updTys[uIdx]'ht).2 hTn hEl with ⟨hmv, _⟩ | htop0
          · exact Or.inl hmv
          · exact Or.inr htop0
    · intro col ft hlkOut
      rw [lookupField_recExtendFields] at hlkOut
      cases hlkU : lookupField updTys col with
      | some uTy =>
        rw [hlkU] at hlkOut
        rcases Option.some.inj hlkOut with rfl
        obtain ⟨uIdx, ht, huEq⟩ := lookupField_to_idx hlkU
        have hu1 : uIdx < uvs1.length := hul1.symm ▸ ht
        have hu2 : uIdx < uvs2.length := hul2.symm ▸ ht
        have hk1 : (uvs1[uIdx]'hu1).1 = col := by
          have := congrArg (·[uIdx]?) huvf1
          simp [List.getElem?_map, List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem ht, huEq] at this
          exact this
        have hk2 : (uvs2[uIdx]'hu2).1 = col := by
          have := congrArg (·[uIdx]?) huvf2
          simp [List.getElem?_map, List.getElem?_eq_getElem hu2, List.getElem?_eq_getElem ht, huEq] at this
          exact this
        have hlk1 := lookupDynFieldExpr_getElem_of_distinct uIdx hu1 (huvf1.symm ▸ hdistU)
        have hlk2 := lookupDynFieldExpr_getElem_of_distinct uIdx hu2 (huvf2.symm ▸ hdistU)
        rw [hk1] at hlk1; rw [hk2] at hlk2
        have hm1 : lookupDynFieldExpr (mergeDynRecExtend vfs1 uvs1) col = some (uvs1[uIdx]'hu1).2 := by
          rw [lookupDynFieldExpr_mergeDynRecExtend col hdistV, hlk1]
        have hm2 : lookupDynFieldExpr (mergeDynRecExtend vfs2 uvs2) col = some (uvs2[uIdx]'hu2).2 := by
          rw [lookupDynFieldExpr_mergeDynRecExtend col (hkeysV ▸ hdistV), hlk2]
        have hRel := huIdxRel uIdx ht hu1 hu2
        rw [huEq] at hRel
        exact ⟨(uvs1[uIdx]'hu1).2, (uvs2[uIdx]'hu2).2, hm1, hm2, hRel⟩
      | none =>
        rw [hlkU] at hlkOut
        have hnoneU1 : lookupDynFieldExpr uvs1 col = none := by
          cases h1 : lookupDynFieldExpr uvs1 col with
          | none => rfl
          | some uv1 =>
            obtain ⟨uIdx, hu1, hEq1⟩ := lookupDynFieldExpr_to_idx h1
            have ht : uIdx < updTys.length := hul1 ▸ hu1
            have hkEq : (updTys[uIdx]'ht).1 = col := by
              have := congrArg (·[uIdx]?) huvf1.symm
              simp [List.getElem?_map, List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem ht, hEq1] at this
              exact this
            have hlkSome := lookupField_getElem_of_distinct uIdx ht hdistU
            rw [hkEq, hlkU] at hlkSome; cases hlkSome
        have hnoneU2 : lookupDynFieldExpr uvs2 col = none := by
          have his := lookupDynFieldExpr_isSome_eq_of_same_keys col hkeysU
          rw [hnoneU1] at his
          cases h2 : lookupDynFieldExpr uvs2 col <;> simp [h2] at his ⊢
        obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hfieldsV col ft hlkOut
        have hm1 : lookupDynFieldExpr (mergeDynRecExtend vfs1 uvs1) col = some fv1 := by
          rw [lookupDynFieldExpr_mergeDynRecExtend col hdistV, hnoneU1, hfv1]
        have hm2 : lookupDynFieldExpr (mergeDynRecExtend vfs2 uvs2) col = some fv2 := by
          rw [lookupDynFieldExpr_mergeDynRecExtend col (hkeysV ▸ hdistV), hnoneU2, hfv2]
        exact ⟨fv1, fv2, hm1, hm2,
          (interpFam Δ R ρT ρK ρR γ1 [] ft).mono hkeep'.1 ((interpFam Δ R ρT ρK ρR γ1 [] ft).anti hfvRel)⟩

private theorem rawInterp_openRec_ord_indep {Δ : Adts} {R : Refines} :
    ∀ (k : Nat) {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)}
      {es : List (ColKey × Ty)} {tl : RowTail} {ord1 ord2 : Bool}
      {w : World k} {v1 v2 : DynExpr},
      rawInterp Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord1)) w v1 v2 ↔
        rawInterp Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord2)) w v1 v2
  | k => rawInterp_openRec_congr
      (fun _ _ _ _ _ => by
        cases (openRecFieldAt ..).map _
        · trivial
        · exact RawFamEqUpTo.refl 0 _)
      (fun _ _ _ => Iff.rfl)
      (fun i' _ _ _ _ _ => rawInterp_openRec_ord_indep i')

theorem exprRel_recExtend_openRec {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {baseTy0 : Ty} {s : Schema} {updTys : List (PString × Ty)}
    {b1 b2 : DynExpr} {u1 u2 : List (PString × DynExpr)}
    (hunf : unfoldRefineHead baseTy0 = .openRec s)
    (hsObj : WfSubSchema Δ ΓK ΓR (s.withOrdered false) = true)
    (hsepUpd : SepTyFields ΓK ΓR updTys = true)
    (hexUpd : WfExtraFields Δ updTys = true)
    (hchkOvr : checkOpenOverrides subCheckFuel (s.withOrdered false) updTys = true)
    (hdistU : distinctStrings (updTys.map Prod.fst) = true)
    (hfst1 : u1.map Prod.fst = updTys.map Prod.fst)
    (hfst2 : u2.map Prod.fst = updTys.map Prod.fst)
    (hb : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] baseTy0).rel b1 b2)
    (hu : ∀ (i : Nat) (ht : i < updTys.length) (h1 : i < u1.length) (h2 : i < u2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).rel (u1[i]'h1).2 (u2[i]'h2).2) :
    exprRel Δ R k w
      (fun j wj x1 x2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.openRec (s.withOrdered false)) wj x1 x2)
      (.recExtend b1 u1) (.recExtend b2 u2) := by
  refine exprRelWith_bind (recExtendBaseCtx Δ u1) (recExtendBaseCtx Δ u2) hb ?_
  intro j hjk w1 vb1 vb2 hkeep1 hvb1 hvb2 hbRel0
  let Rs := updTys.map (fun (nm, ft) => (nm, interpFam Δ R ρT ρK ρR γ1 [] ft))
  have hRsFst : Rs.map Prod.fst = updTys.map Prod.fst :=
    map_fst_pair_keep (interpFam Δ R ρT ρK ρR γ1 []) updTys
  have hRsLen : Rs.length = updTys.length := List.length_map _
  refine exprRel_fieldList (recExtendUpdCtx Δ hvb1) (recExtendUpdCtx Δ hvb2) Rs
    (hfst1.trans hRsFst.symm) (hfst2.trans hRsFst.symm)
    (fun i hi h1 h2 m hmj w2 hkeep2 => by
      have ht : i < updTys.length := hRsLen ▸ hi
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      simpa [Rs] using hu i ht h1 h2 m (Nat.le_trans hmj hjk) w2 hkeepTot) ?_
  intro m hmj w2 uvs1 uvs2 hkeep2 huvFst1 huvFst2 huvVal1 huvVal2 huvRel
  have hbObj0 : interpSlice Δ R m ρT ρK ρR γ1 [] (.openRec s) w2 vb1 vb2 := by
    rw [← hunf]
    exact unfoldRefineHead_semSub
      ((interpFam Δ R ρT ρK ρR γ1 [] baseTy0).mono hkeep2.1
        ((interpFam Δ R ρT ρK ρR γ1 [] baseTy0).antiLe hmj hbRel0))
  cases s with
  | mk es tl ord =>
    have hbObj : interpSlice Δ R m ρT ρK ρR γ1 [] (.openRec (.mk es tl false)) w2 vb1 vb2 := by
      dsimp only [interpSlice, interpFam] at hbObj0 ⊢
      exact (rawInterp_openRec_ord_indep m).mp hbObj0
    cases m with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ m' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hmEq σ1 σ2 a1 a2; cases hmEq; dsimp only
      intro hsat ha1 ha2
      obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
        stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      have hbObj' : interpSlice Δ R m' ρT ρK ρR γ1 [] (.openRec (.mk es tl false)) w' vb1 vb2 :=
        (interpFam Δ R ρT ρK ρR γ1 [] (.openRec (.mk es tl false))).mono hkeep'.1
          ((interpFam Δ R ρT ρK ρR γ1 [] (.openRec (.mk es tl false))).anti hbObj)
      have huvf1 : uvs1.map Prod.fst = updTys.map Prod.fst := huvFst1.trans hRsFst
      have huvf2 : uvs2.map Prod.fst = updTys.map Prod.fst := huvFst2.trans hRsFst
      have huIdxRel : ∀ (i : Nat) (ht : i < updTys.length) (h1 : i < uvs1.length) (h2 : i < uvs2.length),
          interpSlice Δ R m' ρT ρK ρR γ1 [] (updTys[i]'ht).2 w' (uvs1[i]'h1).2 (uvs2[i]'h2).2 := by
        intro i ht h1 h2
        have hiR : i < Rs.length := hRsLen.symm ▸ ht
        have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).rel (m' + 1) w2 (uvs1[i]'h1).2 (uvs2[i]'h2).2 := by
          simpa [Rs] using huvRel i hiR h1 h2
        exact (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).mono hkeep'.1
          ((interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).anti h0)
      have hTm' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m' F :=
        fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_of_lt hmj) hjk)
      have hRm' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m' rs :=
        fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans (Nat.le_of_lt hmj) hjk)
      have hupdValid : OpenRecUpdateValid Δ R m' ρT ρK ρR γ1 [] es tl false w' uvs1 uvs2 :=
        checkOpenOverrides_sem hwfΔ hwfK hsObj hsepUpd hexUpd hchkOvr henv hTm' hRm'
          (huvf1.symm ▸ hdistU) huvf1 huvf2 huIdxRel
      have hnmEs : noSurfaceMethKeyFields es = true := by
        simp only [Schema.withOrdered, WfSubSchema, SepSchema, Bool.and_eq_true] at hsObj
        exact hsObj.1.1.1.1.2
      obtain ⟨id1, id2, vfs1, vfs2, hvbEq1, hvbEq2, hAllIn1, hAllIn2, hresObj⟩ :=
        openRec_recExtend_preserves hnmEs hTm' hRm' hbObj' hidRel hupdValid
      subst hvbEq1; subst hvbEq2
      have hmerge1 : mergeDynRecExtend vfs1 uvs1 = replaceDynRecExtendFields uvs1 vfs1 := by
        simp [mergeDynRecExtend, appendDynRecExtendFields_eq_nil_of_all_in hAllIn1]
      have hmerge2 : mergeDynRecExtend vfs2 uvs2 = replaceDynRecExtendFields uvs2 vfs2 := by
        simp [mergeDynRecExtend, appendDynRecExtendFields_eq_nil_of_all_in hAllIn2]
      have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.recExtend (.record (some id1) vfs1) uvs1) =
          some (σ1, a1 + 1, .step (.record (some a1) (replaceDynRecExtendFields uvs1 vfs1))) := by
        have hvf1 : isDynValFields vfs1 = true := hvb1
        rw [← hmerge1]
        simp [dynStepFn, isDynVal, hvf1, dynStepFieldList_allVals_forall Δ _ σ1 a1 huvVal1]
      have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.recExtend (.record (some id2) vfs2) uvs2) =
          some (σ2, a2 + 1, .step (.record (some a2) (replaceDynRecExtendFields uvs2 vfs2))) := by
        have hvf2 : isDynValFields vfs2 = true := hvb2
        rw [← hmerge2]
        simp [dynStepFn, isDynVal, hvf2, dynStepFieldList_allVals_forall Δ _ σ2 a2 huvVal2]
      have hshRes := (interpFam Δ R ρT ρK ρR γ1 [] (.openRec (.mk es tl false))).shape hresObj
      exact ⟨σ2, a2 + 1, _, σ1, a1 + 1, _, w', hs2, .single rfl hs1, hkeep', hsat',
        by omega, by omega,
        exprRelWith_val hshRes.isDynVal_left hshRes.isDynVal_right hresObj⟩

private theorem lookupFieldInst_wf {R : Refines} {D : Defs} {valDepth : Nat} {allowUnres : Bool} :
    ∀ {insts : List FieldPolyInst} {col : PString} {pArgs : List PolyArg} {ps : List Ty},
      WfRefineFieldInsts R D valDepth [] allowUnres insts = true →
      lookupFieldInst insts col = some (pArgs, ps) →
      WfRefinePolyArgs R D valDepth [] allowUnres pArgs = true
  | [], _, _, _, _, h => by cases h
  | (k', pas, ps') :: rest, col, _, _, hwf, hlk => by
    simp only [WfRefineFieldInsts, Bool.and_eq_true] at hwf
    dsimp only [lookupFieldInst] at hlk
    by_cases heq : (k' == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
      rcases hlk with ⟨rfl, _⟩
      exact hwf.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact lookupFieldInst_wf hwf.2 hlk

private theorem applyInstFieldTys_lookup {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)} {col : PString} {ft' : Ty},
      distinctStrings (fts.map Prod.fst) = true →
      applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts →
      lookupField outFts col = some ft' →
      ∃ ft,
        lookupField fts col = some ft ∧
        match lookupFieldInst insts col with
        | none => ft' = ft
        | some (pArgs, ps) => instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft = some ft'
  | [], _, _, _, _, happ, hlk => by
    injection happ with hEq; subst hEq; cases hlk
  | (k, ft0) :: rest, _, col, ft', hdist, happ, hlk => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    dsimp only [applyInstFieldTys] at happ
    cases hr : applyInstFieldTys Δ tvars ΓK ΓR insts rest with
    | none => rw [hr] at happ; cases happ
    | some rest' =>
      rw [hr] at happ
      dsimp only at happ
      cases hfi : lookupFieldInst insts k with
      | none =>
        rw [hfi] at happ
        injection happ with hEq; subst hEq
        dsimp only [lookupField] at hlk ⊢
        by_cases heq : (k == col) = true
        · have hkc := LawfulBEq.eq_of_beq heq; subst hkc
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk ⊢
          subst hlk
          rw [hfi]
          exact ⟨_, rfl, rfl⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk ⊢
          exact applyInstFieldTys_lookup hdist.2 hr hlk
      | some pair =>
        rcases pair with ⟨pArgs, ps⟩
        rw [hfi] at happ
        dsimp only at happ
        cases hi : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft0 with
        | none => rw [hi] at happ; cases happ
        | some ft1 =>
          rw [hi] at happ
          injection happ with hEq; subst hEq
          dsimp only [lookupField] at hlk ⊢
          by_cases heq : (k == col) = true
          · have hkc := LawfulBEq.eq_of_beq heq; subst hkc
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk ⊢
            subst hlk
            rw [hfi]
            exact ⟨ft0, rfl, hi⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk ⊢
            exact applyInstFieldTys_lookup hdist.2 hr hlk

theorem interpSlice_instFields {Δ : Adts} {R : Refines} {D : Defs}
    {tvars valDepth : Nat} {allowUnres : Bool}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {v1 v2 : DynExpr}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {eTy0 : Ty} {fts outFts : List (PString × Ty)} {insts : List FieldPolyInst}
    (hunf : unfoldRefineHead eTy0 = .record fts)
    (hsepFts : SepTyFields ΓK ΓR fts = true)
    (hdistFts : distinctStrings (fts.map Prod.fst) = true)
    (hrefInsts : WfRefineFieldInsts R D valDepth [] allowUnres insts = true)
    (happ : applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] eTy0 w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.record outFts) w v1 v2 := by
  have hrec : interpSlice Δ R k ρT ρK ρR γ1 [] (.record fts) w v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hv
  dsimp only [interpSlice, interpFam] at hrec ⊢
  rw [rawInterp_record] at hrec ⊢
  rcases hrec with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdistV, hkeysV, htopV, hfieldsV⟩
  refine ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdistV, hkeysV, htopV, ?_⟩
  intro col ft' hlkOut
  obtain ⟨ft, hlkIn, hinstSpec⟩ := applyInstFieldTys_lookup hdistFts happ hlkOut
  obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hfieldsV col ft hlkIn
  refine ⟨fv1, fv2, hfv1, hfv2, ?_⟩
  have hordFt : noOrderedRvar ft = true := sepTy_noOrderedRvar ft (sepTy_of_lookupField hsepFts hlkIn)
  cases hfi : lookupFieldInst insts col with
  | none =>
    rw [hfi] at hinstSpec
    subst hinstSpec
    exact hfvRel
  | some pair =>
    rcases pair with ⟨pArgs, ps⟩
    rw [hfi] at hinstSpec
    dsimp only at hinstSpec
    have hrefPa := lookupFieldInst_wf hrefInsts hfi
    by_cases hmeth : ∃ selfTy fnTy, ft = .meth selfTy fnTy
    · rcases hmeth with ⟨selfTy, fnTy, rfl⟩
      dsimp only [instOneFieldTy] at hinstSpec
      cases hpa : applyPolyArgs Δ tvars ΓK ΓR pArgs fnTy with
      | none => rw [hpa] at hinstSpec; cases hinstSpec
      | some res =>
        rw [hpa] at hinstSpec
        cases res <;> try cases hinstSpec
        rename_i ps' retTy
        dsimp only at hinstSpec
        split at hinstSpec
        · rename_i heqPs
          injection hinstSpec with hftEq
          subst hftEq
          have hpsEq := tyEqList_sound heqPs
          subst hpsEq
          dsimp only [noOrderedRvar] at hordFt
          simp only [Bool.and_eq_true] at hordFt
          rw [rawInterp_meth] at hfvRel ⊢
          rcases hfvRel with ⟨hshF, hexM, hbodyM⟩
          refine ⟨hshF, hexM, ?_⟩
          cases k with
          | zero => trivial
          | succ k' =>
            intro ar b1 b2 he1 he2 j' hj wj hwj self1 self2 hself
            have hfn := hbodyM ar b1 b2 he1 he2 j' hj wj hwj self1 self2 hself
            have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
              fun F hF => (hT F hF).mono_le (Nat.le_succ_of_le hj)
            have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
              fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_succ_of_le hj)
            exact interpSlice_applyPolyArgs henv hTj' hRj' hordFt.2 hrefPa hpa hfn
        · cases hinstSpec
    · have hnmFt : noSurfaceMeth ft = true := by
        cases hnm0 : noSurfaceMeth ft with
        | true => rfl
        | false =>
          cases ft <;> try exact False.elim (hmeth ⟨_, _, rfl⟩)
          all_goals (simp [instOneFieldTy, hnm0] at hinstSpec)
      rw [instOneFieldTy_of_noSurfaceMeth _ _ _ _ _ _ hnmFt] at hinstSpec
      cases hpa : applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
      | none => rw [hpa] at hinstSpec; cases hinstSpec
      | some res =>
        rw [hpa] at hinstSpec
        cases res <;> try cases hinstSpec
        rename_i ps' retTy
        dsimp only at hinstSpec
        split at hinstSpec
        · rename_i heqPs
          injection hinstSpec with hftEq
          subst hftEq
          have hpsEq := tyEqList_sound heqPs
          subst hpsEq
          exact interpSlice_applyPolyArgs henv hT hR_env hordFt hrefPa hpa hfvRel
        · cases hinstSpec

theorem exprRel_instFields {Δ : Adts} {R : Refines} {D : Defs}
    {tvars valDepth : Nat} {allowUnres : Bool}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {e1 e2 : DynExpr}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {eTy0 : Ty} {fts outFts : List (PString × Ty)} {insts : List FieldPolyInst}
    (hunf : unfoldRefineHead eTy0 = .record fts)
    (hsepFts : SepTyFields ΓK ΓR fts = true)
    (hdistFts : distinctStrings (fts.map Prod.fst) = true)
    (hrefInsts : WfRefineFieldInsts R D valDepth [] allowUnres insts = true)
    (happ : applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.record outFts) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _j hj _ _ _ hv =>
      interpSlice_instFields henv (fun F hF => (hT F hF).mono_le hj)
        (fun rs hrs => (hR_env rs hrs).mono_le hj)
        hunf hsepFts hdistFts hrefInsts happ hv) he

def getFieldCtx (Δ : Adts) (col : PString) : DynEvalCtx Δ where
  K := fun e => .getField e col
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def getFieldDirectCtx (Δ : Adts) (col : PString) : DynEvalCtx Δ where
  K := fun e => .getFieldDirect e col
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

private theorem replaceDynRecExtendFields_nil :
    ∀ (vfs : List (PString × DynExpr)), replaceDynRecExtendFields [] vfs = vfs
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (replaceDynRecExtendFields_nil rest)

private theorem isDynVal_bindDynMethodSelf (Δ : Adts) (recVal : DynExpr) (ar : Nat) (b : DynExpr) :
    isDynVal (bindDynMethodSelf Δ recVal (.lam ar b)) = true := by
  cases ar <;> rfl

theorem topSlice_not_methVal {Δ : Adts} {R : Refines} {k : Nat} {w : World k}
    {v1 v2 : DynExpr} (h : topSlice Δ R k w v1 v2) :
    isDynMethVal v1 = false ∧ isDynMethVal v2 = false := by
  unfold topSlice at h
  rw [rawInterp.eq_def] at h
  exact ⟨h.2.1, h.2.2.1⟩

private theorem dynStepFn_getField_nonMeth (Δ : Adts) (D : DynDefs) (σ : DynStore) (a id : Nat)
    (vfs : List (PString × DynExpr)) (col : PString) (fv : DynExpr)
    (hvf : isDynValFields vfs = true)
    (hfv : lookupDynFieldExpr vfs col = some fv)
    (hm : isDynMethVal fv = false) :
    dynStepFn Δ D σ a (.getField (.record (some id) vfs) col) = some (σ, a, .step fv) := by
  unfold dynStepFn
  have hrecVal : isDynVal (.record (some id) vfs) = true := hvf
  simp only [hrecVal, hvf, ↓reduceIte]
  split
  · rename_i fnBody h; rw [hfv] at h; injection h with hEq; rw [hEq] at hm; cases hm
  · rename_i fv' _ h; rw [hfv] at h; injection h with hEq; rw [hEq]
  · rename_i h; rw [hfv] at h; cases h

private theorem dynStepFn_getFieldDirect_nonMeth (Δ : Adts) (D : DynDefs) (σ : DynStore) (a id : Nat)
    (vfs : List (PString × DynExpr)) (col : PString) (fv : DynExpr)
    (hvf : isDynValFields vfs = true)
    (hfv : lookupDynFieldExpr vfs col = some fv)
    (hm : isDynMethVal fv = false) :
    dynStepFn Δ D σ a (.getFieldDirect (.record (some id) vfs) col) = some (σ, a, .step fv) := by
  unfold dynStepFn
  have hrecVal : isDynVal (.record (some id) vfs) = true := hvf
  simp only [hrecVal, hvf, ↓reduceIte]
  split
  · rename_i fnBody h; rw [hfv] at h; injection h with hEq; rw [hEq] at hm; cases hm
  · rename_i fv' _ h; rw [hfv] at h; injection h with hEq; rw [hEq]
  · rename_i h; rw [hfv] at h; cases h

theorem exprRel_getField_record {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {eTy0 t outTy : Ty} {fts : List (PString × Ty)} {col : PString} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .record fts)
    (hwfRec : WfSubTy Δ ΓK ΓR (.record fts) = true)
    (hlk : lookupField fts col = some t)
    (hspec : (noSurfaceMeth t = true ∧ outTy = t) ∨
      (∃ selfTy fnTy, t = .meth selfTy fnTy ∧ outTy = fnTy ∧
        WfSubTy Δ ΓK ΓR selfTy = true ∧
        strictValidSelfCheck subCheckFuel (.record fts) selfTy = true))
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.getField e1 col) (.getField e2 col) := by
  refine exprRelWith_bind (getFieldCtx Δ col) (getFieldCtx Δ col) he ?_
  intro j hjk w1 v1 v2 _ hv1 hv2 hvRel
  have hrec : interpSlice Δ R j ρT ρK ρR γ1 [] (.record fts) w1 v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvRel
  have hrec0 := hrec
  dsimp only [interpSlice, interpFam] at hrec0
  rw [rawInterp_record] at hrec0
  rcases hrec0 with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, _, _, hfields⟩
  have hvf1 : isDynValFields vfs1 = true := hv1
  have hvf2 : isDynValFields vfs2 = true := hv2
  obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hfields col t hlk
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R (j' + 1) F := fun F hF => (hT F hF).mono_le hjk
    rcases hspec with ⟨hnmT, rfl⟩ | ⟨selfTy, fnTy, rfl, rfl, hwfSelf, hselfChk⟩
    · have htopFv := noSurfaceMeth_semTop hnmT hTj hfvRel
      obtain ⟨hm1, hm2⟩ := topSlice_not_methVal htopFv
      have hs1 := dynStepFn_getField_nonMeth Δ (wBase w1).defs1 σ1 a1 id1 vfs1 col fv1 hvf1 hfv1 hm1
      have hs2 := dynStepFn_getField_nonMeth Δ (wBase w1).defs2 σ2 a2 id2 vfs2 col fv2 hvf2 hfv2 hm2
      refine ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w1,
        hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, ?_⟩
      exact exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hfv1)
        (isDynVal_of_lookupDynFieldExpr hvf2 hfv2)
        ((interpFam Δ R ρT ρK ρR γ1 [] outTy).anti hfvRel)
    · rw [rawInterp_meth] at hfvRel
      rcases hfvRel with ⟨_, ⟨ar, b1, b2, rfl, rfl⟩, hbodyM⟩
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.getField (.record (some id1) vfs1) col) =
          some (σ1, a1, .step (bindDynMethodSelf Δ (.record (some id1) vfs1) (.lam ar b1))) := by
        simp [dynStepFn, isDynVal, hvf1, hfv1]
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.getField (.record (some id2) vfs2) col) =
          some (σ2, a2, .step (bindDynMethodSelf Δ (.record (some id2) vfs2) (.lam ar b2))) := by
        simp [dynStepFn, isDynVal, hvf2, hfv2]
      have hrecTr : interpSlice Δ R j' ρT ρK ρR γ1 [] (.record fts) (trunc1 w1)
          (.record (some id1) vfs1) (.record (some id2) vfs2) :=
        (interpFam Δ R ρT ρK ρR γ1 [] (.record fts)).anti hrec
      have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
        fun F hF => (hT F hF).mono_le (Nat.le_of_lt hjk)
      have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
        fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hjk)
      have hselfRel : interpSlice Δ R j' ρT ρK ρR γ1 [] selfTy (trunc1 w1)
          (.record (some id1) vfs1) (.record (some id2) vfs2) :=
        strictValidSelfCheck_semSub hwfΔ hwfK rfl hwfRec hwfSelf hselfChk henv hTj' hRj' hrecTr
      have hwExtSelf : WExt j' (truncLe (Nat.le_refl j') (trunc1 w1)) (trunc1 w1) := by
        simpa using WExt.refl j' (trunc1 w1)
      have hfnRel := hbodyM ar b1 b2 rfl rfl j' (Nat.le_refl j') (trunc1 w1) hwExtSelf
        (.record (some id1) vfs1) (.record (some id2) vfs2) hselfRel
      exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w1,
        hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
        exprRelWith_val (isDynVal_bindDynMethodSelf Δ _ ar b1)
          (isDynVal_bindDynMethodSelf Δ _ ar b2) hfnRel⟩

theorem exprRel_getField_openRec {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    {eTy0 t : Ty} {s : Schema} {col : PString} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .openRec s)
    (hpw : pairwiseKeyApart ΓK (s.entries.map Prod.fst) = true)
    (hlk : lookupColKey s.entries (.lit col) = some t)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] t wj u1 u2)
      (.getField e1 col) (.getField e2 col) := by
  refine exprRelWith_bind (getFieldCtx Δ col) (getFieldCtx Δ col) he ?_
  intro j _ w1 v1 v2 _ hv1 hv2 hvRel
  have hobj : interpSlice Δ R j ρT ρK ρR γ1 [] (.openRec s) w1 v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvRel
  cases s with
  | mk es tl ord =>
    dsimp only [Schema.entries] at hpw hlk
    have hsyn : lookupKeyFieldSyntax ρK es col = some t :=
      henv.lookupColKey_to_syntax hpw hlk
    dsimp only [interpSlice, interpFam] at hobj
    rw [rawInterp_openRec_iff] at hobj
    rcases hobj with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, _, _, _, hdata, hself⟩
    have hvf1 : isDynValFields vfs1 = true := hv1
    have hvf2 : isDynValFields vfs2 = true := hv2
    have hfa : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] es tl j w1 col =
        some (rawInterp Δ R j (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] t w1) := by
      unfold openRecFieldAt; rw [hsyn]
    obtain ⟨fv1, fv2, hfv1, hfv2, hdisj⟩ := hdata col _ hfa
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      rcases hdisj with ⟨hm1, hm2, hvalRel⟩ | ⟨ar, b1, b2, rfl, rfl, _⟩
      · have hs1 := dynStepFn_getField_nonMeth Δ (wBase w1).defs1 σ1 a1 id1 vfs1 col fv1 hvf1 hfv1 hm1
        have hs2 := dynStepFn_getField_nonMeth Δ (wBase w1).defs2 σ2 a2 id2 vfs2 col fv2 hvf2 hfv2 hm2
        refine ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w1,
          hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, ?_⟩
        exact exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hfv1)
          (isDynVal_of_lookupDynFieldExpr hvf2 hfv2)
          ((interpFam Δ R ρT ρK ρR γ1 [] t).anti hvalRel)
      · have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.getField (.record (some id1) vfs1) col) =
            some (σ1, a1, .step (bindDynMethodSelf Δ (.record (some id1) vfs1) (.lam ar b1))) := by
          simp [dynStepFn, isDynVal, hvf1, hfv1]
        have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.getField (.record (some id2) vfs2) col) =
            some (σ2, a2, .step (bindDynMethodSelf Δ (.record (some id2) vfs2) (.lam ar b2))) := by
          simp [dynStepFn, isDynVal, hvf2, hfv2]
        have hidRel : (wBase (trunc1 w1)).allocBij.Rel id1 id2 := by
          cases hsh with | record hid _ => simpa [wBase_trunc1] using hid
        have hfaJ : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] es tl j' (trunc1 w1) col =
            some (rawInterp Δ R j' (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] t (trunc1 w1)) := by
          unfold openRecFieldAt; rw [hsyn]
        have hfnRel := hself j' (Nat.le_refl j') (trunc1 w1)
          (by simpa using WExt.refl j' (trunc1 w1))
          id1 id2 [] [] hidRel rfl rfl .nil (fun _ h => absurd h (Nat.not_lt_zero _))
          col _ (.lam ar b1) (.lam ar b2) hfaJ
          (by rwa [replaceDynRecExtendFields_nil])
          (by rwa [replaceDynRecExtendFields_nil])
        rw [replaceDynRecExtendFields_nil, replaceDynRecExtendFields_nil] at hfnRel
        exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w1,
          hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
          exprRelWith_val (isDynVal_bindDynMethodSelf Δ _ ar b1)
            (isDynVal_bindDynMethodSelf Δ _ ar b2) hfnRel⟩

theorem exprRel_getFieldDirect_record {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {eTy0 t : Ty} {fts : List (PString × Ty)} {col : PString} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .record fts)
    (hlk : lookupField fts col = some t)
    (hnm : nonMethFieldTy t = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] t wj u1 u2)
      (.getFieldDirect e1 col) (.getFieldDirect e2 col) := by
  refine exprRelWith_bind (getFieldDirectCtx Δ col) (getFieldDirectCtx Δ col) he ?_
  intro j hjk w1 v1 v2 _ hv1 hv2 hvRel
  have hrec : interpSlice Δ R j ρT ρK ρR γ1 [] (.record fts) w1 v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvRel
  dsimp only [interpSlice, interpFam] at hrec
  rw [rawInterp_record] at hrec
  rcases hrec with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, _, _, hfields⟩
  have hvf1 : isDynValFields vfs1 = true := hv1
  have hvf2 : isDynValFields vfs2 = true := hv2
  obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hfields col t hlk
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R (j' + 1) F := fun F hF => (hT F hF).mono_le hjk
    obtain ⟨hm1, hm2⟩ := topSlice_not_methVal (noSurfaceMeth_semTop (nonMethFieldTy_noSurfaceMeth hnm) hTj hfvRel)
    have hs1 := dynStepFn_getFieldDirect_nonMeth Δ (wBase w1).defs1 σ1 a1 id1 vfs1 col fv1 hvf1 hfv1 hm1
    have hs2 := dynStepFn_getFieldDirect_nonMeth Δ (wBase w1).defs2 σ2 a2 id2 vfs2 col fv2 hvf2 hfv2 hm2
    exact ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w1,
      hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
      exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hfv1)
        (isDynVal_of_lookupDynFieldExpr hvf2 hfv2)
        ((interpFam Δ R ρT ρK ρR γ1 [] t).anti hfvRel)⟩

theorem exprRel_getFieldDirect_openRec {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    {eTy0 t : Ty} {s : Schema} {col : PString} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .openRec s)
    (hpw : pairwiseKeyApart ΓK (s.entries.map Prod.fst) = true)
    (hlk : lookupColKey s.entries (.lit col) = some t)
    (hnm : nonMethFieldTy t = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] t wj u1 u2)
      (.getFieldDirect e1 col) (.getFieldDirect e2 col) := by
  refine exprRelWith_bind (getFieldDirectCtx Δ col) (getFieldDirectCtx Δ col) he ?_
  intro j _ w1 v1 v2 _ hv1 hv2 hvRel
  have hobj : interpSlice Δ R j ρT ρK ρR γ1 [] (.openRec s) w1 v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hvRel
  cases s with
  | mk es tl ord =>
    dsimp only [Schema.entries] at hpw hlk
    have hsyn : lookupKeyFieldSyntax ρK es col = some t :=
      henv.lookupColKey_to_syntax hpw hlk
    dsimp only [interpSlice, interpFam] at hobj
    rw [rawInterp_openRec_iff] at hobj
    rcases hobj with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, _, _, hdata, _⟩
    have hvf1 : isDynValFields vfs1 = true := hv1
    have hvf2 : isDynValFields vfs2 = true := hv2
    have hfa : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] es tl j w1 col =
        some (rawInterp Δ R j (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] t w1) := by
      unfold openRecFieldAt; rw [hsyn]
    obtain ⟨fv1, fv2, hfv1, hfv2, hdisj⟩ := hdata col _ hfa
    rcases hdisj with ⟨hm1, hm2, hvalRel⟩ | ⟨_, _, _, _, _, hcm⟩
    · cases j with
      | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
      | succ j' =>
        refine exprRelWith_step_pair rfl ?_
        intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
        intro hsat ha1 ha2
        have hs1 := dynStepFn_getFieldDirect_nonMeth Δ (wBase w1).defs1 σ1 a1 id1 vfs1 col fv1 hvf1 hfv1 hm1
        have hs2 := dynStepFn_getFieldDirect_nonMeth Δ (wBase w1).defs2 σ2 a2 id2 vfs2 col fv2 hvf2 hfv2 hm2
        exact ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w1,
          hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
          exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hfv1)
            (isDynVal_of_lookupDynFieldExpr hvf2 hfv2)
            ((interpFam Δ R ρT ρK ρR γ1 [] t).anti hvalRel)⟩
    · unfold openRecCanBeMeth at hcm
      rw [hsyn] at hcm
      rcases hcm with ⟨_, _, _, _, _, hlam0⟩
      exact False.elim (nonMethFieldTy_not_lam0 t hnm hlam0)

private theorem lookupKeyFieldSyntax_map_lit (ρK : List PString) :
    ∀ (fts : List (PString × Ty)) (col : PString),
      lookupKeyFieldSyntax ρK (fts.map (fun (k, t) => (.lit k, t))) col = lookupField fts col
  | [], _ => rfl
  | (k, t) :: rest, col => by
    dsimp only [List.map, lookupKeyFieldSyntax, evalColKey, lookupField]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupKeyFieldSyntax_map_lit ρK rest col]

def rowLitFieldCtx (Δ : Adts) : FieldListCtx Δ where
  K := DynExpr.rowLit none
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

theorem exprRel_rowLit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {fts : List (PString × Ty)} {fs1 fs2 : List (PString × DynExpr)}
    (hdist : distinctStrings (fts.map Prod.fst) = true)
    (hnmFts : noSurfaceMethFields fts = true)
    (hfst1 : fs1.map Prod.fst = fts.map Prod.fst)
    (hfst2 : fs2.map Prod.fst = fts.map Prod.fst)
    (hfs : ∀ (i : Nat) (ht : i < fts.length) (h1 : i < fs1.length) (h2 : i < fs2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).rel (fs1[i]'h1).2 (fs2[i]'h2).2) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 []
          (.row (.mk (fts.map (fun (nm, t) => (.lit nm, t))) .closed false)) wj u1 u2)
      (.rowLit none fs1) (.rowLit none fs2) := by
  let Rs := fts.map (fun (nm, ft) => (nm, interpFam Δ R ρT ρK ρR γ1 [] ft))
  have hRsFst : Rs.map Prod.fst = fts.map Prod.fst :=
    map_fst_pair_keep (interpFam Δ R ρT ρK ρR γ1 []) fts
  have hRsLen : Rs.length = fts.length := List.length_map _
  refine exprRel_fieldList (rowLitFieldCtx Δ) (rowLitFieldCtx Δ) Rs
    (hfst1.trans hRsFst.symm) (hfst2.trans hRsFst.symm)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      have ht : i < fts.length := hRsLen ▸ hi
      simpa [Rs] using hfs i ht h1 h2 j hjk w1 hkeep1) ?_
  intro j hjk w1 vfs1 vfs2 _ hvFst1 hvFst2 hvVal1 hvVal2 hvRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.rowLit none vfs1) =
        some (σ1, a1 + 1, .step (.rowLit (some a1) vfs1)) := by
      simp [dynStepFn, dynStepFieldList_allVals_forall Δ _ σ1 a1 hvVal1]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.rowLit none vfs2) =
        some (σ2, a2 + 1, .step (.rowLit (some a2) vfs2)) := by
      simp [dynStepFn, dynStepFieldList_allVals_forall Δ _ σ2 a2 hvVal2]
    refine ⟨σ2, a2 + 1, .rowLit (some a2) vfs2, σ1, a1 + 1, .rowLit (some a1) vfs1, w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
    refine exprRelWith_val (by simp [isDynVal, isDynValFields_of_forall hvVal1])
      (by simp [isDynVal, isDynValFields_of_forall hvVal2]) ?_
    have hvf1 : vfs1.map Prod.fst = fts.map Prod.fst := hvFst1.trans hRsFst
    have hvf2 : vfs2.map Prod.fst = fts.map Prod.fst := hvFst2.trans hRsFst
    have hkeys : vfs1.map Prod.fst = vfs2.map Prod.fst := hvf1.trans hvf2.symm
    have hl1 : vfs1.length = fts.length := by have := congrArg List.length hvf1; simpa using this
    have hl2 : vfs2.length = fts.length := by have := congrArg List.length hvf2; simpa using this
    have hIdxRel : ∀ (i : Nat) (ht : i < fts.length) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
        interpSlice Δ R j' ρT ρK ρR γ1 [] (fts[i]'ht).2 w' (vfs1[i]'h1).2 (vfs2[i]'h2).2 := by
      intro i ht h1 h2
      have hiR : i < Rs.length := hRsLen.symm ▸ ht
      have h0 : (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).rel (j' + 1) w1 (vfs1[i]'h1).2 (vfs2[i]'h2).2 := by
        simpa [Rs] using hvRel i hiR h1 h2
      exact (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'ht).2).anti h0)
    have hsh : ValShapeSim (wBase w').allocBij (wBase w').locBij
        (.rowLit (some a1) vfs1) (.rowLit (some a2) vfs2) :=
      .rowLit hidRel (valShapeSimFields_of_idx hkeys
        (fun i h1 h2 => (interpFam Δ R ρT ρK ρR γ1 [] (fts[i]'(hl1 ▸ h1)).2).shape
          (hIdxRel i (hl1 ▸ h1) h1 h2)))
    have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
      fun F hF => (hT F hF).mono_le (Nat.le_of_lt hjk)
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_row]
    refine ⟨hsh, a1, a2, vfs1, vfs2, rfl, rfl, hvf1.symm ▸ hdist, hkeys, ?_, ?_, ?_⟩
    · intro i h1 h2
      have ht : i < fts.length := hl1 ▸ h1
      have hlkFt := lookupField_getElem_of_distinct i ht hdist
      have hnmFt := noSurfaceMeth_of_lookupField hnmFts hlkFt
      exact noSurfaceMeth_semTop hnmFt hTj' (hIdxRel i ht h1 h2)
    · intro col ft hsyn
      rw [lookupKeyFieldSyntax_map_lit] at hsyn
      obtain ⟨i, ht, hftEq⟩ := lookupField_to_idx hsyn
      have h1 : i < vfs1.length := hl1.symm ▸ ht
      have h2 : i < vfs2.length := hl2.symm ▸ ht
      have hk1 : (vfs1[i]'h1).1 = col := by
        have := congrArg (·[i]?) hvf1
        simp [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem ht, hftEq] at this
        exact this
      have hk2 : (vfs2[i]'h2).1 = col := by
        have := congrArg (·[i]?) hvf2
        simp [List.getElem?_map, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem ht, hftEq] at this
        exact this
      have hlk1 := lookupDynFieldExpr_getElem_of_distinct i h1 (hvf1.symm ▸ hdist)
      have hlk2 := lookupDynFieldExpr_getElem_of_distinct i h2 (hvf2.symm ▸ hdist)
      rw [hk1] at hlk1; rw [hk2] at hlk2
      have hRel := hIdxRel i ht h1 h2
      rw [hftEq] at hRel
      exact ⟨(vfs1[i]'h1).2, (vfs2[i]'h2).2, hlk1, hlk2, hRel⟩
    · intro col fv1 hlk1
      rw [lookupKeyFieldSyntax_map_lit]
      obtain ⟨i, h1, hEq⟩ := lookupDynFieldExpr_to_idx hlk1
      have ht : i < fts.length := hl1 ▸ h1
      have hkEq : (fts[i]'ht).1 = col := by
        have := congrArg (·[i]?) hvf1.symm
        simp [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem ht, hEq] at this
        exact this
      have hlkFt := lookupField_getElem_of_distinct i ht hdist
      rw [hkEq] at hlkFt
      simp [hlkFt]

theorem exprRel_rowLit1 {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {colTy valTy outTy : Ty} {c1 c2 e1 e2 : DynExpr}
    (hnmVal : noSurfaceMeth valTy = true)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hspec : (∃ ck, colTy = .singStr ck ∧ outTy = .row (.mk [(ck, valTy)] .closed false)) ∨
      (strictSubCheck subCheckFuel colTy .str = true ∧ outTy = .row (.mk [] (.slush valTy) false)))
    (hc : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2)
    (he : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] valTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.rowLit1 c1 e1) (.rowLit1 c2 e2) := by
  refine exprRel_bind2 DynExpr.rowLit1 DynExpr.rowLit1
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] colTy)
    (interpFam Δ R ρT ρK ρR γ1 [] valTy) hc he ?_
  intro j hjk w2 vc1 vc2 vv1 vv2 _ hvc1 _ hvv1 hvv2 hcRel hvRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hvRel' : interpSlice Δ R j' ρT ρK ρR γ1 [] valTy w' vv1 vv2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] valTy).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] valTy).anti hvRel)
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R (j' + 1) F := fun F hF => (hT F hF).mono_le hjk
    have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R (j' + 1) rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
    have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hTj F hF).mono_le (Nat.le_succ _)
    have htopV : topSlice Δ R j' w' vv1 vv2 := noSurfaceMeth_semTop hnmVal hTj' hvRel'
    have hvSh := (interpFam Δ R ρT ρK ρR γ1 [] valTy).shape hvRel'
    rcases hspec with ⟨ck, rfl, rfl⟩ | ⟨hsubStr, rfl⟩
    · dsimp only [interpFam] at hcRel
      rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowLit1 (.lit (.str (evalColKey ρK ck))) vv1) =
          some (σ1, a1 + 1, .step (.rowLit (some a1) [(evalColKey ρK ck, vv1)])) := by
        simp [dynStepFn, isDynVal, hvv1]
      have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowLit1 (.lit (.str (evalColKey ρK ck))) vv2) =
          some (σ2, a2 + 1, .step (.rowLit (some a2) [(evalColKey ρK ck, vv2)])) := by
        simp [dynStepFn, isDynVal, hvv2]
      refine ⟨σ2, a2 + 1, .rowLit (some a2) [(evalColKey ρK ck, vv2)],
        σ1, a1 + 1, .rowLit (some a1) [(evalColKey ρK ck, vv1)], w',
        hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
      refine exprRelWith_val (by simp [isDynVal, isDynValFields, hvv1])
        (by simp [isDynVal, isDynValFields, hvv2]) ?_
      dsimp only [interpSlice, interpFam]
      rw [rawInterp_row]
      refine ⟨.rowLit hidRel (.cons (evalColKey ρK ck) hvSh .nil),
        a1, a2, [(evalColKey ρK ck, vv1)], [(evalColKey ρK ck, vv2)],
        rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro i h1 _
        cases i with
        | zero => exact htopV
        | succ _ => simp at h1
      · intro col ft hsyn
        dsimp only [lookupKeyFieldSyntax] at hsyn
        by_cases heq : (evalColKey ρK ck == col) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hsyn
          subst hsyn
          exact ⟨vv1, vv2, by simp [lookupDynFieldExpr, heq], by simp [lookupDynFieldExpr, heq], hvRel'⟩
        · simp [heq] at hsyn
      · intro col fv1 hlk1
        dsimp only [lookupDynFieldExpr] at hlk1
        by_cases heq : (evalColKey ρK ck == col) = true
        · simp [lookupKeyFieldSyntax, heq]
        · simp [heq] at hlk1
    · have hstr : interpSlice Δ R (j' + 1) ρT ρK ρR γ1 [] .str w2 vc1 vc2 :=
        strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
      dsimp only [interpSlice, interpFam] at hstr
      rw [rawInterp_str] at hstr
      rcases hstr with ⟨s, rfl, rfl⟩
      have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowLit1 (.lit (.str s)) vv1) =
          some (σ1, a1 + 1, .step (.rowLit (some a1) [(s, vv1)])) := by
        simp [dynStepFn, isDynVal, hvv1]
      have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowLit1 (.lit (.str s)) vv2) =
          some (σ2, a2 + 1, .step (.rowLit (some a2) [(s, vv2)])) := by
        simp [dynStepFn, isDynVal, hvv2]
      refine ⟨σ2, a2 + 1, .rowLit (some a2) [(s, vv2)], σ1, a1 + 1, .rowLit (some a1) [(s, vv1)], w',
        hs2, .single rfl hs1, hkeep', hsat', by omega, by omega, ?_⟩
      refine exprRelWith_val (by simp [isDynVal, isDynValFields, hvv1])
        (by simp [isDynVal, isDynValFields, hvv2]) ?_
      dsimp only [interpSlice, interpFam]
      rw [rawInterp_row]
      refine ⟨.rowLit hidRel (.cons s hvSh .nil), a1, a2, [(s, vv1)], [(s, vv2)],
        rfl, rfl, rfl, rfl, ?_, (fun _ _ h => nomatch h), ?_⟩
      · intro i h1 _
        cases i with
        | zero => exact htopV
        | succ _ => simp at h1
      · intro col fv1 fv2 _ hlk1 hlk2
        dsimp only [lookupDynFieldExpr] at hlk1 hlk2
        by_cases heq : (s == col) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk1 hlk2
          subst hlk1; subst hlk2; exact hvRel'
        · simp [heq] at hlk1

theorem exprRel_rowGet {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {rowTy0 colTy outTy : Ty} {s : Schema} {r1 r2 c1 c2 : DynExpr}
    (hunf : unfoldRefineHead rowTy0 = .row s)
    (hwfSch : WfSubSchema Δ ΓK ΓR s = true)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hspec :
      (∃ ck, colTy = .singStr ck ∧ lookupColKey s.entries ck = some outTy) ∨
      (slushApartTy ΓK ΓR colTy s = some outTy) ∨
      (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
        outTy = schemaSlushRetTy s u))
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rowTy0).rel r1 r2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.rowGet r1 c1) (.rowGet r2 c2) := by
  refine exprRel_bind2 DynExpr.rowGet DynExpr.rowGet
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] rowTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] colTy) hr hc ?_
  intro j hjk w2 vr1 vr2 vc1 vc2 _ hvr1 hvr2 _ _ hrRel0 hcRel
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row s) w2 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  cases s with
  | mk es tl ord =>
    have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
      simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch; exact hwfSch.1.1.1.1.1
    rcases hspec with ⟨ck, rfl, hlkCk⟩ | hslAp | ⟨u, htlEq, hsubStr, rfl⟩
    · dsimp only [interpFam] at hcRel
      rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      have hsyn := henv.lookupColKey_to_syntax hpw hlkCk
      dsimp only [interpSlice, interpFam] at hrow
      rw [rawInterp_row] at hrow
      rcases hrow with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, _, _, hexp, _⟩
      have hvf1 : isDynValFields vfs1 = true := hvr1
      have hvf2 : isDynValFields vfs2 = true := hvr2
      obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hexp (evalColKey ρK ck) outTy hsyn
      cases j with
      | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
      | succ j' =>
        refine exprRelWith_step_pair rfl ?_
        intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
        intro hsat ha1 ha2
        have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowGet (.rowLit (some id1) vfs1) (.lit (.str (evalColKey ρK ck)))) =
            some (σ1, a1, .step fv1) := by
          simp [dynStepFn, isDynVal, hvf1, hfv1]
        have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowGet (.rowLit (some id2) vfs2) (.lit (.str (evalColKey ρK ck)))) =
            some (σ2, a2, .step fv2) := by
          simp [dynStepFn, isDynVal, hvf2, hfv2]
        exact ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w2,
          hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
          exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hfv1)
            (isDynVal_of_lookupDynFieldExpr hvf2 hfv2)
            ((interpFam Δ R ρT ρK ρR γ1 [] outTy).anti hfvRel)⟩
    · obtain ⟨ck, rfl, htlSl, hapCk⟩ := slushApartTy_some hslAp
      dsimp only [Schema.tail, Schema.entries] at htlSl hapCk
      subst htlSl
      dsimp only [interpFam] at hcRel
      rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      have hsynNone := henv.keyApartFromSchema_none hapCk
      dsimp only [interpSlice, interpFam] at hrow
      rw [rawInterp_row] at hrow
      rcases hrow with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, hkeys, _, _, htail⟩
      have hvf1 : isDynValFields vfs1 = true := hvr1
      have hvf2 : isDynValFields vfs2 = true := hvr2
      let colS := evalColKey ρK ck
      have hisEq := lookupDynFieldExpr_isSome_eq_of_same_keys colS hkeys
      cases hlk1 : lookupDynFieldExpr vfs1 colS <;> cases hlk2 : lookupDynFieldExpr vfs2 colS
      · cases j with
        | zero => exact exprRelWith_err_pair rfl (fun _ h => nomatch h)
        | succ j' =>
          refine exprRelWith_err_pair rfl ?_
          intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
          intro hsat ha1 ha2
          have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowGet (.rowLit (some id1) vfs1) (.lit (.str colS))) =
              some (σ1, a1, .err .columnNotFound none) := by
            simp [dynStepFn, isDynVal, hvf1, hlk1]
          have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowGet (.rowLit (some id2) vfs2) (.lit (.str colS))) =
              some (σ2, a2, .err .columnNotFound none) := by
            simp [dynStepFn, isDynVal, hvf2, hlk2]
          exact ⟨σ2, a2, .columnNotFound, none, σ1, a1, _, σ1, a1, none, trunc1 w2,
            herr2, .refl _ _ _, rfl, herr1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
            by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, trivial⟩
      · rw [hlk1, hlk2] at hisEq; cases hisEq
      · rw [hlk1, hlk2] at hisEq; cases hisEq
      · rename_i fv1 fv2
        have hfvRel := htail colS fv1 fv2 hsynNone hlk1 hlk2
        cases j with
        | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
        | succ j' =>
          refine exprRelWith_step_pair rfl ?_
          intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
          intro hsat ha1 ha2
          have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowGet (.rowLit (some id1) vfs1) (.lit (.str colS))) =
              some (σ1, a1, .step fv1) := by
            simp [dynStepFn, isDynVal, hvf1, hlk1]
          have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowGet (.rowLit (some id2) vfs2) (.lit (.str colS))) =
              some (σ2, a2, .step fv2) := by
            simp [dynStepFn, isDynVal, hvf2, hlk2]
          exact ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w2,
            hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
            by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
            exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hlk1)
              (isDynVal_of_lookupDynFieldExpr hvf2 hlk2)
              ((interpFam Δ R ρT ρK ρR γ1 [] outTy).anti hfvRel)⟩
    · dsimp only [Schema.tail] at htlEq
      subst htlEq
      have hstr : interpSlice Δ R j ρT ρK ρR γ1 [] .str w2 vc1 vc2 :=
        strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
      dsimp only [interpSlice, interpFam] at hstr
      rw [rawInterp_str] at hstr
      rcases hstr with ⟨colS, rfl, rfl⟩
      obtain ⟨id1, id2, vfs1, vfs2, rfl, rfl, hkeys, hslLookup⟩ :=
        row_lookup_schemaSlushRetTy hwfΔ hwfK hwfSch henv hTj hRj hrow
      have hvf1 : isDynValFields vfs1 = true := hvr1
      have hvf2 : isDynValFields vfs2 = true := hvr2
      have hisEq := lookupDynFieldExpr_isSome_eq_of_same_keys colS hkeys
      cases hlk1 : lookupDynFieldExpr vfs1 colS <;> cases hlk2 : lookupDynFieldExpr vfs2 colS
      · cases j with
        | zero => exact exprRelWith_err_pair rfl (fun _ h => nomatch h)
        | succ j' =>
          refine exprRelWith_err_pair rfl ?_
          intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
          intro hsat ha1 ha2
          have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowGet (.rowLit (some id1) vfs1) (.lit (.str colS))) =
              some (σ1, a1, .err .columnNotFound none) := by
            simp [dynStepFn, isDynVal, hvf1, hlk1]
          have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowGet (.rowLit (some id2) vfs2) (.lit (.str colS))) =
              some (σ2, a2, .err .columnNotFound none) := by
            simp [dynStepFn, isDynVal, hvf2, hlk2]
          exact ⟨σ2, a2, .columnNotFound, none, σ1, a1, _, σ1, a1, none, trunc1 w2,
            herr2, .refl _ _ _, rfl, herr1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
            by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, trivial⟩
      · rw [hlk1, hlk2] at hisEq; cases hisEq
      · rw [hlk1, hlk2] at hisEq; cases hisEq
      · rename_i fv1 fv2
        have hfvRel := hslLookup colS fv1 fv2 hlk1 hlk2
        cases j with
        | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
        | succ j' =>
          refine exprRelWith_step_pair rfl ?_
          intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
          intro hsat ha1 ha2
          have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowGet (.rowLit (some id1) vfs1) (.lit (.str colS))) =
              some (σ1, a1, .step fv1) := by
            simp [dynStepFn, isDynVal, hvf1, hlk1]
          have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowGet (.rowLit (some id2) vfs2) (.lit (.str colS))) =
              some (σ2, a2, .step fv2) := by
            simp [dynStepFn, isDynVal, hvf2, hlk2]
          exact ⟨σ2, a2, fv2, σ1, a1, fv1, trunc1 w2,
            hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
            by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
            exprRelWith_val (isDynVal_of_lookupDynFieldExpr hvf1 hlk1)
              (isDynVal_of_lookupDynFieldExpr hvf2 hlk2)
              ((interpFam Δ R ρT ρK ρR γ1 [] (schemaSlushRetTy (.mk es (.slush u) ord) u)).anti hfvRel)⟩

theorem exprRel_rowHas {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {rowTy0 colTy : Ty} {s : Schema} {r1 r2 c1 c2 : DynExpr}
    (hunf : unfoldRefineHead rowTy0 = .row s)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hsubStr : strictSubCheck subCheckFuel colTy .str = true)
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rowTy0).rel r1 r2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .bool wj u1 u2)
      (.rowHas r1 c1) (.rowHas r2 c2) := by
  refine exprRel_bind2 DynExpr.rowHas DynExpr.rowHas
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] rowTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] colTy) hr hc ?_
  intro j hjk w2 vr1 vr2 vc1 vc2 _ hvr1 hvr2 _ _ hrRel0 hcRel
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row s) w2 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  have hstr : interpSlice Δ R j ρT ρK ρR γ1 [] .str w2 vc1 vc2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hcRel
  dsimp only [interpSlice, interpFam] at hstr
  rw [rawInterp_str] at hstr
  rcases hstr with ⟨colS, rfl, rfl⟩
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at hrow
    rw [rawInterp_row] at hrow
    rcases hrow with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, hkeys, _, _, _⟩
    have hvf1 : isDynValFields vfs1 = true := hvr1
    have hvf2 : isDynValFields vfs2 = true := hvr2
    have hisEq := lookupDynFieldExpr_isSome_eq_of_same_keys colS hkeys
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowHas (.rowLit (some id1) vfs1) (.lit (.str colS))) =
          some (σ1, a1, .step (.lit (.bool (lookupDynFieldExpr vfs1 colS).isSome))) := by
        simp [dynStepFn, isDynVal, hvf1]
      have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowHas (.rowLit (some id2) vfs2) (.lit (.str colS))) =
          some (σ2, a2, .step (.lit (.bool (lookupDynFieldExpr vfs1 colS).isSome))) := by
        rw [hisEq]; simp [dynStepFn, isDynVal, hvf2]
      exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w2,
        hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
        exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨_, rfl, rfl⟩)⟩

def rowColCountCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.rowColCount
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_rowColCount {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {rowTy0 : Ty} {s : Schema} {r1 r2 : DynExpr}
    (hunf : unfoldRefineHead rowTy0 = .row s)
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rowTy0).rel r1 r2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .num wj u1 u2)
      (.rowColCount r1) (.rowColCount r2) := by
  refine exprRelWith_bind (rowColCountCtx Δ) (rowColCountCtx Δ) hr ?_
  intro j _ w1 vr1 vr2 _ hvr1 hvr2 hrRel0
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row s) w1 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at hrow
    rw [rawInterp_row] at hrow
    rcases hrow with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, hkeys, _, _, _⟩
    have hlen : vfs1.length = vfs2.length := by have := congrArg List.length hkeys; simpa using this
    have hvf1 : isDynValFields vfs1 = true := hvr1
    have hvf2 : isDynValFields vfs2 = true := hvr2
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.rowColCount (.rowLit (some id1) vfs1)) =
          some (σ1, a1, .step (.lit (.num (mkExact (Int.ofNat vfs1.length) 1)))) := by
        simp [dynStepFn, isDynVal, hvf1]
      have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.rowColCount (.rowLit (some id2) vfs2)) =
          some (σ2, a2, .step (.lit (.num (mkExact (Int.ofNat vfs1.length) 1)))) := by
        rw [hlen]; simp [dynStepFn, isDynVal, hvf2]
      exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w1,
        hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w1), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
        exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨_, rfl, rfl⟩)⟩

private theorem evalDynRowColNameN_congr {vfs1 vfs2 : List (PString × DynExpr)} (nv : NumVal)
    (hkeys : vfs1.map Prod.fst = vfs2.map Prod.fst) :
    evalDynRowColNameN vfs1 nv = evalDynRowColNameN vfs2 nv := by
  have hlen : vfs1.length = vfs2.length := by have := congrArg List.length hkeys; simpa using this
  unfold evalDynRowColNameN
  rw [hlen]
  cases checkExactIndex nv vfs2.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    have hm := congrArg (·[i]?) hkeys
    simp only [List.getElem?_map] at hm
    cases h1 : vfs1[i]? <;> cases h2 : vfs2[i]?
    · rfl
    · rw [h1, h2] at hm; cases hm
    · rw [h1, h2] at hm; cases hm
    · rename_i p1 p2
      rcases p1 with ⟨c1, _⟩
      rcases p2 with ⟨c2, _⟩
      rw [h1, h2] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      rfl

theorem exprRel_rowColNameN {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {rowTy0 idxTy : Ty} {s : Schema} {r1 r2 i1 i2 : DynExpr}
    (hunf : unfoldRefineHead rowTy0 = .row s)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rowTy0).rel r1 r2)
    (hi : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel i1 i2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .str wj u1 u2)
      (.rowColNameN r1 i1) (.rowColNameN r2 i2) := by
  refine exprRel_bind2 DynExpr.rowColNameN DynExpr.rowColNameN
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] rowTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy) hr hi ?_
  intro j hjk w2 vr1 vr2 vi1 vi2 _ hvr1 hvr2 _ _ hrRel0 hiRel
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row s) w2 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w2 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hiRel
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at hrow
    rw [rawInterp_row] at hrow
    rcases hrow with ⟨_, id1, id2, vfs1, vfs2, rfl, rfl, _, hkeys, _, _, _⟩
    have hvf1 : isDynValFields vfs1 = true := hvr1
    have hvf2 : isDynValFields vfs2 = true := hvr2
    have hEqEv := evalDynRowColNameN_congr nv hkeys
    cases hev1 : evalDynRowColNameN vfs1 nv with
    | ok c =>
      have hev2 : evalDynRowColNameN vfs2 nv = .ok c := hEqEv.symm.trans hev1
      cases j with
      | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
      | succ j' =>
        refine exprRelWith_step_pair rfl ?_
        intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
        intro hsat ha1 ha2
        have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowColNameN (.rowLit (some id1) vfs1) (.lit (.num nv))) =
            some (σ1, a1, .step (.lit (.str c))) := by
          simp [dynStepFn, isDynVal, hvf1, hev1]
        have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowColNameN (.rowLit (some id2) vfs2) (.lit (.num nv))) =
            some (σ2, a2, .step (.lit (.str c))) := by
          simp [dynStepFn, isDynVal, hvf2, hev2]
        exact ⟨σ2, a2, _, σ1, a1, _, trunc1 w2,
          hs2, .single rfl hs1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
          exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_str]; exact ⟨c, rfl, rfl⟩)⟩
    | error err =>
      have hev2 : evalDynRowColNameN vfs2 nv = .error err := hEqEv.symm.trans hev1
      cases j with
      | zero => exact exprRelWith_err_pair rfl (fun _ h => nomatch h)
      | succ j' =>
        refine exprRelWith_err_pair rfl ?_
        intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
        intro hsat ha1 ha2
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rowColNameN (.rowLit (some id1) vfs1) (.lit (.num nv))) =
            some (σ1, a1, .err err none) := by
          simp [dynStepFn, isDynVal, hvf1, hev1]
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rowColNameN (.rowLit (some id2) vfs2) (.lit (.num nv))) =
            some (σ2, a2, .err err none) := by
          simp [dynStepFn, isDynVal, hvf2, hev2]
        exact ⟨σ2, a2, err, none, σ1, a1, _, σ1, a1, none, trunc1 w2,
          herr2, .refl _ _ _, rfl, herr1, WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
          by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, trivial⟩

def allocRefCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.allocRef
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_allocRef {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {initTy ty : Ty} {i1 i2 : DynExpr}
    (hnm : noSurfaceMeth ty = true)
    (hwfInit : WfSubTy Δ ΓK ΓR initTy = true)
    (hwfTy : WfSubTy Δ ΓK ΓR ty = true)
    (hsub : strictSubCheck subCheckFuel initTy ty = true)
    (hi : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] initTy).rel i1 i2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.ref ty) wj u1 u2)
      (.allocRef i1) (.allocRef i2) := by
  refine exprRelWith_bind (allocRefCtx Δ) (allocRefCtx Δ) hi ?_
  intro j hjk w1 v1 v2 _ hv1 hv2 hvInit
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have hvTy : interpSlice Δ R j ρT ρK ρR γ1 [] ty w1 v1 v2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfInit hwfTy hsub henv hTj hRj hvInit
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    have hvTr := (interpFam Δ R ρT ρK ρR γ1 [] ty).anti hvTy
    obtain ⟨w', hkeep', hsat', ha1', ha2', hrefInv⟩ :=
      stepAllocRefSome (interpFam Δ R ρT ρK ρR γ1 [] ty) hsat hvTr
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.allocRef v1) =
        some (σ1 ++ [.refCell (some v1)], a1, .step (.refVal σ1.length)) := by
      simp [dynStepFn, hv1]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.allocRef v2) =
        some (σ2 ++ [.refCell (some v2)], a2, .step (.refVal σ2.length)) := by
      simp [dynStepFn, hv2]
    exact ⟨_, a2, .refVal σ2.length, _, a1, .refVal σ1.length, w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega,
      exprRelWith_val rfl rfl
        (interpSlice_of_hasRefInv hnm (fun F hF => (hTj F hF).mono_le (Nat.le_succ _)) hrefInv)⟩

theorem exprRel_allocUninit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {ty : Ty} (hnm : noSurfaceMeth ty = true) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.ref ty) wj u1 u2)
      .allocUninit .allocUninit := by
  cases k with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ k' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hkEq σ1 σ2 a1 a2; cases hkEq; dsimp only
    intro hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', ha1', ha2', hrefInv⟩ :=
      stepAllocRefNone (interpFam Δ R ρT ρK ρR γ1 [] ty) hsat
    exact ⟨_, a2, .refVal σ2.length, _, a1, .refVal σ1.length, w',
      rfl, .single rfl rfl, hkeep', hsat', by omega, by omega,
      exprRelWith_val rfl rfl
        (interpSlice_of_hasRefInv hnm (fun F hF => (hT F hF).mono_le (Nat.le_succ _)) hrefInv)⟩

def derefCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.deref
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem stepSimWith_step_pair
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k' : Nat} {w1 : World (k' + 1)}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {σ1 σ2 σ1' σ2' : DynStore} {a1 a2 a1' a2' : Nat}
    {e1 e2 e1' e2' : DynExpr} {w' : World k'}
    (hnv2 : isDynVal e2 = false)
    (hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 e2 = some (σ2', a2', .step e2'))
    (hs1 : DynStepFnPlus Δ (wBase w1).defs1 σ1 a1 e1 σ1' a1' e1')
    (hkeep : WExtKeepDefs k' (trunc1 w1) w')
    (hsat' : StoreSat k' w' σ1' σ2')
    (ha1' : (wBase w').alloc1 ≤ a1')
    (ha2' : (wBase w').alloc2 ≤ a2')
    (hcont : exprRelWith errRel Δ k' w' Q e1' e2') :
    stepSimWith errRel Δ (k' + 1) w1 Q σ1 σ2 a1 a2 e1 e2 := by
  dsimp only [stepSimWith]
  simp only [hnv2, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨(σ2', a2', .step e2'), hs2⟩, ?_, ?_⟩
  · intro σ2'' a2'' e2'' hs2'
    rw [hs2] at hs2'
    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2'
    rcases hs2' with ⟨rfl, rfl, rfl⟩
    exact ⟨σ1', a1', e1', w', hs1, hkeep, hsat', ha1', ha2',
      hcont σ1' σ2' a1' a2' hsat' ha1' ha2'⟩
  · intro σ2'' a2'' err optV2 hs2'
    rw [hs2] at hs2'
    simp only [Option.some.injEq, Prod.mk.injEq] at hs2'
    nomatch hs2'.2.2

theorem stepSimWith_err_pair
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k' : Nat} {w1 : World (k' + 1)}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {σ1 σ2 σ1' σ2' : DynStore} {a1 a2 a1' a2' : Nat}
    {e1 e2 : DynExpr} {err : DynErr} {optV1 optV2 : Option DynExpr} {w' : World k'}
    (hnv1 : isDynVal e1 = false)
    (hnv2 : isDynVal e2 = false)
    (hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 e2 = some (σ2', a2', .err err optV2))
    (hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 e1 = some (σ1', a1', .err err optV1))
    (hkeep : WExtKeepDefs k' (trunc1 w1) w')
    (hsat' : StoreSat k' w' σ1' σ2')
    (ha1' : (wBase w').alloc1 ≤ a1')
    (ha2' : (wBase w').alloc2 ≤ a2')
    (hpay : ErrPayloadRel (errRel k') w' optV1 optV2) :
    stepSimWith errRel Δ (k' + 1) w1 Q σ1 σ2 a1 a2 e1 e2 := by
  dsimp only [stepSimWith]
  simp only [hnv2, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨(σ2', a2', .err err optV2), hs2⟩, ?_, ?_⟩
  · intro σ2'' a2'' e2'' hs2'
    rw [hs2] at hs2'
    simp only [Option.some.injEq, Prod.mk.injEq] at hs2'
    nomatch hs2'.2.2
  · intro σ2'' a2'' err' optV2' hs2'
    rw [hs2] at hs2'
    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.err.injEq] at hs2'
    rcases hs2' with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨σ1, a1, e1, σ1', a1', optV1, w', .refl _ _ _, hnv1, hs1, hkeep, hsat', ha1', ha2', hpay⟩

theorem exprRel_deref {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy0 ty : Ty} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .ref ty)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] ty wj u1 u2)
      (.deref e1) (.deref e2) := by
  refine exprRelWith_bind (derefCtx Δ) (derefCtx Δ) he ?_
  intro j _ w1 vr1 vr2 _ _ _ hrRel0
  dsimp only [derefCtx]
  have hrefTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.ref ty) w1 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  obtain ⟨l1, l2, rfl, rfl, hrefInv⟩ := hasRefInv_of_interpSlice hrefTy
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    rcases hrefInv.deref hsat with ⟨hs1, hs2⟩ | ⟨v1, v2, hs1, hs2, hvRel⟩
    · have herr2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.deref (.refVal l2)) =
          some (σ2, a2, .err .uninitialized none) := by simp [dynStepFn, isDynVal, hs2]
      have herr1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.deref (.refVal l1)) =
          some (σ1, a1, .err .uninitialized none) := by simp [dynStepFn, isDynVal, hs1]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
    · have hvSh := (interpFam Δ R ρT ρK ρR γ1 [] ty).shape hvRel
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.deref (.refVal l2)) =
          some (σ2, a2, .step v2) := by simp [dynStepFn, isDynVal, hs2]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.deref (.refVal l1)) =
          some (σ1, a1, .step v1) := by simp [dynStepFn, isDynVal, hs1]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val hvSh.isDynVal_left hvSh.isDynVal_right hvRel)

theorem exprRel_setRef {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {rTy0 vTy ty : Ty} {r1 r2 e1 e2 : DynExpr}
    (hunf : unfoldRefineHead rTy0 = .ref ty)
    (hwfV : WfSubTy Δ ΓK ΓR vTy = true)
    (hwfTy : WfSubTy Δ ΓK ΓR ty = true)
    (hsub : strictSubCheck subCheckFuel vTy ty = true)
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rTy0).rel r1 r2)
    (hv : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] vTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .nothing wj u1 u2)
      (.setRef r1 e1) (.setRef r2 e2) := by
  refine exprRel_bind2 DynExpr.setRef DynExpr.setRef
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (fun hv0 hnv hs => by simp [dynStepFn, hv0, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] rTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] vTy) hr hv ?_
  intro j hjk w2 vr1 vr2 vv1 vv2 _ _ _ hvv1 hvv2 hrRel0 hvRel0
  have hrefTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.ref ty) w2 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  obtain ⟨l1, l2, rfl, rfl, hrefInv⟩ := hasRefInv_of_interpSlice hrefTy
  have hvTy : interpSlice Δ R j ρT ρK ρR γ1 [] ty w2 vv1 vv2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfV hwfTy hsub henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hvRel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hvTr := (interpFam Δ R ρT ρK ρR γ1 [] ty).anti hvTy
    have hsat' := stepSetRef hsat hrefInv hvTr
    have hcell1 : ∃ opt1, σ1[l1]? = some (.refCell opt1) := by
      rcases hrefInv.deref hsat with ⟨hs1, _⟩ | ⟨_, _, hs1, _, _⟩
      · exact ⟨none, hs1⟩
      · exact ⟨_, hs1⟩
    have hcell2 : ∃ opt2, σ2[l2]? = some (.refCell opt2) := by
      rcases hrefInv.deref hsat with ⟨_, hs2⟩ | ⟨_, _, _, hs2, _⟩
      · exact ⟨none, hs2⟩
      · exact ⟨_, hs2⟩
    rcases hcell1 with ⟨opt1, hopt1⟩
    rcases hcell2 with ⟨opt2, hopt2⟩
    have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.setRef (.refVal l2) vv2) =
        some (σ2.set l2 (.refCell (some vv2)), a2, .step (.lit .nothing)) := by
      simp [dynStepFn, isDynVal, hvv2, hopt2]
    have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.setRef (.refVal l1) vv1) =
        some (σ1.set l1 (.refCell (some vv1)), a1, .step (.lit .nothing)) := by
      simp [dynStepFn, isDynVal, hvv1, hopt1]
    exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
      (WExtKeepDefs.refl j' (trunc1 w2)) hsat'
      (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      (exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_nothing]; exact ⟨rfl, rfl⟩))

def rawArrayLitArgCtx (Δ : Adts) : ArgListCtx Δ where
  K := DynExpr.rawArrayLit
  nonVal := fun _ => rfl
  mapStep := fun _ _ h => by simp [dynStepFn, h]
  mapErr := fun _ _ h => by simp [dynStepFn, h]

private theorem forall2_of_getElem {α β : Type} (P : α → β → Prop) :
    ∀ {xs : List α} {ys : List β},
      xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), P (xs[i]'h1) (ys[i]'h2)) →
      List.Forall₂ P xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, hlen, hp =>
    .cons (hp 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall2_of_getElem P (Nat.succ.inj hlen)
        (fun i h1 h2 => hp (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

private theorem forall2_getElem_of_lt {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys →
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        P (xs[i]'h1) (ys[i]'h2)
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons hp _, 0, _, _ => hp
  | _ :: _, _ :: _, .cons _ hrest, i + 1, h1, h2 =>
    forall2_getElem_of_lt hrest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem forall2_replicate {α β : Type} {P : α → β → Prop} {a : α} {b : β}
    (hp : P a b) : ∀ (n : Nat), List.Forall₂ P (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons hp (forall2_replicate hp n)

private theorem forall2_set {α β : Type} {P : α → β → Prop} {a : α} {b : β} (hp : P a b) :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys →
      ∀ (i : Nat), List.Forall₂ P (xs.set i a) (ys.set i b)
  | _, _, .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ hrest, 0 => .cons hp hrest
  | _ :: _, _ :: _, .cons h0 hrest, i + 1 => .cons h0 (forall2_set hp hrest i)

theorem exprRel_rawArrayLit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {elemTy : Ty} {es1 es2 : List DynExpr}
    (hnm : noSurfaceMeth elemTy = true)
    (hlen : es1.length = es2.length)
    (hes : ∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] elemTy).rel (es1[i]'h1) (es2[i]'h2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) wj u1 u2)
      (.rawArrayLit es1) (.rawArrayLit es2) := by
  let Rf := interpFam Δ R ρT ρK ρR γ1 [] elemTy
  let Rs := List.replicate es1.length Rf
  have hlenR : Rs.length = es1.length := List.length_replicate
  refine exprRel_argList (rawArrayLitArgCtx Δ) (rawArrayLitArgCtx Δ) Rs
    hlenR.symm (hlen.symm.trans hlenR.symm)
    (fun i hi h1 h2 j hjk w1 hkeep1 => by
      simpa [Rs, Rf] using hes i h1 h2 j hjk w1 hkeep1) ?_
  intro j hjk w1 vs1 vs2 _ hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
    intro hsat ha1 ha2
    have hvsTr : List.Forall₂ (Rf.rel j' (trunc1 w1)) vs1 vs2 := by
      refine forall2_of_getElem _ (hvs1Len.trans hvs2Len.symm) (fun i h1 h2 => ?_)
      have hiR : i < Rs.length := hvs1Len ▸ h1
      have h0 : Rf.rel (j' + 1) w1 (vs1[i]'h1) (vs2[i]'h2) := by
        simpa [Rs] using hvsRel i hiR h1 h2
      exact Rf.anti h0
    obtain ⟨w', hkeep', hsat', ha1', ha2', harrInv⟩ := stepAllocArr Rf hsat hvsTr
    have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.rawArrayLit vs1) =
        some (σ1 ++ [.arrCell vs1], a1, .step (.arrVal σ1.length)) := by
      simp [dynStepFn, dynStepArgList_allVals_forall Δ _ σ1 a1 hvs1Val]
    have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.rawArrayLit vs2) =
        some (σ2 ++ [.arrCell vs2], a2, .step (.arrVal σ2.length)) := by
      simp [dynStepFn, dynStepArgList_allVals_forall Δ _ σ2 a2 hvs2Val]
    exact ⟨_, a2, .arrVal σ2.length, _, a1, .arrVal σ1.length, w',
      hs2, .single rfl hs1, hkeep', hsat', by omega, by omega,
      exprRelWith_val rfl rfl
        (interpSlice_of_hasArrInv hnm (fun F hF => (hT F hF).mono_le (Nat.le_of_lt hjk)) harrInv)⟩

theorem exprRel_rawArrayOf {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {elemTy initTy countTy : Ty} {i1 i2 c1 c2 : DynExpr}
    (hnm : noSurfaceMeth elemTy = true)
    (hwfElem : WfSubTy Δ ΓK ΓR elemTy = true)
    (hwfInit : WfSubTy Δ ΓK ΓR initTy = true)
    (hwfCnt : WfSubTy Δ ΓK ΓR countTy = true)
    (hsubInit : strictSubCheck subCheckFuel initTy elemTy = true)
    (hsubCnt : strictSubCheck subCheckFuel countTy .num = true)
    (hi : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] initTy).rel i1 i2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] countTy).rel c1 c2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) wj u1 u2)
      (.rawArrayOf i1 c1) (.rawArrayOf i2 c2) := by
  refine exprRel_bind2 DynExpr.rawArrayOf DynExpr.rawArrayOf
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] initTy)
    (interpFam Δ R ρT ρK ρR γ1 [] countTy) hi hc ?_
  intro j hjk w2 vi1 vi2 vc1 vc2 _ hvi1 hvi2 _ _ hiRel0 hcRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have hvElem : interpSlice Δ R j ρT ρK ρR γ1 [] elemTy w2 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfInit hwfElem hsubInit henv hTj hRj hiRel0
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w2 vc1 vc2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfCnt rfl hsubCnt henv hTj hRj hcRel0
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases hcnt : checkExactNonNegCount nv with
  | ok cnt =>
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_step_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      let Rf := interpFam Δ R ρT ρK ρR γ1 [] elemTy
      have hvTr : Rf.rel j' (trunc1 w2) vi1 vi2 := Rf.anti hvElem
      obtain ⟨w', hkeep', hsat', ha1', ha2', harrInv⟩ :=
        stepAllocArr Rf hsat (forall2_replicate hvTr cnt)
      have hs1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rawArrayOf vi1 (.lit (.num nv))) =
          some (σ1 ++ [.arrCell (List.replicate cnt vi1)], a1, .step (.arrVal σ1.length)) := by
        simp [dynStepFn, isDynVal, hvi1, hcnt]
      have hs2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rawArrayOf vi2 (.lit (.num nv))) =
          some (σ2 ++ [.arrCell (List.replicate cnt vi2)], a2, .step (.arrVal σ2.length)) := by
        simp [dynStepFn, isDynVal, hvi2, hcnt]
      exact ⟨_, a2, .arrVal σ2.length, _, a1, .arrVal σ1.length, w',
        hs2, .single rfl hs1, hkeep', hsat', by omega, by omega,
        exprRelWith_val rfl rfl
          (interpSlice_of_hasArrInv hnm (fun F hF => (hTj F hF).mono_le (Nat.le_succ _)) harrInv)⟩
  | error err =>
    cases j with
    | zero => exact exprRelWith_err_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      refine exprRelWith_err_pair rfl ?_
      intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
      intro hsat ha1 ha2
      exact ⟨σ2, a2, err, none, σ1, a1, _, σ1, a1, none, trunc1 w2,
        by simp [dynStepFn, isDynVal, hvi2, hcnt], .refl _ _ _, rfl,
        by simp [dynStepFn, isDynVal, hvi1, hcnt], WExtKeepDefs.refl j' (trunc1 w2), hsat.trunc1,
        by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, trivial⟩

theorem exprRel_rawArrayGet {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {arrTy0 idxTy elemTy : Ty} {arr1 arr2 idx1 idx2 : DynExpr}
    (hunf : unfoldRefineHead arrTy0 = .rawArray elemTy)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (harr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] arrTy0).rel arr1 arr2)
    (hidx : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel idx1 idx2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] elemTy wj u1 u2)
      (.rawArrayGet arr1 idx1) (.rawArrayGet arr2 idx2) := by
  refine exprRel_bind2 DynExpr.rawArrayGet DynExpr.rawArrayGet
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] arrTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy) harr hidx ?_
  intro j hjk w2 va1 va2 vi1 vi2 _ _ _ _ _ haRel0 hiRel0
  have harrTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) w2 va1 va2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub haRel0
  obtain ⟨l1, l2, rfl, rfl, harrInv⟩ := hasArrInv_of_interpSlice harrTy
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w2 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hiRel0
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨vs1, vs2, hs1, hs2, hvsRel⟩ := harrInv.getCell hsat
    have hlenEq : vs1.length = vs2.length := hvsRel.length_eq
    cases hchk : checkExactIndex nv vs1.length with
    | error err =>
      have hchk2 : checkExactIndex nv vs2.length = .error err := hlenEq ▸ hchk
      have hev1 : evalDynRawArrayGet vs1 nv = .error err := by simp [evalDynRawArrayGet, hchk]
      have hev2 : evalDynRawArrayGet vs2 nv = .error err := by simp [evalDynRawArrayGet, hchk2]
      have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rawArrayGet (.arrVal l2) (.lit (.num nv))) =
          some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hs2, hev2]
      have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rawArrayGet (.arrVal l1) (.lit (.num nv))) =
          some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hs1, hev1]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
    | ok i =>
      have hchk2 : checkExactIndex nv vs2.length = .ok i := hlenEq ▸ hchk
      have hlt1 : i < vs1.length := by
        unfold checkExactIndex at hchk
        cases nv with
        | rough _ => cases hchk
        | exact n d =>
          by_cases hd : (d != 1) = true
          · simp [hd] at hchk
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hn : n < 0
            · simp [hn] at hchk
            · simp only [hn, ↓reduceIte] at hchk
              by_cases hlt : n.toNat < vs1.length
              · simp only [hlt, ↓reduceIte, Except.ok.injEq] at hchk; omega
              · simp [hlt] at hchk
      have hlt2 : i < vs2.length := hlenEq ▸ hlt1
      have hev1 : evalDynRawArrayGet vs1 nv = .ok (vs1[i]'hlt1) := by
        simp [evalDynRawArrayGet, hchk, List.getElem?_eq_getElem hlt1]
      have hev2 : evalDynRawArrayGet vs2 nv = .ok (vs2[i]'hlt2) := by
        simp [evalDynRawArrayGet, hchk2, List.getElem?_eq_getElem hlt2]
      have hEl := forall2_getElem_of_lt hvsRel i hlt1 hlt2
      have hElSh := (interpFam Δ R ρT ρK ρR γ1 [] elemTy).shape hEl
      have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.rawArrayGet (.arrVal l2) (.lit (.num nv))) =
          some (σ2, a2, .step (vs2[i]'hlt2)) := by simp [dynStepFn, isDynVal, hs2, hev2]
      have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.rawArrayGet (.arrVal l1) (.lit (.num nv))) =
          some (σ1, a1, .step (vs1[i]'hlt1)) := by simp [dynStepFn, isDynVal, hs1, hev1]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val hElSh.isDynVal_left hElSh.isDynVal_right hEl)

theorem exprRel_rawArraySet {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {arrTy0 idxTy valTy elemTy : Ty} {arr1 arr2 idx1 idx2 e1 e2 : DynExpr}
    (hunf : unfoldRefineHead arrTy0 = .rawArray elemTy)
    (hnm : noSurfaceMeth elemTy = true)
    (hwfElem : WfSubTy Δ ΓK ΓR elemTy = true)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hwfVal : WfSubTy Δ ΓK ΓR valTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (hsubVal : strictSubCheck subCheckFuel valTy elemTy = true)
    (harr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] arrTy0).rel arr1 arr2)
    (hidx : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel idx1 idx2)
    (hval : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] valTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) wj u1 u2)
      (.rawArraySet arr1 idx1 e1) (.rawArraySet arr2 idx2 e2) := by
  refine exprRel_bind3 DynExpr.rawArraySet DynExpr.rawArraySet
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
    (interpFam Δ R ρT ρK ρR γ1 [] arrTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy)
    (interpFam Δ R ρT ρK ρR γ1 [] valTy) harr hidx hval ?_
  intro j hjk w3 va1 va2 vi1 vi2 vv1 vv2 _ _ _ _ _ hvv1 hvv2 haRel0 hiRel0 hvRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have harrTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) w3 va1 va2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub haRel0
  obtain ⟨l1, l2, rfl, rfl, harrInv⟩ := hasArrInv_of_interpSlice harrTy
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w3 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv hTj hRj hiRel0
  have hvElem : interpSlice Δ R j ρT ρK ρR γ1 [] elemTy w3 vv1 vv2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfVal hwfElem hsubVal henv hTj hRj hvRel0
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨vs1, vs2, hs1, hs2, hvsRel⟩ := harrInv.getCell hsat
    have hlenEq : vs1.length = vs2.length := hvsRel.length_eq
    cases hchk : checkExactIndex nv vs1.length with
    | error err =>
      have hchk2 : checkExactIndex nv vs2.length = .error err := hlenEq ▸ hchk
      have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2 (.rawArraySet (.arrVal l2) (.lit (.num nv)) vv2) =
          some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvv2, hs2, hchk2]
      have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1 (.rawArraySet (.arrVal l1) (.lit (.num nv)) vv1) =
          some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvv1, hs1, hchk]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
    | ok i =>
      have hchk2 : checkExactIndex nv vs2.length = .ok i := hlenEq ▸ hchk
      have hvTr := (interpFam Δ R ρT ρK ρR γ1 [] elemTy).anti hvElem
      have hsat' := stepSetArr hsat harrInv (forall2_set hvTr hvsRel i)
      have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2 (.rawArraySet (.arrVal l2) (.lit (.num nv)) vv2) =
          some (σ2.set l2 (.arrCell (vs2.set i vv2)), a2, .step (.arrVal l2)) := by
        simp [dynStepFn, isDynVal, hvv2, hs2, hchk2]
      have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1 (.rawArraySet (.arrVal l1) (.lit (.num nv)) vv1) =
          some (σ1.set l1 (.arrCell (vs1.set i vv1)), a1, .step (.arrVal l1)) := by
        simp [dynStepFn, isDynVal, hvv1, hs1, hchk]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w3)) hsat'
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val rfl rfl
          (interpSlice_of_hasArrInv hnm (fun F hF => (hTj F hF).mono_le (Nat.le_succ _)) harrInv.anti))

def rawArrayLenCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.rawArrayLen
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_rawArrayLen {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {arrTy0 elemTy : Ty} {arr1 arr2 : DynExpr}
    (hunf : unfoldRefineHead arrTy0 = .rawArray elemTy)
    (harr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] arrTy0).rel arr1 arr2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .num wj u1 u2)
      (.rawArrayLen arr1) (.rawArrayLen arr2) := by
  refine exprRelWith_bind (rawArrayLenCtx Δ) (rawArrayLenCtx Δ) harr ?_
  intro j _ w1 va1 va2 _ _ _ haRel0
  dsimp only [rawArrayLenCtx]
  have harrTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) w1 va1 va2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub haRel0
  obtain ⟨l1, l2, rfl, rfl, harrInv⟩ := hasArrInv_of_interpSlice harrTy
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨vs1, vs2, hs1, hs2, hvsRel⟩ := harrInv.getCell hsat
    have hlenEq : vs1.length = vs2.length := hvsRel.length_eq
    have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.rawArrayLen (.arrVal l2)) =
        some (σ2, a2, .step (.lit (.num (mkExact (Int.ofNat vs1.length) 1)))) := by
      rw [hlenEq]; simp [dynStepFn, isDynVal, hs2]
    have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.rawArrayLen (.arrVal l1)) =
        some (σ1, a1, .step (.lit (.num (mkExact (Int.ofNat vs1.length) 1)))) := by
      simp [dynStepFn, isDynVal, hs1]
    exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
      (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
      (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
      (exprRelWith_val rfl rfl
        (by dsimp [interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨mkExact (Int.ofNat vs1.length) 1, rfl, rfl⟩))

end StaticPyretVerify

