import StaticPyretVerify.LogicalRelLaws

namespace StaticPyretVerify

open StaticPyret

def emptyRawSchema : RawSchema where
  entries := []
  tail := .closed
  ordered := false

private theorem lex2_lt_k_subst {j k b1 b2 : Nat} (hj : j < k) :
    Prod.Lex Nat.lt Nat.lt (j, b1) (k, b2) :=
  .left _ _ hj

private theorem lex2_le_sub_subst {j k : Nat} {b1 b2 : Nat} (hj : j ≤ k) (hm : b1 < b2) :
    Prod.Lex Nat.lt Nat.lt (j, b1) (k, b2) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    exact .right _ hm

private theorem rawInterp_top_both {Δ : Adts} {R : Refines} {k : Nat}
    (ρT1 ρT2 : List RawFam) (ρK1 ρK2 : List PString) (ρR1 ρR2 : List RawSchema)
    (γ1 γ2 : List DynExpr) (α1 α2 : List (List DynExpr))
    {w : World k} {v1 v2 : DynExpr} :
    rawInterp Δ R k ρT1 ρK1 ρR1 γ1 α1 .top w v1 v2 ↔
      rawInterp Δ R k ρT2 ρK2 ρR2 γ2 α2 .top w v1 v2 :=
  (Iff.of_eq (rawInterp_top_env ..)).trans (Iff.of_eq (rawInterp_top_env ..)).symm

theorem rawInterp_openRec_congr {Δ : Adts} {R : Refines} {k : Nat}
    {ρT1 ρT2 : List RawFam} {ρK1 ρK2 : List PString} {ρR1 ρR2 : List RawSchema}
    {γ1 γ2 : List DynExpr} {α1 α2 : List (List DynExpr)}
    {es1 es2 : List (ColKey × Ty)} {tl1 tl2 : RowTail} {ord1 ord2 : Bool}
    {w : World k} {v1 v2 : DynExpr}
    (hFieldIff : ∀ (m : Nat), m ≤ k → ∀ (wm : World m), (wBase w).defs1 <+: (wBase wm).defs1 →
      ∀ (col : PString),
        RawOptFamEqUpTo 0
          ((openRecFieldAt Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 m wm col).map (fun P _ _ u1 u2 => P u1 u2))
          ((openRecFieldAt Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 m wm col).map (fun P _ _ u1 u2 => P u1 u2)))
    (hCanMethIff : ∀ (defs1 : DynDefs), (wBase w).defs1 <+: defs1 → ∀ col,
      openRecCanBeMeth Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 defs1 col ↔
      openRecCanBeMeth Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 defs1 col)
    (hSelfIff : ∀ (i' : Nat), i' < k → ∀ (wi : World i'), (wBase w).defs1 <+: (wBase wi).defs1 →
      ∀ (s1 s2 : DynExpr),
        rawInterp Δ R i' ρT1 ρK1 ρR1 γ1 α1 (.openRec (.mk es1 tl1 ord1)) wi s1 s2 ↔
        rawInterp Δ R i' ρT2 ρK2 ρR2 γ2 α2 (.openRec (.mk es2 tl2 ord2)) wi s1 s2) :
    rawInterp Δ R k ρT1 ρK1 ρR1 γ1 α1 (.openRec (.mk es1 tl1 ord1)) w v1 v2 ↔
      rawInterp Δ R k ρT2 ρK2 ρR2 γ2 α2 (.openRec (.mk es2 tl2 ord2)) w v1 v2 := by
  rw [rawInterp_openRec_iff, rawInterp_openRec_iff]
  constructor
  · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hself⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
    · intro col P2 hfa2
      have hf := hFieldIff k (Nat.le_refl k) w (List.prefix_refl _) col
      cases hfa1 : openRecFieldAt Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 k w col with
      | none => simp only [RawOptFamEqUpTo, Option.map, hfa1, hfa2] at hf
      | some P1 =>
        simp only [RawOptFamEqUpTo, Option.map, hfa1, hfa2] at hf
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata col P1 hfa1
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, hp1⟩ | ⟨ar, b1, b2, e1, e2, hcm⟩
        · exact Or.inl ⟨hm1, hm2, (hf 0 (Nat.le_refl 0) (truncLe (Nat.zero_le k) w) fv1 fv2).mp hp1⟩
        · exact Or.inr ⟨ar, b1, b2, e1, e2, (hCanMethIff (wBase w).defs1 (List.prefix_refl _) col).mp hcm⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU huvs2
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        intro col Pj2 fn1 fn2 hfaJ2 hlk1 hlk2
        have hfj := hFieldIff j' hj1 wj hpreWj col
        cases hfaJ1 : openRecFieldAt Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 j' wj col with
        | none => simp only [RawOptFamEqUpTo, Option.map, hfaJ1, hfaJ2] at hfj
        | some Pj1 =>
          simp only [RawOptFamEqUpTo, Option.map, hfaJ1, hfaJ2] at hfj
          refine (hfj 0 (Nat.le_refl 0) (truncLe (Nat.zero_le j') wj) _ _).mp
            (hself j' hj wj hwj id1' id2' uvs1 uvs2
              hidRel hdistU hkeysU hshU ?_ col Pj1 fn1 fn2 hfaJ1 hlk1 hlk2)
          intro uIdx hu1 hu2
          obtain ⟨Pu2, hfaU2, hdisj2⟩ := huvs2 uIdx hu1 hu2
          have hfU := hFieldIff j' hj1 wj hpreWj uvs1[uIdx].1
          cases hfaU1 : openRecFieldAt Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 j' wj uvs1[uIdx].1 with
          | none => simp only [RawOptFamEqUpTo, Option.map, hfaU1, hfaU2] at hfU
          | some Pu1 =>
            simp only [RawOptFamEqUpTo, Option.map, hfaU1, hfaU2] at hfU
            refine ⟨Pu1, rfl, ?_⟩
            rcases hdisj2 with ⟨hm1, hm2, hpu2⟩ | ⟨ar, ub1, ub2, he1, he2, hcmU2, hcb2⟩
            · exact Or.inl ⟨hm1, hm2, (hfU 0 (Nat.le_refl 0) (truncLe (Nat.zero_le j') wj) _ _).mpr hpu2⟩
            · refine Or.inr ⟨ar, ub1, ub2, he1, he2, (hCanMethIff (wBase wj).defs1 hpreWj _).mpr hcmU2, ?_⟩
              intro i' hi wi hwi s1 s2 hs1 Pui1 hfaUi1
              have hpreWi : (wBase w).defs1 <+: (wBase wi).defs1 :=
                hpreWj.trans (by simpa only [wBase_truncLe] using hwi.base.defs1Pre)
              have hilt : i' < k' + 1 := Nat.lt_succ_of_le (Nat.le_trans hi hj)
              have hi1 : i' ≤ k' + 1 := Nat.le_of_lt hilt
              have hs2 := (hSelfIff i' hilt wi hpreWi s1 s2).mp hs1
              have hfUi := hFieldIff i' hi1 wi hpreWi uvs1[uIdx].1
              cases hfaUi2 : openRecFieldAt Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 i' wi uvs1[uIdx].1 with
              | none => simp only [RawOptFamEqUpTo, Option.map, hfaUi1, hfaUi2] at hfUi
              | some Pui2 =>
                simp only [RawOptFamEqUpTo, Option.map, hfaUi1, hfaUi2] at hfUi
                exact (hfUi 0 (Nat.le_refl 0) (truncLe (Nat.zero_le i') wi) _ _).mpr
                  (hcb2 i' hi wi hwi s1 s2 hs2 Pui2 hfaUi2)
  · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata', hself'⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
    · intro col P1 hfa1
      have hf := hFieldIff k (Nat.le_refl k) w (List.prefix_refl _) col
      cases hfa2 : openRecFieldAt Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 k w col with
      | none => simp only [RawOptFamEqUpTo, Option.map, hfa1, hfa2] at hf
      | some P2 =>
        simp only [RawOptFamEqUpTo, Option.map, hfa1, hfa2] at hf
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata' col P2 hfa2
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, hp2⟩ | ⟨ar, b1, b2, e1, e2, hcm⟩
        · exact Or.inl ⟨hm1, hm2, (hf 0 (Nat.le_refl 0) (truncLe (Nat.zero_le k) w) fv1 fv2).mpr hp2⟩
        · exact Or.inr ⟨ar, b1, b2, e1, e2, (hCanMethIff (wBase w).defs1 (List.prefix_refl _) col).mpr hcm⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU huvs1
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        intro col Pj1 fn1 fn2 hfaJ1 hlk1 hlk2
        have hfj := hFieldIff j' hj1 wj hpreWj col
        cases hfaJ2 : openRecFieldAt Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 j' wj col with
        | none => simp only [RawOptFamEqUpTo, Option.map, hfaJ1, hfaJ2] at hfj
        | some Pj2 =>
          simp only [RawOptFamEqUpTo, Option.map, hfaJ1, hfaJ2] at hfj
          refine (hfj 0 (Nat.le_refl 0) (truncLe (Nat.zero_le j') wj) _ _).mpr
            (hself' j' hj wj hwj id1' id2' uvs1 uvs2
              hidRel hdistU hkeysU hshU ?_ col Pj2 fn1 fn2 hfaJ2 hlk1 hlk2)
          intro uIdx hu1 hu2
          obtain ⟨Pu1, hfaU1, hdisj1⟩ := huvs1 uIdx hu1 hu2
          have hfU := hFieldIff j' hj1 wj hpreWj uvs1[uIdx].1
          cases hfaU2 : openRecFieldAt Δ R ρT2 ρK2 ρR2 γ2 α2 es2 tl2 j' wj uvs1[uIdx].1 with
          | none => simp only [RawOptFamEqUpTo, Option.map, hfaU1, hfaU2] at hfU
          | some Pu2 =>
            simp only [RawOptFamEqUpTo, Option.map, hfaU1, hfaU2] at hfU
            refine ⟨Pu2, rfl, ?_⟩
            rcases hdisj1 with ⟨hm1, hm2, hpu1⟩ | ⟨ar, ub1, ub2, he1, he2, hcmU1, hcb1⟩
            · exact Or.inl ⟨hm1, hm2, (hfU 0 (Nat.le_refl 0) (truncLe (Nat.zero_le j') wj) _ _).mp hpu1⟩
            · refine Or.inr ⟨ar, ub1, ub2, he1, he2, (hCanMethIff (wBase wj).defs1 hpreWj _).mp hcmU1, ?_⟩
              intro i' hi wi hwi s1 s2 hs2 Pui2 hfaUi2
              have hpreWi : (wBase w).defs1 <+: (wBase wi).defs1 :=
                hpreWj.trans (by simpa only [wBase_truncLe] using hwi.base.defs1Pre)
              have hilt : i' < k' + 1 := Nat.lt_succ_of_le (Nat.le_trans hi hj)
              have hi1 : i' ≤ k' + 1 := Nat.le_of_lt hilt
              have hs1 := (hSelfIff i' hilt wi hpreWi s1 s2).mpr hs2
              have hfUi := hFieldIff i' hi1 wi hpreWi uvs1[uIdx].1
              cases hfaUi1 : openRecFieldAt Δ R ρT1 ρK1 ρR1 γ1 α1 es1 tl1 i' wi uvs1[uIdx].1 with
              | none => simp only [RawOptFamEqUpTo, Option.map, hfaUi1, hfaUi2] at hfUi
              | some Pui1 =>
                simp only [RawOptFamEqUpTo, Option.map, hfaUi1, hfaUi2] at hfUi
                exact (hfUi 0 (Nat.le_refl 0) (truncLe (Nat.zero_le i') wi) _ _).mp
                  (hcb1 i' hi wi hwi s1 s2 hs1 Pui1 hfaUi1)

theorem evalColKey_renameColKey {ρK ρK' : List PString} {fK : Nat → Nat}
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty) :
    ∀ (ck : ColKey), evalColKey ρK (renameColKey fK ck) = evalColKey ρK' ck
  | .lit _ => rfl
  | .kvar i => hK i

theorem evalColKeyList_renameColKeyList {ρK ρK' : List PString} {fK : Nat → Nat}
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty) :
    ∀ (ks : List ColKey), evalColKeyList ρK (renameColKeyList fK ks) = evalColKeyList ρK' ks
  | [] => rfl
  | ck :: rest => by
    simp only [renameColKeyList, evalColKeyList, List.map_cons]
    rw [evalColKey_renameColKey hK ck]
    exact congrArg (_ :: ·) (evalColKeyList_renameColKeyList hK rest)

theorem lookupField_renameAllFields (fT fK fR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)) (col : PString),
      lookupField (renameAllFields fT fK fR fs) col =
        (lookupField fs col).map (renameAll fT fK fR)
  | [], _ => rfl
  | (k, t) :: rest, col => by
    dsimp only [renameAllFields, lookupField]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupField_renameAllFields fT fK fR rest col]

theorem lookupKeyFieldSyntax_renameAllKeyFields {ρK ρK' : List PString}
    (fT : Nat → Nat) {fK : Nat → Nat} (fR : Nat → Nat)
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty) :
    ∀ (es : List (ColKey × Ty)) (col : PString),
      lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col =
        (lookupKeyFieldSyntax ρK' es col).map (renameAll fT fK fR)
  | [], _ => rfl
  | (ck, t) :: rest, col => by
    dsimp only [renameAllKeyFields, lookupKeyFieldSyntax]
    rw [evalColKey_renameColKey hK ck]
    by_cases heq : (evalColKey ρK' ck == col) = true
    · simp [heq]
    · simp [heq, lookupKeyFieldSyntax_renameAllKeyFields fT fR hK rest col]

theorem renameAllList_length (fT fK fR : Nat → Nat) :
    ∀ (ts : List Ty), (renameAllList fT fK fR ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (renameAllList_length fT fK fR rest)

theorem renameAllList_getElem (fT fK fR : Nat → Nat) :
    ∀ (ts : List Ty) (i : Nat) (hi : i < ts.length)
      (hi' : i < (renameAllList fT fK fR ts).length),
      (renameAllList fT fK fR ts)[i] = renameAll fT fK fR ts[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, hi, hi' =>
    renameAllList_getElem fT fK fR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem renameAllKeyFields_length (fT fK fR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)), (renameAllKeyFields fT fK fR es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (renameAllKeyFields_length fT fK fR rest)

theorem renameAllKeyFields_getElem (fT fK fR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)) (i : Nat) (hi : i < es.length)
      (hi' : i < (renameAllKeyFields fT fK fR es).length),
      (renameAllKeyFields fT fK fR es)[i] = (renameColKey fK es[i].1, renameAll fT fK fR es[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    renameAllKeyFields_getElem fT fK fR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem renameAllKeyFields_map_eval {ρK ρK' : List PString}
    (fT : Nat → Nat) {fK : Nat → Nat} (fR : Nat → Nat)
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty) :
    ∀ (es : List (ColKey × Ty)),
      (renameAllKeyFields fT fK fR es).map (fun (ck, _) => evalColKey ρK ck) =
        es.map (fun (ck, _) => evalColKey ρK' ck)
  | [] => rfl
  | (ck, _) :: rest => by
    simp only [renameAllKeyFields, List.map_cons]
    rw [evalColKey_renameColKey hK ck]
    exact congrArg (_ :: ·) (renameAllKeyFields_map_eval fT fR hK rest)

theorem renameAllVarList_length (fT fK fR : Nat → Nat) :
    ∀ (vs : List (Variance × Ty)), (renameAllVarList fT fK fR vs).length = vs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (renameAllVarList_length fT fK fR rest)

theorem renameAllVarList_getElem (fT fK fR : Nat → Nat) :
    ∀ (vs : List (Variance × Ty)) (i : Nat) (hi : i < vs.length)
      (hi' : i < (renameAllVarList fT fK fR vs).length),
      (renameAllVarList fT fK fR vs)[i] = (vs[i].1, renameAll fT fK fR vs[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    renameAllVarList_getElem fT fK fR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

def RawRowRenEqUpTo (k : Nat) (fR : Nat → Nat) (ρR ρR' : List RawSchema) : Prop :=
  ∀ (r : Nat),
    match ρR[fR r]?, ρR'[r]? with
    | none, none => True
    | some s1, some s2 => RawSchemaEqUpTo k s1 s2
    | _, _ => False

theorem RawRowRenEqUpTo.antiLe {j k : Nat} {fR : Nat → Nat} {ρR ρR' : List RawSchema}
    (hjk : j ≤ k) (h : RawRowRenEqUpTo k fR ρR ρR') :
    RawRowRenEqUpTo j fR ρR ρR' := by
  intro r
  have hr := h r
  cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
  · trivial
  · simp [h1, h2] at hr
  · simp [h1, h2] at hr
  · simp only [h1, h2] at hr ⊢
    exact hr.antiLe hjk

theorem RawRowRenEqUpTo.lift1 {k : Nat} {fR : Nat → Nat} {ρR ρR' : List RawSchema}
    (s : RawSchema) (h : RawRowRenEqUpTo k fR ρR ρR') :
    RawRowRenEqUpTo k (liftTyRen 1 fR) (s :: ρR) (s :: ρR')
  | 0 => RawSchemaEqUpTo.refl k s
  | r + 1 => by
    have hge : ¬ (r + 1 < 1) := by omega
    have hsub : 1 + fR (r + 1 - 1) = fR r + 1 := by simp only [Nat.add_sub_cancel]; omega
    dsimp only [liftTyRen]
    simp only [hge, ↓reduceIte, hsub]
    exact h r

private theorem liftTyRen_rawEnv {k : Nat} {fT : Nat → Nat} {ρT ρT' : List RawFam}
    {r1 r2 : RawFam} (hr : RawFamEqUpTo k r1 r2)
    (hT : ∀ i, RawFamEqUpTo k (ρT.getD (fT i) botRawFam) (ρT'.getD i botRawFam)) :
    ∀ i, RawFamEqUpTo k ((r1 :: ρT).getD (liftTyRen 1 fT i) botRawFam) ((r2 :: ρT').getD i botRawFam)
  | 0 => hr
  | i + 1 => by
    have hge : ¬ (i + 1 < 1) := by omega
    have hsub : 1 + fT (i + 1 - 1) = fT i + 1 := by simp only [Nat.add_sub_cancel]; omega
    dsimp only [liftTyRen]
    simp only [hge, ↓reduceIte, hsub]
    exact hT i

private theorem liftTyRen_keyEnv {fK : Nat → Nat} {ρK ρK' : List PString} (s : PString)
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty) :
    ∀ i, (s :: ρK).getD (liftTyRen 1 fK i) PString.empty = (s :: ρK').getD i PString.empty
  | 0 => rfl
  | i + 1 => by
    have hge : ¬ (i + 1 < 1) := by omega
    have hsub : 1 + fK (i + 1 - 1) = fK i + 1 := by simp only [Nat.add_sub_cancel]; omega
    dsimp only [liftTyRen]
    simp only [hge, ↓reduceIte, hsub]
    exact hK i

theorem rawInterp_renameAll_iff {Δ : Adts} {R : Refines}
    (k : Nat) {ρT ρT' : List RawFam} {ρK ρK' : List PString} {ρR ρR' : List RawSchema}
    {fT fK fR : Nat → Nat}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hT : ∀ i, RawFamEqUpTo k (ρT.getD (fT i) botRawFam) (ρT'.getD i botRawFam))
    (hK : ∀ i, ρK.getD (fK i) PString.empty = ρK'.getD i PString.empty)
    (hR : RawRowRenEqUpTo k fR ρR ρR') :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (renameAll fT fK fR t) w v1 v2 ↔
      rawInterp Δ R k ρT' ρK' ρR' γ1 α1 t w v1 v2 :=
  match t with
  | .bot => by dsimp only [renameAll]; rw [rawInterp_bot, rawInterp_bot]
  | .num => by dsimp only [renameAll]; rw [rawInterp_num, rawInterp_num]
  | .str => by dsimp only [renameAll]; rw [rawInterp_str, rawInterp_str]
  | .singStr ck => by
    dsimp only [renameAll]
    rw [rawInterp_singStr, rawInterp_singStr, evalColKey_renameColKey hK ck]
  | .bool => by dsimp only [renameAll]; rw [rawInterp_bool, rawInterp_bool]
  | .nothing => by dsimp only [renameAll]; rw [rawInterp_nothing, rawInterp_nothing]
  | .top => by dsimp only [renameAll]; exact rawInterp_top_both ..
  | .tvar i => by
    dsimp only [renameAll]
    rw [rawInterp_tvar, rawInterp_tvar]
    exact hT i k (Nat.le_refl k) w v1 v2
  | .arrow ps r => by
    dsimp only [renameAll]
    rw [rawInterp_arrow, rawInterp_arrow]
    constructor
    · rintro ⟨hsh, hf1, hf2, hbody⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs'
        have hl1' : vs1.length = (renameAllList fT fK fR ps).length := by rw [renameAllList_length]; exact hl1
        have hl2' : vs2.length = (renameAllList fT fK fR ps).length := by rw [renameAllList_length]; exact hl2
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hargs : ∀ (i : Nat) (hp : i < (renameAllList fT fK fR ps).length)
            (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: α1) (renameAllList fT fK fR ps)[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have hp0 : i < ps.length := by rwa [renameAllList_length] at hp
          rw [renameAllList_getElem fT fK fR ps i hp0 hp]
          have _ := tyMeasure_lt_of_getElem_list hp0
          exact (rawInterp_renameAll_iff j' ps[i]
            (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mpr (hargs' i hp0 h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody j' hj wj hwj hwfDefs vs1 vs2 hl1' hl2' hargs)
        intro m hm wm u1 u2 hr1
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr1 ⊢
        exact (rawInterp_renameAll_iff m r
          (fun idx => (hT idx).antiLe hmle) hK (hR.antiLe hmle)).mp hr1
    · rintro ⟨hsh, hf1, hf2, hbody'⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1' hl2' hargs
        have hl1 : vs1.length = ps.length := by rwa [renameAllList_length] at hl1'
        have hl2 : vs2.length = ps.length := by rwa [renameAllList_length] at hl2'
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hargs' : ∀ (i : Nat) (hp0 : i < ps.length)
            (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT' ρK' ρR' γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp0 h1 h2
          have hp : i < (renameAllList fT fK fR ps).length := by rwa [renameAllList_length]
          have hgi := hargs i hp h1 h2
          rw [renameAllList_getElem fT fK fR ps i hp0 hp] at hgi
          have _ := tyMeasure_lt_of_getElem_list hp0
          exact (rawInterp_renameAll_iff j' ps[i]
            (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mp hgi
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody' j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs')
        intro m hm wm u1 u2 hr2
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr2 ⊢
        exact (rawInterp_renameAll_iff m r
          (fun idx => (hT idx).antiLe hmle) hK (hR.antiLe hmle)).mpr hr2
  | .meth s fn => by
    dsimp only [renameAll]
    rw [rawInterp_meth, rawInterp_meth]
    constructor
    · rintro ⟨hsh, hmv, hbody⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself'
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hself := (rawInterp_renameAll_iff j' s
          (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mpr hself'
        exact (rawInterp_renameAll_iff j' fn
          (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mp
            (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself)
    · rintro ⟨hsh, hmv, hbody'⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hself' := (rawInterp_renameAll_iff j' s
          (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mp hself
        exact (rawInterp_renameAll_iff j' fn
          (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)).mpr
            (hbody' ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself')
  | .forall_ b => by
    dsimp only [renameAll]
    rw [rawInterp_forall, rawInterp_forall]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_renameAll_iff k b (liftTyRen_rawEnv (RawFamEqUpTo.refl k Rf.rel) hT) hK hR).mp (hb Rf htop)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_renameAll_iff k b (liftTyRen_rawEnv (RawFamEqUpTo.refl k Rf.rel) hT) hK hR).mpr (hb Rf htop)⟩⟩
  | .forallKey avoid b => by
    dsimp only [renameAll]
    rw [rawInterp_forallKey, rawInterp_forallKey, evalColKeyList_renameColKeyList hK avoid]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_renameAll_iff k b hT (liftTyRen_keyEnv s hK) hR).mp (hb s hap)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_renameAll_iff k b hT (liftTyRen_keyEnv s hK) hR).mpr (hb s hap)⟩⟩
  | .forallRow avoid b => by
    dsimp only [renameAll]
    rw [rawInterp_forallRow, rawInterp_forallRow, evalColKeyList_renameColKeyList hK avoid]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        (rawInterp_renameAll_iff k b hT hK (hR.lift1 rs.toRaw)).mp (hb rs hord hdist hap htopE htopT)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        (rawInterp_renameAll_iff k b hT hK (hR.lift1 rs.toRaw)).mpr (hb rs hord hdist hap htopE htopT)⟩⟩
  | .mu body => by
    dsimp only [renameAll]
    rw [rawInterp_mu, rawInterp_mu]
    have hPrevEq : ∀ (j : Nat) (hj : j < k) (wj : World j) (x1 x2 : DynExpr),
        rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu (renameAll (liftTyRen 1 fT) fK fR body)) wj x1 x2 ↔
        rawInterp Δ R j ρT' ρK' ρR' γ1 α1 (.mu body) wj x1 x2 := by
      intro j hj wj x1 x2
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_renameAll_iff j (.mu body)
        (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)
    have hExtEq : ∀ (P : World k → DynExpr → DynExpr → Prop),
        RawFamEqUpTo k
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu (renameAll (liftTyRen 1 fT) fK fR body))) P)
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT' ρK' ρR' γ1 α1 (.mu body)) P) := by
      intro P j hj wj x1 x2
      by_cases hlt : j < k
      · simp only [extMuRaw_lt _ _ hlt]
        exact hPrevEq j hlt wj x1 x2
      · have heq : j = k := by omega
        subst heq
        simp only [extMuRaw_eq]
    constructor
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed' => hlfp P (fun wk u1 u2 htopK hbody1 => ?_)⟩
      exact hclosed' wk u1 u2 htopK
        ((rawInterp_renameAll_iff k body (liftTyRen_rawEnv (hExtEq P) hT) hK hR).mp hbody1)
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed1 => hlfp P (fun wk u1 u2 htopK hbody' => ?_)⟩
      exact hclosed1 wk u1 u2 htopK
        ((rawInterp_renameAll_iff k body (liftTyRen_rawEnv (hExtEq P) hT) hK hR).mpr hbody')
  | .tuple ts => by
    dsimp only [renameAll]
    rw [rawInterp_tuple, rawInterp_tuple]
    constructor
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1', hl2', helems⟩
      have hl1 : vs1.length = ts.length := by rwa [renameAllList_length] at hl1'
      have hl2 : vs2.length = ts.length := by rwa [renameAllList_length] at hl2'
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht0 h1 h2 => ?_⟩
      have ht : i < (renameAllList fT fK fR ts).length := by rwa [renameAllList_length]
      have hgi := helems i ht h1 h2
      rw [renameAllList_getElem fT fK fR ts i ht0 ht] at hgi
      have _ := tyMeasure_lt_of_getElem_list ht0
      exact (rawInterp_renameAll_iff k ts[i] hT hK hR).mp hgi
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems'⟩
      have hl1' : vs1.length = (renameAllList fT fK fR ts).length := by rw [renameAllList_length]; exact hl1
      have hl2' : vs2.length = (renameAllList fT fK fR ts).length := by rw [renameAllList_length]; exact hl2
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1', hl2', fun i ht h1 h2 => ?_⟩
      have ht0 : i < ts.length := by rwa [renameAllList_length] at ht
      rw [renameAllList_getElem fT fK fR ts i ht0 ht]
      have _ := tyMeasure_lt_of_getElem_list ht0
      exact (rawInterp_renameAll_iff k ts[i] hT hK hR).mpr (helems' i ht0 h1 h2)
  | .record fs => by
    dsimp only [renameAll]
    rw [rawInterp_record, rawInterp_record]
    constructor
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft hlk => ?_⟩
      have hlkRen : lookupField (renameAllFields fT fK fR fs) col = some (renameAll fT fK fR ft) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col (renameAll fT fK fR ft) hlkRen
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, (rawInterp_renameAll_iff k ft hT hK hR).mp hft⟩
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields'⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ftRen hlkRen => ?_⟩
      rw [lookupField_renameAllFields] at hlkRen
      rcases Option.map_eq_some_iff.mp hlkRen with ⟨ft, hlk, rfl⟩
      obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hfields' col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, (rawInterp_renameAll_iff k ft hT hK hR).mpr hft'⟩
  | .openRec (.mk es tl ord) => by
    dsimp only [renameAll, renameAllSchema]
    refine rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi _ s1 s2 => ?_)
    · intro m hm wm _ col
      dsimp only [openRecFieldAt]
      rw [lookupKeyFieldSyntax_renameAllKeyFields fT fR hK es col]
      cases hlk : lookupKeyFieldSyntax ρK' es col with
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro _ _ _ u1 u2
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact rawInterp_renameAll_iff m ft (fun idx => (hT idx).antiLe hm) hK (hR.antiLe hm)
      | none =>
        dsimp only [Option.map]
        cases tl with
        | closed | slush _ => trivial
        | rvar r =>
          dsimp only [renameAllRowTail]
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · trivial
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr ⊢
            have hc := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col <;> cases hlk2 : lookupRawKey s2.entries col
            · trivial
            · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
            · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
            · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
              dsimp only [Option.map, RawOptFamEqUpTo]
              intro _ _ _ u1 u2
              exact hc m hm wm u1 u2
    · intro defs1 _ col
      dsimp only [openRecCanBeMeth]
      rw [lookupKeyFieldSyntax_renameAllKeyFields fT fR hK es col]
      cases hlk : lookupKeyFieldSyntax ρK' es col with
      | some ft =>
        dsimp only [Option.map]
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        have hiff0 : ∀ (w0 : World 0) (ar : Nat) (d1 d2 : DynExpr),
            rawInterp Δ R 0 ρT ρK ρR γ1 α1 (renameAll fT fK fR ft) w0 (.lam ar d1) (.lam ar d2) ↔
            rawInterp Δ R 0 ρT' ρK' ρR' γ1 α1 ft w0 (.lam ar d1) (.lam ar d2) :=
          fun _ _ _ _ => rawInterp_renameAll_iff 0 ft
            (fun idx => (hT idx).antiLe (Nat.zero_le k)) hK (hR.antiLe (Nat.zero_le k))
        exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hiff0 w0 ar d1 d2).mp h⟩,
               fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hiff0 w0 ar d1 d2).mpr h⟩⟩
      | none =>
        dsimp only [Option.map]
        cases tl with
        | closed | slush _ => exact Iff.rfl
        | rvar r =>
          dsimp only [renameAllRowTail]
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · exact Iff.rfl
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr ⊢
            have hc := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col <;> cases hlk2 : lookupRawKey s2.entries col
            · exact Iff.rfl
            · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
            · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
            · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
              exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hc 0 (Nat.zero_le k) w0 _ _).mp h⟩,
                     fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hc 0 (Nat.zero_le k) w0 _ _).mpr h⟩⟩
    · have hile : i' ≤ k := Nat.le_of_lt hilt
      exact rawInterp_renameAll_iff i' (.openRec (.mk es tl ord))
        (fun idx => (hT idx).antiLe hile) hK (hR.antiLe hile)
  | .row (.mk es tl ord) => by
    dsimp only [renameAll, renameAllSchema]
    rw [rawInterp_row, rawInterp_row]
    have hlkEq := lookupKeyFieldSyntax_renameAllKeyFields fT fR hK es
    constructor
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col ft hlk
        have hlk1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = some (renameAll fT fK fR ft) := by
          rw [hlkEq col, hlk]; rfl
        obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col (renameAll fT fK fR ft) hlk1
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, (rawInterp_renameAll_iff k ft hT hK hR).mp hft⟩
      · cases tl with
        | closed =>
          dsimp only [renameAllRowTail] at htail ⊢
          intro col fv1 hfv1
          have his := htail col fv1 hfv1
          rw [hlkEq col, Option.isSome_map] at his
          exact his
        | slush ut =>
          dsimp only [renameAllRowTail] at htail ⊢
          intro col fv1 fv2 hnone hfv1 hfv2
          have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = none := by
            rw [hlkEq col, hnone]; rfl
          exact (rawInterp_renameAll_iff k ut hT hK hR).mp (htail col fv1 fv2 hnone1 hfv1 hfv2)
        | rvar r =>
          dsimp only [renameAllRowTail] at htail ⊢
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · simp only [h1] at htail ⊢
            intro col fv1 hfv1
            have his := htail col fv1 hfv1
            rw [hlkEq col, Option.isSome_map] at his
            exact his
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr htail ⊢
            refine ⟨?_, ?_⟩
            · intro col rf2 hnone hlk2
              have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = none := by
                rw [hlkEq col, hnone]; rfl
              have hc := hrr.1 col
              cases hlk1 : lookupRawKey s1.entries col
              · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨fv1, fv2, hf1, hf2, hrf1⟩ := htail.1 col _ hnone1 hlk1
                exact ⟨fv1, fv2, hf1, hf2, (hc k (Nat.le_refl k) w fv1 fv2).mp hrf1⟩
            · have ht := hrr.2
              cases hst1 : s1.tail <;> cases hst2 : s2.tail
              · simp only [hst1] at htail ⊢
                intro col fv1 hfv1
                rcases htail.2 col fv1 hfv1 with his | hisR
                · rw [hlkEq col, Option.isSome_map] at his
                  exact Or.inl his
                · have hc := hrr.1 col
                  rcases Option.isSome_iff_exists.mp hisR with ⟨rf1, hlk1⟩
                  cases hlk2 : lookupRawKey s2.entries col
                  · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
                  · exact Or.inr rfl
              · simp [hst1, hst2] at ht
              · simp [hst1, hst2] at ht
              · simp only [hst1, hst2] at ht htail ⊢
                intro col fv1 fv2 hnone hnone2 hfv1 hfv2
                have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = none := by
                  rw [hlkEq col, hnone]; rfl
                have hc := hrr.1 col
                have hnone1' : lookupRawKey s1.entries col = none := by
                  cases hlk1 : lookupRawKey s1.entries col
                  · rfl
                  · simp [RawOptFamEqUpTo, hlk1, hnone2] at hc
                exact (ht k (Nat.le_refl k) w fv1 fv2).mp (htail.2 col fv1 fv2 hnone1 hnone1' hfv1 hfv2)
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp', htail'⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col ftRen hlk1
        rw [hlkEq col] at hlk1
        rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
        obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hexp' col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, (rawInterp_renameAll_iff k ft hT hK hR).mpr hft'⟩
      · cases tl with
        | closed =>
          dsimp only [renameAllRowTail] at htail' ⊢
          intro col fv1 hfv1
          rw [hlkEq col, Option.isSome_map]
          exact htail' col fv1 hfv1
        | slush ut =>
          dsimp only [renameAllRowTail] at htail' ⊢
          intro col fv1 fv2 hnone1 hfv1 hfv2
          rw [hlkEq col, Option.map_eq_none_iff] at hnone1
          exact (rawInterp_renameAll_iff k ut hT hK hR).mpr (htail' col fv1 fv2 hnone1 hfv1 hfv2)
        | rvar r =>
          dsimp only [renameAllRowTail] at htail' ⊢
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · simp only [h2] at htail' ⊢
            intro col fv1 hfv1
            rw [hlkEq col, Option.isSome_map]
            exact htail' col fv1 hfv1
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr htail' ⊢
            refine ⟨?_, ?_⟩
            · intro col rf1 hnone1 hlk1
              rw [hlkEq col, Option.map_eq_none_iff] at hnone1
              have hc := hrr.1 col
              cases hlk2 : lookupRawKey s2.entries col
              · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨fv1, fv2, hf1, hf2, hrf2⟩ := htail'.1 col _ hnone1 hlk2
                exact ⟨fv1, fv2, hf1, hf2, (hc k (Nat.le_refl k) w fv1 fv2).mpr hrf2⟩
            · have ht := hrr.2
              cases hst1 : s1.tail <;> cases hst2 : s2.tail
              · simp only [hst2] at htail' ⊢
                intro col fv1 hfv1
                rcases htail'.2 col fv1 hfv1 with his | hisR
                · rw [hlkEq col, Option.isSome_map]
                  exact Or.inl his
                · have hc := hrr.1 col
                  rcases Option.isSome_iff_exists.mp hisR with ⟨rf2, hlk2⟩
                  cases hlk1 : lookupRawKey s1.entries col
                  · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
                  · exact Or.inr rfl
              · simp [hst1, hst2] at ht
              · simp [hst1, hst2] at ht
              · simp only [hst1, hst2] at ht htail' ⊢
                intro col fv1 fv2 hnone1 hnone1' hfv1 hfv2
                rw [hlkEq col, Option.map_eq_none_iff] at hnone1
                have hc := hrr.1 col
                have hnone2 : lookupRawKey s2.entries col = none := by
                  cases hlk2 : lookupRawKey s2.entries col
                  · rfl
                  · simp [RawOptFamEqUpTo, hnone1', hlk2] at hc
                exact (ht k (Nat.le_refl k) w fv1 fv2).mpr (htail'.2 col fv1 fv2 hnone1 hnone2 hfv1 hfv2)
  | .table (.mk es tl ord) => by
    dsimp only [renameAll, renameAllSchema]
    rw [rawInterp_table, rawInterp_table]
    have hlkEq := lookupKeyFieldSyntax_renameAllKeyFields fT fR hK es
    constructor
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hexp, htail⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl1, hcols1, hcells1⟩ := hord ho
        have htl0 : tl = .closed := by cases tl <;> first | rfl | cases htl1
        rw [renameAllKeyFields_map_eval fT fR hK es] at hcols1
        refine ⟨htl0, hcols1, fun cIdx hc he0 rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have he1 : cIdx < (renameAllKeyFields fT fK fR es).length := by rwa [renameAllKeyFields_length]
        have hcell := hcells1 cIdx hc he1 rIdx hr1 hr2 hc1 hc2
        rw [renameAllKeyFields_getElem fT fK fR es cIdx he0 he1] at hcell
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he0)
        exact (rawInterp_renameAll_iff k es[cIdx].2 hT hK hR).mp hcell
      · intro col ft hlk
        have hlk1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = some (renameAll fT fK fR ft) := by
          rw [hlkEq col, hlk]; rfl
        obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col (renameAll fT fK fR ft) hlk1
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_renameAll_iff k ft hT hK hR).mp (hcells rIdx hr1 hr2 hc1 hc2)⟩
      · cases tl with
        | closed =>
          dsimp only [renameAllRowTail] at htail ⊢
          intro cIdx hc
          have his := htail cIdx hc
          rw [hlkEq cols[cIdx], Option.isSome_map] at his
          exact his
        | slush ut =>
          dsimp only [renameAllRowTail] at htail ⊢
          intro cIdx hc hnone rIdx hr1 hr2 hc1 hc2
          have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) cols[cIdx] = none := by
            rw [hlkEq cols[cIdx], hnone]; rfl
          exact (rawInterp_renameAll_iff k ut hT hK hR).mp (htail cIdx hc hnone1 rIdx hr1 hr2 hc1 hc2)
        | rvar r =>
          dsimp only [renameAllRowTail] at htail ⊢
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · simp only [h1] at htail ⊢
            intro cIdx hc
            have his := htail cIdx hc
            rw [hlkEq cols[cIdx], Option.isSome_map] at his
            exact his
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr htail ⊢
            refine ⟨?_, ?_⟩
            · intro col rf2 hnone hlk2
              have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) col = none := by
                rw [hlkEq col, hnone]; rfl
              have hc := hrr.1 col
              cases hlk1 : lookupRawKey s1.entries col
              · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨cIdx, hci, hce, hcells⟩ := htail.1 col _ hnone1 hlk1
                exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
                  (hc k (Nat.le_refl k) w _ _).mp (hcells rIdx hr1 hr2 hc1 hc2)⟩
            · have ht := hrr.2
              cases hst1 : s1.tail <;> cases hst2 : s2.tail
              · simp only [hst1] at htail ⊢
                intro cIdx hc
                rcases htail.2 cIdx hc with his | hisR
                · rw [hlkEq cols[cIdx], Option.isSome_map] at his
                  exact Or.inl his
                · have hcol := hrr.1 cols[cIdx]
                  rcases Option.isSome_iff_exists.mp hisR with ⟨rf1, hlk1⟩
                  cases hlk2 : lookupRawKey s2.entries cols[cIdx]
                  · simp [RawOptFamEqUpTo, hlk1, hlk2] at hcol
                  · exact Or.inr rfl
              · simp [hst1, hst2] at ht
              · simp [hst1, hst2] at ht
              · simp only [hst1, hst2] at ht htail ⊢
                intro cIdx hc hnone hnone2 rIdx hr1 hr2 hc1 hc2
                have hnone1 : lookupKeyFieldSyntax ρK (renameAllKeyFields fT fK fR es) cols[cIdx] = none := by
                  rw [hlkEq cols[cIdx], hnone]; rfl
                have hcol := hrr.1 cols[cIdx]
                have hnone1' : lookupRawKey s1.entries cols[cIdx] = none := by
                  cases hlk1 : lookupRawKey s1.entries cols[cIdx]
                  · rfl
                  · simp [RawOptFamEqUpTo, hlk1, hnone2] at hcol
                exact (ht k (Nat.le_refl k) w _ _).mp
                  (htail.2 cIdx hc hnone1 hnone1' rIdx hr1 hr2 hc1 hc2)
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord', hexp', htail'⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl0, hcols0, hcells0⟩ := hord' ho
        have htl1 : renameAllRowTail fT fK fR tl = .closed := by rw [htl0]; rfl
        have hcols1 : cols = (renameAllKeyFields fT fK fR es).map (fun (ck, _) => evalColKey ρK ck) := by
          rw [renameAllKeyFields_map_eval fT fR hK es]; exact hcols0
        refine ⟨htl1, hcols1, fun cIdx hc he1 rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have he0 : cIdx < es.length := by rwa [renameAllKeyFields_length] at he1
        rw [renameAllKeyFields_getElem fT fK fR es cIdx he0 he1]
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he0)
        exact (rawInterp_renameAll_iff k es[cIdx].2 hT hK hR).mpr
          (hcells0 cIdx hc he0 rIdx hr1 hr2 hc1 hc2)
      · intro col ftRen hlk1
        rw [hlkEq col] at hlk1
        rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
        obtain ⟨cIdx, hc, hce, hcells'⟩ := hexp' col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_renameAll_iff k ft hT hK hR).mpr (hcells' rIdx hr1 hr2 hc1 hc2)⟩
      · cases tl with
        | closed =>
          dsimp only [renameAllRowTail] at htail' ⊢
          intro cIdx hc
          rw [hlkEq cols[cIdx], Option.isSome_map]
          exact htail' cIdx hc
        | slush ut =>
          dsimp only [renameAllRowTail] at htail' ⊢
          intro cIdx hc hnone1 rIdx hr1 hr2 hc1 hc2
          rw [hlkEq cols[cIdx], Option.map_eq_none_iff] at hnone1
          exact (rawInterp_renameAll_iff k ut hT hK hR).mpr (htail' cIdx hc hnone1 rIdx hr1 hr2 hc1 hc2)
        | rvar r =>
          dsimp only [renameAllRowTail] at htail' ⊢
          have hrr := hR r
          cases h1 : ρR[fR r]? <;> cases h2 : ρR'[r]?
          · simp only [h2] at htail' ⊢
            intro cIdx hc
            rw [hlkEq cols[cIdx], Option.isSome_map]
            exact htail' cIdx hc
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr htail' ⊢
            refine ⟨?_, ?_⟩
            · intro col rf1 hnone1 hlk1
              rw [hlkEq col, Option.map_eq_none_iff] at hnone1
              have hc := hrr.1 col
              cases hlk2 : lookupRawKey s2.entries col
              · simp [RawOptFamEqUpTo, hlk1, hlk2] at hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨cIdx, hci, hce, hcells'⟩ := htail'.1 col _ hnone1 hlk2
                exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
                  (hc k (Nat.le_refl k) w _ _).mpr (hcells' rIdx hr1 hr2 hc1 hc2)⟩
            · have ht := hrr.2
              cases hst1 : s1.tail <;> cases hst2 : s2.tail
              · simp only [hst2] at htail' ⊢
                intro cIdx hc
                rcases htail'.2 cIdx hc with his | hisR
                · rw [hlkEq cols[cIdx], Option.isSome_map]
                  exact Or.inl his
                · have hcol := hrr.1 cols[cIdx]
                  rcases Option.isSome_iff_exists.mp hisR with ⟨rf2, hlk2⟩
                  cases hlk1 : lookupRawKey s1.entries cols[cIdx]
                  · simp [RawOptFamEqUpTo, hlk1, hlk2] at hcol
                  · exact Or.inr rfl
              · simp [hst1, hst2] at ht
              · simp [hst1, hst2] at ht
              · simp only [hst1, hst2] at ht htail' ⊢
                intro cIdx hc hnone1 hnone1' rIdx hr1 hr2 hc1 hc2
                rw [hlkEq cols[cIdx], Option.map_eq_none_iff] at hnone1
                have hcol := hrr.1 cols[cIdx]
                have hnone2 : lookupRawKey s2.entries cols[cIdx] = none := by
                  cases hlk2 : lookupRawKey s2.entries cols[cIdx]
                  · rfl
                  · simp [RawOptFamEqUpTo, hnone1', hlk2] at hcol
                exact (ht k (Nat.le_refl k) w _ _).mpr
                  (htail'.2 cIdx hc hnone1 hnone2 rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    dsimp only [renameAll]
    rw [rawInterp_ref, rawInterp_ref]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 (renameAll fT fK fR elemTy) wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT' ρK' ρR' γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_renameAll_iff j elemTy (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)
    exact ⟨fun ⟨l1, l2, hv1, hv2, href, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr hCongr href, htopR⟩,
      fun ⟨l1, l2, hv1, hv2, href', htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) href', htopR⟩⟩
  | .rawArray elemTy => by
    dsimp only [renameAll]
    rw [rawInterp_rawArray, rawInterp_rawArray]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 (renameAll fT fK fR elemTy) wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT' ρK' ρR' γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_renameAll_iff j elemTy (fun idx => (hT idx).antiLe hjle) hK (hR.antiLe hjle)
    exact ⟨fun ⟨l1, l2, hv1, hv2, harr, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr hCongr harr, htopA⟩,
      fun ⟨l1, l2, hv1, hv2, harr', htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) harr', htopA⟩⟩
  | .data adtId args => by
    dsimp only [renameAll]
    rw [rawInterp_data, rawInterp_data]
    have hListIff :
        (match renameAllVarList fT fK fR args with
         | [(vr, elemTy)] =>
           (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
           ∃ pairs, extractDynListPairs adtId (wBase w).allocBij v1 v2 = some pairs ∧
             ∀ p ∈ pairs, rawInterp Δ R k ρT ρK ρR γ1 α1 elemTy w p.1 p.2
         | _ => True) ↔
        (match args with
         | [(vr, elemTy)] =>
           (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
           ∃ pairs, extractDynListPairs adtId (wBase w).allocBij v1 v2 = some pairs ∧
             ∀ p ∈ pairs, rawInterp Δ R k ρT' ρK' ρR' γ1 α1 elemTy w p.1 p.2
         | _ => True) := by
      cases args with
      | nil => dsimp only [renameAllVarList]; exact Iff.rfl
      | cons hd tlA =>
        cases tlA with
        | cons _ _ => dsimp only [renameAllVarList]; exact Iff.rfl
        | nil =>
          rcases hd with ⟨vr, elemTy⟩
          dsimp only [renameAllVarList]
          constructor
          · intro h1 hcond
            obtain ⟨pairs, hp, hall⟩ := h1 hcond
            exact ⟨pairs, hp, fun p hm => (rawInterp_renameAll_iff k elemTy hT hK hR).mp (hall p hm)⟩
          · intro h2 hcond
            obtain ⟨pairs, hp, hall⟩ := h2 hcond
            exact ⟨pairs, hp, fun p hm => (rawInterp_renameAll_iff k elemTy hT hK hR).mpr (hall p hm)⟩
    have hFieldsIff :
        (match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∀ (adt : AdtDecl) (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 ((renameAllVarList fT fK fR args).map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ↔
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i])) := by
      cases k with
      | zero => trivial
      | succ k' =>
        intro adt vdecl vs1 vs2
        have hArgEq : RawEnvEqUpTo k'
            ((renameAllVarList fT fK fR args).map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False)) := by
          intro idx m hm wm x1 x2
          by_cases hidx : idx < args.length
          · have hidx1 : idx < (renameAllVarList fT fK fR args).length := by rwa [renameAllVarList_length]
            have hg1 : ((renameAllVarList fT fK fR args).map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 (renameAll fT fK fR args[idx].2) wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx1,
                renameAllVarList_getElem fT fK fR args idx hidx hidx1]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
            have hmle : m ≤ k' + 1 := Nat.le_of_lt hmlt
            simp only [hmlt, ↓reduceDIte]
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_renameAll_iff m args[idx].2 (fun i => (hT i).antiLe hmle) hK (hR.antiLe hmle)
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            have hge1 : (renameAllVarList fT fK fR args).length ≤ idx := by rwa [renameAllVarList_length]
            simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge, List.getElem?_eq_none hge1]
        exact ⟨fun hf1 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mp (hf1 i hf h1 h2),
          fun hf2 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mpr (hf2 i hf h1 h2)⟩
    constructor
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2,
        hListIff.mp hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ k' => exact ⟨(hFieldsIff adt vdecl vs1 vs2).mp hfields.1, hfields.2⟩
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2,
        hListIff.mpr hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ k' => exact ⟨(hFieldsIff adt vdecl vs1 vs2).mpr hfields.1, hfields.2⟩
  | .refine rId args valArgs u => by
    dsimp only [renameAll]
    rw [rawInterp_refine, rawInterp_refine]
    exact and_congr_left (fun _ => rawInterp_renameAll_iff k u hT hK hR)
  | .union a b => by
    dsimp only [renameAll]
    rw [rawInterp_union, rawInterp_union]
    exact or_congr (rawInterp_renameAll_iff k a hT hK hR) (rawInterp_renameAll_iff k b hT hK hR)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_subst; omega)
    | (apply lex2_le_sub_subst (by omega);
       try (simp only [tyMeasure, schemaMeasure, rowTailMeasure, tyVarsMeasure]);
       omega)

theorem rawInterp_shiftAll_iff {Δ : Adts} {R : Refines} {k : Nat}
    (ρT_pre ρT : List RawFam) (ρK_pre ρK : List PString) (ρR_pre ρR : List RawSchema)
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr} :
    rawInterp Δ R k (ρT_pre ++ ρT) (ρK_pre ++ ρK) (ρR_pre ++ ρR) γ1 α1
        (shiftAll ρT_pre.length ρK_pre.length ρR_pre.length t) w v1 v2 ↔
      rawInterp Δ R k ρT ρK ρR γ1 α1 t w v1 v2 := by
  refine rawInterp_renameAll_iff k t ?_ ?_ ?_
  · intro i
    have hge : ρT_pre.length ≤ i + ρT_pre.length := by omega
    have hsub : i + ρT_pre.length - ρT_pre.length = i := by omega
    simp only [List.getD, List.getElem?_append_right hge, hsub]
    exact RawFamEqUpTo.refl k _
  · intro i
    have hge : ρK_pre.length ≤ i + ρK_pre.length := by omega
    have hsub : i + ρK_pre.length - ρK_pre.length = i := by omega
    simp [List.getD, List.getElem?_append_right hge, hsub]
  · intro r
    have hge : ρR_pre.length ≤ r + ρR_pre.length := by omega
    have hsub : r + ρR_pre.length - ρR_pre.length = r := by omega
    rw [List.getElem?_append_right hge, hsub]
    cases ρR[r]?
    · trivial
    · exact RawSchemaEqUpTo.refl k _

theorem interpSlice_shiftAll_iff {Δ : Adts} {R : Refines} {k : Nat}
    (ρT_pre ρT : List SemTypeFam) (ρK_pre ρK : List PString) (ρR_pre ρR : List SemSchema)
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr} :
    interpSlice Δ R k (ρT_pre ++ ρT) (ρK_pre ++ ρK) (ρR_pre ++ ρR) γ1 α1
        (shiftAll ρT_pre.length ρK_pre.length ρR_pre.length t) w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 := by
  dsimp only [interpSlice, interpFam]
  rw [List.map_append, List.map_append]
  have hlT : ρT_pre.length = (ρT_pre.map SemTypeFam.rel).length := (List.length_map _).symm
  have hlR : ρR_pre.length = (ρR_pre.map SemSchema.toRaw).length := (List.length_map _).symm
  rw [hlT, hlR]
  exact rawInterp_shiftAll_iff (ρT_pre.map SemTypeFam.rel) (ρT.map SemTypeFam.rel)
    ρK_pre ρK (ρR_pre.map SemSchema.toRaw) (ρR.map SemSchema.toRaw) t

theorem interpSlice_shiftTy1_iff {Δ : Adts} {R : Refines} {k : Nat}
    (Rf : SemTypeFam) {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr} :
    interpSlice Δ R k (Rf :: ρT) ρK ρR γ1 α1 (shiftAll 1 0 0 t) w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 :=
  interpSlice_shiftAll_iff [Rf] ρT [] ρK [] ρR t

theorem interpSlice_shiftKey1_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} (s : PString) {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr} :
    interpSlice Δ R k ρT (s :: ρK) ρR γ1 α1 (shiftAll 0 1 0 t) w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 :=
  interpSlice_shiftAll_iff [] ρT [s] ρK [] ρR t

theorem interpSlice_shiftRow1_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} (rs : SemSchema) {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr} :
    interpSlice Δ R k ρT ρK (rs :: ρR) γ1 α1 (shiftAll 0 0 1 t) w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 :=
  interpSlice_shiftAll_iff [] ρT [] ρK [rs] ρR t

mutual
def noFreeArrowParam (d : Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => noFreeArrowParamList (d + 1) ps && noFreeArrowParam (d + 1) r
  | .meth s fn => noFreeArrowParam d s && noFreeArrowParam d fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => noFreeArrowParam d b
  | .mu b => noFreeArrowParam 0 b
  | .tuple ts => noFreeArrowParamList d ts
  | .record fs => noFreeArrowParamFields d fs
  | .openRec s | .table s | .row s => noFreeArrowParamSchema d s
  | .ref t | .rawArray t => noFreeArrowParam d t
  | .data _ args => noFreeArrowParamVars d args
  | .refine _ args vas u =>
    vas.all (fun | .param ad _ => decide (ad < d) | _ => true) &&
    noFreeArrowParamVars d args &&
    noFreeArrowParam d u
  | .union a b => noFreeArrowParam d a && noFreeArrowParam d b

def noFreeArrowParamRowTail (d : Nat) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => noFreeArrowParam d t

def noFreeArrowParamSchema (d : Nat) : Schema → Bool
  | .mk es tl _ => noFreeArrowParamKeyFields d es && noFreeArrowParamRowTail d tl

def noFreeArrowParamKeyFields (d : Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noFreeArrowParam d t && noFreeArrowParamKeyFields d rest

def noFreeArrowParamList (d : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => noFreeArrowParam d t && noFreeArrowParamList d ts

def noFreeArrowParamFields (d : Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noFreeArrowParam d t && noFreeArrowParamFields d rest

def noFreeArrowParamVars (d : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noFreeArrowParam d t && noFreeArrowParamVars d rest
end

private theorem wfRefineValIndex_param_lt {D : Defs} {vd : Nat} {ar : List Nat} {au : Bool}
    {vi : ValIndex} (h : WfRefineValIndex D vd ar au vi = true) :
    (match vi with | .param ad _ => decide (ad < ar.length) | _ => true) = true := by
  cases vi with
  | param ad p =>
    dsimp only [WfRefineValIndex] at h
    cases hg : ar[ad]? with
    | none => rw [hg] at h; cases h
    | some _ =>
      have hlt : ad < ar.length := Nat.lt_of_not_le (fun hge => by
        rw [List.getElem?_eq_none hge] at hg; cases hg)
      exact decide_eq_true hlt
  | _ => rfl

mutual
theorem wfRefineTy_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (t : Ty) :
    WfRefineTy R D vd ar au t = true → noFreeArrowParam ar.length t = true := by
  cases t with
  | num | str | singStr _ | bool | nothing | top | bot | tvar _ => intro _; rfl
  | arrow ps r =>
    intro h
    simp only [WfRefineTy, Bool.and_eq_true] at h
    have hps := wfRefineTyList_noFreeArrowParam ps h.1
    have hr := wfRefineTy_noFreeArrowParam r h.2
    simp only [List.length_cons] at hps hr
    simp [noFreeArrowParam, hps, hr]
  | meth s fn =>
    intro h
    simp only [WfRefineTy, Bool.and_eq_true] at h
    simp [noFreeArrowParam, wfRefineTy_noFreeArrowParam s h.1, wfRefineTy_noFreeArrowParam fn h.2]
  | forall_ b | forallKey _ b | forallRow _ b =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTy_noFreeArrowParam b h
  | mu b =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTy_noFreeArrowParam (ar := []) b h
  | tuple ts =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTyList_noFreeArrowParam ts h
  | record fs =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTyFields_noFreeArrowParam fs h
  | openRec s | table s | row s =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineSchema_noFreeArrowParam s h
  | ref u | rawArray u =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTy_noFreeArrowParam (au := false) u h
  | data _ args =>
    intro h
    simp only [WfRefineTy] at h
    exact wfRefineTyVars_noFreeArrowParam args h
  | refine rId args vas u =>
    intro h
    simp only [WfRefineTy, Bool.and_eq_true] at h
    cases hrd : R[rId]? with
    | none => simp [hrd] at h
    | some rd =>
      have h0 := h.1.1
      simp only [hrd, Bool.and_eq_true] at h0
      have hvas : vas.all (fun | .param ad _ => decide (ad < ar.length) | _ => true) = true := by
        rw [List.all_eq_true]
        intro vi hvi
        have hwvi := List.all_eq_true.mp h0.1.2 vi hvi
        cases vi with
        | param ad p => exact wfRefineValIndex_param_lt hwvi
        | _ => rfl
      simp [noFreeArrowParam, hvas, wfRefineTyVars_noFreeArrowParam args h.1.2,
        wfRefineTy_noFreeArrowParam u h.2]
  | union a b =>
    intro h
    simp only [WfRefineTy, Bool.and_eq_true] at h
    simp [noFreeArrowParam, wfRefineTy_noFreeArrowParam a h.1, wfRefineTy_noFreeArrowParam b h.2]
termination_by sizeOf t

theorem wfRefineRowTail_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (tl : RowTail) :
    WfRefineRowTail R D vd ar au tl = true → noFreeArrowParamRowTail ar.length tl = true := by
  cases tl with
  | closed | rvar _ => intro _; rfl
  | slush t => intro h; exact wfRefineTy_noFreeArrowParam t h
termination_by sizeOf tl

theorem wfRefineSchema_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (s : Schema) :
    WfRefineSchema R D vd ar au s = true → noFreeArrowParamSchema ar.length s = true := by
  cases s with
  | mk es tl _ =>
    intro h
    simp only [WfRefineSchema, Bool.and_eq_true] at h
    simp [noFreeArrowParamSchema, wfRefineKeyFields_noFreeArrowParam es h.1,
      wfRefineRowTail_noFreeArrowParam tl h.2]
termination_by sizeOf s

theorem wfRefineKeyFields_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (es : List (ColKey × Ty)) :
    WfRefineKeyFields R D vd ar au es = true → noFreeArrowParamKeyFields ar.length es = true := by
  cases es with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h
    simp only [WfRefineKeyFields, Bool.and_eq_true] at h
    simp [noFreeArrowParamKeyFields, wfRefineTy_noFreeArrowParam t h.1,
      wfRefineKeyFields_noFreeArrowParam rest h.2]
termination_by sizeOf es

theorem wfRefineTyList_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (ts : List Ty) :
    WfRefineTyList R D vd ar au ts = true → noFreeArrowParamList ar.length ts = true := by
  cases ts with
  | nil => intro _; rfl
  | cons t rest =>
    intro h
    simp only [WfRefineTyList, Bool.and_eq_true] at h
    simp [noFreeArrowParamList, wfRefineTy_noFreeArrowParam t h.1,
      wfRefineTyList_noFreeArrowParam rest h.2]
termination_by sizeOf ts

theorem wfRefineTyFields_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (fs : List (PString × Ty)) :
    WfRefineTyFields R D vd ar au fs = true → noFreeArrowParamFields ar.length fs = true := by
  cases fs with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h
    simp only [WfRefineTyFields, Bool.and_eq_true] at h
    simp [noFreeArrowParamFields, wfRefineTy_noFreeArrowParam t h.1,
      wfRefineTyFields_noFreeArrowParam rest h.2]
termination_by sizeOf fs

theorem wfRefineTyVars_noFreeArrowParam {R : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} (vs : List (Variance × Ty)) :
    WfRefineTyVars R D vd ar au vs = true → noFreeArrowParamVars ar.length vs = true := by
  cases vs with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h
    simp only [WfRefineTyVars, Bool.and_eq_true] at h
    simp [noFreeArrowParamVars, wfRefineTy_noFreeArrowParam t h.1,
      wfRefineTyVars_noFreeArrowParam rest h.2]
termination_by sizeOf vs
end

private theorem noFreeArrowParam_getElem_list {d : Nat} :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      noFreeArrowParamList d ts = true → noFreeArrowParam d ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noFreeArrowParamList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noFreeArrowParamList] at h
    exact noFreeArrowParam_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem noFreeArrowParam_lookupField {d : Nat} :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      noFreeArrowParamFields d fs = true → lookupField fs col = some ft → noFreeArrowParam d ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t) :: rest, col, _, h, hlk => by
    simp [noFreeArrowParamFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact noFreeArrowParam_lookupField h.2 hlk

private theorem noFreeArrowParam_mem_keyFields {d : Nat} {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      noFreeArrowParamKeyFields d es = true → (ck, ft) ∈ es → noFreeArrowParam d ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [noFreeArrowParamKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact noFreeArrowParam_mem_keyFields h.2 hrest

private theorem noFreeArrowParam_lookupKeyFieldSyntax {d : Nat} {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : noFreeArrowParamKeyFields d es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    noFreeArrowParam d ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact noFreeArrowParam_mem_keyFields hes hm

private theorem noFreeArrowParam_getElem_vars {d : Nat} :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      noFreeArrowParamVars d vs = true → noFreeArrowParam d vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noFreeArrowParamVars] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noFreeArrowParamVars] at h
    exact noFreeArrowParam_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

private theorem resolveRefineValArgs_alpha_prefix (defs1 : DynDefs) (γ1 : List DynExpr)
    (α_pre α1 α2 : List (List DynExpr)) :
    ∀ {vas : List ValIndex},
      vas.all (fun | .param ad _ => decide (ad < α_pre.length) | _ => true) = true →
      resolveRefineValArgs defs1 γ1 (α_pre ++ α1) vas =
      resolveRefineValArgs defs1 γ1 (α_pre ++ α2) vas
  | [], _ => rfl
  | vi :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hvi : resolveRefineValIndex defs1 γ1 (α_pre ++ α1) vi =
        resolveRefineValIndex defs1 γ1 (α_pre ++ α2) vi := by
      match vi with
      | .param ad p =>
        have hlt : ad < α_pre.length := of_decide_eq_true h.1
        dsimp only [resolveRefineValIndex]
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      | .global _ b => cases b <;> rfl
      | .local _ | .unres => rfl
    dsimp only [resolveRefineValArgs]
    rw [hvi, resolveRefineValArgs_alpha_prefix defs1 γ1 α_pre α1 α2 h.2]

theorem dataListClause_congr {Δ : Adts} (adtId : Nat) (b : PartialBij) (v1 v2 : DynExpr)
    (P1 P2 : Ty → DynExpr → DynExpr → Prop) :
    ∀ (args1 args2 : List (Variance × Ty)),
      args1.map Prod.fst = args2.map Prod.fst →
      (∀ vr t1 t2, args1 = [(vr, t1)] → args2 = [(vr, t2)] →
        ∀ u1 u2, P1 t1 u1 u2 ↔ P2 t2 u1 u2) →
      ((match args1 with
        | [(vr, elemTy)] =>
          (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
          ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
            ∀ p ∈ pairs, P1 elemTy p.1 p.2
        | _ => True) ↔
       (match args2 with
        | [(vr, elemTy)] =>
          (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
          ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
            ∀ p ∈ pairs, P2 elemTy p.1 p.2
        | _ => True))
  | [], [] => fun _ _ => Iff.rfl
  | [], _ :: _ => fun h => by cases h
  | _ :: _, [] => fun h => by cases h
  | [(vr1, t1)], [(vr2, t2)] => fun hvr hElem => by
    injection hvr with hve _
    subst hve
    dsimp only
    have hIff := hElem vr1 t1 t2 rfl rfl
    exact ⟨fun h1 hc => by obtain ⟨ps, hp, hall⟩ := h1 hc; exact ⟨ps, hp, fun p hm => (hIff p.1 p.2).mp (hall p hm)⟩,
           fun h2 hc => by obtain ⟨ps, hp, hall⟩ := h2 hc; exact ⟨ps, hp, fun p hm => (hIff p.1 p.2).mpr (hall p hm)⟩⟩
  | [_], _ :: _ :: _ => fun h => by injection h with _ h2; cases h2
  | _ :: _ :: _, [_] => fun h => by injection h with _ h2; cases h2
  | _ :: _ :: _, _ :: _ :: _ => fun _ _ => Iff.rfl

theorem substAllVarList_map_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (vs : List (Variance × Ty)), (substAllVarList σT σK σR vs).map Prod.fst = vs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (substAllVarList_map_fst σT σK σR rest)

theorem rawInterp_alpha_prefix_iff {Δ : Adts} {R : Refines}
    (k : Nat) {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} (α_pre α1 α2 : List (List DynExpr)) (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hnf : noFreeArrowParam α_pre.length t = true) :
    rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) t w v1 v2 ↔
      rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α2) t w v1 v2 :=
  match t with
  | .bot => by rw [rawInterp_bot, rawInterp_bot]
  | .num => by rw [rawInterp_num, rawInterp_num]
  | .str => by rw [rawInterp_str, rawInterp_str]
  | .singStr _ => by rw [rawInterp_singStr, rawInterp_singStr]
  | .bool => by rw [rawInterp_bool, rawInterp_bool]
  | .nothing => by rw [rawInterp_nothing, rawInterp_nothing]
  | .top => rawInterp_top_both ..
  | .tvar _ => by rw [rawInterp_tvar, rawInterp_tvar]
  | .arrow ps r => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at hnf
    rw [rawInterp_arrow, rawInterp_arrow]
    constructor
    · rintro ⟨hsh, hf1, hf2, hbody⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2
        have hargs1 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: (α_pre ++ α1)) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          have hpi : noFreeArrowParam (vs1 :: α_pre).length ps[i] = true :=
            noFreeArrowParam_getElem_list hp hnf.1
          exact (rawInterp_alpha_prefix_iff j' (vs1 :: α_pre) α1 α2 ps[i] hpi).mpr (hargs2 i hp h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1)
        intro m hm wm u1 u2 hr1
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr1 ⊢
        exact (rawInterp_alpha_prefix_iff m (vs1 :: α_pre) α1 α2 r hnf.2).mp hr1
    · rintro ⟨hsh, hf1, hf2, hbody2⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1
        have hargs2 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: (α_pre ++ α2)) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          have hpi : noFreeArrowParam (vs1 :: α_pre).length ps[i] = true :=
            noFreeArrowParam_getElem_list hp hnf.1
          exact (rawInterp_alpha_prefix_iff j' (vs1 :: α_pre) α1 α2 ps[i] hpi).mp (hargs1 i hp h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody2 j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2)
        intro m hm wm u1 u2 hr2
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr2 ⊢
        exact (rawInterp_alpha_prefix_iff m (vs1 :: α_pre) α1 α2 r hnf.2).mpr hr2
  | .meth s fn => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at hnf
    rw [rawInterp_meth, rawInterp_meth]
    constructor
    · rintro ⟨hsh, hmv, hbody⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2
        have hself1 := (rawInterp_alpha_prefix_iff j' α_pre α1 α2 s hnf.1).mpr hself2
        exact (rawInterp_alpha_prefix_iff j' α_pre α1 α2 fn hnf.2).mp
          (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1)
    · rintro ⟨hsh, hmv, hbody2⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1
        have hself2 := (rawInterp_alpha_prefix_iff j' α_pre α1 α2 s hnf.1).mp hself1
        exact (rawInterp_alpha_prefix_iff j' α_pre α1 α2 fn hnf.2).mpr
          (hbody2 ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2)
  | .forall_ b => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_forall, rawInterp_forall]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mp (hb Rf htop)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mpr (hb Rf htop)⟩⟩
  | .forallKey _ b => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_forallKey, rawInterp_forallKey]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mp (hb s hap)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mpr (hb s hap)⟩⟩
  | .forallRow _ b => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_forallRow, rawInterp_forallRow]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mp (hb rs hord hdist hap htopE htopT)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf).mpr (hb rs hord hdist hap htopE htopT)⟩⟩
  | .mu body => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_mu, rawInterp_mu]
    have hPrevEq : ∀ (j : Nat) (hj : j < k) (wj : World j) (x1 x2 : DynExpr),
        rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) (.mu body) wj x1 x2 ↔
        rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α2) (.mu body) wj x1 x2 :=
      fun j _ _ _ _ => rawInterp_alpha_prefix_iff j α_pre α1 α2 (.mu body) hnf
    have hExtEq : ∀ (P : World k → DynExpr → DynExpr → Prop),
        RawFamEqUpTo k
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) (.mu body)) P)
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α2) (.mu body)) P) := by
      intro P j hj wj x1 x2
      by_cases hlt : j < k
      · simp only [extMuRaw_lt _ _ hlt]
        exact hPrevEq j hlt wj x1 x2
      · have heq : j = k := by omega
        subst heq
        simp only [extMuRaw_eq]
    constructor
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed2 => hlfp P (fun wk u1 u2 htopK hbody1 => ?_)⟩
      have hbody1' := (rawInterp_alpha_prefix_iff k [] (α_pre ++ α1) (α_pre ++ α2) body hnf).mp hbody1
      exact hclosed2 wk u1 u2 htopK
        ((rawInterp_congr_env (RawEnvEqUpTo.cons (hExtEq P) (RawEnvEqUpTo.refl k ρT))
          (RawRowEnvEqUpTo.refl k ρR)).mp hbody1')
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed1 => hlfp P (fun wk u1 u2 htopK hbody2 => ?_)⟩
      have hbody2' := (rawInterp_alpha_prefix_iff k [] (α_pre ++ α1) (α_pre ++ α2) body hnf).mpr hbody2
      exact hclosed1 wk u1 u2 htopK
        ((rawInterp_congr_env (RawEnvEqUpTo.cons (hExtEq P).symm (RawEnvEqUpTo.refl k ρT))
          (RawRowEnvEqUpTo.refl k ρR)).mp hbody2')
  | .tuple ts => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_tuple, rawInterp_tuple]
    constructor
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht h1 h2 => ?_⟩
      have _ := tyMeasure_lt_of_getElem_list ht
      exact (rawInterp_alpha_prefix_iff k α_pre α1 α2 ts[i]
        (noFreeArrowParam_getElem_list ht hnf)).mp (helems i ht h1 h2)
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems2⟩
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht h1 h2 => ?_⟩
      have _ := tyMeasure_lt_of_getElem_list ht
      exact (rawInterp_alpha_prefix_iff k α_pre α1 α2 ts[i]
        (noFreeArrowParam_getElem_list ht hnf)).mpr (helems2 i ht h1 h2)
  | .record fs => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_record, rawInterp_record]
    constructor
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft hlk => ?_⟩
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2,
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft (noFreeArrowParam_lookupField hnf hlk)).mp hft⟩
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields2⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft hlk => ?_⟩
      obtain ⟨fv1, fv2, h1, h2, hft2⟩ := hfields2 col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2,
        (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft (noFreeArrowParam_lookupField hnf hlk)).mpr hft2⟩
  | .openRec (.mk es tl ord) => by
    have hnfObj : noFreeArrowParam α_pre.length (.openRec (.mk es tl ord)) = true := hnf
    simp only [noFreeArrowParam, noFreeArrowParamSchema, Bool.and_eq_true] at hnf
    refine rawInterp_openRec_congr ?_ ?_ (fun i' _ _ _ _ _ => rawInterp_alpha_prefix_iff i' α_pre α1 α2 (.openRec (.mk es tl ord)) hnfObj)
    · intro m _ wm _ col
      dsimp only [openRecFieldAt]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro _ _ _ u1 u2
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact rawInterp_alpha_prefix_iff m α_pre α1 α2 ft (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)
      | none =>
        cases tl with
        | closed | slush _ => trivial
        | rvar r =>
          dsimp only
          cases ρR[r]? with
          | none => trivial
          | some rs =>
            dsimp only
            cases lookupRawKey rs.entries col with
            | none => trivial
            | some _ => dsimp only [Option.map, RawOptFamEqUpTo]; intro _ _ _ _ _; exact Iff.rfl
    · intro defs1 _ col
      dsimp only [openRecCanBeMeth]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        dsimp only
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        have hnfFt := noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk
        exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (rawInterp_alpha_prefix_iff 0 α_pre α1 α2 ft hnfFt).mp h⟩,
               fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (rawInterp_alpha_prefix_iff 0 α_pre α1 α2 ft hnfFt).mpr h⟩⟩
      | none => exact Iff.rfl
  | .row (.mk es tl ord) => by
    simp only [noFreeArrowParam, noFreeArrowParamSchema, Bool.and_eq_true] at hnf
    rw [rawInterp_row, rawInterp_row]
    constructor
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col ft hlk
        obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2,
          (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)).mp hft⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hnfUt : noFreeArrowParam α_pre.length ut = true := by
            have h2 := hnf.2; simp [htl, noFreeArrowParamRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            (rawInterp_alpha_prefix_iff k α_pre α1 α2 ut hnfUt).mp (htail col fv1 fv2 hn h1 h2)
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp2, htail2⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col ft hlk
        obtain ⟨fv1, fv2, h1, h2, hft2⟩ := hexp2 col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2,
          (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)).mpr hft2⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail2; exact htail2
        | slush ut =>
          simp only [htl] at htail2
          have hnfUt : noFreeArrowParam α_pre.length ut = true := by
            have h2 := hnf.2; simp [htl, noFreeArrowParamRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            (rawInterp_alpha_prefix_iff k α_pre α1 α2 ut hnfUt).mpr (htail2 col fv1 fv2 hn h1 h2)
  | .table (.mk es tl ord) => by
    simp only [noFreeArrowParam, noFreeArrowParamSchema, Bool.and_eq_true] at hnf
    rw [rawInterp_table, rawInterp_table]
    constructor
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hexp, htail⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl0, hcols0, hcells0⟩ := hord ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        have hnfCell := noFreeArrowParam_mem_keyFields hnf.1 (List.getElem_mem he)
        exact (rawInterp_alpha_prefix_iff k α_pre α1 α2 es[cIdx].2 hnfCell).mp
          (hcells0 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col ft hlk
        obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft
            (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)).mp (hcells rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hnfUt : noFreeArrowParam α_pre.length ut = true := by
            have h2 := hnf.2; simp [htl, noFreeArrowParamRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_alpha_prefix_iff k α_pre α1 α2 ut hnfUt).mp (htail cIdx hc hn rIdx hr1 hr2 hc1 hc2)
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord2, hexp2, htail2⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl0, hcols0, hcells2⟩ := hord2 ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        have hnfCell := noFreeArrowParam_mem_keyFields hnf.1 (List.getElem_mem he)
        exact (rawInterp_alpha_prefix_iff k α_pre α1 α2 es[cIdx].2 hnfCell).mpr
          (hcells2 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col ft hlk
        obtain ⟨cIdx, hc, hce, hcells2⟩ := hexp2 col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_alpha_prefix_iff k α_pre α1 α2 ft
            (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)).mpr (hcells2 rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail2; exact htail2
        | slush ut =>
          simp only [htl] at htail2
          have hnfUt : noFreeArrowParam α_pre.length ut = true := by
            have h2 := hnf.2; simp [htl, noFreeArrowParamRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_alpha_prefix_iff k α_pre α1 α2 ut hnfUt).mpr (htail2 cIdx hc hn rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_ref, rawInterp_ref]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) elemTy wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α2) elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      exact rawInterp_alpha_prefix_iff j α_pre α1 α2 elemTy hnf
    exact ⟨fun ⟨l1, l2, hv1, hv2, href, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr hCongr href, htopR⟩,
      fun ⟨l1, l2, hv1, hv2, href2, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) href2, htopR⟩⟩
  | .rawArray elemTy => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_rawArray, rawInterp_rawArray]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) elemTy wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α2) elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      exact rawInterp_alpha_prefix_iff j α_pre α1 α2 elemTy hnf
    exact ⟨fun ⟨l1, l2, hv1, hv2, harr, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr hCongr harr, htopA⟩,
      fun ⟨l1, l2, hv1, hv2, harr2, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) harr2, htopA⟩⟩
  | .data adtId args => by
    simp only [noFreeArrowParam] at hnf
    rw [rawInterp_data, rawInterp_data]
    have hListIff := dataListClause_congr (Δ := Δ) adtId (wBase w).allocBij v1 v2
      (fun elemTy => rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) elemTy w)
      (fun elemTy => rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α2) elemTy w)
      args args rfl
      (fun vr t1 t2 h1 h2 _ _ => by
        have ht12 : t1 = t2 := by rw [h1] at h2; injection h2 with hhd _; injection hhd
        subst ht12
        have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by rw [h1]; simp [tyVarsMeasure]; omega
        have hnfEl : noFreeArrowParam α_pre.length t1 = true := by
          have hnf' := hnf; rw [h1] at hnf'; simpa [noFreeArrowParamVars] using hnf'
        exact rawInterp_alpha_prefix_iff k α_pre α1 α2 t1 hnfEl)
    have hFieldsIff :
        (match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∀ (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ↔
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α2) argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i])) := by
      cases k with
      | zero => trivial
      | succ k' =>
        intro vdecl vs1 vs2
        have hArgEq : RawEnvEqUpTo k'
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α2) argTy wm u1 u2 else False)) := by
          intro idx m hm wm x1 x2
          by_cases hidx : idx < args.length
          · have hg1 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α2) argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α2) args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
            simp only [hmlt, ↓reduceDIte]
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_alpha_prefix_iff m α_pre α1 α2 args[idx].2 (noFreeArrowParam_getElem_vars hidx hnf)
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
        exact ⟨fun hf1 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mp (hf1 i hf h1 h2),
          fun hf2 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mpr (hf2 i hf h1 h2)⟩
    constructor
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hListIff.mp hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mp hfields.1, hfields.2⟩
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hListIff.mpr hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mpr hfields.1, hfields.2⟩
  | .refine rId _ vas u => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at hnf
    rw [rawInterp_refine, rawInterp_refine]
    have hRefEq : RefineSide1Holds Δ R rId vas γ1 (α_pre ++ α1) (wBase w).defs1 v1 =
        RefineSide1Holds Δ R rId vas γ1 (α_pre ++ α2) (wBase w).defs1 v1 := by
      unfold RefineSide1Holds
      rw [resolveRefineValArgs_alpha_prefix (wBase w).defs1 γ1 α_pre α1 α2 hnf.1.1]
    rw [hRefEq]
    exact and_congr_left (fun _ => rawInterp_alpha_prefix_iff k α_pre α1 α2 u hnf.2)
  | .union a b => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at hnf
    rw [rawInterp_union, rawInterp_union]
    exact or_congr (rawInterp_alpha_prefix_iff k α_pre α1 α2 a hnf.1)
      (rawInterp_alpha_prefix_iff k α_pre α1 α2 b hnf.2)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_subst; omega)
    | (apply lex2_le_sub_subst (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       omega)

theorem rawInterp_alpha_indep {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} (α1 α2 : List (List DynExpr)) {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hnf : noFreeArrowParam 0 t = true) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 t w v1 v2 ↔
      rawInterp Δ R k ρT ρK ρR γ1 α2 t w v1 v2 :=
  rawInterp_alpha_prefix_iff k [] α1 α2 t hnf

def evalRawKeyFields (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) :
    List (ColKey × Ty) → List (PString × RawFam)
  | [] => []
  | (ck, t) :: rest =>
    (evalColKey ρK ck, fun m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α1 t wm u1 u2) ::
      evalRawKeyFields Δ R ρT ρK ρR γ1 α1 rest

def evalRawSchema (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) : Schema → RawSchema
  | .mk es tl ord =>
    let esRaw := evalRawKeyFields Δ R ρT ρK ρR γ1 α1 es
    match tl with
    | .closed => { entries := esRaw, tail := .closed, ordered := ord }
    | .slush ut =>
      { entries := esRaw
        tail := .slush (fun m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α1 ut wm u1 u2)
        ordered := ord }
    | .rvar r =>
      let rs := ρR.getD r emptyRawSchema
      { entries := esRaw ++ rs.entries, tail := rs.tail, ordered := ord }

theorem evalSemSchema_toRaw (Δ : Adts) (R : Refines)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (s : Schema) :
    (evalSemSchema Δ R ρT ρK ρR γ1 α1 s).toRaw =
      evalRawSchema Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 s := by
  cases s with
  | mk es tl ord =>
    have hes : (es.map (fun (ck, t) => (evalColKey ρK ck, interpFam Δ R ρT ρK ρR γ1 α1 t))).map
        (fun (nm, Rf) => (nm, Rf.rel)) =
        evalRawKeyFields Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es := by
      induction es with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ck, t⟩
        dsimp only [List.map, evalRawKeyFields, interpFam]
        exact congrArg (_ :: ·) ih
    cases tl with
    | closed =>
      dsimp only [evalSemSchema, evalRawSchema, SemSchema.toRaw, SemTail.toRaw]
      rw [hes]
    | slush ut =>
      dsimp only [evalSemSchema, evalRawSchema, SemSchema.toRaw, SemTail.toRaw]
      rw [hes]
      rfl
    | rvar r =>
      dsimp only [evalSemSchema, evalRawSchema]
      cases hr : ρR[r]? with
      | none =>
        simp [List.getD, hr, hes, emptyRawSchema, SemSchema.toRaw, SemTail.toRaw]
      | some rs =>
        dsimp only [List.getD, SemSchema.toRaw]
        rw [List.getElem?_map, hr, List.map_append, hes]
        rfl

theorem lookupRawKey_append (es1 es2 : List (PString × RawFam)) (col : PString) :
    lookupRawKey (es1 ++ es2) col =
      match lookupRawKey es1 col with
      | some rf => some rf
      | none => lookupRawKey es2 col := by
  induction es1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, rf⟩
    dsimp only [List.cons_append, lookupRawKey]
    by_cases heq : (nm == col) = true
    · simp [heq]
    · simp [heq, ih]

theorem lookupKeyFieldSyntax_append (ρK : List PString) (es1 es2 : List (ColKey × Ty)) (col : PString) :
    lookupKeyFieldSyntax ρK (es1 ++ es2) col =
      match lookupKeyFieldSyntax ρK es1 col with
      | some ft => some ft
      | none => lookupKeyFieldSyntax ρK es2 col := by
  induction es1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨ck, ft⟩
    dsimp only [List.cons_append, lookupKeyFieldSyntax]
    by_cases heq : (evalColKey ρK ck == col) = true
    · simp [heq]
    · simp [heq, ih]

theorem lookupRawKey_evalRawKeyFields (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (res : List (ColKey × Ty)) (col : PString) :
    lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α1 res) col =
      (lookupKeyFieldSyntax ρK res col).map
        (fun ft m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α1 ft wm u1 u2) := by
  induction res with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨ck, ft⟩
    dsimp only [evalRawKeyFields, lookupRawKey, lookupKeyFieldSyntax]
    by_cases heq : (evalColKey ρK ck == col) = true
    · simp [heq]
    · simp [heq, ih]

theorem evalRawSchema_shiftSchemaAll {Δ : Adts} {R : Refines} {k : Nat}
    (ρT_pre ρT : List RawFam) (ρK_pre ρK : List PString) (ρR_pre ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (s : Schema) :
    RawSchemaEqUpTo k
      (evalRawSchema Δ R (ρT_pre ++ ρT) (ρK_pre ++ ρK) (ρR_pre ++ ρR) γ1 α1
        (shiftSchemaAll ρT_pre.length ρK_pre.length ρR_pre.length s))
      (evalRawSchema Δ R ρT ρK ρR γ1 α1 s) := by
  cases s with
  | mk es tl ord =>
    have hK : ∀ i, (ρK_pre ++ ρK).getD (i + ρK_pre.length) PString.empty = ρK.getD i PString.empty := by
      intro i
      have hge : ρK_pre.length ≤ i + ρK_pre.length := by omega
      have hsub : i + ρK_pre.length - ρK_pre.length = i := by omega
      simp [List.getD, List.getElem?_append_right hge, hsub]
    have hes : ∀ col,
        RawOptFamEqUpTo k
          (lookupRawKey (evalRawKeyFields Δ R (ρT_pre ++ ρT) (ρK_pre ++ ρK) (ρR_pre ++ ρR) γ1 α1
            (renameAllKeyFields (· + ρT_pre.length) (· + ρK_pre.length) (· + ρR_pre.length) es)) col)
          (lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α1 es) col) := by
      intro col
      rw [lookupRawKey_evalRawKeyFields, lookupRawKey_evalRawKeyFields,
          lookupKeyFieldSyntax_renameAllKeyFields _ _ hK es col]
      cases lookupKeyFieldSyntax ρK es col with
      | none => trivial
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro j _ wj u1 u2
        exact rawInterp_shiftAll_iff ρT_pre ρT ρK_pre ρK ρR_pre ρR ft
    cases tl with
    | closed =>
      exact ⟨hes, trivial⟩
    | slush ut =>
      refine ⟨hes, ?_⟩
      dsimp only [shiftSchemaAll, renameAllSchema, renameAllRowTail, evalRawSchema]
      intro j _ wj u1 u2
      exact rawInterp_shiftAll_iff ρT_pre ρT ρK_pre ρK ρR_pre ρR ut
    | rvar r =>
      dsimp only [shiftSchemaAll, renameAllSchema, renameAllRowTail, evalRawSchema]
      have hge : ρR_pre.length ≤ r + ρR_pre.length := by omega
      have hsub : r + ρR_pre.length - ρR_pre.length = r := by omega
      have hget : (ρR_pre ++ ρR).getD (r + ρR_pre.length) emptyRawSchema = ρR.getD r emptyRawSchema := by
        simp [List.getD, List.getElem?_append_right hge, hsub]
      rw [hget]
      refine ⟨fun col => ?_, ?_⟩
      · rw [lookupRawKey_append, lookupRawKey_append]
        have hec := hes col
        cases h1 : lookupRawKey (evalRawKeyFields Δ R (ρT_pre ++ ρT) (ρK_pre ++ ρK) (ρR_pre ++ ρR) γ1 α1
            (renameAllKeyFields (· + ρT_pre.length) (· + ρK_pre.length) (· + ρR_pre.length) es)) col <;>
          cases h2 : lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α1 es) col
        · cases lookupRawKey (ρR.getD r emptyRawSchema).entries col
          · trivial
          · exact RawFamEqUpTo.refl k _
        · simp [RawOptFamEqUpTo, h1, h2] at hec
        · simp [RawOptFamEqUpTo, h1, h2] at hec
        · simp only [RawOptFamEqUpTo, h1, h2] at hec ⊢
          exact hec
      · cases (ρR.getD r emptyRawSchema).tail
        · trivial
        · exact RawFamEqUpTo.refl k _

theorem evalRawSchema_alpha_indep {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} (α1 α2 : List (List DynExpr)) {s : Schema}
    (hnf : noFreeArrowParamSchema 0 s = true) :
    RawSchemaEqUpTo k
      (evalRawSchema Δ R ρT ρK ρR γ1 α1 s)
      (evalRawSchema Δ R ρT ρK ρR γ1 α2 s) := by
  cases s with
  | mk es tl ord =>
    simp only [noFreeArrowParamSchema, Bool.and_eq_true] at hnf
    have hes : ∀ col,
        RawOptFamEqUpTo k
          (lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α1 es) col)
          (lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α2 es) col) := by
      intro col
      rw [lookupRawKey_evalRawKeyFields, lookupRawKey_evalRawKeyFields]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | none => trivial
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro j _ wj u1 u2
        exact rawInterp_alpha_indep α1 α2 (noFreeArrowParam_lookupKeyFieldSyntax hnf.1 hlk)
    cases htl : tl with
    | closed => exact ⟨hes, trivial⟩
    | slush ut =>
      have hnfUt : noFreeArrowParam 0 ut = true := by
        have h2 := hnf.2; simp [htl, noFreeArrowParamRowTail] at h2; exact h2
      refine ⟨hes, ?_⟩
      dsimp only [evalRawSchema]
      intro j _ wj u1 u2
      exact rawInterp_alpha_indep α1 α2 hnfUt
    | rvar r =>
      dsimp only [evalRawSchema]
      refine ⟨fun col => ?_, ?_⟩
      · rw [lookupRawKey_append, lookupRawKey_append]
        have hec := hes col
        cases h1 : lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α1 es) col <;>
          cases h2 : lookupRawKey (evalRawKeyFields Δ R ρT ρK ρR γ1 α2 es) col
        · cases lookupRawKey (ρR.getD r emptyRawSchema).entries col
          · trivial
          · exact RawFamEqUpTo.refl k _
        · simp [RawOptFamEqUpTo, h1, h2] at hec
        · simp [RawOptFamEqUpTo, h1, h2] at hec
        · simp only [RawOptFamEqUpTo, h1, h2] at hec ⊢; exact hec
      · cases (ρR.getD r emptyRawSchema).tail
        · trivial
        · exact RawFamEqUpTo.refl k _

mutual
def noOrderedRvar : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => noOrderedRvarList ps && noOrderedRvar r
  | .meth s fn => noOrderedRvar s && noOrderedRvar fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b => noOrderedRvar b
  | .tuple ts => noOrderedRvarList ts
  | .record fs => noOrderedRvarFields fs
  | .openRec s | .table s | .row s => noOrderedRvarSchema s
  | .data _ args => noOrderedRvarVars args
  | .refine _ args _ u => noOrderedRvarVars args && noOrderedRvar u
  | .union a b => noOrderedRvar a && noOrderedRvar b

def noOrderedRvarRowTail : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => noOrderedRvar t

def noOrderedRvarSchema : Schema → Bool
  | .mk es tl ord =>
    noOrderedRvarKeyFields es && noOrderedRvarRowTail tl &&
    match tl with
    | .rvar _ => !ord
    | _ => true

def noOrderedRvarKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noOrderedRvar t && noOrderedRvarKeyFields rest

def noOrderedRvarList : List Ty → Bool
  | [] => true
  | t :: ts => noOrderedRvar t && noOrderedRvarList ts

def noOrderedRvarFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noOrderedRvar t && noOrderedRvarFields rest

def noOrderedRvarVars : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noOrderedRvar t && noOrderedRvarVars rest
end

mutual
theorem sepTy_noOrderedRvar {ΓK ΓR : List (List ColKey)} (t : Ty) :
    SepTy ΓK ΓR t = true → noOrderedRvar t = true := by
  cases t with
  | num | str | singStr _ | bool | nothing | top | bot | tvar _ => intro _; rfl
  | arrow ps r =>
    intro h; simp [SepTy] at h
    simp [noOrderedRvar, sepTyList_noOrderedRvar ps h.1, sepTy_noOrderedRvar r h.2]
  | meth s fn =>
    intro h; simp [SepTy] at h
    simp [noOrderedRvar, sepTy_noOrderedRvar s h.1.1, sepTy_noOrderedRvar fn h.1.2]
  | forall_ b | forallKey _ b | forallRow _ b | mu b | ref b | rawArray b =>
    intro h; simp [SepTy] at h; exact sepTy_noOrderedRvar b h
  | tuple ts => intro h; simp [SepTy] at h; exact sepTyList_noOrderedRvar ts h
  | record fs => intro h; simp [SepTy] at h; exact sepTyFields_noOrderedRvar fs h
  | openRec s | table s | row s =>
    intro h; simp [SepTy] at h; exact sepSchema_noOrderedRvar s h
  | data _ vs => intro h; simp [SepTy] at h; exact sepTyVars_noOrderedRvar vs h
  | refine _ vs _ u =>
    intro h; simp [SepTy] at h
    simp [noOrderedRvar, sepTyVars_noOrderedRvar vs h.1, sepTy_noOrderedRvar u h.2]
  | union a b =>
    intro h; simp [SepTy] at h
    simp [noOrderedRvar, sepTy_noOrderedRvar a h.1, sepTy_noOrderedRvar b h.2]
termination_by sizeOf t

theorem sepSchema_noOrderedRvar {ΓK ΓR : List (List ColKey)} (s : Schema) :
    SepSchema ΓK ΓR s = true → noOrderedRvarSchema s = true := by
  cases s with
  | mk es tl ord =>
    intro h
    cases tl with
    | closed =>
      simp only [SepSchema, Bool.and_eq_true] at h
      simp [noOrderedRvarSchema, noOrderedRvarRowTail, sepKeyFields_noOrderedRvar es h.1.1.2]
    | slush ut =>
      simp only [SepSchema, SepRowTail, Bool.and_eq_true] at h
      simp [noOrderedRvarSchema, noOrderedRvarRowTail, sepKeyFields_noOrderedRvar es h.1.1.2,
        sepTy_noOrderedRvar ut h.1.2.1]
    | rvar _ =>
      simp only [SepSchema, Bool.and_eq_true] at h
      simp [noOrderedRvarSchema, noOrderedRvarRowTail, sepKeyFields_noOrderedRvar es h.1.1.2, h.2.1]
termination_by sizeOf s

theorem sepKeyFields_noOrderedRvar {ΓK ΓR : List (List ColKey)} (es : List (ColKey × Ty)) :
    SepKeyFields ΓK ΓR es = true → noOrderedRvarKeyFields es = true := by
  cases es with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h; simp [SepKeyFields] at h
    simp [noOrderedRvarKeyFields, sepTy_noOrderedRvar t h.1, sepKeyFields_noOrderedRvar rest h.2]
termination_by sizeOf es

theorem sepTyList_noOrderedRvar {ΓK ΓR : List (List ColKey)} (ts : List Ty) :
    SepTyList ΓK ΓR ts = true → noOrderedRvarList ts = true := by
  cases ts with
  | nil => intro _; rfl
  | cons t rest =>
    intro h; simp [SepTyList] at h
    simp [noOrderedRvarList, sepTy_noOrderedRvar t h.1, sepTyList_noOrderedRvar rest h.2]
termination_by sizeOf ts

theorem sepTyFields_noOrderedRvar {ΓK ΓR : List (List ColKey)} (fs : List (PString × Ty)) :
    SepTyFields ΓK ΓR fs = true → noOrderedRvarFields fs = true := by
  cases fs with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h; simp [SepTyFields] at h
    simp [noOrderedRvarFields, sepTy_noOrderedRvar t h.1, sepTyFields_noOrderedRvar rest h.2]
termination_by sizeOf fs

theorem sepTyVars_noOrderedRvar {ΓK ΓR : List (List ColKey)} (vs : List (Variance × Ty)) :
    SepTyVars ΓK ΓR vs = true → noOrderedRvarVars vs = true := by
  cases vs with
  | nil => intro _; rfl
  | cons hd rest =>
    rcases hd with ⟨_, t⟩
    intro h; simp [SepTyVars] at h
    simp [noOrderedRvarVars, sepTy_noOrderedRvar t h.1, sepTyVars_noOrderedRvar rest h.2]
termination_by sizeOf vs
end

theorem wfTy_noOrderedRvar {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty}
    (h : WfTy Δ tvars ΓK ΓR t = true) : noOrderedRvar t = true :=
  sepTy_noOrderedRvar t (wfTy_to_sepTy h)

private theorem noOrderedRvar_getElem_list :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      noOrderedRvarList ts = true → noOrderedRvar ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noOrderedRvarList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noOrderedRvarList] at h
    exact noOrderedRvar_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem noOrderedRvar_lookupField :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      noOrderedRvarFields fs = true → lookupField fs col = some ft → noOrderedRvar ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t) :: rest, col, _, h, hlk => by
    simp [noOrderedRvarFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact noOrderedRvar_lookupField h.2 hlk

private theorem noOrderedRvar_mem_keyFields {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      noOrderedRvarKeyFields es = true → (ck, ft) ∈ es → noOrderedRvar ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [noOrderedRvarKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact noOrderedRvar_mem_keyFields h.2 hrest

private theorem noOrderedRvar_lookupKeyFieldSyntax {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : noOrderedRvarKeyFields es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    noOrderedRvar ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact noOrderedRvar_mem_keyFields hes hm

private theorem noOrderedRvar_getElem_vars :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      noOrderedRvarVars vs = true → noOrderedRvar vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noOrderedRvarVars] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noOrderedRvarVars] at h
    exact noOrderedRvar_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

theorem evalColKey_substColKey {ρK ρK' : List PString} {σK : Nat → ColKey}
    (hK : ∀ i, evalColKey ρK (σK i) = ρK'.getD i PString.empty) :
    ∀ (ck : ColKey), evalColKey ρK (substColKey σK ck) = evalColKey ρK' ck
  | .lit _ => rfl
  | .kvar i => hK i

theorem evalColKeyList_substColKeyList {ρK ρK' : List PString} {σK : Nat → ColKey}
    (hK : ∀ i, evalColKey ρK (σK i) = ρK'.getD i PString.empty) :
    ∀ (ks : List ColKey), evalColKeyList ρK (substColKeyList σK ks) = evalColKeyList ρK' ks
  | [] => rfl
  | ck :: rest => by
    simp only [substColKeyList, evalColKeyList, List.map_cons]
    rw [evalColKey_substColKey hK ck]
    exact congrArg (_ :: ·) (evalColKeyList_substColKeyList hK rest)

theorem lookupField_substAllFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Ty)) (col : PString),
      lookupField (substAllFields σT σK σR fs) col =
        (lookupField fs col).map (substAll σT σK σR)
  | [], _ => rfl
  | (k, t) :: rest, col => by
    dsimp only [substAllFields, lookupField]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupField_substAllFields σT σK σR rest col]

theorem lookupKeyFieldSyntax_substAllKeyFields {ρK ρK' : List PString}
    (σT : Nat → Ty) {σK : Nat → ColKey} (σR : Nat → Schema)
    (hK : ∀ i, evalColKey ρK (σK i) = ρK'.getD i PString.empty) :
    ∀ (es : List (ColKey × Ty)) (col : PString),
      lookupKeyFieldSyntax ρK (substAllKeyFields σT σK σR es) col =
        (lookupKeyFieldSyntax ρK' es col).map (substAll σT σK σR)
  | [], _ => rfl
  | (ck, t) :: rest, col => by
    dsimp only [substAllKeyFields, lookupKeyFieldSyntax]
    rw [evalColKey_substColKey hK ck]
    by_cases heq : (evalColKey ρK' ck == col) = true
    · simp [heq]
    · simp [heq, lookupKeyFieldSyntax_substAllKeyFields σT σR hK rest col]

theorem substAllList_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (ts : List Ty), (substAllList σT σK σR ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (substAllList_length σT σK σR rest)

theorem substAllList_getElem (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (ts : List Ty) (i : Nat) (hi : i < ts.length)
      (hi' : i < (substAllList σT σK σR ts).length),
      (substAllList σT σK σR ts)[i] = substAll σT σK σR ts[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, hi, hi' =>
    substAllList_getElem σT σK σR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem substAllKeyFields_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)), (substAllKeyFields σT σK σR es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (substAllKeyFields_length σT σK σR rest)

theorem substAllKeyFields_getElem (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)) (i : Nat) (hi : i < es.length)
      (hi' : i < (substAllKeyFields σT σK σR es).length),
      (substAllKeyFields σT σK σR es)[i] = (substColKey σK es[i].1, substAll σT σK σR es[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    substAllKeyFields_getElem σT σK σR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem substAllKeyFields_map_eval {ρK ρK' : List PString}
    (σT : Nat → Ty) {σK : Nat → ColKey} (σR : Nat → Schema)
    (hK : ∀ i, evalColKey ρK (σK i) = ρK'.getD i PString.empty) :
    ∀ (es : List (ColKey × Ty)),
      (substAllKeyFields σT σK σR es).map (fun (ck, _) => evalColKey ρK ck) =
        es.map (fun (ck, _) => evalColKey ρK' ck)
  | [] => rfl
  | (ck, _) :: rest => by
    simp only [substAllKeyFields, List.map_cons]
    rw [evalColKey_substColKey hK ck]
    exact congrArg (_ :: ·) (substAllKeyFields_map_eval σT σR hK rest)

theorem substAllVarList_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (vs : List (Variance × Ty)), (substAllVarList σT σK σR vs).length = vs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (substAllVarList_length σT σK σR rest)

theorem substAllVarList_getElem (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (vs : List (Variance × Ty)) (i : Nat) (hi : i < vs.length)
      (hi' : i < (substAllVarList σT σK σR vs).length),
      (substAllVarList σT σK σR vs)[i] = (vs[i].1, substAll σT σK σR vs[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    substAllVarList_getElem σT σK σR rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem openRecFieldAt_rvar_evalRawSchema (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es' res : List (ColKey × Ty)) (rtl : RowTail) (rord : Bool)
    (m : Nat) (wm : World m) {col : PString}
    (hnone : lookupKeyFieldSyntax ρK es' col = none) :
    openRecFieldAt Δ R ρT ρK ρR γ1 α1 (es' ++ res) rtl m wm col =
      (lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col).map
        (fun rf => rf m wm) := by
  unfold openRecFieldAt
  rw [lookupKeyFieldSyntax_append, hnone]
  cases hres : lookupKeyFieldSyntax ρK res col with
  | some rft =>
    cases rtl with
    | closed | slush _ =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_evalRawKeyFields, hres]
      rfl
    | rvar r' =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
      rfl
  | none =>
    cases rtl with
    | closed | slush _ =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_evalRawKeyFields, hres]
      rfl
    | rvar r' =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
      dsimp only [Option.map]
      cases hr' : ρR[r']? with
      | none => simp [List.getD, hr', emptyRawSchema, lookupRawKey]
      | some rs' => simp only [List.getD, hr', Option.getD]

private theorem openRecCanBeMeth_rvar_evalRawSchema (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es' res : List (ColKey × Ty)) (rtl : RowTail) (rord : Bool) (defs1 : DynDefs)
    {col : PString} (hnone : lookupKeyFieldSyntax ρK es' col = none) :
    openRecCanBeMeth Δ R ρT ρK ρR γ1 α1 (es' ++ res) rtl defs1 col ↔
      match lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col with
      | some rf => SemFieldCanBeMethAtRaw defs1 rf
      | none => False := by
  unfold openRecCanBeMeth
  rw [lookupKeyFieldSyntax_append, hnone]
  cases hres : lookupKeyFieldSyntax ρK res col with
  | some rft =>
    cases rtl with
    | closed | slush _ =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_evalRawKeyFields, hres]
      rfl
    | rvar r' =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
      rfl
  | none =>
    cases rtl with
    | closed | slush _ =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_evalRawKeyFields, hres]
      rfl
    | rvar r' =>
      dsimp only [evalRawSchema]
      rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
      dsimp only [Option.map]
      cases hr' : ρR[r']? with
      | none => simp [List.getD, hr', emptyRawSchema, lookupRawKey]
      | some rs' => simp only [List.getD, hr', Option.getD]; exact Iff.rfl

private theorem openRecFieldAt_getD_eq (Δ : Adts) (R : Refines)
    (ρT' : List RawFam) (ρK' : List PString) (ρR' : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (r : Nat) (m : Nat) (wm : World m) {col : PString}
    (hnone : lookupKeyFieldSyntax ρK' es col = none) :
    openRecFieldAt Δ R ρT' ρK' ρR' γ1 α1 es (.rvar r) m wm col =
      (lookupRawKey (ρR'.getD r emptyRawSchema).entries col).map (fun rf => rf m wm) := by
  unfold openRecFieldAt
  rw [hnone]
  dsimp only
  cases hr : ρR'[r]? with
  | none => simp [List.getD, hr, emptyRawSchema, lookupRawKey]
  | some rs => simp [List.getD, hr]

private theorem openRecCanBeMeth_getD_eq (Δ : Adts) (R : Refines)
    (ρT' : List RawFam) (ρK' : List PString) (ρR' : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (r : Nat) (defs1 : DynDefs) {col : PString}
    (hnone : lookupKeyFieldSyntax ρK' es col = none) :
    openRecCanBeMeth Δ R ρT' ρK' ρR' γ1 α1 es (.rvar r) defs1 col ↔
      match lookupRawKey (ρR'.getD r emptyRawSchema).entries col with
      | some rf => SemFieldCanBeMethAtRaw defs1 rf
      | none => False := by
  unfold openRecCanBeMeth
  rw [hnone]
  dsimp only
  cases hr : ρR'[r]? with
  | none => simp [List.getD, hr, emptyRawSchema, lookupRawKey]
  | some rs => simp only [List.getD, hr, Option.getD]; exact Iff.rfl

private theorem rowRvarTail_getD_iff (k : Nat) (w : World k)
    (ρK' : List PString) (es : List (ColKey × Ty)) (ρR' : List RawSchema) (r : Nat)
    (fs1 fs2 : List (PString × DynExpr)) :
    (match ρR'[r]? with
     | none =>
       ∀ (col : PString) (fv1 : DynExpr),
         lookupDynFieldExpr fs1 col = some fv1 →
         (lookupKeyFieldSyntax ρK' es col).isSome = true
     | some rs =>
       (∀ (col : PString) (rf : RawFam),
         lookupKeyFieldSyntax ρK' es col = none →
         lookupRawKey rs.entries col = some rf →
         ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧ rf k w fv1 fv2) ∧
       match rs.tail with
       | .closed =>
         ∀ (col : PString) (fv1 : DynExpr),
           lookupDynFieldExpr fs1 col = some fv1 →
           (lookupKeyFieldSyntax ρK' es col).isSome = true ∨ (lookupRawKey rs.entries col).isSome = true
       | .slush rSlush =>
         ∀ (col : PString) (fv1 fv2 : DynExpr),
           lookupKeyFieldSyntax ρK' es col = none →
           lookupRawKey rs.entries col = none →
           lookupDynFieldExpr fs1 col = some fv1 →
           lookupDynFieldExpr fs2 col = some fv2 →
           rSlush k w fv1 fv2) ↔
    (let rs := ρR'.getD r emptyRawSchema
     (∀ (col : PString) (rf : RawFam),
       lookupKeyFieldSyntax ρK' es col = none →
       lookupRawKey rs.entries col = some rf →
       ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧ rf k w fv1 fv2) ∧
     match rs.tail with
     | .closed =>
       ∀ (col : PString) (fv1 : DynExpr),
         lookupDynFieldExpr fs1 col = some fv1 →
         (lookupKeyFieldSyntax ρK' es col).isSome = true ∨ (lookupRawKey rs.entries col).isSome = true
     | .slush rSlush =>
       ∀ (col : PString) (fv1 fv2 : DynExpr),
         lookupKeyFieldSyntax ρK' es col = none →
         lookupRawKey rs.entries col = none →
         lookupDynFieldExpr fs1 col = some fv1 →
         lookupDynFieldExpr fs2 col = some fv2 →
         rSlush k w fv1 fv2) := by
  cases hr : ρR'[r]? with
  | some rs => simp only [List.getD, hr, Option.getD]
  | none =>
    simp only [List.getD, hr, Option.getD, emptyRawSchema, lookupRawKey]
    constructor
    · intro h
      exact ⟨(fun _ _ _ hlk => by cases hlk), fun col fv1 hfv1 => Or.inl (h col fv1 hfv1)⟩
    · rintro ⟨_, h2⟩ col fv1 hfv1
      rcases h2 col fv1 hfv1 with his | hisEmpty
      · exact his
      · cases hisEmpty

private theorem tableRvarTail_getD_iff (k : Nat) (w : World k)
    (ρK' : List PString) (es : List (ColKey × Ty)) (ρR' : List RawSchema) (r : Nat)
    (cols : List PString) (rs1 rs2 : List (List DynExpr)) :
    (match ρR'[r]? with
     | none =>
       ∀ (cIdx : Nat) (hc : cIdx < cols.length),
         (lookupKeyFieldSyntax ρK' es cols[cIdx]).isSome = true
     | some rs =>
       (∀ (col : PString) (rf : RawFam),
         lookupKeyFieldSyntax ρK' es col = none →
         lookupRawKey rs.entries col = some rf →
         ∃ (cIdx : Nat) (hc : cIdx < cols.length),
           cols[cIdx] = col ∧
           ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
             (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
             rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
       match rs.tail with
       | .closed =>
         ∀ (cIdx : Nat) (hc : cIdx < cols.length),
           (lookupKeyFieldSyntax ρK' es cols[cIdx]).isSome = true ∨
           (lookupRawKey rs.entries cols[cIdx]).isSome = true
       | .slush rSlush =>
         ∀ (cIdx : Nat) (hc : cIdx < cols.length),
           lookupKeyFieldSyntax ρK' es cols[cIdx] = none →
           lookupRawKey rs.entries cols[cIdx] = none →
           ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
             (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
             rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ↔
    (let rs := ρR'.getD r emptyRawSchema
     (∀ (col : PString) (rf : RawFam),
       lookupKeyFieldSyntax ρK' es col = none →
       lookupRawKey rs.entries col = some rf →
       ∃ (cIdx : Nat) (hc : cIdx < cols.length),
         cols[cIdx] = col ∧
         ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
           (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
           rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
     match rs.tail with
     | .closed =>
       ∀ (cIdx : Nat) (hc : cIdx < cols.length),
         (lookupKeyFieldSyntax ρK' es cols[cIdx]).isSome = true ∨
         (lookupRawKey rs.entries cols[cIdx]).isSome = true
     | .slush rSlush =>
       ∀ (cIdx : Nat) (hc : cIdx < cols.length),
         lookupKeyFieldSyntax ρK' es cols[cIdx] = none →
         lookupRawKey rs.entries cols[cIdx] = none →
         ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
           (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
           rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) := by
  cases hr : ρR'[r]? with
  | some rs => simp only [List.getD, hr, Option.getD]
  | none =>
    simp only [List.getD, hr, Option.getD, emptyRawSchema, lookupRawKey]
    constructor
    · intro h
      exact ⟨(fun _ _ _ hlk => by cases hlk), fun cIdx hc => Or.inl (h cIdx hc)⟩
    · rintro ⟨_, h2⟩ cIdx hc
      rcases h2 cIdx hc with his | hisEmpty
      · exact his
      · cases hisEmpty

private theorem rowSubstRvar_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    (es' res : List (ColKey × Ty)) (rtl : RowTail) (rord : Bool)
    (fs1 fs2 : List (PString × DynExpr))
    (hexpEs' : ∀ col ft, lookupKeyFieldSyntax ρK es' col = some ft →
      ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧
        rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2) :
    ((∀ col ft, lookupKeyFieldSyntax ρK (es' ++ res) col = some ft →
        ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧
          rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2) ∧
      match rtl with
      | .closed =>
        ∀ col fv1, lookupDynFieldExpr fs1 col = some fv1 →
          (lookupKeyFieldSyntax ρK (es' ++ res) col).isSome = true
      | .slush ut =>
        ∀ col fv1 fv2, lookupKeyFieldSyntax ρK (es' ++ res) col = none →
          lookupDynFieldExpr fs1 col = some fv1 → lookupDynFieldExpr fs2 col = some fv2 →
          rawInterp Δ R k ρT ρK ρR γ1 α1 ut w fv1 fv2
      | .rvar r' =>
        match ρR[r']? with
        | none =>
          ∀ col fv1, lookupDynFieldExpr fs1 col = some fv1 →
            (lookupKeyFieldSyntax ρK (es' ++ res) col).isSome = true
        | some rs' =>
          (∀ col rf, lookupKeyFieldSyntax ρK (es' ++ res) col = none →
            lookupRawKey rs'.entries col = some rf →
            ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧ rf k w fv1 fv2) ∧
          match rs'.tail with
          | .closed =>
            ∀ col fv1, lookupDynFieldExpr fs1 col = some fv1 →
              (lookupKeyFieldSyntax ρK (es' ++ res) col).isSome = true ∨ (lookupRawKey rs'.entries col).isSome = true
          | .slush rSlush =>
            ∀ col fv1 fv2, lookupKeyFieldSyntax ρK (es' ++ res) col = none →
              lookupRawKey rs'.entries col = none →
              lookupDynFieldExpr fs1 col = some fv1 → lookupDynFieldExpr fs2 col = some fv2 →
              rSlush k w fv1 fv2) ↔
    (let rs := evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)
     (∀ col rf, lookupKeyFieldSyntax ρK es' col = none →
       lookupRawKey rs.entries col = some rf →
       ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧ rf k w fv1 fv2) ∧
     match rs.tail with
     | .closed =>
       ∀ col fv1, lookupDynFieldExpr fs1 col = some fv1 →
         (lookupKeyFieldSyntax ρK es' col).isSome = true ∨ (lookupRawKey rs.entries col).isSome = true
     | .slush rSlush =>
       ∀ col fv1 fv2, lookupKeyFieldSyntax ρK es' col = none →
         lookupRawKey rs.entries col = none →
         lookupDynFieldExpr fs1 col = some fv1 → lookupDynFieldExpr fs2 col = some fv2 →
         rSlush k w fv1 fv2) := by
  cases rtl with
  | closed =>
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, htlAll⟩
      refine ⟨fun col rf hnone hlkR => ?_, fun col fv1 hfv1 => ?_⟩
      · rw [lookupRawKey_evalRawKeyFields] at hlkR
        rcases Option.map_eq_some_iff.mp hlkR with ⟨rft, hres, rfl⟩
        exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone]; exact hres)
      · have his := htlAll col fv1 hfv1
        rw [lookupKeyFieldSyntax_append] at his
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some _ => exact Or.inl rfl
        | none =>
          simp only [hes1] at his
          rw [lookupRawKey_evalRawKeyFields, Option.isSome_map]
          exact Or.inr his
    · rintro ⟨hexpR, htlR⟩
      refine ⟨fun col ft hlkAll => ?_, fun col fv1 hfv1 => ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpR col _ hes1 (by rw [lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append]
        rcases htlR col fv1 hfv1 with his1 | his2
        · rcases Option.isSome_iff_exists.mp his1 with ⟨ft1, h1⟩; rw [h1]; rfl
        · rw [lookupRawKey_evalRawKeyFields, Option.isSome_map] at his2
          cases lookupKeyFieldSyntax ρK es' col with
          | some _ => rfl
          | none => exact his2
  | slush ut =>
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, htlAll⟩
      refine ⟨fun col rf hnone hlkR => ?_, fun col fv1 fv2 hnone1 hnoneR hfv1 hfv2 => ?_⟩
      · rw [lookupRawKey_evalRawKeyFields] at hlkR
        rcases Option.map_eq_some_iff.mp hlkR with ⟨rft, hres, rfl⟩
        exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone]; exact hres)
      · rw [lookupRawKey_evalRawKeyFields, Option.map_eq_none_iff] at hnoneR
        exact htlAll col fv1 fv2 (by rw [lookupKeyFieldSyntax_append, hnone1, hnoneR]) hfv1 hfv2
    · rintro ⟨hexpR, htlR⟩
      refine ⟨fun col ft hlkAll => ?_, fun col fv1 fv2 hnoneAll hfv1 hfv2 => ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpR col _ hes1 (by rw [lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append] at hnoneAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some _ => simp [hes1] at hnoneAll
        | none =>
          simp only [hes1] at hnoneAll
          exact htlR col fv1 fv2 hes1 (by rw [lookupRawKey_evalRawKeyFields, hnoneAll]; rfl) hfv1 hfv2
  | rvar r' =>
    dsimp only
    rw [rowRvarTail_getD_iff]
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, hexpR', htlR'⟩
      refine ⟨fun col rf hnone hlkR => ?_, ?_⟩
      · rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hlkR
        cases hres : lookupKeyFieldSyntax ρK res col with
        | some rft =>
          simp only [hres, Option.map, Option.some.injEq] at hlkR
          subst hlkR
          exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone, hres])
        | none =>
          simp only [hres, Option.map] at hlkR
          exact hexpR' col rf (by rw [lookupKeyFieldSyntax_append, hnone, hres]) hlkR
      · cases hst : (ρR.getD r' emptyRawSchema).tail with
        | closed =>
          simp only [hst] at htlR'
          intro col fv1 hfv1
          rcases htlR' col fv1 hfv1 with hisAll | hisRs'
          · rw [lookupKeyFieldSyntax_append] at hisAll
            cases hes1 : lookupKeyFieldSyntax ρK es' col with
            | some _ => exact Or.inl rfl
            | none =>
              simp only [hes1] at hisAll
              rcases Option.isSome_iff_exists.mp hisAll with ⟨rft, hres⟩
              rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
              exact Or.inr rfl
          · cases hes1 : lookupKeyFieldSyntax ρK es' col with
            | some _ => exact Or.inl rfl
            | none =>
              rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields]
              cases lookupKeyFieldSyntax ρK res col with
              | some _ => exact Or.inr rfl
              | none => exact Or.inr hisRs'
        | slush rSlush =>
          simp only [hst] at htlR'
          intro col fv1 fv2 hnone1 hnoneApp hfv1 hfv2
          rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hnoneApp
          cases hres : lookupKeyFieldSyntax ρK res col with
          | some _ => simp [hres] at hnoneApp
          | none =>
            simp only [hres, Option.map] at hnoneApp
            exact htlR' col fv1 fv2 (by rw [lookupKeyFieldSyntax_append, hnone1, hres]) hnoneApp hfv1 hfv2
    · rintro ⟨hexpApp, htlApp⟩
      refine ⟨fun col ft hlkAll => ?_, fun col rf hnoneAll hlkRs' => ?_, ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpApp col _ hes1 (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append] at hnoneAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some _ => simp [hes1] at hnoneAll
        | none =>
          simp only [hes1] at hnoneAll
          exact hexpApp col rf hes1 (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hnoneAll]; exact hlkRs')
      · cases hst : (ρR.getD r' emptyRawSchema).tail with
        | closed =>
          simp only [hst] at htlApp
          intro col fv1 hfv1
          rw [lookupKeyFieldSyntax_append]
          rcases htlApp col fv1 hfv1 with his1 | hisApp
          · rcases Option.isSome_iff_exists.mp his1 with ⟨ft1, h1⟩; rw [h1]; exact Or.inl rfl
          · rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hisApp
            cases hes1 : lookupKeyFieldSyntax ρK es' col with
            | some _ => exact Or.inl rfl
            | none =>
              cases hres : lookupKeyFieldSyntax ρK res col with
              | some _ => exact Or.inl rfl
              | none => simp only [hres, Option.map] at hisApp; exact Or.inr hisApp
        | slush rSlush =>
          simp only [hst] at htlApp
          intro col fv1 fv2 hnoneAll hnoneRs' hfv1 hfv2
          rw [lookupKeyFieldSyntax_append] at hnoneAll
          cases hes1 : lookupKeyFieldSyntax ρK es' col with
          | some _ => simp [hes1] at hnoneAll
          | none =>
            simp only [hes1] at hnoneAll
            exact htlApp col fv1 fv2 hes1
              (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hnoneAll]; exact hnoneRs') hfv1 hfv2

private theorem tableSubstRvar_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    (es' res : List (ColKey × Ty)) (rtl : RowTail) (rord : Bool)
    (cols : List PString) (rs1 rs2 : List (List DynExpr)) :
    (∀ col ft, lookupKeyFieldSyntax ρK es' col = some ft →
      ∃ (cIdx : Nat) (hc : cIdx < cols.length),
        cols[cIdx] = col ∧
        ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
          (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
          rawInterp Δ R k ρT ρK ρR γ1 α1 ft w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) →
    (((∀ col ft, lookupKeyFieldSyntax ρK (es' ++ res) col = some ft →
        ∃ (cIdx : Nat) (hc : cIdx < cols.length),
          cols[cIdx] = col ∧
          ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1 α1 ft w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
      match rtl with
      | .closed =>
        ∀ (cIdx : Nat) (hc : cIdx < cols.length),
          (lookupKeyFieldSyntax ρK (es' ++ res) cols[cIdx]).isSome = true
      | .slush ut =>
        ∀ (cIdx : Nat) (hc : cIdx < cols.length),
          lookupKeyFieldSyntax ρK (es' ++ res) cols[cIdx] = none →
          ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1 α1 ut w rs1[rIdx][cIdx] rs2[rIdx][cIdx]
      | .rvar r' =>
        match ρR[r']? with
        | none =>
          ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            (lookupKeyFieldSyntax ρK (es' ++ res) cols[cIdx]).isSome = true
        | some rs' =>
          (∀ col rf, lookupKeyFieldSyntax ρK (es' ++ res) col = none →
            lookupRawKey rs'.entries col = some rf →
            ∃ (cIdx : Nat) (hc : cIdx < cols.length),
              cols[cIdx] = col ∧
              ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
          match rs'.tail with
          | .closed =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              (lookupKeyFieldSyntax ρK (es' ++ res) cols[cIdx]).isSome = true ∨
              (lookupRawKey rs'.entries cols[cIdx]).isSome = true
          | .slush rSlush =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              lookupKeyFieldSyntax ρK (es' ++ res) cols[cIdx] = none →
              lookupRawKey rs'.entries cols[cIdx] = none →
              ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ↔
    (let rs := evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)
     (∀ col rf, lookupKeyFieldSyntax ρK es' col = none →
       lookupRawKey rs.entries col = some rf →
       ∃ (cIdx : Nat) (hc : cIdx < cols.length),
         cols[cIdx] = col ∧
         ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
           (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
           rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
     match rs.tail with
     | .closed =>
       ∀ (cIdx : Nat) (hc : cIdx < cols.length),
         (lookupKeyFieldSyntax ρK es' cols[cIdx]).isSome = true ∨
         (lookupRawKey rs.entries cols[cIdx]).isSome = true
     | .slush rSlush =>
       ∀ (cIdx : Nat) (hc : cIdx < cols.length),
         lookupKeyFieldSyntax ρK es' cols[cIdx] = none →
         lookupRawKey rs.entries cols[cIdx] = none →
         ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
           (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
           rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx])) := by
  intro hexpEs'
  cases rtl with
  | closed =>
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, htlAll⟩
      refine ⟨fun col rf hnone hlkR => ?_, fun cIdx hc => ?_⟩
      · rw [lookupRawKey_evalRawKeyFields] at hlkR
        rcases Option.map_eq_some_iff.mp hlkR with ⟨rft, hres, rfl⟩
        exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone]; exact hres)
      · have his := htlAll cIdx hc
        rw [lookupKeyFieldSyntax_append] at his
        cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
        | some _ => exact Or.inl rfl
        | none =>
          simp only [hes1] at his
          rw [lookupRawKey_evalRawKeyFields, Option.isSome_map]
          exact Or.inr his
    · rintro ⟨hexpR, htlR⟩
      refine ⟨fun col ft hlkAll => ?_, fun cIdx hc => ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpR col _ hes1 (by rw [lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append]
        rcases htlR cIdx hc with his1 | his2
        · rcases Option.isSome_iff_exists.mp his1 with ⟨ft1, h1⟩; rw [h1]; rfl
        · rw [lookupRawKey_evalRawKeyFields, Option.isSome_map] at his2
          cases lookupKeyFieldSyntax ρK es' cols[cIdx] with
          | some _ => rfl
          | none => exact his2
  | slush ut =>
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, htlAll⟩
      refine ⟨fun col rf hnone hlkR => ?_, fun cIdx hc hnone1 hnoneR rIdx hr1 hr2 hc1 hc2 => ?_⟩
      · rw [lookupRawKey_evalRawKeyFields] at hlkR
        rcases Option.map_eq_some_iff.mp hlkR with ⟨rft, hres, rfl⟩
        exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone]; exact hres)
      · rw [lookupRawKey_evalRawKeyFields, Option.map_eq_none_iff] at hnoneR
        exact htlAll cIdx hc (by rw [lookupKeyFieldSyntax_append, hnone1, hnoneR]) rIdx hr1 hr2 hc1 hc2
    · rintro ⟨hexpR, htlR⟩
      refine ⟨fun col ft hlkAll => ?_, fun cIdx hc hnoneAll rIdx hr1 hr2 hc1 hc2 => ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpR col _ hes1 (by rw [lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append] at hnoneAll
        cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
        | some _ => simp [hes1] at hnoneAll
        | none =>
          simp only [hes1] at hnoneAll
          exact htlR cIdx hc hes1 (by rw [lookupRawKey_evalRawKeyFields, hnoneAll]; rfl) rIdx hr1 hr2 hc1 hc2
  | rvar r' =>
    dsimp only
    rw [tableRvarTail_getD_iff]
    dsimp only [evalRawSchema]
    constructor
    · rintro ⟨hexpAll, hexpR', htlR'⟩
      refine ⟨fun col rf hnone hlkR => ?_, ?_⟩
      · rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hlkR
        cases hres : lookupKeyFieldSyntax ρK res col with
        | some rft =>
          simp only [hres, Option.map, Option.some.injEq] at hlkR
          subst hlkR
          exact hexpAll col rft (by rw [lookupKeyFieldSyntax_append, hnone, hres])
        | none =>
          simp only [hres, Option.map] at hlkR
          exact hexpR' col rf (by rw [lookupKeyFieldSyntax_append, hnone, hres]) hlkR
      · cases hst : (ρR.getD r' emptyRawSchema).tail with
        | closed =>
          simp only [hst] at htlR'
          intro cIdx hc
          rcases htlR' cIdx hc with hisAll | hisRs'
          · rw [lookupKeyFieldSyntax_append] at hisAll
            cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
            | some _ => exact Or.inl rfl
            | none =>
              simp only [hes1] at hisAll
              rcases Option.isSome_iff_exists.mp hisAll with ⟨rft, hres⟩
              rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hres]
              exact Or.inr rfl
          · cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
            | some _ => exact Or.inl rfl
            | none =>
              rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields]
              cases lookupKeyFieldSyntax ρK res cols[cIdx] with
              | some _ => exact Or.inr rfl
              | none => exact Or.inr hisRs'
        | slush rSlush =>
          simp only [hst] at htlR'
          intro cIdx hc hnone1 hnoneApp rIdx hr1 hr2 hc1 hc2
          rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hnoneApp
          cases hres : lookupKeyFieldSyntax ρK res cols[cIdx] with
          | some _ => simp [hres] at hnoneApp
          | none =>
            simp only [hres, Option.map] at hnoneApp
            exact htlR' cIdx hc (by rw [lookupKeyFieldSyntax_append, hnone1, hres]) hnoneApp rIdx hr1 hr2 hc1 hc2
    · rintro ⟨hexpApp, htlApp⟩
      refine ⟨fun col ft hlkAll => ?_, fun col rf hnoneAll hlkRs' => ?_, ?_⟩
      · rw [lookupKeyFieldSyntax_append] at hlkAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some ft1 => simp only [hes1, Option.some.injEq] at hlkAll; subst hlkAll; exact hexpEs' col ft1 hes1
        | none =>
          simp only [hes1] at hlkAll
          exact hexpApp col _ hes1 (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hlkAll]; rfl)
      · rw [lookupKeyFieldSyntax_append] at hnoneAll
        cases hes1 : lookupKeyFieldSyntax ρK es' col with
        | some _ => simp [hes1] at hnoneAll
        | none =>
          simp only [hes1] at hnoneAll
          exact hexpApp col rf hes1 (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hnoneAll]; exact hlkRs')
      · cases hst : (ρR.getD r' emptyRawSchema).tail with
        | closed =>
          simp only [hst] at htlApp
          intro cIdx hc
          rw [lookupKeyFieldSyntax_append]
          rcases htlApp cIdx hc with his1 | hisApp
          · rcases Option.isSome_iff_exists.mp his1 with ⟨ft1, h1⟩; rw [h1]; exact Or.inl rfl
          · rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields] at hisApp
            cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
            | some _ => exact Or.inl rfl
            | none =>
              cases hres : lookupKeyFieldSyntax ρK res cols[cIdx] with
              | some _ => exact Or.inl rfl
              | none => simp only [hres, Option.map] at hisApp; exact Or.inr hisApp
        | slush rSlush =>
          simp only [hst] at htlApp
          intro cIdx hc hnoneAll hnoneRs' rIdx hr1 hr2 hc1 hc2
          rw [lookupKeyFieldSyntax_append] at hnoneAll
          cases hes1 : lookupKeyFieldSyntax ρK es' cols[cIdx] with
          | some _ => simp [hes1] at hnoneAll
          | none =>
            simp only [hes1] at hnoneAll
            exact htlApp cIdx hc hes1
              (by rw [lookupRawKey_append, lookupRawKey_evalRawKeyFields, hnoneAll]; exact hnoneRs')
              rIdx hr1 hr2 hc1 hc2

private theorem liftTySubstAll_100_rawEnv {Δ : Adts} {R : Refines} {k : Nat}
    {ρT ρT' : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {σT : Nat → Ty} {r1 r2 : RawFam}
    (hr : RawFamEqUpTo k r1 r2)
    (hT : ∀ α1 i, RawFamEqUpTo k
      (fun m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α1 (σT i) wm u1 u2)
      (ρT'.getD i botRawFam)) :
    ∀ α1 i, RawFamEqUpTo k
      (fun m wm u1 u2 => rawInterp Δ R m (r1 :: ρT) ρK ρR γ1 α1 (liftTySubstAll 1 0 0 σT i) wm u1 u2)
      ((r2 :: ρT').getD i botRawFam) := by
  intro α1 i
  cases i with
  | zero =>
    intro m hm wm u1 u2
    dsimp only [liftTySubstAll]
    simp only [Nat.zero_lt_one, ↓reduceIte]
    rw [rawInterp_tvar]
    exact hr m hm wm u1 u2
  | succ idx =>
    have hnl : ¬ (idx + 1 < 1) := by omega
    have hsub : idx + 1 - 1 = idx := by omega
    dsimp only [liftTySubstAll]
    simp only [hnl, ↓reduceIte, hsub]
    intro m hm wm u1 u2
    exact (rawInterp_shiftAll_iff [r1] ρT [] ρK [] ρR (σT idx)).trans (hT α1 idx m hm wm u1 u2)

private theorem RawSchemaEqUpTo.trans {k : Nat} {s1 s2 s3 : RawSchema}
    (h12 : RawSchemaEqUpTo k s1 s2) (h23 : RawSchemaEqUpTo k s2 s3) :
    RawSchemaEqUpTo k s1 s3 := by
  refine ⟨fun col => ?_, ?_⟩
  · have hc1 := h12.1 col
    have hc2 := h23.1 col
    cases h1 : lookupRawKey s1.entries col <;>
      cases h2 : lookupRawKey s2.entries col <;>
      cases h3 : lookupRawKey s3.entries col
    · trivial
    · simp only [RawOptFamEqUpTo, h2, h3] at hc2
    · simp only [RawOptFamEqUpTo, h1, h2] at hc1
    · simp only [RawOptFamEqUpTo, h1, h2] at hc1
    · simp only [RawOptFamEqUpTo, h1, h2] at hc1
    · simp only [RawOptFamEqUpTo, h1, h2] at hc1
    · simp only [RawOptFamEqUpTo, h2, h3] at hc2
    · simp only [RawOptFamEqUpTo, h1, h2, h3] at hc1 hc2 ⊢
      exact hc1.trans hc2
  · have ht1 := h12.2
    have ht2 := h23.2
    cases h1 : s1.tail <;> cases h2 : s2.tail <;> cases h3 : s3.tail
    · trivial
    · simp only [h2, h3] at ht2
    · simp only [h1, h2] at ht1
    · simp only [h1, h2] at ht1
    · simp only [h1, h2] at ht1
    · simp only [h1, h2] at ht1
    · simp only [h2, h3] at ht2
    · simp only [h1, h2, h3] at ht1 ht2 ⊢
      exact ht1.trans ht2

private theorem liftRowSubstAll_100_rawEnv {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR ρR' : List RawSchema}
    {γ1 : List DynExpr} {σR : Nat → Schema} (r1 : RawFam)
    (hR : ∀ α1 r, RawSchemaEqUpTo k (evalRawSchema Δ R ρT ρK ρR γ1 α1 (σR r)) (ρR'.getD r emptyRawSchema)) :
    ∀ α1 r, RawSchemaEqUpTo k
      (evalRawSchema Δ R (r1 :: ρT) ρK ρR γ1 α1 (liftRowSubstAll 1 0 0 σR r))
      (ρR'.getD r emptyRawSchema) := by
  intro α1 r
  dsimp only [liftRowSubstAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  exact (evalRawSchema_shiftSchemaAll [r1] ρT [] ρK [] ρR γ1 α1 (σR r)).trans (hR α1 r)

theorem rawInterp_substAll_iff {Δ : Adts} {R : Refines}
    (k : Nat) {ρT ρT' : List RawFam} {ρK ρK' : List PString} {ρR ρR' : List RawSchema}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hT : ∀ α_any i, RawFamEqUpTo k
      (fun m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α_any (σT i) wm u1 u2)
      (ρT'.getD i botRawFam))
    (hK : ∀ i, evalColKey ρK (σK i) = ρK'.getD i PString.empty)
    (hR : ∀ α_any r, RawSchemaEqUpTo k
      (evalRawSchema Δ R ρT ρK ρR γ1 α_any (σR r))
      (ρR'.getD r emptyRawSchema)) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (substAll σT σK σR t) w v1 v2 ↔
      rawInterp Δ R k ρT' ρK' ρR' γ1 α1 t w v1 v2 :=
  match t with
  | .bot => by dsimp only [substAll]; rw [rawInterp_bot, rawInterp_bot]
  | .num => by dsimp only [substAll]; rw [rawInterp_num, rawInterp_num]
  | .str => by dsimp only [substAll]; rw [rawInterp_str, rawInterp_str]
  | .singStr ck => by
    dsimp only [substAll]
    rw [rawInterp_singStr, rawInterp_singStr, evalColKey_substColKey hK ck]
  | .bool => by dsimp only [substAll]; rw [rawInterp_bool, rawInterp_bool]
  | .nothing => by dsimp only [substAll]; rw [rawInterp_nothing, rawInterp_nothing]
  | .top => by dsimp only [substAll]; exact rawInterp_top_both ..
  | .tvar i => by
    dsimp only [substAll]
    rw [rawInterp_tvar]
    exact hT α1 i k (Nat.le_refl k) w v1 v2
  | .arrow ps r => by
    simp only [noOrderedRvar, Bool.and_eq_true] at hord
    dsimp only [substAll]
    rw [rawInterp_arrow, rawInterp_arrow]
    constructor
    · rintro ⟨hsh, hf1, hf2, hbody⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs'
        have hl1' : vs1.length = (substAllList σT σK σR ps).length := by rw [substAllList_length]; exact hl1
        have hl2' : vs2.length = (substAllList σT σK σR ps).length := by rw [substAllList_length]; exact hl2
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hargs : ∀ (i : Nat) (hp : i < (substAllList σT σK σR ps).length)
            (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: α1) (substAllList σT σK σR ps)[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have hp0 : i < ps.length := by rwa [substAllList_length] at hp
          rw [substAllList_getElem σT σK σR ps i hp0 hp]
          have _ := tyMeasure_lt_of_getElem_list hp0
          exact (rawInterp_substAll_iff j' ps[i] (noOrderedRvar_getElem_list hp0 hord.1)
            (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mpr
              (hargs' i hp0 h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody j' hj wj hwj hwfDefs vs1 vs2 hl1' hl2' hargs)
        intro m hm wm u1 u2 hr1
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr1 ⊢
        exact (rawInterp_substAll_iff m r hord.2
          (fun α_a idx => (hT α_a idx).antiLe hmle) hK (fun α_a r0 => (hR α_a r0).antiLe hmle)).mp hr1
    · rintro ⟨hsh, hf1, hf2, hbody'⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1' hl2' hargs
        have hl1 : vs1.length = ps.length := by rwa [substAllList_length] at hl1'
        have hl2 : vs2.length = ps.length := by rwa [substAllList_length] at hl2'
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hargs' : ∀ (i : Nat) (hp0 : i < ps.length)
            (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT' ρK' ρR' γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp0 h1 h2
          have hp : i < (substAllList σT σK σR ps).length := by rwa [substAllList_length]
          have hgi := hargs i hp h1 h2
          rw [substAllList_getElem σT σK σR ps i hp0 hp] at hgi
          have _ := tyMeasure_lt_of_getElem_list hp0
          exact (rawInterp_substAll_iff j' ps[i] (noOrderedRvar_getElem_list hp0 hord.1)
            (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mp hgi
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody' j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs')
        intro m hm wm u1 u2 hr2
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr2 ⊢
        exact (rawInterp_substAll_iff m r hord.2
          (fun α_a idx => (hT α_a idx).antiLe hmle) hK (fun α_a r0 => (hR α_a r0).antiLe hmle)).mpr hr2
  | .meth s fn => by
    simp only [noOrderedRvar, Bool.and_eq_true] at hord
    dsimp only [substAll]
    rw [rawInterp_meth, rawInterp_meth]
    constructor
    · rintro ⟨hsh, hmv, hbody⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself'
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hself := (rawInterp_substAll_iff j' s hord.1
          (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mpr hself'
        exact (rawInterp_substAll_iff j' fn hord.2
          (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mp
            (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself)
    · rintro ⟨hsh, hmv, hbody'⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hself' := (rawInterp_substAll_iff j' s hord.1
          (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mp hself
        exact (rawInterp_substAll_iff j' fn hord.2
          (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)).mpr
            (hbody' ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself')
  | .forall_ b => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_forall, rawInterp_forall]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_substAll_iff k b hord
          (liftTySubstAll_100_rawEnv (RawFamEqUpTo.refl k Rf.rel) hT) hK
          (liftRowSubstAll_100_rawEnv Rf.rel hR)).mp (hb Rf htop)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        (rawInterp_substAll_iff k b hord
          (liftTySubstAll_100_rawEnv (RawFamEqUpTo.refl k Rf.rel) hT) hK
          (liftRowSubstAll_100_rawEnv Rf.rel hR)).mpr (hb Rf htop)⟩⟩
  | .forallKey avoid b => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_forallKey, rawInterp_forallKey, evalColKeyList_substColKeyList hK avoid]
    have hT' : ∀ s α_a i, RawFamEqUpTo k
        (fun m wm u1 u2 => rawInterp Δ R m ρT (s :: ρK) ρR γ1 α_a (liftTySubstAll 0 1 0 σT i) wm u1 u2)
        (ρT'.getD i botRawFam) := by
      intro s α_a i m hm wm u1 u2
      dsimp only [liftTySubstAll]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      exact (rawInterp_shiftAll_iff [] ρT [s] ρK [] ρR (σT i)).trans (hT α_a i m hm wm u1 u2)
    have hK' : ∀ s i, evalColKey (s :: ρK) (liftKeySubstAll 1 σK i) = (s :: ρK').getD i PString.empty := by
      intro s i
      cases i with
      | zero => rfl
      | succ idx =>
        have hnl : ¬ (idx + 1 < 1) := by omega
        have hsub : idx + 1 - 1 = idx := by omega
        dsimp only [liftKeySubstAll, shiftKey]
        simp only [hnl, ↓reduceIte, hsub]
        have hkRen : ∀ j, (s :: ρK).getD (j + 1) PString.empty = ρK.getD j PString.empty := fun _ => rfl
        rw [evalColKey_renameColKey hkRen (σK idx)]
        exact hK idx
    have hR' : ∀ s α_a r, RawSchemaEqUpTo k
        (evalRawSchema Δ R ρT (s :: ρK) ρR γ1 α_a (liftRowSubstAll 0 1 0 σR r))
        (ρR'.getD r emptyRawSchema) := by
      intro s α_a r
      dsimp only [liftRowSubstAll]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      exact (evalRawSchema_shiftSchemaAll [] ρT [s] ρK [] ρR γ1 α_a (σR r)).trans (hR α_a r)
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_substAll_iff k b hord (hT' s) (hK' s) (hR' s)).mp (hb s hap)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        (rawInterp_substAll_iff k b hord (hT' s) (hK' s) (hR' s)).mpr (hb s hap)⟩⟩
  | .forallRow avoid b => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_forallRow, rawInterp_forallRow, evalColKeyList_substColKeyList hK avoid]
    have hT' : ∀ (rs : RawSchema) α_a i, RawFamEqUpTo k
        (fun m wm u1 u2 => rawInterp Δ R m ρT ρK (rs :: ρR) γ1 α_a (liftTySubstAll 0 0 1 σT i) wm u1 u2)
        (ρT'.getD i botRawFam) := by
      intro rs α_a i m hm wm u1 u2
      dsimp only [liftTySubstAll]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      exact (rawInterp_shiftAll_iff [] ρT [] ρK [rs] ρR (σT i)).trans (hT α_a i m hm wm u1 u2)
    have hR' : ∀ (rs : RawSchema) α_a r, RawSchemaEqUpTo k
        (evalRawSchema Δ R ρT ρK (rs :: ρR) γ1 α_a (liftRowSubstAll 0 0 1 σR r))
        ((rs :: ρR').getD r emptyRawSchema) := by
      intro rs α_a r
      cases r with
      | zero =>
        dsimp only [liftRowSubstAll, evalRawSchema, evalRawKeyFields]
        simp only [Nat.zero_lt_one, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD]
        exact RawSchemaEqUpTo.refl k rs
      | succ r0 =>
        have hnl : ¬ (r0 + 1 < 1) := by omega
        have hsub : r0 + 1 - 1 = r0 := by omega
        dsimp only [liftRowSubstAll]
        simp only [hnl, ↓reduceIte, hsub]
        exact (evalRawSchema_shiftSchemaAll [] ρT [] ρK [rs] ρR γ1 α_a (σR r0)).trans (hR α_a r0)
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hordR hdist hap htopE htopT =>
        (rawInterp_substAll_iff k b hord (hT' rs.toRaw) hK (hR' rs.toRaw)).mp
          (hb rs hordR hdist hap htopE htopT)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hordR hdist hap htopE htopT =>
        (rawInterp_substAll_iff k b hord (hT' rs.toRaw) hK (hR' rs.toRaw)).mpr
          (hb rs hordR hdist hap htopE htopT)⟩⟩
  | .mu body => by
    have hordMu : noOrderedRvar (.mu body) = true := hord
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_mu, rawInterp_mu]
    have hPrevEq : ∀ (j : Nat) (hj : j < k) (wj : World j) (x1 x2 : DynExpr),
        rawInterp Δ R j ρT ρK ρR γ1 α1
          (.mu (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) body)) wj x1 x2 ↔
        rawInterp Δ R j ρT' ρK' ρR' γ1 α1 (.mu body) wj x1 x2 := by
      intro j hj wj x1 x2
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_substAll_iff j (.mu body) hordMu
        (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)
    have hExtEq : ∀ (P : World k → DynExpr → DynExpr → Prop),
        RawFamEqUpTo k
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ1 α1
            (.mu (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) body))) P)
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT' ρK' ρR' γ1 α1 (.mu body)) P) := by
      intro P j hj wj x1 x2
      by_cases hlt : j < k
      · simp only [extMuRaw_lt _ _ hlt]
        exact hPrevEq j hlt wj x1 x2
      · have heq : j = k := by omega
        subst heq
        simp only [extMuRaw_eq]
    constructor
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed' => hlfp P (fun wk u1 u2 htopK hbody1 => ?_)⟩
      exact hclosed' wk u1 u2 htopK
        ((rawInterp_substAll_iff k body hord
          (liftTySubstAll_100_rawEnv (hExtEq P) hT) hK
          (liftRowSubstAll_100_rawEnv _ hR)).mp hbody1)
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed1 => hlfp P (fun wk u1 u2 htopK hbody' => ?_)⟩
      exact hclosed1 wk u1 u2 htopK
        ((rawInterp_substAll_iff k body hord
          (liftTySubstAll_100_rawEnv (hExtEq P) hT) hK
          (liftRowSubstAll_100_rawEnv _ hR)).mpr hbody')
  | .tuple ts => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_tuple, rawInterp_tuple]
    constructor
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1', hl2', helems⟩
      have hl1 : vs1.length = ts.length := by rwa [substAllList_length] at hl1'
      have hl2 : vs2.length = ts.length := by rwa [substAllList_length] at hl2'
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht0 h1 h2 => ?_⟩
      have ht : i < (substAllList σT σK σR ts).length := by rwa [substAllList_length]
      have hgi := helems i ht h1 h2
      rw [substAllList_getElem σT σK σR ts i ht0 ht] at hgi
      have _ := tyMeasure_lt_of_getElem_list ht0
      exact (rawInterp_substAll_iff k ts[i] (noOrderedRvar_getElem_list ht0 hord) hT hK hR).mp hgi
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems'⟩
      have hl1' : vs1.length = (substAllList σT σK σR ts).length := by rw [substAllList_length]; exact hl1
      have hl2' : vs2.length = (substAllList σT σK σR ts).length := by rw [substAllList_length]; exact hl2
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1', hl2', fun i ht h1 h2 => ?_⟩
      have ht0 : i < ts.length := by rwa [substAllList_length] at ht
      rw [substAllList_getElem σT σK σR ts i ht0 ht]
      have _ := tyMeasure_lt_of_getElem_list ht0
      exact (rawInterp_substAll_iff k ts[i] (noOrderedRvar_getElem_list ht0 hord) hT hK hR).mpr (helems' i ht0 h1 h2)
  | .record fs => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_record, rawInterp_record]
    constructor
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft hlk => ?_⟩
      have hlkSub : lookupField (substAllFields σT σK σR fs) col = some (substAll σT σK σR ft) := by
        rw [lookupField_substAllFields, hlk]; rfl
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col (substAll σT σK σR ft) hlkSub
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupField hord hlk) hT hK hR).mp hft⟩
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields'⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ftSub hlkSub => ?_⟩
      rw [lookupField_substAllFields] at hlkSub
      rcases Option.map_eq_some_iff.mp hlkSub with ⟨ft, hlk, rfl⟩
      obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hfields' col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupField hord hlk) hT hK hR).mpr hft'⟩
  | .openRec (.mk es tl ord) => by
    have hordObj : noOrderedRvar (.openRec (.mk es tl ord)) = true := hord
    simp only [noOrderedRvar, noOrderedRvarSchema, Bool.and_eq_true] at hord
    cases tl with
    | closed =>
      dsimp only [substAll, substAllSchema]
      refine rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi _ s1 s2 => ?_)
      · intro m hm wm _ col
        dsimp only [openRecFieldAt]
        rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col]
        cases hlk : lookupKeyFieldSyntax ρK' es col with
        | none => trivial
        | some ft =>
          dsimp only [Option.map, RawOptFamEqUpTo]
          intro _ _ _ u1 u2
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact rawInterp_substAll_iff m ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk)
            (fun α_a idx => (hT α_a idx).antiLe hm) hK (fun α_a r0 => (hR α_a r0).antiLe hm)
      · intro defs1 _ col
        dsimp only [openRecCanBeMeth]
        rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col]
        cases hlk : lookupKeyFieldSyntax ρK' es col with
        | none => exact Iff.rfl
        | some ft =>
          dsimp only [Option.map]
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          have hoFt := noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk
          exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
              (rawInterp_substAll_iff 0 ft hoFt
                (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mp h⟩,
            fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
              (rawInterp_substAll_iff 0 ft hoFt
                (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mpr h⟩⟩
      · have hile : i' ≤ k := Nat.le_of_lt hilt
        exact rawInterp_substAll_iff i' (.openRec (.mk es .closed ord)) hordObj
          (fun α_a idx => (hT α_a idx).antiLe hile) hK (fun α_a r0 => (hR α_a r0).antiLe hile)
    | slush ut =>
      dsimp only [substAll, substAllSchema]
      refine rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi _ s1 s2 => ?_)
      · intro m hm wm _ col
        dsimp only [openRecFieldAt]
        rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col]
        cases hlk : lookupKeyFieldSyntax ρK' es col with
        | none => trivial
        | some ft =>
          dsimp only [Option.map, RawOptFamEqUpTo]
          intro _ _ _ u1 u2
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact rawInterp_substAll_iff m ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk)
            (fun α_a idx => (hT α_a idx).antiLe hm) hK (fun α_a r0 => (hR α_a r0).antiLe hm)
      · intro defs1 _ col
        dsimp only [openRecCanBeMeth]
        rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col]
        cases hlk : lookupKeyFieldSyntax ρK' es col with
        | none => exact Iff.rfl
        | some ft =>
          dsimp only [Option.map]
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          have hoFt := noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk
          exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
              (rawInterp_substAll_iff 0 ft hoFt
                (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mp h⟩,
            fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
              (rawInterp_substAll_iff 0 ft hoFt
                (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mpr h⟩⟩
      · have hile : i' ≤ k := Nat.le_of_lt hilt
        exact rawInterp_substAll_iff i' (.openRec (.mk es (.slush ut) ord)) hordObj
          (fun α_a idx => (hT α_a idx).antiLe hile) hK (fun α_a r0 => (hR α_a r0).antiLe hile)
    | rvar r =>
      cases hσr : σR r with
      | mk res rtl rord =>
        have hSubObj : substAll σT σK σR (.openRec (.mk es (.rvar r) ord)) =
            .openRec (.mk (substAllKeyFields σT σK σR es ++ res) rtl ord) := by
          simp [substAll, substAllSchema, hσr]
        rw [hSubObj]
        refine rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi _ s1 s2 => ?_)
        · intro m hm wm _ col
          cases hlk : lookupKeyFieldSyntax ρK' es col with
          | some ft =>
            have hlk1 : lookupKeyFieldSyntax ρK (substAllKeyFields σT σK σR es) col =
                some (substAll σT σK σR ft) := by
              rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col, hlk]; rfl
            unfold openRecFieldAt
            rw [lookupKeyFieldSyntax_append, hlk1, hlk]
            dsimp only [Option.map, RawOptFamEqUpTo]
            intro _ _ _ u1 u2
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact rawInterp_substAll_iff m ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk)
              (fun α_a idx => (hT α_a idx).antiLe hm) hK (fun α_a r0 => (hR α_a r0).antiLe hm)
          | none =>
            have hnone1 : lookupKeyFieldSyntax ρK (substAllKeyFields σT σK σR es) col = none := by
              rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col, hlk]; rfl
            rw [openRecFieldAt_rvar_evalRawSchema Δ R ρT ρK ρR γ1 α1 _ res rtl rord m wm hnone1,
                openRecFieldAt_getD_eq Δ R ρT' ρK' ρR' γ1 α1 es r m wm hlk]
            have hrr := hR α1 r
            rw [hσr] at hrr
            have hc := hrr.1 col
            cases h1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col <;>
              cases h2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
            · trivial
            · simp only [RawOptFamEqUpTo, h1, h2] at hc
            · simp only [RawOptFamEqUpTo, h1, h2] at hc
            · simp only [RawOptFamEqUpTo, Option.map, h1, h2] at hc ⊢
              intro _ _ _ u1 u2
              exact hc m hm wm u1 u2
        · intro defs1 _ col
          cases hlk : lookupKeyFieldSyntax ρK' es col with
          | some ft =>
            have hlk1 : lookupKeyFieldSyntax ρK (substAllKeyFields σT σK σR es) col =
                some (substAll σT σK σR ft) := by
              rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col, hlk]; rfl
            unfold openRecCanBeMeth
            rw [lookupKeyFieldSyntax_append, hlk1, hlk]
            dsimp only
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            have hoFt := noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk
            exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
                (rawInterp_substAll_iff 0 ft hoFt
                  (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                  (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mp h⟩,
              fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd,
                (rawInterp_substAll_iff 0 ft hoFt
                  (fun α_a idx => (hT α_a idx).antiLe (Nat.zero_le k)) hK
                  (fun α_a r0 => (hR α_a r0).antiLe (Nat.zero_le k))).mpr h⟩⟩
          | none =>
            have hnone1 : lookupKeyFieldSyntax ρK (substAllKeyFields σT σK σR es) col = none := by
              rw [lookupKeyFieldSyntax_substAllKeyFields σT σR hK es col, hlk]; rfl
            rw [openRecCanBeMeth_rvar_evalRawSchema Δ R ρT ρK ρR γ1 α1 _ res rtl rord defs1 hnone1,
                openRecCanBeMeth_getD_eq Δ R ρT' ρK' ρR' γ1 α1 es r defs1 hlk]
            have hrr := hR α1 r
            rw [hσr] at hrr
            have hc := hrr.1 col
            cases h1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col <;>
              cases h2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
            · exact Iff.rfl
            · simp only [RawOptFamEqUpTo, h1, h2] at hc
            · simp only [RawOptFamEqUpTo, h1, h2] at hc
            · simp only [RawOptFamEqUpTo, h1, h2] at hc
              exact ⟨fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hc 0 (Nat.zero_le k) w0 _ _).mp h⟩,
                     fun ⟨w0, ar, d1, d2, hd, h⟩ => ⟨w0, ar, d1, d2, hd, (hc 0 (Nat.zero_le k) w0 _ _).mpr h⟩⟩
        · have hile : i' ≤ k := Nat.le_of_lt hilt
          rw [← hSubObj]
          exact rawInterp_substAll_iff i' (.openRec (.mk es (.rvar r) ord)) hordObj
            (fun α_a idx => (hT α_a idx).antiLe hile) hK (fun α_a r0 => (hR α_a r0).antiLe hile)
  | .row (.mk es tl ord) => by
    simp only [noOrderedRvar, noOrderedRvarSchema, Bool.and_eq_true] at hord
    have hlkEq := lookupKeyFieldSyntax_substAllKeyFields σT σR hK es
    cases htl : tl with
    | closed =>
      change rawInterp Δ R k ρT ρK ρR γ1 α1 (.row (.mk (substAllKeyFields σT σK σR es) .closed ord)) w v1 v2 ↔ _
      rw [rawInterp_row, rawInterp_row]
      constructor
      · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
        refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ft hlk => ?_, fun col fv1 hfv1 => ?_⟩
        · obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col (substAll σT σK σR ft) (by rw [hlkEq col, hlk]; rfl)
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp hft⟩
        · have his := htail col fv1 hfv1; rw [hlkEq col, Option.isSome_map] at his; exact his
      · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp', htail'⟩
        refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ftSub hlk1 => ?_, fun col fv1 hfv1 => ?_⟩
        · rw [hlkEq col] at hlk1
          rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
          obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hexp' col ft hlk
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr hft'⟩
        · rw [hlkEq col, Option.isSome_map]; exact htail' col fv1 hfv1
    | slush ut =>
      have hoUt : noOrderedRvar ut = true := by
        have h2 := hord.1.2; simp [htl, noOrderedRvarRowTail] at h2; exact h2
      have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
      change rawInterp Δ R k ρT ρK ρR γ1 α1 (.row (.mk (substAllKeyFields σT σK σR es) (.slush (substAll σT σK σR ut)) ord)) w v1 v2 ↔ _
      rw [rawInterp_row, rawInterp_row]
      constructor
      · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
        refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ft hlk => ?_, fun col fv1 fv2 hnone h1 h2 => ?_⟩
        · obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col (substAll σT σK σR ft) (by rw [hlkEq col, hlk]; rfl)
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp hft⟩
        · exact (rawInterp_substAll_iff k ut hoUt hT hK hR).mp
            (htail col fv1 fv2 (by rw [hlkEq col, hnone]; rfl) h1 h2)
      · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp', htail'⟩
        refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ftSub hlk1 => ?_, fun col fv1 fv2 hnone1 h1 h2 => ?_⟩
        · rw [hlkEq col] at hlk1
          rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
          obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hexp' col ft hlk
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr hft'⟩
        · rw [hlkEq col, Option.map_eq_none_iff] at hnone1
          exact (rawInterp_substAll_iff k ut hoUt hT hK hR).mpr (htail' col fv1 fv2 hnone1 h1 h2)
    | rvar r =>
      cases hσr : σR r with
      | mk res rtl rord =>
        have hSubRow : substAll σT σK σR (.row (.mk es (.rvar r) ord)) =
            .row (.mk (substAllKeyFields σT σK σR es ++ res) rtl ord) := by
          simp [substAll, substAllSchema, hσr]
        rw [hSubRow, rawInterp_row, rawInterp_row]
        let es' := substAllKeyFields σT σK σR es
        have hrr := hR α1 r
        rw [hσr] at hrr
        constructor
        · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexpAll, htlAll⟩
          have hexpEs' : ∀ col ft1, lookupKeyFieldSyntax ρK es' col = some ft1 →
              ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧
                rawInterp Δ R k ρT ρK ρR γ1 α1 ft1 w fv1 fv2 := by
            intro col ft1 h1
            exact hexpAll col ft1 (by rw [lookupKeyFieldSyntax_append, h1])
          have hEval := (rowSubstRvar_iff es' res rtl rord fs1 fs2 hexpEs').mp ⟨hexpAll, htlAll⟩
          refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
          · intro col ft hlk
            obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexpEs' col (substAll σT σK σR ft) (by dsimp only [es']; rw [hlkEq col, hlk]; rfl)
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp hft⟩
          · refine (rowRvarTail_getD_iff k w ρK' es ρR' r fs1 fs2).mpr ⟨fun col rf2 hnone hlk2 => ?_, ?_⟩
            · have hnone1 : lookupKeyFieldSyntax ρK es' col = none := by dsimp only [es']; rw [hlkEq col, hnone]; rfl
              have hc := hrr.1 col
              cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col
              · rw [hlk1, hlk2] at hc; cases hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨fv1, fv2, hf1, hf2, hrf1⟩ := hEval.1 col _ hnone1 hlk1
                exact ⟨fv1, fv2, hf1, hf2, (hc k (Nat.le_refl k) w fv1 fv2).mp hrf1⟩
            · have ht := hrr.2
              cases hst1 : (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).tail <;>
                cases hst2 : (ρR'.getD r emptyRawSchema).tail
              · have hEval2 := hEval.2; simp only [hst1] at hEval2
                intro col fv1 hfv1
                rcases hEval2 col fv1 hfv1 with his1 | hisR1
                · dsimp only [es'] at his1; rw [hlkEq col, Option.isSome_map] at his1; exact Or.inl his1
                · have hc := hrr.1 col
                  rcases Option.isSome_iff_exists.mp hisR1 with ⟨rf1, hlk1⟩
                  cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
                  · rw [hlk1, hlk2] at hc; cases hc
                  · exact Or.inr rfl
              · rw [hst1, hst2] at ht; cases ht
              · rw [hst1, hst2] at ht; cases ht
              · have hEval2 := hEval.2; simp only [hst1] at hEval2
                simp only [hst1, hst2] at ht
                intro col fv1 fv2 hnone hnone2 hfv1 hfv2
                have hnone1 : lookupKeyFieldSyntax ρK es' col = none := by dsimp only [es']; rw [hlkEq col, hnone]; rfl
                have hc := hrr.1 col
                have hnoneR1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col = none := by
                  cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col
                  · rfl
                  · rw [hlk1, hnone2] at hc; cases hc
                exact (ht k (Nat.le_refl k) w fv1 fv2).mp (hEval2 col fv1 fv2 hnone1 hnoneR1 hfv1 hfv2)
        · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp', htail0⟩
          have htail' := (rowRvarTail_getD_iff k w ρK' es ρR' r fs1 fs2).mp htail0
          have hexpEs' : ∀ col ft1, lookupKeyFieldSyntax ρK es' col = some ft1 →
              ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧
                rawInterp Δ R k ρT ρK ρR γ1 α1 ft1 w fv1 fv2 := by
            intro col ft1 hlk1
            dsimp only [es'] at hlk1
            rw [hlkEq col] at hlk1
            rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
            obtain ⟨fv1, fv2, h1, h2, hft'⟩ := hexp' col ft hlk
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact ⟨fv1, fv2, h1, h2, (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr hft'⟩
          have hEval : (let rs := evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)
              (∀ col rf, lookupKeyFieldSyntax ρK es' col = none → lookupRawKey rs.entries col = some rf →
                ∃ fv1 fv2, lookupDynFieldExpr fs1 col = some fv1 ∧ lookupDynFieldExpr fs2 col = some fv2 ∧ rf k w fv1 fv2) ∧
              match rs.tail with
              | .closed => ∀ col fv1, lookupDynFieldExpr fs1 col = some fv1 →
                  (lookupKeyFieldSyntax ρK es' col).isSome = true ∨ (lookupRawKey rs.entries col).isSome = true
              | .slush rSlush => ∀ col fv1 fv2, lookupKeyFieldSyntax ρK es' col = none →
                  lookupRawKey rs.entries col = none → lookupDynFieldExpr fs1 col = some fv1 →
                  lookupDynFieldExpr fs2 col = some fv2 → rSlush k w fv1 fv2) := by
            refine ⟨fun col rf1 hnone1 hlk1 => ?_, ?_⟩
            · have hnone : lookupKeyFieldSyntax ρK' es col = none := by
                dsimp only [es'] at hnone1; rwa [hlkEq col, Option.map_eq_none_iff] at hnone1
              have hc := hrr.1 col
              cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
              · rw [hlk1, hlk2] at hc; cases hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨fv1, fv2, hf1, hf2, hrf2⟩ := htail'.1 col _ hnone hlk2
                exact ⟨fv1, fv2, hf1, hf2, (hc k (Nat.le_refl k) w fv1 fv2).mpr hrf2⟩
            · have ht := hrr.2
              cases hst1 : (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).tail <;>
                cases hst2 : (ρR'.getD r emptyRawSchema).tail
              · have ht2 := htail'.2; simp only [hst2] at ht2
                intro col fv1 hfv1
                rcases ht2 col fv1 hfv1 with his | hisR2
                · dsimp only [es']; rw [hlkEq col, Option.isSome_map]; exact Or.inl his
                · have hc := hrr.1 col
                  rcases Option.isSome_iff_exists.mp hisR2 with ⟨rf2, hlk2⟩
                  cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col
                  · rw [hlk1, hlk2] at hc; cases hc
                  · exact Or.inr rfl
              · rw [hst1, hst2] at ht; cases ht
              · rw [hst1, hst2] at ht; cases ht
              · have ht2 := htail'.2; simp only [hst2] at ht2
                simp only [hst1, hst2] at ht
                intro col fv1 fv2 hnone1 hnoneR1 hfv1 hfv2
                have hnone : lookupKeyFieldSyntax ρK' es col = none := by
                  dsimp only [es'] at hnone1; rwa [hlkEq col, Option.map_eq_none_iff] at hnone1
                have hc := hrr.1 col
                have hnone2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col = none := by
                  cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
                  · rfl
                  · rw [hnoneR1, hlk2] at hc; cases hc
                exact (ht k (Nat.le_refl k) w fv1 fv2).mpr (ht2 col fv1 fv2 hnone hnone2 hfv1 hfv2)
          obtain ⟨hexpAll, htlAll⟩ := (rowSubstRvar_iff es' res rtl rord fs1 fs2 hexpEs').mpr hEval
          exact ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexpAll, htlAll⟩
  | .table (.mk es tl ord) => by
    simp only [noOrderedRvar, noOrderedRvarSchema, Bool.and_eq_true] at hord
    have hlkEq := lookupKeyFieldSyntax_substAllKeyFields σT σR hK es
    cases htl : tl with
    | closed =>
      change rawInterp Δ R k ρT ρK ρR γ1 α1 (.table (.mk (substAllKeyFields σT σK σR es) .closed ord)) w v1 v2 ↔ _
      rw [rawInterp_table, rawInterp_table]
      constructor
      · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC, hexp, htail⟩
        refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
        · intro ho
          obtain ⟨_, hcols1, hcells1⟩ := hordC ho
          rw [substAllKeyFields_map_eval σT σR hK es] at hcols1
          refine ⟨rfl, hcols1, fun cIdx hc he0 rIdx hr1 hr2 hc1 hc2 => ?_⟩
          have he1 : cIdx < (substAllKeyFields σT σK σR es).length := by rwa [substAllKeyFields_length]
          have hcell := hcells1 cIdx hc he1 rIdx hr1 hr2 hc1 hc2
          rw [substAllKeyFields_getElem σT σK σR es cIdx he0 he1] at hcell
          have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
            tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he0)
          exact (rawInterp_substAll_iff k es[cIdx].2
            (noOrderedRvar_mem_keyFields hord.1.1 (List.getElem_mem he0)) hT hK hR).mp hcell
        · intro col ft hlk
          obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col (substAll σT σK σR ft) (by rw [hlkEq col, hlk]; rfl)
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp
              (hcells rIdx hr1 hr2 hc1 hc2)⟩
        · intro cIdx hc
          have his := htail cIdx hc; rw [hlkEq cols[cIdx], Option.isSome_map] at his; exact his
      · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC', hexp', htail'⟩
        refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
        · intro ho
          obtain ⟨_, hcols0, hcells0⟩ := hordC' ho
          have hcols1 : cols = (substAllKeyFields σT σK σR es).map (fun (ck, _) => evalColKey ρK ck) := by
            rw [substAllKeyFields_map_eval σT σR hK es]; exact hcols0
          refine ⟨rfl, hcols1, fun cIdx hc he1 rIdx hr1 hr2 hc1 hc2 => ?_⟩
          have he0 : cIdx < es.length := by rwa [substAllKeyFields_length] at he1
          rw [substAllKeyFields_getElem σT σK σR es cIdx he0 he1]
          have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
            tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he0)
          exact (rawInterp_substAll_iff k es[cIdx].2
            (noOrderedRvar_mem_keyFields hord.1.1 (List.getElem_mem he0)) hT hK hR).mpr
              (hcells0 cIdx hc he0 rIdx hr1 hr2 hc1 hc2)
        · intro col ftSub hlk1
          rw [hlkEq col] at hlk1
          rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
          obtain ⟨cIdx, hc, hce, hcells'⟩ := hexp' col ft hlk
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr
              (hcells' rIdx hr1 hr2 hc1 hc2)⟩
        · intro cIdx hc
          rw [hlkEq cols[cIdx], Option.isSome_map]; exact htail' cIdx hc
    | slush ut =>
      have hoUt : noOrderedRvar ut = true := by
        have h2 := hord.1.2; simp [htl, noOrderedRvarRowTail] at h2; exact h2
      have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
      change rawInterp Δ R k ρT ρK ρR γ1 α1 (.table (.mk (substAllKeyFields σT σK σR es) (.slush (substAll σT σK σR ut)) ord)) w v1 v2 ↔ _
      rw [rawInterp_table, rawInterp_table]
      constructor
      · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC, hexp, htail⟩
        refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC,
          (fun ho => by cases (hordC ho).1), ?_, ?_⟩
        · intro col ft hlk
          obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col (substAll σT σK σR ft) (by rw [hlkEq col, hlk]; rfl)
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp
              (hcells rIdx hr1 hr2 hc1 hc2)⟩
        · intro cIdx hc hnone rIdx hr1 hr2 hc1 hc2
          exact (rawInterp_substAll_iff k ut hoUt hT hK hR).mp
            (htail cIdx hc (by rw [hlkEq cols[cIdx], hnone]; rfl) rIdx hr1 hr2 hc1 hc2)
      · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC', hexp', htail'⟩
        refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC,
          (fun ho => by cases (hordC' ho).1), ?_, ?_⟩
        · intro col ftSub hlk1
          rw [hlkEq col] at hlk1
          rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
          obtain ⟨cIdx, hc, hce, hcells'⟩ := hexp' col ft hlk
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr
              (hcells' rIdx hr1 hr2 hc1 hc2)⟩
        · intro cIdx hc hnone1 rIdx hr1 hr2 hc1 hc2
          rw [hlkEq cols[cIdx], Option.map_eq_none_iff] at hnone1
          exact (rawInterp_substAll_iff k ut hoUt hT hK hR).mpr
            (htail' cIdx hc hnone1 rIdx hr1 hr2 hc1 hc2)
    | rvar r =>
      have hordFalse : ord = false := by
        have h2 := hord.2; simp [htl] at h2; exact h2
      subst hordFalse
      cases hσr : σR r with
      | mk res rtl rord =>
        have hSubTbl : substAll σT σK σR (.table (.mk es (.rvar r) false)) =
            .table (.mk (substAllKeyFields σT σK σR es ++ res) rtl false) := by
          simp [substAll, substAllSchema, hσr]
        rw [hSubTbl, rawInterp_table, rawInterp_table]
        let es' := substAllKeyFields σT σK σR es
        have hrr := hR α1 r
        rw [hσr] at hrr
        constructor
        · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, _, hexpAll, htlAll⟩
          have hexpEs' : ∀ col ft1, lookupKeyFieldSyntax ρK es' col = some ft1 →
              ∃ (cIdx : Nat) (hc : cIdx < cols.length),
                cols[cIdx] = col ∧
                ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                  (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                  rawInterp Δ R k ρT ρK ρR γ1 α1 ft1 w rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
            intro col ft1 h1
            exact hexpAll col ft1 (by rw [lookupKeyFieldSyntax_append, h1])
          have hEval := (tableSubstRvar_iff es' res rtl rord cols rs1 rs2 hexpEs').mp ⟨hexpAll, htlAll⟩
          refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC,
            (fun ho => by cases ho), ?_, ?_⟩
          · intro col ft hlk
            obtain ⟨cIdx, hc, hce, hcells⟩ := hexpEs' col (substAll σT σK σR ft) (by dsimp only [es']; rw [hlkEq col, hlk]; rfl)
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
              (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mp
                (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · refine (tableRvarTail_getD_iff k w ρK' es ρR' r cols rs1 rs2).mpr ⟨fun col rf2 hnone hlk2 => ?_, ?_⟩
            · have hnone1 : lookupKeyFieldSyntax ρK es' col = none := by dsimp only [es']; rw [hlkEq col, hnone]; rfl
              have hc := hrr.1 col
              cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries col
              · rw [hlk1, hlk2] at hc; cases hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨cIdx, hci, hce, hcells⟩ := hEval.1 col _ hnone1 hlk1
                exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
                  (hc k (Nat.le_refl k) w _ _).mp (hcells rIdx hr1 hr2 hc1 hc2)⟩
            · have ht := hrr.2
              cases hst1 : (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).tail <;>
                cases hst2 : (ρR'.getD r emptyRawSchema).tail
              · have hEval2 := hEval.2; simp only [hst1] at hEval2
                intro cIdx hc
                rcases hEval2 cIdx hc with his1 | hisR1
                · dsimp only [es'] at his1; rw [hlkEq cols[cIdx], Option.isSome_map] at his1; exact Or.inl his1
                · have hcol := hrr.1 cols[cIdx]
                  rcases Option.isSome_iff_exists.mp hisR1 with ⟨rf1, hlk1⟩
                  cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries cols[cIdx]
                  · rw [hlk1, hlk2] at hcol; cases hcol
                  · exact Or.inr rfl
              · rw [hst1, hst2] at ht; cases ht
              · rw [hst1, hst2] at ht; cases ht
              · have hEval2 := hEval.2; simp only [hst1] at hEval2
                simp only [hst1, hst2] at ht
                intro cIdx hc hnone hnone2 rIdx hr1 hr2 hc1 hc2
                have hnone1 : lookupKeyFieldSyntax ρK es' cols[cIdx] = none := by
                  dsimp only [es']; rw [hlkEq cols[cIdx], hnone]; rfl
                have hcol := hrr.1 cols[cIdx]
                have hnoneR1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries cols[cIdx] = none := by
                  cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries cols[cIdx]
                  · rfl
                  · rw [hlk1, hnone2] at hcol; cases hcol
                exact (ht k (Nat.le_refl k) w _ _).mp
                  (hEval2 cIdx hc hnone1 hnoneR1 rIdx hr1 hr2 hc1 hc2)
        · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, _, hexp', htail0⟩
          have htail' := (tableRvarTail_getD_iff k w ρK' es ρR' r cols rs1 rs2).mp htail0
          have hexpEs' : ∀ col ft1, lookupKeyFieldSyntax ρK es' col = some ft1 →
              ∃ (cIdx : Nat) (hc : cIdx < cols.length),
                cols[cIdx] = col ∧
                ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                  (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                  rawInterp Δ R k ρT ρK ρR γ1 α1 ft1 w rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
            intro col ft1 hlk1
            dsimp only [es'] at hlk1
            rw [hlkEq col] at hlk1
            rcases Option.map_eq_some_iff.mp hlk1 with ⟨ft, hlk, rfl⟩
            obtain ⟨cIdx, hc, hce, hcells'⟩ := hexp' col ft hlk
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
              (rawInterp_substAll_iff k ft (noOrderedRvar_lookupKeyFieldSyntax hord.1.1 hlk) hT hK hR).mpr
                (hcells' rIdx hr1 hr2 hc1 hc2)⟩
          have hEval : (let rs := evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)
              (∀ col rf, lookupKeyFieldSyntax ρK es' col = none → lookupRawKey rs.entries col = some rf →
                ∃ (cIdx : Nat) (hc : cIdx < cols.length),
                  cols[cIdx] = col ∧
                  ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                    rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
              match rs.tail with
              | .closed => ∀ (cIdx : Nat) (hc : cIdx < cols.length),
                  (lookupKeyFieldSyntax ρK es' cols[cIdx]).isSome = true ∨ (lookupRawKey rs.entries cols[cIdx]).isSome = true
              | .slush rSlush => ∀ (cIdx : Nat) (hc : cIdx < cols.length),
                  lookupKeyFieldSyntax ρK es' cols[cIdx] = none → lookupRawKey rs.entries cols[cIdx] = none →
                  ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                    rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) := by
            refine ⟨fun col rf1 hnone1 hlk1 => ?_, ?_⟩
            · have hnone : lookupKeyFieldSyntax ρK' es col = none := by
                dsimp only [es'] at hnone1; rwa [hlkEq col, Option.map_eq_none_iff] at hnone1
              have hc := hrr.1 col
              cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries col
              · rw [hlk1, hlk2] at hc; cases hc
              · simp only [RawOptFamEqUpTo, hlk1, hlk2] at hc
                obtain ⟨cIdx, hci, hce, hcells'⟩ := htail'.1 col _ hnone hlk2
                exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
                  (hc k (Nat.le_refl k) w _ _).mpr (hcells' rIdx hr1 hr2 hc1 hc2)⟩
            · have ht := hrr.2
              cases hst1 : (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).tail <;>
                cases hst2 : (ρR'.getD r emptyRawSchema).tail
              · have ht2 := htail'.2; simp only [hst2] at ht2
                intro cIdx hc
                rcases ht2 cIdx hc with his | hisR2
                · dsimp only [es']; rw [hlkEq cols[cIdx], Option.isSome_map]; exact Or.inl his
                · have hcol := hrr.1 cols[cIdx]
                  rcases Option.isSome_iff_exists.mp hisR2 with ⟨rf2, hlk2⟩
                  cases hlk1 : lookupRawKey (evalRawSchema Δ R ρT ρK ρR γ1 α1 (.mk res rtl rord)).entries cols[cIdx]
                  · rw [hlk1, hlk2] at hcol; cases hcol
                  · exact Or.inr rfl
              · rw [hst1, hst2] at ht; cases ht
              · rw [hst1, hst2] at ht; cases ht
              · have ht2 := htail'.2; simp only [hst2] at ht2
                simp only [hst1, hst2] at ht
                intro cIdx hc hnone1 hnoneR1 rIdx hr1 hr2 hc1 hc2
                have hnone : lookupKeyFieldSyntax ρK' es cols[cIdx] = none := by
                  dsimp only [es'] at hnone1; rwa [hlkEq cols[cIdx], Option.map_eq_none_iff] at hnone1
                have hcol := hrr.1 cols[cIdx]
                have hnone2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries cols[cIdx] = none := by
                  cases hlk2 : lookupRawKey (ρR'.getD r emptyRawSchema).entries cols[cIdx]
                  · rfl
                  · rw [hnoneR1, hlk2] at hcol; cases hcol
                exact (ht k (Nat.le_refl k) w _ _).mpr
                  (ht2 cIdx hc hnone hnone2 rIdx hr1 hr2 hc1 hc2)
          obtain ⟨hexpAll, htlAll⟩ := (tableSubstRvar_iff es' res rtl rord cols rs1 rs2 hexpEs').mpr hEval
          exact ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, (fun ho => by cases ho), hexpAll, htlAll⟩
  | .ref elemTy => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_ref, rawInterp_ref]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 (substAll σT σK σR elemTy) wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT' ρK' ρR' γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_substAll_iff j elemTy hord
        (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)
    exact ⟨fun ⟨l1, l2, hv1, hv2, href, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr hCongr href, htopR⟩,
      fun ⟨l1, l2, hv1, hv2, href', htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) href', htopR⟩⟩
  | .rawArray elemTy => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_rawArray, rawInterp_rawArray]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 (substAll σT σK σR elemTy) wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT' ρK' ρR' γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact rawInterp_substAll_iff j elemTy hord
        (fun α_a idx => (hT α_a idx).antiLe hjle) hK (fun α_a r0 => (hR α_a r0).antiLe hjle)
    exact ⟨fun ⟨l1, l2, hv1, hv2, harr, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr hCongr harr, htopA⟩,
      fun ⟨l1, l2, hv1, hv2, harr', htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) harr', htopA⟩⟩
  | .data adtId args => by
    simp only [noOrderedRvar] at hord
    dsimp only [substAll]
    rw [rawInterp_data, rawInterp_data]
    have hListIff := dataListClause_congr (Δ := Δ) adtId (wBase w).allocBij v1 v2
      (fun elemTy => rawInterp Δ R k ρT ρK ρR γ1 α1 elemTy w)
      (fun elemTy => rawInterp Δ R k ρT' ρK' ρR' γ1 α1 elemTy w)
      (substAllVarList σT σK σR args) args (substAllVarList_map_fst σT σK σR args)
      (fun vr t1 t2 h1 h2 _ _ => by
        have ht1 : t1 = substAll σT σK σR t2 := by
          rw [h2] at h1; dsimp only [substAllVarList] at h1
          injection h1 with hhd _; injection hhd with _ hte; exact hte.symm
        subst ht1
        have _ : tyMeasure t2 < 1 + tyVarsMeasure args := by rw [h2]; simp [tyVarsMeasure]; omega
        have hoEl : noOrderedRvar t2 = true := by
          have ho' := hord; rw [h2] at ho'; simpa [noOrderedRvarVars] using ho'
        exact rawInterp_substAll_iff k t2 hoEl hT hK hR)
    have hFieldsIff :
        (match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∀ (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 ((substAllVarList σT σK σR args).map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ↔
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i])) := by
      cases k with
      | zero => trivial
      | succ k' =>
        intro vdecl vs1 vs2
        have hArgEq : RawEnvEqUpTo k'
            ((substAllVarList σT σK σR args).map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False)) := by
          intro idx m hm wm x1 x2
          by_cases hidx : idx < args.length
          · have hidx1 : idx < (substAllVarList σT σK σR args).length := by rwa [substAllVarList_length]
            have hg1 : ((substAllVarList σT σK σR args).map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 (substAll σT σK σR args[idx].2) wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx1,
                substAllVarList_getElem σT σK σR args idx hidx hidx1]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT' ρK' ρR' γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
            have hmle : m ≤ k' + 1 := Nat.le_of_lt hmlt
            simp only [hmlt, ↓reduceDIte]
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_substAll_iff m args[idx].2 (noOrderedRvar_getElem_vars hidx hord)
              (fun α_a i => (hT α_a i).antiLe hmle) hK (fun α_a r0 => (hR α_a r0).antiLe hmle)
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            have hge1 : (substAllVarList σT σK σR args).length ≤ idx := by rwa [substAllVarList_length]
            simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge, List.getElem?_eq_none hge1]
        exact ⟨fun hf1 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mp (hf1 i hf h1 h2),
          fun hf2 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mpr (hf2 i hf h1 h2)⟩
    constructor
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hListIff.mp hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mp hfields.1, hfields.2⟩
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hListIff.mpr hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mpr hfields.1, hfields.2⟩
  | .refine rId _ valArgs u => by
    simp only [noOrderedRvar, Bool.and_eq_true] at hord
    dsimp only [substAll]
    rw [rawInterp_refine, rawInterp_refine]
    exact and_congr_left (fun _ => rawInterp_substAll_iff k u hord.2 hT hK hR)
  | .union a b => by
    simp only [noOrderedRvar, Bool.and_eq_true] at hord
    dsimp only [substAll]
    rw [rawInterp_union, rawInterp_union]
    exact or_congr (rawInterp_substAll_iff k a hord.1 hT hK hR) (rawInterp_substAll_iff k b hord.2 hT hK hR)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_subst; omega)
    | (apply lex2_le_sub_subst (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       omega)

private theorem evalRawSchema_idRowSubst (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (r : Nat) :
    RawSchemaEqUpTo k
      (evalRawSchema Δ R ρT ρK ρR γ1 α1 (idRowSubst r))
      (ρR.getD r emptyRawSchema) := by
  dsimp only [idRowSubst, evalRawSchema, evalRawKeyFields]
  rw [List.nil_append]
  exact RawSchemaEqUpTo.refl k _

theorem rawInterp_substTyList_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {ts : List Ty} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hnf : ∀ u ∈ ts, noFreeArrowParam 0 u = true) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (substTyList ts t) w v1 v2 ↔
      rawInterp Δ R k
        ((ts.map (fun u m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 u wm x1 x2)) ++ ρT)
        ρK ρR γ1 α1 t w v1 v2 := by
  unfold substTyList substTy
  refine rawInterp_substAll_iff k t hord ?_ (fun _ => rfl)
    (fun α_a r => evalRawSchema_idRowSubst Δ R k ρT ρK ρR γ1 α_a r)
  intro α_a i m _ wm x1 x2
  by_cases hi : i < ts.length
  · have hg : ((ts.map (fun u m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 u wm x1 x2)) ++ ρT).getD i botRawFam =
        (fun m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 ts[i] wm x1 x2) := by
      have hi' : i < (ts.map (fun u m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 u wm x1 x2)).length := by
        rwa [List.length_map]
      simp [List.getD, List.getElem?_append_left hi', List.getElem?_map, List.getElem?_eq_getElem hi]
    rw [hg]
    simp only [List.getElem?_eq_getElem hi]
    exact rawInterp_alpha_indep α_a α1 (hnf ts[i] (List.getElem_mem hi))
  · have hge : ts.length ≤ i := Nat.le_of_not_lt hi
    have hge' : (ts.map (fun u m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 u wm x1 x2)).length ≤ i := by
      rwa [List.length_map]
    dsimp only [List.getD]
    rw [List.getElem?_eq_none hge, List.getElem?_append_right hge', List.length_map]
    dsimp only [Option.getD]
    rw [rawInterp_tvar]
    exact Iff.rfl

theorem interpSlice_substTyList_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {ts : List Ty} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hnf : ∀ u ∈ ts, noFreeArrowParam 0 u = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (substTyList ts t) w v1 v2 ↔
      interpSlice Δ R k ((ts.map (interpFam Δ R ρT ρK ρR γ1 α1)) ++ ρT) ρK ρR γ1 α1 t w v1 v2 := by
  dsimp only [interpSlice, interpFam]
  rw [List.map_append, List.map_map]
  exact rawInterp_substTyList_iff hord hnf

theorem rawInterp_substTy0_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {u t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hnf : noFreeArrowParam 0 u = true) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (substTy0 u t) w v1 v2 ↔
      rawInterp Δ R k
        ((fun m wm x1 x2 => rawInterp Δ R m ρT ρK ρR γ1 α1 u wm x1 x2) :: ρT)
        ρK ρR γ1 α1 t w v1 v2 :=
  rawInterp_substTyList_iff (ts := [u]) hord (fun x hx => by
    rcases List.mem_singleton.mp hx with rfl; exact hnf)

theorem interpSlice_substTy0_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {u t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hnf : noFreeArrowParam 0 u = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (substTy0 u t) w v1 v2 ↔
      interpSlice Δ R k (interpFam Δ R ρT ρK ρR γ1 α1 u :: ρT) ρK ρR γ1 α1 t w v1 v2 :=
  interpSlice_substTyList_iff (ts := [u]) hord (fun x hx => by
    rcases List.mem_singleton.mp hx with rfl; exact hnf)

theorem interpSlice_substKey0_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {ck : ColKey} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (substKey0 ck t) w v1 v2 ↔
      interpSlice Δ R k ρT (evalColKey ρK ck :: ρK) ρR γ1 α1 t w v1 v2 := by
  dsimp only [interpSlice, interpFam, substKey0]
  refine rawInterp_substAll_iff k t hord
    (fun _ i _ _ _ _ _ => by dsimp only; rw [rawInterp_tvar])
    (fun i => by cases i <;> rfl)
    (fun α_a r => evalRawSchema_idRowSubst Δ R k _ ρK _ γ1 α_a r)

theorem interpSlice_substRow0_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {sch : Schema} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (hnf : noFreeArrowParamSchema 0 sch = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (substRow0 sch t) w v1 v2 ↔
      interpSlice Δ R k ρT ρK (evalSemSchema Δ R ρT ρK ρR γ1 α1 (sch.withOrdered false) :: ρR) γ1 α1 t w v1 v2 := by
  dsimp only [interpSlice, interpFam, substRow0, List.map]
  refine rawInterp_substAll_iff k t hord
    (fun _ i _ _ _ _ _ => by dsimp only; rw [rawInterp_tvar])
    (fun _ => rfl)
    (fun α_a r => ?_)
  cases r with
  | zero =>
    dsimp only [substRowEnv0, List.getD, List.getElem?_cons_zero, Option.getD]
    rw [evalSemSchema_toRaw]
    have hnf0 : noFreeArrowParamSchema 0 (sch.withOrdered false) = true := by
      cases sch; exact hnf
    exact evalRawSchema_alpha_indep α_a α1 hnf0
  | succ r0 =>
    dsimp only [substRowEnv0, List.getD, List.getElem?_cons_succ]
    exact evalRawSchema_idRowSubst Δ R k _ ρK _ γ1 α_a r0

theorem rawInterp_tvarOnlyBelow_zero_iff {Δ : Adts} {R : Refines} {k : Nat}
    (ρT1 ρT2 : List RawFam) {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hord : noOrderedRvar t = true)
    (htv : tvarOnlyBelow 0 t = true) :
    rawInterp Δ R k ρT1 ρK ρR γ1 α1 t w v1 v2 ↔
      rawInterp Δ R k ρT2 ρK ρR γ1 α1 t w v1 v2 := by
  have heq : substTy (fun _ => .bot) t = t := by
    have h1 := substTy_eq_of_tvarOnlyBelow (σ1 := fun _ => .bot) (σ2 := Ty.tvar) htv
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rwa [substTy_id] at h1
  have h1 : rawInterp Δ R k ρT1 ρK ρR γ1 α1 (substTy (fun _ => .bot) t) w v1 v2 ↔
      rawInterp Δ R k [] ρK ρR γ1 α1 t w v1 v2 :=
    rawInterp_substAll_iff k t hord
      (fun _ _ _ _ _ _ _ => by dsimp only; rw [rawInterp_bot]; exact Iff.rfl)
      (fun _ => rfl)
      (fun α_a r => evalRawSchema_idRowSubst Δ R k ρT1 ρK ρR γ1 α_a r)
  have h2 : rawInterp Δ R k ρT2 ρK ρR γ1 α1 (substTy (fun _ => .bot) t) w v1 v2 ↔
      rawInterp Δ R k [] ρK ρR γ1 α1 t w v1 v2 :=
    rawInterp_substAll_iff k t hord
      (fun _ _ _ _ _ _ _ => by dsimp only; rw [rawInterp_bot]; exact Iff.rfl)
      (fun _ => rfl)
      (fun α_a r => evalRawSchema_idRowSubst Δ R k ρT2 ρK ρR γ1 α_a r)
  rw [heq] at h1 h2
  exact h1.trans h2.symm

def EnvApart (ΓK ΓR : List (List ColKey)) (ρK : List PString) (ρR : List SemSchema) : Prop :=
  (∀ (i : Nat) (av : List ColKey), ΓK[i]? = some av →
    ∀ ck ∈ av, evalColKey ρK (.kvar i) ≠ evalColKey ρK ck) ∧
  (∀ (r : Nat) (av : List ColKey), ΓR[r]? = some av →
    ∀ ck ∈ av, semKeyApart (evalColKey ρK ck) (ρR.getD r emptySemSchema) = true)

theorem EnvApart.empty : EnvApart [] [] [] [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem mem_of_contains_true {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true] at h
    rcases h with heq | htl
    · exact List.mem_cons.mpr (Or.inl (LawfulBEq.eq_of_beq heq))
    · exact List.mem_cons_of_mem _ (ih htl)

theorem EnvApart.keyApart_ne {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) {k1 k2 : ColKey}
    (hap : KeyApart ΓK k1 k2 = true) :
    evalColKey ρK k1 ≠ evalColKey ρK k2 := by
  cases k1 with
  | lit s1 =>
    cases k2 with
    | lit s2 =>
      dsimp only [KeyApart] at hap
      exact bne_iff_ne.mp hap
    | kvar j =>
      dsimp only [KeyApart] at hap
      cases hg : ΓK[j]? with
      | none => simp [hg] at hap
      | some av =>
        simp only [hg, Option.map, Option.getD] at hap
        exact Ne.symm (henv.1 j av hg (.lit s1) (mem_of_contains_true hap))
  | kvar i =>
    dsimp only [KeyApart] at hap
    simp only [Bool.or_eq_true] at hap
    rcases hap with h1 | h2
    · cases hg : ΓK[i]? with
      | none => simp [hg] at h1
      | some av =>
        simp only [hg, Option.map, Option.getD] at h1
        exact henv.1 i av hg k2 (mem_of_contains_true h1)
    · cases k2 with
      | lit _ => cases h2
      | kvar j =>
        cases hg : ΓK[j]? with
        | none => simp [hg] at h2
        | some av =>
          simp only [hg, Option.map, Option.getD] at h2
          exact Ne.symm (henv.1 j av hg (.kvar i) (mem_of_contains_true h2))

theorem EnvApart.pairwise_distinctStrings {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) :
    ∀ {ks : List ColKey},
      pairwiseKeyApart ΓK ks = true →
      distinctStrings (ks.map (evalColKey ρK)) = true
  | [], _ => rfl
  | ck :: rest, h => by
    simp only [pairwiseKeyApart, Bool.and_eq_true] at h
    dsimp only [List.map, distinctStrings]
    rw [Bool.and_eq_true]
    refine ⟨?_, henv.pairwise_distinctStrings h.2⟩
    cases hc : (rest.map (evalColKey ρK)).contains (evalColKey ρK ck) with
    | false => rfl
    | true =>
      have hmem := mem_of_contains_true hc
      rcases List.mem_map.mp hmem with ⟨ck', hm', heq⟩
      exact False.elim (henv.keyApart_ne (List.all_eq_true.mp h.1 ck' hm') heq.symm)

theorem EnvApart.lookupColKey_to_syntax {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) :
    ∀ {es : List (ColKey × Ty)} {ck : ColKey} {ft : Ty},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      lookupColKey es ck = some ft →
      lookupKeyFieldSyntax ρK es (evalColKey ρK ck) = some ft
  | [], _, _, _, hlk => by cases hlk
  | (ck', ft') :: rest, ck, ft, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupColKey] at hlk
    dsimp only [lookupKeyFieldSyntax]
    by_cases heq : (ck' == ck) = true
    · simp only [heq, ↓reduceIte] at hlk
      have hck : ck' = ck := LawfulBEq.eq_of_beq heq
      subst hck
      simp [hlk]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      have hmem : ck ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(ck, ft), lookupColKey_mem hlk, rfl⟩
      have hne := henv.keyApart_ne (List.all_eq_true.mp hpw.1 ck hmem)
      simp [beq_eq_false_iff_ne.mpr hne, henv.lookupColKey_to_syntax hpw.2 hlk]

theorem EnvApart.lookupSyntax_to_colKey {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) :
    ∀ {es : List (ColKey × Ty)} {col : PString} {ft : Ty},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      lookupKeyFieldSyntax ρK es col = some ft →
      ∃ ck, evalColKey ρK ck = col ∧ lookupColKey es ck = some ft
  | [], _, _, _, hlk => by cases hlk
  | (ck', ft') :: rest, col, ft, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupKeyFieldSyntax] at hlk
    by_cases heq : (evalColKey ρK ck' == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk
      exact ⟨ck', LawfulBEq.eq_of_beq heq, by simp [lookupColKey]⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ck, hk, hlkRest⟩ := henv.lookupSyntax_to_colKey hpw.2 hlk
      have hneCk : (ck' == ck) = false := by
        cases hb : (ck' == ck) with
        | false => rfl
        | true =>
          have hck : ck' = ck := LawfulBEq.eq_of_beq hb
          subst hck; subst hk
          simp at heq
      exact ⟨ck, hk, by simp [lookupColKey, hneCk, hlkRest]⟩

theorem EnvApart.rowApart_sem {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) {r : Nat} {ck : ColKey}
    (hap : RowApart ΓR r ck = true) :
    semKeyApart (evalColKey ρK ck) (ρR.getD r emptySemSchema) = true := by
  dsimp only [RowApart] at hap
  cases hg : ΓR[r]? with
  | none => simp [hg] at hap
  | some av =>
    simp only [hg, Option.map, Option.getD] at hap
    exact henv.2 r av hg ck (mem_of_contains_true hap)

theorem semKeyApart_lookupSemKey_none {col : PString} {rs : SemSchema}
    (h : semKeyApart col rs = true) :
    lookupSemKey rs.entries col = none ∧ rs.tail = .closed := by
  unfold semKeyApart at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_⟩
  · have hall := h.1
    revert hall
    generalize rs.entries = entries
    intro hall
    induction entries with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ek, Rf⟩
      simp only [List.all_cons, Bool.and_eq_true] at hall
      dsimp only [lookupSemKey]
      have hne : (ek == col) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hall.1))
      simp [hne, ih hall.2]
  · cases htl : rs.tail with
    | closed => rfl
    | slush _ => simp [htl] at h

theorem semKeyApart_lookupRawKey_none {col : PString} {rs : SemSchema}
    (h : semKeyApart col rs = true) :
    lookupRawKey rs.toRaw.entries col = none ∧ rs.toRaw.tail = .closed := by
  obtain ⟨h1, h2⟩ := semKeyApart_lookupSemKey_none h
  refine ⟨?_, ?_⟩
  · dsimp only [SemSchema.toRaw]
    rw [lookupRawKey_toRaw, h1]
    rfl
  · dsimp only [SemSchema.toRaw]
    rw [h2]
    rfl

theorem EnvApart.keyApartFromSchema_none {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) {ck : ColKey} {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    (hap : KeyApartFromSchema ΓK ΓR ck (.mk es tl ord) = true) :
    lookupKeyFieldSyntax ρK es (evalColKey ρK ck) = none := by
  dsimp only [KeyApartFromSchema, Schema.entries, Schema.tail] at hap
  simp only [Bool.and_eq_true] at hap
  have hall := hap.1
  clear hap
  induction es with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨ek, ft⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    dsimp only [lookupKeyFieldSyntax]
    have hne : (evalColKey ρK ek == evalColKey ρK ck) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (henv.keyApart_ne hall.1))
    simp [hne, ih hall.2]

theorem EnvApart.keyApartFromSchema_sem (Δ : Adts) (R : Refines)
    (ρT : List SemTypeFam) {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (henv : EnvApart ΓK ΓR ρK ρR) {ck : ColKey} {s : Schema}
    (hap : KeyApartFromSchema ΓK ΓR ck s = true) :
    semKeyApart (evalColKey ρK ck) (evalSemSchema Δ R ρT ρK ρR γ1 α1 s) = true := by
  cases s with
  | mk es tl ord =>
    dsimp only [KeyApartFromSchema, Schema.entries, Schema.tail] at hap
    simp only [Bool.and_eq_true] at hap
    have hesApart : (es.map (fun (ek, t) => (evalColKey ρK ek, interpFam Δ R ρT ρK ρR γ1 α1 t))).all
        (fun (nm, _) => evalColKey ρK ck != nm) = true := by
      rw [List.all_eq_true]
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨ek, ft⟩, hm, rfl⟩
      exact bne_iff_ne.mpr (henv.keyApart_ne (List.all_eq_true.mp hap.1 (ek, ft) hm))
    cases htl : tl with
    | closed =>
      dsimp only [evalSemSchema, semKeyApart]
      simp [hesApart]
    | slush _ =>
      simp [htl] at hap
    | rvar r =>
      simp only [htl] at hap
      have hrAp := henv.rowApart_sem hap.2
      dsimp only [evalSemSchema]
      cases hr : ρR[r]? with
      | none =>
        dsimp only [semKeyApart]
        simp [hesApart]
      | some rs =>
        simp only [List.getD, hr, Option.getD] at hrAp
        unfold semKeyApart at hrAp ⊢
        simp only [Bool.and_eq_true, List.all_append] at hrAp ⊢
        exact ⟨⟨hesApart, hrAp.1⟩, hrAp.2⟩

theorem EnvApart.enterKey {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) {avoid : List ColKey} {s : PString}
    (hap : (evalColKeyList ρK avoid).all (fun ak => s != ak) = true) :
    EnvApart ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (s :: ρK) ρR := by
  have hShiftEval : ∀ ck, evalColKey (s :: ρK) (shiftKey 1 ck) = evalColKey ρK ck :=
    evalColKey_renameColKey (fun _ => rfl)
  have hMemShift : ∀ {av : List ColKey} {ck' : ColKey},
      ck' ∈ shiftKeyList 1 av → ∃ ck ∈ av, ck' = shiftKey 1 ck := by
    intro av
    induction av with
    | nil => intro _ hm; cases hm
    | cons c cs ih =>
      intro ck' hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨c, List.mem_cons_self, rfl⟩
      · obtain ⟨ck0, hm0, heq⟩ := ih hrest
        exact ⟨ck0, List.mem_cons_of_mem _ hm0, heq⟩
  refine ⟨?_, ?_⟩
  · intro i av' hg ck' hmem
    cases i with
    | zero =>
      rcases Option.some.inj hg with rfl
      obtain ⟨ck, hm, rfl⟩ := hMemShift hmem
      rw [hShiftEval ck]
      have hmemEv : evalColKey ρK ck ∈ evalColKeyList ρK avoid :=
        List.mem_map.mpr ⟨ck, hm, rfl⟩
      exact bne_iff_ne.mp (List.all_eq_true.mp hap _ hmemEv)
    | succ i0 =>
      simp only [List.getElem?_cons_succ, List.getElem?_map] at hg
      rcases Option.map_eq_some_iff.mp hg with ⟨av, hg0, rfl⟩
      obtain ⟨ck, hm, rfl⟩ := hMemShift hmem
      rw [hShiftEval ck]
      exact henv.1 i0 av hg0 ck hm
  · intro r av' hg ck' hmem
    rw [List.getElem?_map] at hg
    rcases Option.map_eq_some_iff.mp hg with ⟨av, hg0, rfl⟩
    obtain ⟨ck, hm, rfl⟩ := hMemShift hmem
    rw [hShiftEval ck]
    exact henv.2 r av hg0 ck hm

theorem EnvApart.enterRow {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) {avoid : List ColKey} {rs : SemSchema}
    (hap : (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true) :
    EnvApart ΓK (avoid :: ΓR) ρK (rs :: ρR) := by
  refine ⟨henv.1, ?_⟩
  intro r av hg ck hmem
  cases r with
  | zero =>
    rcases Option.some.inj hg with rfl
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD]
    have hmemEv : evalColKey ρK ck ∈ evalColKeyList ρK avoid :=
      List.mem_map.mpr ⟨ck, hmem, rfl⟩
    exact List.all_eq_true.mp hap _ hmemEv
  | succ r0 =>
    simp only [List.getElem?_cons_succ, List.getD] at hg ⊢
    exact henv.2 r0 av hg ck hmem

end StaticPyretVerify
