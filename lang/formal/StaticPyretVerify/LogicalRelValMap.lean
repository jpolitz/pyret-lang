import StaticPyretVerify.LogicalRelSubst

namespace StaticPyretVerify

open StaticPyret

private theorem lex2_lt_k_vmap {j k b1 b2 : Nat} (hj : j < k) :
    Prod.Lex Nat.lt Nat.lt (j, b1) (k, b2) :=
  .left _ _ hj

private theorem lex2_le_sub_vmap {j k : Nat} {b1 b2 : Nat} (hj : j ≤ k) (hm : b1 < b2) :
    Prod.Lex Nat.lt Nat.lt (j, b1) (k, b2) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    exact .right _ hm

private theorem rawInterp_top_both {Δ R k ρT1 ρK1 ρR1 γ1 α1 ρT2 ρK2 ρR2 γ2 α2 w v1 v2} :
    rawInterp Δ R k ρT1 ρK1 ρR1 γ1 α1 .top w v1 v2 ↔
      rawInterp Δ R k ρT2 ρK2 ρR2 γ2 α2 .top w v1 v2 := by
  conv => lhs; rw [rawInterp_top_env]
  conv => rhs; rw [rawInterp_top_env]

theorem exprRelWith_congr_keepDefs
    {err1 err2 : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts}
    {k : Nat} {w : World k}
    {R1 R2 : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (herr : ∀ m, m < k → ∀ wm, (wBase wm).defs1 = (wBase w).defs1 → ∀ u1 u2, err1 m wm u1 u2 → err2 m wm u1 u2)
    (hpost : ∀ j, j ≤ k → ∀ wj, (wBase wj).defs1 = (wBase w).defs1 → ∀ u1 u2, R1 j wj u1 u2 → R2 j wj u1 u2)
    (h : exprRelWith err1 Δ k w R1 e1 e2) :
    exprRelWith err2 Δ k w R2 e1 e2 :=
  fun σ1 σ2 a1 a2 hsat ha1 ha2 =>
    stepSimWith_congr_keepDefs herr hpost (h σ1 σ2 a1 a2 hsat ha1 ha2)

theorem dataListClause_imp {Δ : Adts} (adtId : Nat) (b : PartialBij) (v1 v2 : DynExpr)
    (P1 P2 : Ty → DynExpr → DynExpr → Prop) :
    ∀ (args1 args2 : List (Variance × Ty)),
      args1.map Prod.fst = args2.map Prod.fst →
      (∀ vr t1 t2, args1 = [(vr, t1)] → args2 = [(vr, t2)] →
        (vr == .cov || vr == .inv) = true →
        ∀ u1 u2, P1 t1 u1 u2 → P2 t2 u1 u2) →
      (match args1 with
       | [(vr, elemTy)] =>
         (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
         ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
           ∀ p ∈ pairs, P1 elemTy p.1 p.2
       | _ => True) →
      (match args2 with
       | [(vr, elemTy)] =>
         (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
         ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
           ∀ p ∈ pairs, P2 elemTy p.1 p.2
       | _ => True)
  | [], [] => fun _ _ h => h
  | [], _ :: _ => fun h => by cases h
  | _ :: _, [] => fun h => by cases h
  | [(vr1, t1)], [(vr2, t2)] => fun hvr hElem h1 hc => by
    injection hvr with hve _
    subst hve
    obtain ⟨ps, hp, hall⟩ := h1 hc
    exact ⟨ps, hp, fun p hm => hElem vr1 t1 t2 rfl rfl hc.2 p.1 p.2 (hall p hm)⟩
  | [_], _ :: _ :: _ => fun h => by injection h with _ h2; cases h2
  | _ :: _ :: _, [_] => fun h => by injection h with _ h2; cases h2
  | _ :: _ :: _, _ :: _ :: _ => fun _ _ _ => trivial

mutual
def wfDataArities (Δ : Adts) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfDataAritiesList Δ ps && wfDataArities Δ r
  | .meth s fn => wfDataArities Δ s && wfDataArities Δ fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => wfDataArities Δ b
  | .mu b => wfDataArities Δ b && noOrderedRvar b
  | .tuple ts => wfDataAritiesList Δ ts
  | .record fs => wfDataAritiesFields Δ fs
  | .openRec s | .table s | .row s => wfDataAritiesSchema Δ s
  | .ref t | .rawArray t => wfDataArities Δ t
  | .data id args =>
    (match Δ[id]? with
     | some adt => args.map Prod.fst == adt.variances
     | none => false) &&
    wfDataAritiesVars Δ args
  | .refine _ args _ u => wfDataAritiesVars Δ args && wfDataArities Δ u
  | .union a b => wfDataArities Δ a && wfDataArities Δ b

def wfDataAritiesRowTail (Δ : Adts) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfDataArities Δ t

def wfDataAritiesSchema (Δ : Adts) : Schema → Bool
  | .mk es tl _ => wfDataAritiesKeyFields Δ es && wfDataAritiesRowTail Δ tl

def wfDataAritiesKeyFields (Δ : Adts) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfDataArities Δ t && wfDataAritiesKeyFields Δ rest

def wfDataAritiesList (Δ : Adts) : List Ty → Bool
  | [] => true
  | t :: ts => wfDataArities Δ t && wfDataAritiesList Δ ts

def wfDataAritiesFields (Δ : Adts) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfDataArities Δ t && wfDataAritiesFields Δ rest

def wfDataAritiesVars (Δ : Adts) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfDataArities Δ t && wfDataAritiesVars Δ rest
end

mutual
theorem wfTy_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → wfDataArities Δ t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .singStr _, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .tvar _, _ => rfl
  | _, _, _, .arrow ps r, h => by
    simp [WfTy] at h
    simp [wfDataArities, wfTyList_wfDataArities (ts := ps) h.1, wfTy_wfDataArities (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfTy] at h
    simp [wfDataArities, wfTy_wfDataArities (t := s) h.1.1, wfTy_wfDataArities (t := fn) h.1.2]
  | _, _, _, .forall_ b, h => by simp [WfTy] at h; exact wfTy_wfDataArities (t := b) h
  | _, _, _, .forallKey _ b, h => by simp [WfTy] at h; exact wfTy_wfDataArities (t := b) h.2
  | _, _, _, .forallRow _ b, h => by simp [WfTy] at h; exact wfTy_wfDataArities (t := b) h.2
  | _, _, _, .mu b, h => by
    simp [WfTy] at h
    simp [wfDataArities, wfTy_wfDataArities (t := b) h.1, wfTy_noOrderedRvar h.1]
  | _, _, _, .tuple ts, h => by simp [WfTy] at h; exact wfTyList_wfDataArities (ts := ts) h
  | _, _, _, .record fs, h => by simp [WfTy] at h; exact wfTyFields_wfDataArities (fs := fs) h.2
  | _, _, _, .openRec s, h => by simp [WfTy] at h; exact wfSchema_wfDataArities (s := s) h.1.1
  | _, _, _, .table s, h => by simp [WfTy] at h; exact wfSchema_wfDataArities (s := s) h
  | _, _, _, .row s, h => by simp [WfTy] at h; exact wfSchema_wfDataArities (s := s) h.1
  | _, _, _, .ref t, h => by simp [WfTy] at h; exact wfTy_wfDataArities (t := t) h.1
  | _, _, _, .rawArray t, h => by simp [WfTy] at h; exact wfTy_wfDataArities (t := t) h.1
  | _, _, _, .data _ args, h => by
    simp only [WfTy, Bool.and_eq_true] at h
    simp only [wfDataArities, Bool.and_eq_true]
    exact ⟨h.1, wfTyVars_wfDataArities (vs := args) h.2⟩
  | _, _, _, .refine _ args _ u, h => by
    simp [WfTy] at h
    simp [wfDataArities, wfTyVars_wfDataArities (vs := args) h.1, wfTy_wfDataArities (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfTy] at h
    simp [wfDataArities, wfTy_wfDataArities (t := a) h.1, wfTy_wfDataArities (t := b) h.2]
termination_by _ _ _ t _ => sizeOf t

theorem wfSchema_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → wfDataAritiesSchema Δ s = true
  | _, _, _, .mk es tl _, h => by
    cases tl with
    | closed | rvar _ =>
      simp only [WfSchema, Bool.and_eq_true] at h
      simp [wfDataAritiesSchema, wfDataAritiesRowTail, wfKeyFields_wfDataArities (es := es) h.1.2]
    | slush ut =>
      simp only [WfSchema, Bool.and_eq_true] at h
      simp [wfDataAritiesSchema, wfDataAritiesRowTail, wfKeyFields_wfDataArities (es := es) h.1.2,
        wfTy_wfDataArities (t := ut) h.2.1.2]
termination_by _ _ _ s _ => sizeOf s

theorem wfKeyFields_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → wfDataAritiesKeyFields Δ es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfKeyFields] at h
    simp [wfDataAritiesKeyFields, wfTy_wfDataArities (t := t) h.1.2, wfKeyFields_wfDataArities (es := rest) h.2]
termination_by _ _ _ es _ => sizeOf es

theorem wfTyList_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true → wfDataAritiesList Δ ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfTyList] at h
    simp [wfDataAritiesList, wfTy_wfDataArities (t := t) h.1, wfTyList_wfDataArities (ts := ts) h.2]
termination_by _ _ _ ts _ => sizeOf ts

theorem wfTyFields_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true → wfDataAritiesFields Δ fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyFields] at h
    simp [wfDataAritiesFields, wfTy_wfDataArities (t := t) h.1, wfTyFields_wfDataArities (fs := rest) h.2]
termination_by _ _ _ fs _ => sizeOf fs

theorem wfTyVars_wfDataArities {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true → wfDataAritiesVars Δ vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyVars] at h
    simp [wfDataAritiesVars, wfTy_wfDataArities (t := t) h.1, wfTyVars_wfDataArities (vs := rest) h.2]
termination_by _ _ _ vs _ => sizeOf vs
end

theorem wfAdts_variantField_wf {Δ : Adts} {adtId varIdx : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    (hwfΔ : WfAdts Δ) (hadt : Δ[adtId]? = some adt) (hvar : adt.variants[varIdx]? = some vdecl) :
    ∀ (i : Nat) (hi : i < vdecl.fields.length),
      WfTy Δ adt.variances.length [] [] vdecl.fields[i].2 = true ∧
      noSurfaceMeth vdecl.fields[i].2 = true ∧
      (∀ (idx : Nat) (hidx : idx < adt.variances.length),
        checkVariance true adt.variances[idx] idx vdecl.fields[i].2 = true) := by
  intro i hi
  have hadtMem : adt ∈ Δ := List.mem_of_getElem? hadt
  have hadtWf : checkAdtWf Δ adt = true := List.all_eq_true.mp hwfΔ adt hadtMem
  simp only [checkAdtWf, Bool.and_eq_true] at hadtWf
  have hvarMem : vdecl ∈ adt.variants := List.mem_of_getElem? hvar
  have hvarWf : checkVariantWf Δ adt.variances vdecl = true :=
    List.all_eq_true.mp hadtWf.1.2 vdecl hvarMem
  simp only [checkVariantWf, Bool.and_eq_true] at hvarWf
  have hfMem : vdecl.fields[i] ∈ vdecl.fields := List.getElem_mem hi
  have hfWf := List.all_eq_true.mp hvarWf.2 vdecl.fields[i] hfMem
  simp only [Bool.and_eq_true] at hfWf
  refine ⟨hfWf.1.1, hfWf.1.2, fun idx hidx => ?_⟩
  have hcf := List.all_eq_true.mp hfWf.2 idx (List.mem_range.mpr hidx)
  simp only [List.getElem?_eq_getElem hidx] at hcf
  exact hcf

def VarRawEnvRel (defs1_bound : DynDefs) (k : Nat) (depth : Nat) (vars : List Variance)
    (ρT1 ρT2 : List RawFam) : Prop :=
  (∀ j < depth, RawFamEqUpTo k (ρT1.getD j botRawFam) (ρT2.getD j botRawFam)) ∧
  (∀ (idx : Nat) (hidx : idx < vars.length),
    match vars[idx] with
    | .cov => ∀ m ≤ k, ∀ wm, defs1_bound <+: (wBase wm).defs1 → ∀ u1 u2,
        (ρT1.getD (depth + idx) botRawFam) m wm u1 u2 →
        (ρT2.getD (depth + idx) botRawFam) m wm u1 u2
    | .contra => ∀ m ≤ k, ∀ wm, defs1_bound <+: (wBase wm).defs1 → ∀ u1 u2,
        (ρT2.getD (depth + idx) botRawFam) m wm u1 u2 →
        (ρT1.getD (depth + idx) botRawFam) m wm u1 u2
    | .inv => ∀ m ≤ k, ∀ wm, defs1_bound <+: (wBase wm).defs1 → ∀ u1 u2,
        (ρT1.getD (depth + idx) botRawFam) m wm u1 u2 ↔
        (ρT2.getD (depth + idx) botRawFam) m wm u1 u2
    | .bivar => True) ∧
  (∀ i, depth + vars.length ≤ i → RawFamEqUpTo k (ρT1.getD i botRawFam) (ρT2.getD i botRawFam))

theorem VarRawEnvRel.antiLe {defs1_bound : DynDefs} {j k : Nat} {depth : Nat} {vars : List Variance}
    {ρT1 ρT2 : List RawFam}
    (hjk : j ≤ k) (h : VarRawEnvRel defs1_bound k depth vars ρT1 ρT2) :
    VarRawEnvRel defs1_bound j depth vars ρT1 ρT2 := by
  refine ⟨fun i hi => (h.1 i hi).antiLe hjk, fun idx hidx => ?_, fun i hi => (h.2.2 i hi).antiLe hjk⟩
  have hv := h.2.1 idx hidx
  cases hvi : vars[idx] <;> simp only [hvi] at hv ⊢
  · exact fun m hm => hv m (Nat.le_trans hm hjk)
  · exact fun m hm => hv m (Nat.le_trans hm hjk)
  · exact fun m hm => hv m (Nat.le_trans hm hjk)

theorem VarRawEnvRel.mono_defs {d0 d1 : DynDefs} {k : Nat} {depth : Nat} {vars : List Variance}
    {ρT1 ρT2 : List RawFam}
    (hpre : d0 <+: d1) (h : VarRawEnvRel d0 k depth vars ρT1 ρT2) :
    VarRawEnvRel d1 k depth vars ρT1 ρT2 := by
  refine ⟨h.1, fun idx hidx => ?_, h.2.2⟩
  have hv := h.2.1 idx hidx
  cases hvi : vars[idx] <;> simp only [hvi] at hv ⊢
  · exact fun m hm wm hp => hv m hm wm (hpre.trans hp)
  · exact fun m hm wm hp => hv m hm wm (hpre.trans hp)
  · exact fun m hm wm hp => hv m hm wm (hpre.trans hp)

theorem VarRawEnvRel.lift1 {defs1_bound : DynDefs} {k : Nat} {depth : Nat} {vars : List Variance}
    {ρT1 ρT2 : List RawFam}
    (rf : RawFam) (h : VarRawEnvRel defs1_bound k depth vars ρT1 ρT2) :
    VarRawEnvRel defs1_bound k (depth + 1) vars (rf :: ρT1) (rf :: ρT2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact RawFamEqUpTo.refl k rf
    | succ j0 => exact h.1 j0 (Nat.lt_of_succ_lt_succ hj)
  · intro idx hidx
    have hadd : depth + 1 + idx = (depth + idx) + 1 := by omega
    rw [hadd]
    exact h.2.1 idx hidx
  · intro i hi
    cases i with
    | zero => omega
    | succ i0 => exact h.2.2 i0 (by omega)

private theorem wfDataArities_getElem_list {Δ : Adts} :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      wfDataAritiesList Δ ts = true → wfDataArities Δ ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [wfDataAritiesList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [wfDataAritiesList] at h
    exact wfDataArities_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem wfDataArities_lookupField {Δ : Adts} :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      wfDataAritiesFields Δ fs = true → lookupField fs col = some ft → wfDataArities Δ ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t) :: rest, col, _, h, hlk => by
    simp [wfDataAritiesFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact wfDataArities_lookupField h.2 hlk

private theorem wfDataArities_mem_keyFields {Δ : Adts} {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      wfDataAritiesKeyFields Δ es = true → (ck, ft) ∈ es → wfDataArities Δ ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [wfDataAritiesKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact wfDataArities_mem_keyFields h.2 hrest

private theorem wfDataArities_lookupKeyFieldSyntax {Δ : Adts} {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : wfDataAritiesKeyFields Δ es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    wfDataArities Δ ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact wfDataArities_mem_keyFields hes hm

private theorem wfDataArities_getElem_vars {Δ : Adts} :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      wfDataAritiesVars Δ vs = true → wfDataArities Δ vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [wfDataAritiesVars] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [wfDataAritiesVars] at h
    exact wfDataArities_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

private theorem checkVariance_getElem_list {pol : Bool} {vr : Variance} {vIdx : Nat} :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      checkVarianceList pol vr vIdx ts = true → checkVariance pol vr vIdx ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [checkVarianceList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [checkVarianceList] at h
    exact checkVariance_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem checkVariance_lookupField {pol : Bool} {vr : Variance} {vIdx : Nat} :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      checkVarianceFields pol vr vIdx fs = true → lookupField fs col = some ft →
      checkVariance pol vr vIdx ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t) :: rest, col, _, h, hlk => by
    simp [checkVarianceFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact checkVariance_lookupField h.2 hlk

private theorem checkVariance_mem_keyFields {pol : Bool} {vr : Variance} {vIdx : Nat}
    {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      checkVarianceKeyFields pol vr vIdx es = true → (ck, ft) ∈ es →
      checkVariance pol vr vIdx ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [checkVarianceKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact checkVariance_mem_keyFields h.2 hrest

private theorem checkVariance_lookupKeyFieldSyntax {pol : Bool} {vr : Variance} {vIdx : Nat}
    {ρK : List PString} {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : checkVarianceKeyFields pol vr vIdx es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    checkVariance pol vr vIdx ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact checkVariance_mem_keyFields hes hm

private theorem checkVarianceDataArgs_getElem {pol : Bool} {vr : Variance} {vIdx : Nat} :
    ∀ {as_ : List (Variance × Ty)} {j : Nat} (hj : j < as_.length),
      checkVarianceDataArgs pol vr vIdx as_ = true →
      match as_[j].1 with
      | .cov => checkVariance pol vr vIdx as_[j].2 = true
      | .contra => checkVariance (!pol) vr vIdx as_[j].2 = true
      | .inv => checkVariance true vr vIdx as_[j].2 = true ∧ checkVariance false vr vIdx as_[j].2 = true
      | .bivar => True
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | (v0, t0) :: _, 0, _, h => by
    cases v0 <;> simp [checkVarianceDataArgs] at h
    · exact h.1
    · exact h.1
    · exact h.1
    · trivial
  | (v0, _) :: rest, j + 1, hj, h => by
    have hrest : checkVarianceDataArgs pol vr vIdx rest = true := by
      cases v0 <;> simp [checkVarianceDataArgs] at h
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h
    exact checkVarianceDataArgs_getElem (Nat.lt_of_succ_lt_succ hj) hrest

private theorem checkVarianceSchema_keyFields {pol : Bool} {vr : Variance} {vIdx : Nat}
    {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    (h : checkVarianceSchema pol vr vIdx (.mk es tl ord) = true) :
    checkVarianceKeyFields pol vr vIdx es = true := by
  rw [checkVarianceSchema.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

private theorem checkVarianceSchema_slush {pol : Bool} {vr : Variance} {vIdx : Nat}
    {es : List (ColKey × Ty)} {ut : Ty} {ord : Bool}
    (h : checkVarianceSchema pol vr vIdx (.mk es (.slush ut) ord) = true) :
    checkVariance pol vr vIdx ut = true := by
  rw [checkVarianceSchema.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

theorem rawInterp_variance {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    (k : Nat) (bpol : Bool) {depth : Nat} {vars : List Variance}
    {ρT1 ρT2 : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (ft : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hwfFt : wfDataArities Δ ft = true)
    (henv : VarRawEnvRel (wBase w).defs1 k depth vars ρT1 ρT2)
    (hchk : ∀ (idx : Nat) (hidx : idx < vars.length),
      checkVariance bpol vars[idx] (depth + idx) ft = true) :
    if bpol then
      rawInterp Δ R k ρT1 ρK ρR γ1 α1 ft w v1 v2 →
      rawInterp Δ R k ρT2 ρK ρR γ1 α1 ft w v1 v2
    else
      rawInterp Δ R k ρT2 ρK ρR γ1 α1 ft w v1 v2 →
      rawInterp Δ R k ρT1 ρK ρR γ1 α1 ft w v1 v2 :=
  match ft with
  | .bot => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_bot] <;> exact id
  | .num => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_num] <;> exact id
  | .str => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_str] <;> exact id
  | .singStr _ => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_singStr] <;> exact id
  | .bool => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_bool] <;> exact id
  | .nothing => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_nothing] <;> exact id
  | .top => by
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (rawInterp_top_both ..).mpr
    · exact (rawInterp_top_both ..).mp
  | .tvar i => by
    by_cases hltD : i < depth
    · have heq := henv.1 i hltD k (Nat.le_refl k) w v1 v2
      cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_tvar]
      · exact heq.mpr
      · exact heq.mp
    · by_cases hltV : i < depth + vars.length
      · let idx := i - depth
        have hidx : idx < vars.length := by omega
        have hik : depth + idx = i := by omega
        have hc := hchk idx hidx
        have hv := henv.2.1 idx hidx
        rw [hik] at hc hv
        simp only [checkVariance, beq_self_eq_true, ↓reduceIte] at hc
        cases hvi : vars[idx] <;> simp only [hvi] at hc hv
        · cases bpol
          · cases hc
          · simp only [↓reduceIte, rawInterp_tvar]; exact hv k (Nat.le_refl k) w (List.prefix_refl _) v1 v2
        · cases bpol
          · simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_tvar]; exact hv k (Nat.le_refl k) w (List.prefix_refl _) v1 v2
          · cases hc
        · have heq := hv k (Nat.le_refl k) w (List.prefix_refl _) v1 v2
          cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_tvar]
          · exact heq.mpr
          · exact heq.mp
        · cases hc
      · have heq := henv.2.2 i (by omega) k (Nat.le_refl k) w v1 v2
        cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte, rawInterp_tvar]
        · exact heq.mpr
        · exact heq.mp
  | .arrow ps r => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    have hchkPs : ∀ idx (hidx : idx < vars.length), checkVarianceList (!bpol) vars[idx] (depth + idx) ps = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.1
    have hchkR : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) r = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.2
    cases bpol with
    | true =>
      simp only [↓reduceIte]
      rw [rawInterp_arrow, rawInterp_arrow]
      rintro ⟨hsh, hf1, hf2, hbody⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe] using hwj.base.defs1Pre
        have hpreTrWj : (wBase w).defs1 <+: (wBase (trunc1 wj)).defs1 := by
          simpa only [wBase_trunc1] using hpreWj
        have hargs1 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT1 ρK ρR γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          exact rawInterp_variance hwfΔ j' false ps[i] (wfDataArities_getElem_list hp hwfFt.1)
            ((henv.antiLe hjle).mono_defs hpreTrWj)
            (fun idx hidx => checkVariance_getElem_list hp (hchkPs idx hidx))
            (hargs2 i hp h1 h2)
        refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ (hbody j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1)
        intro m hm wm hdm u1 u2 hr1
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr1 ⊢
        exact rawInterp_variance hwfΔ m true r hwfFt.2
          ((henv.antiLe hmle).mono_defs (hdm ▸ hpreWj)) hchkR hr1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rawInterp_arrow, rawInterp_arrow]
      rintro ⟨hsh, hf1, hf2, hbody2⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe] using hwj.base.defs1Pre
        have hpreTrWj : (wBase w).defs1 <+: (wBase (trunc1 wj)).defs1 := by
          simpa only [wBase_trunc1] using hpreWj
        have hargs2 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT2 ρK ρR γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          exact rawInterp_variance hwfΔ j' true ps[i] (wfDataArities_getElem_list hp hwfFt.1)
            ((henv.antiLe hjle).mono_defs hpreTrWj)
            (fun idx hidx => checkVariance_getElem_list hp (hchkPs idx hidx))
            (hargs1 i hp h1 h2)
        refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ (hbody2 j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2)
        intro m hm wm hdm u1 u2 hr2
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr2 ⊢
        exact rawInterp_variance hwfΔ m false r hwfFt.2
          ((henv.antiLe hmle).mono_defs (hdm ▸ hpreWj)) hchkR hr2
  | .meth s fn => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    have hchkS : ∀ idx (hidx : idx < vars.length), checkVariance (!bpol) vars[idx] (depth + idx) s = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.1
    have hchkFn : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) fn = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.2
    cases bpol with
    | true =>
      simp only [↓reduceIte]; rw [rawInterp_meth, rawInterp_meth]
      rintro ⟨hsh, hmv, hbody⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hself1 := rawInterp_variance hwfΔ j' false s hwfFt.1
          ((henv.antiLe hjle).mono_defs hpreWj) hchkS hself2
        exact rawInterp_variance hwfΔ j' true fn hwfFt.2
          ((henv.antiLe hjle).mono_defs hpreWj) hchkFn
          (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_meth, rawInterp_meth]
      rintro ⟨hsh, hmv, hbody2⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1
        have hjle : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hself2 := rawInterp_variance hwfΔ j' true s hwfFt.1
          ((henv.antiLe hjle).mono_defs hpreWj) hchkS hself1
        exact rawInterp_variance hwfΔ j' false fn hwfFt.2
          ((henv.antiLe hjle).mono_defs hpreWj) hchkFn
          (hbody2 ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2)
  | .forall_ b => by
    simp only [wfDataArities] at hwfFt
    have hchkB : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] ((depth + 1) + idx) b = true := by
      intro idx hidx
      have h := hchk idx hidx
      simp only [checkVariance] at h
      have hadd : depth + 1 + idx = depth + idx + 1 := by omega
      rwa [hadd]
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_forall, rawInterp_forall])
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        rawInterp_variance hwfΔ k false b hwfFt (henv.lift1 Rf.rel) hchkB (hb Rf htop)⟩
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop =>
        rawInterp_variance hwfΔ k true b hwfFt (henv.lift1 Rf.rel) hchkB (hb Rf htop)⟩
  | .forallKey _ b => by
    simp only [wfDataArities] at hwfFt
    have hchkB : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) b = true :=
      fun idx hidx => hchk idx hidx
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_forallKey, rawInterp_forallKey])
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        rawInterp_variance hwfΔ k false b hwfFt henv hchkB (hb s hap)⟩
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap =>
        rawInterp_variance hwfΔ k true b hwfFt henv hchkB (hb s hap)⟩
  | .forallRow _ b => by
    simp only [wfDataArities] at hwfFt
    have hchkB : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) b = true :=
      fun idx hidx => hchk idx hidx
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_forallRow, rawInterp_forallRow])
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        rawInterp_variance hwfΔ k false b hwfFt henv hchkB (hb rs hord hdist hap htopE htopT)⟩
    · exact fun ⟨hsh, hb⟩ => ⟨hsh, fun rs hord hdist hap htopE htopT =>
        rawInterp_variance hwfΔ k true b hwfFt henv hchkB (hb rs hord hdist hap htopE htopT)⟩
  | .mu body => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    cases hvars : vars with
    | nil =>
      have hEq : RawEnvEqUpTo k ρT1 ρT2 := by
        intro i
        by_cases hi : i < depth
        · exact henv.1 i hi
        · exact henv.2.2 i (by simp [hvars]; omega)
      have hiff := rawInterp_congr_env (Δ := Δ) (R := R) (ρK := ρK) (γ1 := γ1) (α1 := α1)
        (t := .mu body) (w := w) (v1 := v1) (v2 := v2) hEq (RawRowEnvEqUpTo.refl k ρR)
      cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hiff.mpr
      · exact hiff.mp
    | cons v0 rest =>
      have hc0 := hchk 0 (by simp [hvars])
      simp only [checkVariance] at hc0
      have hiff := rawInterp_tvarOnlyBelow_zero_iff (Δ := Δ) (R := R) (k := k) ρT1 ρT2
        (ρK := ρK) (ρR := ρR) (γ1 := γ1) (α1 := α1) (t := .mu body) (w := w) (v1 := v1) (v2 := v2)
        hwfFt.2 hc0
      cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hiff.mpr
      · exact hiff.mp
  | .tuple ts => by
    simp only [wfDataArities] at hwfFt
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_tuple, rawInterp_tuple])
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht h1 h2 => ?_⟩
      have _ := tyMeasure_lt_of_getElem_list ht
      exact rawInterp_variance hwfΔ k false ts[i] (wfDataArities_getElem_list ht hwfFt) henv
        (fun idx hidx => checkVariance_getElem_list ht (hchk idx hidx)) (helems i ht h1 h2)
    · rintro ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
      refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, fun i ht h1 h2 => ?_⟩
      have _ := tyMeasure_lt_of_getElem_list ht
      exact rawInterp_variance hwfΔ k true ts[i] (wfDataArities_getElem_list ht hwfFt) henv
        (fun idx hidx => checkVariance_getElem_list ht (hchk idx hidx)) (helems i ht h1 h2)
  | .record fs => by
    simp only [wfDataArities] at hwfFt
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_record, rawInterp_record])
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col fty hlk => ?_⟩
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col fty hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_variance hwfΔ k false fty (wfDataArities_lookupField hwfFt hlk) henv
        (fun idx hidx => checkVariance_lookupField (hchk idx hidx) hlk) hft⟩
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col fty hlk => ?_⟩
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col fty hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_variance hwfΔ k true fty (wfDataArities_lookupField hwfFt hlk) henv
        (fun idx hidx => checkVariance_lookupField (hchk idx hidx) hlk) hft⟩
  | .openRec (.mk es tl ord) => by
    have hwfObj : wfDataArities Δ (.openRec (.mk es tl ord)) = true := hwfFt
    simp only [wfDataArities, wfDataAritiesSchema, Bool.and_eq_true] at hwfFt
    have hchkT : ∀ idx (hidx : idx < vars.length), checkVarianceKeyFields true vars[idx] (depth + idx) es = true := by
      intro idx hidx
      have h := hchk idx hidx
      rw [checkVariance] at h
      cases bpol
      · simp only [Bool.not_false, Bool.and_eq_true] at h
        exact checkVarianceSchema_keyFields h.2
      · simp only [Bool.not_true, Bool.and_eq_true] at h
        exact checkVarianceSchema_keyFields h.1.2
    have hchkF : ∀ idx (hidx : idx < vars.length), checkVarianceKeyFields false vars[idx] (depth + idx) es = true := by
      intro idx hidx
      have h := hchk idx hidx
      rw [checkVariance] at h
      cases bpol
      · simp only [Bool.not_false, Bool.and_eq_true] at h
        exact checkVarianceSchema_keyFields h.1.2
      · simp only [Bool.not_true, Bool.and_eq_true] at h
        exact checkVarianceSchema_keyFields h.2
    have hchkObjT : ∀ idx (hidx : idx < vars.length),
        checkVariance true vars[idx] (depth + idx) (.openRec (.mk es tl ord)) = true := by
      intro idx hidx
      have h := hchk idx hidx
      cases bpol
      · rw [checkVariance] at h ⊢
        simp only [Bool.not_false, Bool.not_true, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
      · exact h
    have hchkObjF : ∀ idx (hidx : idx < vars.length),
        checkVariance false vars[idx] (depth + idx) (.openRec (.mk es tl ord)) = true := by
      intro idx hidx
      have h := hchk idx hidx
      cases bpol
      · exact h
      · rw [checkVariance] at h ⊢
        simp only [Bool.not_false, Bool.not_true, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have hOpenIff : rawInterp Δ R k ρT1 ρK ρR γ1 α1 (.openRec (.mk es tl ord)) w v1 v2 ↔
        rawInterp Δ R k ρT2 ρK ρR γ1 α1 (.openRec (.mk es tl ord)) w v1 v2 := by
      refine rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi hpreWi s1 s2 => ?_)
      · intro m hm wm hpreWm col
        dsimp only [openRecFieldAt]
        cases hlk : lookupKeyFieldSyntax ρK es col with
        | some fty =>
          dsimp only [Option.map, RawOptFamEqUpTo]
          intro _ _ _ u1 u2
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          have hwfF := wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk
          exact ⟨rawInterp_variance hwfΔ m true fty hwfF ((henv.antiLe hm).mono_defs hpreWm)
              (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkT idx hidx) hlk),
            rawInterp_variance hwfΔ m false fty hwfF ((henv.antiLe hm).mono_defs hpreWm)
              (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkF idx hidx) hlk)⟩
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
      · intro defs1 hpreD col
        dsimp only [openRecCanBeMeth]
        cases hlk : lookupKeyFieldSyntax ρK es col with
        | none => exact Iff.rfl
        | some fty =>
          dsimp only
          have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          have hwfF := wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk
          exact ⟨fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0,
              rawInterp_variance hwfΔ 0 true fty hwfF ((henv.antiLe (Nat.zero_le k)).mono_defs (hd0 ▸ hpreD))
                (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkT idx hidx) hlk) h⟩,
            fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0,
              rawInterp_variance hwfΔ 0 false fty hwfF ((henv.antiLe (Nat.zero_le k)).mono_defs (hd0 ▸ hpreD))
                (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkF idx hidx) hlk) h⟩⟩
      · have hile : i' ≤ k := Nat.le_of_lt hilt
        exact ⟨rawInterp_variance hwfΔ i' true (.openRec (.mk es tl ord)) hwfObj
            ((henv.antiLe hile).mono_defs hpreWi) hchkObjT,
          rawInterp_variance hwfΔ i' false (.openRec (.mk es tl ord)) hwfObj
            ((henv.antiLe hile).mono_defs hpreWi) hchkObjF⟩
    cases bpol <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hOpenIff.mpr
    · exact hOpenIff.mp
  | .row (.mk es tl ord) => by
    simp only [wfDataArities, wfDataAritiesSchema, Bool.and_eq_true] at hwfFt
    have hchkEs : ∀ idx (hidx : idx < vars.length), checkVarianceKeyFields bpol vars[idx] (depth + idx) es = true := by
      intro idx hidx
      have h := hchk idx hidx
      rw [checkVariance] at h
      exact checkVarianceSchema_keyFields h
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_row, rawInterp_row])
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col fty hlk
        obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col fty hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, rawInterp_variance hwfΔ k false fty
          (wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk) henv
          (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkEs idx hidx) hlk) hft⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hwfUt : wfDataArities Δ ut = true := by
            have h2 := hwfFt.2; simp [htl, wfDataAritiesRowTail] at h2; exact h2
          have hchkUt : ∀ idx (hidx : idx < vars.length), checkVariance false vars[idx] (depth + idx) ut = true := by
            intro idx hidx; have h := hchk idx hidx
            rw [htl, checkVariance] at h; exact checkVarianceSchema_slush h
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            rawInterp_variance hwfΔ k false ut hwfUt henv hchkUt (htail col fv1 fv2 hn h1 h2)
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
      · intro col fty hlk
        obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col fty hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, rawInterp_variance hwfΔ k true fty
          (wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk) henv
          (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkEs idx hidx) hlk) hft⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hwfUt : wfDataArities Δ ut = true := by
            have h2 := hwfFt.2; simp [htl, wfDataAritiesRowTail] at h2; exact h2
          have hchkUt : ∀ idx (hidx : idx < vars.length), checkVariance true vars[idx] (depth + idx) ut = true := by
            intro idx hidx; have h := hchk idx hidx
            rw [htl, checkVariance] at h; exact checkVarianceSchema_slush h
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            rawInterp_variance hwfΔ k true ut hwfUt henv hchkUt (htail col fv1 fv2 hn h1 h2)
  | .table (.mk es tl ord) => by
    simp only [wfDataArities, wfDataAritiesSchema, Bool.and_eq_true] at hwfFt
    have hchkEs : ∀ idx (hidx : idx < vars.length), checkVarianceKeyFields bpol vars[idx] (depth + idx) es = true := by
      intro idx hidx
      have h := hchk idx hidx
      rw [checkVariance] at h
      exact checkVarianceSchema_keyFields h
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_table, rawInterp_table])
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC, hexp, htail⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl0, hcols0, hcells0⟩ := hordC ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        exact rawInterp_variance hwfΔ k false es[cIdx].2
          (wfDataArities_mem_keyFields hwfFt.1 (List.getElem_mem he)) henv
          (fun idx hidx => checkVariance_mem_keyFields (hchkEs idx hidx) (List.getElem_mem he))
          (hcells0 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col fty hlk
        obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col fty hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          rawInterp_variance hwfΔ k false fty (wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk) henv
            (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkEs idx hidx) hlk)
            (hcells rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hwfUt : wfDataArities Δ ut = true := by
            have h2 := hwfFt.2; simp [htl, wfDataAritiesRowTail] at h2; exact h2
          have hchkUt : ∀ idx (hidx : idx < vars.length), checkVariance false vars[idx] (depth + idx) ut = true := by
            intro idx hidx; have h := hchk idx hidx
            rw [htl, checkVariance] at h; exact checkVarianceSchema_slush h
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            rawInterp_variance hwfΔ k false ut hwfUt henv hchkUt (htail cIdx hc hn rIdx hr1 hr2 hc1 hc2)
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hordC, hexp, htail⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho
        obtain ⟨htl0, hcols0, hcells0⟩ := hordC ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        exact rawInterp_variance hwfΔ k true es[cIdx].2
          (wfDataArities_mem_keyFields hwfFt.1 (List.getElem_mem he)) henv
          (fun idx hidx => checkVariance_mem_keyFields (hchkEs idx hidx) (List.getElem_mem he))
          (hcells0 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col fty hlk
        obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col fty hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          rawInterp_variance hwfΔ k true fty (wfDataArities_lookupKeyFieldSyntax hwfFt.1 hlk) henv
            (fun idx hidx => checkVariance_lookupKeyFieldSyntax (hchkEs idx hidx) hlk)
            (hcells rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hwfUt : wfDataArities Δ ut = true := by
            have h2 := hwfFt.2; simp [htl, wfDataAritiesRowTail] at h2; exact h2
          have hchkUt : ∀ idx (hidx : idx < vars.length), checkVariance true vars[idx] (depth + idx) ut = true := by
            intro idx hidx; have h := hchk idx hidx
            rw [htl, checkVariance] at h; exact checkVarianceSchema_slush h
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            rawInterp_variance hwfΔ k true ut hwfUt henv hchkUt (htail cIdx hc hn rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    simp only [wfDataArities] at hwfFt
    have hchkT : ∀ idx (hidx : idx < vars.length), checkVariance true vars[idx] (depth + idx) elemTy = true := by
      intro idx hidx; have h := hchk idx hidx
      cases bpol <;> simp [checkVariance] at h
      · exact h.2
      · exact h.1
    have hchkF : ∀ idx (hidx : idx < vars.length), checkVariance false vars[idx] (depth + idx) elemTy = true := by
      intro idx hidx; have h := hchk idx hidx
      cases bpol <;> simp [checkVariance] at h
      · exact h.1
      · exact h.2
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j), (wBase w).defs1 <+: (wBase wj).defs1 →
        ∀ (u1 u2 : DynExpr),
          (if _ : j < k then rawInterp Δ R j ρT1 ρK ρR γ1 α1 elemTy wj u1 u2 else False) ↔
          (if _ : j < k then rawInterp Δ R j ρT2 ρK ρR γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj hpre u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact ⟨rawInterp_variance hwfΔ j true elemTy hwfFt ((henv.antiLe hjle).mono_defs hpre) hchkT,
             rawInterp_variance hwfΔ j false elemTy hwfFt ((henv.antiLe hjle).mono_defs hpre) hchkF⟩
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_ref, rawInterp_ref])
    · exact fun ⟨l1, l2, hv1, hv2, href2, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr_defs (fun j hj wj hpre u1 u2 => (hCongr j hj wj hpre u1 u2).symm) href2, htopR⟩
    · exact fun ⟨l1, l2, hv1, hv2, href1, htopR⟩ =>
        ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr_defs hCongr href1, htopR⟩
  | .rawArray elemTy => by
    simp only [wfDataArities] at hwfFt
    have hchkT : ∀ idx (hidx : idx < vars.length), checkVariance true vars[idx] (depth + idx) elemTy = true := by
      intro idx hidx; have h := hchk idx hidx
      cases bpol <;> simp [checkVariance] at h
      · exact h.2
      · exact h.1
    have hchkF : ∀ idx (hidx : idx < vars.length), checkVariance false vars[idx] (depth + idx) elemTy = true := by
      intro idx hidx; have h := hchk idx hidx
      cases bpol <;> simp [checkVariance] at h
      · exact h.1
      · exact h.2
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j), (wBase w).defs1 <+: (wBase wj).defs1 →
        ∀ (u1 u2 : DynExpr),
          (if _ : j < k then rawInterp Δ R j ρT1 ρK ρR γ1 α1 elemTy wj u1 u2 else False) ↔
          (if _ : j < k then rawInterp Δ R j ρT2 ρK ρR γ1 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj hpre u1 u2
      simp only [hj, ↓reduceDIte]
      have hjle : j ≤ k := Nat.le_of_lt hj
      exact ⟨rawInterp_variance hwfΔ j true elemTy hwfFt ((henv.antiLe hjle).mono_defs hpre) hchkT,
             rawInterp_variance hwfΔ j false elemTy hwfFt ((henv.antiLe hjle).mono_defs hpre) hchkF⟩
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_rawArray, rawInterp_rawArray])
    · exact fun ⟨l1, l2, hv1, hv2, harr2, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr_defs (fun j hj wj hpre u1 u2 => (hCongr j hj wj hpre u1 u2).symm) harr2, htopA⟩
    · exact fun ⟨l1, l2, hv1, hv2, harr1, htopA⟩ =>
        ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr_defs hCongr harr1, htopA⟩
  | .data adtId args => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    cases hadt0 : Δ[adtId]? with
    | none => simp [hadt0] at hwfFt
    | some adtDecl =>
      have hArity : args.map Prod.fst = adtDecl.variances := by
        have h1 := hwfFt.1; simp [hadt0] at h1; exact h1
      have hArgsLen : args.length = adtDecl.variances.length := by
        have := congrArg List.length hArity; rwa [List.length_map] at this
      cases bpol with
      | true =>
        simp only [↓reduceIte]; rw [rawInterp_data, rawInterp_data]
        rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
        have hadtEq : adt = adtDecl := Option.some.inj (hadt.symm.trans hadt0)
        subst hadtEq
        refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
        · refine dataListClause_imp adtId (wBase w).allocBij v1 v2
            (fun t u1 u2 => rawInterp Δ R k ρT1 ρK ρR γ1 α1 t w u1 u2)
            (fun t u1 u2 => rawInterp Δ R k ρT2 ρK ρR γ1 α1 t w u1 u2)
            args args rfl (fun vr t1 t2 he1 he2 hvc u1 u2 => ?_) hlist
          have ht12 : t1 = t2 := by have := he1.symm.trans he2; injection this with hhd _; injection hhd
          subst ht12
          have hwfEl : wfDataArities Δ t1 = true := by
            have h2 := hwfFt.2; rw [he1] at h2; simp [wfDataAritiesVars] at h2; exact h2
          have hchkEl : ∀ idx (hidx : idx < vars.length), checkVariance true vars[idx] (depth + idx) t1 = true := by
            intro idx hidx
            have hc := hchk idx hidx
            rw [he1] at hc
            cases vr
            · simp [checkVariance, checkVarianceDataArgs] at hc; exact hc
            · simp at hvc
            · simp [checkVariance, checkVarianceDataArgs] at hc; exact hc.1
            · simp at hvc
          have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by
            rw [he1]; simp [tyVarsMeasure]; omega
          exact rawInterp_variance hwfΔ k true t1 hwfEl henv hchkEl
        · cases k with
          | zero => trivial
          | succ k' =>
            refine ⟨fun i hf h1 h2 => ?_, hfields.2⟩
            obtain ⟨hwfField, _, hcfField⟩ := wfAdts_variantField_wf hwfΔ hadt hvar i hf
            let argRaws1 : List RawFam :=
              args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR γ1 α1 argTy wm u1 u2 else False)
            let argRaws2 : List RawFam :=
              args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR γ1 α1 argTy wm u1 u2 else False)
            have hSubEnv : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws1 argRaws2 := by
              refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
              · have hjA : j < args.length := hArgsLen ▸ hj
                have hvrEq : args[j].1 = adt.variances[j] := by
                  have := congrArg (·[j]?) hArity
                  simp [List.getElem?_map, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hj] at this
                  exact this
                have hg1 : argRaws1.getD (0 + j) botRawFam =
                    (fun m wm u1 u2 => if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR γ1 α1 args[j].2 wm u1 u2 else False) := by
                  simp [argRaws1, List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA]
                have hg2 : argRaws2.getD (0 + j) botRawFam =
                    (fun m wm u1 u2 => if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR γ1 α1 args[j].2 wm u1 u2 else False) := by
                  simp [argRaws2, List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA]
                have _ : tyMeasure args[j].2 < 1 + tyVarsMeasure args :=
                  tyMeasure_lt_of_mem_vars (vr := args[j].1) (List.getElem_mem hjA)
                have hwfArg := wfDataArities_getElem_vars hjA hwfFt.2
                cases hvarJ : adt.variances[j]
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2 hm1
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte] at hm1 ⊢
                  exact rawInterp_variance hwfΔ m true args[j].2 hwfArg
                    ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                    (fun idx hidx => by
                      have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                      rwa [hvrEq, hvarJ] at hc) hm1
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2 hm2
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte] at hm2 ⊢
                  exact rawInterp_variance hwfΔ m false args[j].2 hwfArg
                    ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                    (fun idx hidx => by
                      have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                      rwa [hvrEq, hvarJ] at hc) hm2
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte]
                  exact ⟨rawInterp_variance hwfΔ m true args[j].2 hwfArg
                      ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                      (fun idx hidx => by
                        have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                        rw [hvrEq, hvarJ] at hc; exact hc.1),
                    rawInterp_variance hwfΔ m false args[j].2 hwfArg
                      ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                      (fun idx hidx => by
                        have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                        rw [hvrEq, hvarJ] at hc; exact hc.2)⟩
                · trivial
              · have hge : args.length ≤ j := by omega
                simp [argRaws1, argRaws2, List.getD, List.getElem?_map, List.getElem?_eq_none hge,
                  RawFamEqUpTo.refl]
            exact rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
              hSubEnv (fun idx hidx => by simpa using hcfField idx hidx) (hfields.1 i hf h1 h2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_data, rawInterp_data]
        rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
        have hadtEq : adt = adtDecl := Option.some.inj (hadt.symm.trans hadt0)
        subst hadtEq
        refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
        · refine dataListClause_imp adtId (wBase w).allocBij v1 v2
            (fun t u1 u2 => rawInterp Δ R k ρT2 ρK ρR γ1 α1 t w u1 u2)
            (fun t u1 u2 => rawInterp Δ R k ρT1 ρK ρR γ1 α1 t w u1 u2)
            args args rfl (fun vr t1 t2 he1 he2 hvc u1 u2 => ?_) hlist
          have ht12 : t1 = t2 := by have := he1.symm.trans he2; injection this with hhd _; injection hhd
          subst ht12
          have hwfEl : wfDataArities Δ t1 = true := by
            have h2 := hwfFt.2; rw [he1] at h2; simp [wfDataAritiesVars] at h2; exact h2
          have hchkEl : ∀ idx (hidx : idx < vars.length), checkVariance false vars[idx] (depth + idx) t1 = true := by
            intro idx hidx
            have hc := hchk idx hidx
            rw [he1] at hc
            cases vr
            · simp [checkVariance, checkVarianceDataArgs] at hc; exact hc
            · simp at hvc
            · simp [checkVariance, checkVarianceDataArgs] at hc; exact hc.2
            · simp at hvc
          have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by
            rw [he1]; simp [tyVarsMeasure]; omega
          exact rawInterp_variance hwfΔ k false t1 hwfEl henv hchkEl
        · cases k with
          | zero => trivial
          | succ k' =>
            refine ⟨fun i hf h1 h2 => ?_, hfields.2⟩
            obtain ⟨hwfField, _, hcfField⟩ := wfAdts_variantField_wf hwfΔ hadt hvar i hf
            let argRaws1 : List RawFam :=
              args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR γ1 α1 argTy wm u1 u2 else False)
            let argRaws2 : List RawFam :=
              args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR γ1 α1 argTy wm u1 u2 else False)
            have hSubEnv : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws2 argRaws1 := by
              refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
              · have hjA : j < args.length := hArgsLen ▸ hj
                have hvrEq : args[j].1 = adt.variances[j] := by
                  have := congrArg (·[j]?) hArity
                  simp [List.getElem?_map, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hj] at this
                  exact this
                have hg1 : argRaws1.getD (0 + j) botRawFam =
                    (fun m wm u1 u2 => if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR γ1 α1 args[j].2 wm u1 u2 else False) := by
                  simp [argRaws1, List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA]
                have hg2 : argRaws2.getD (0 + j) botRawFam =
                    (fun m wm u1 u2 => if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR γ1 α1 args[j].2 wm u1 u2 else False) := by
                  simp [argRaws2, List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA]
                have _ : tyMeasure args[j].2 < 1 + tyVarsMeasure args :=
                  tyMeasure_lt_of_mem_vars (vr := args[j].1) (List.getElem_mem hjA)
                have hwfArg := wfDataArities_getElem_vars hjA hwfFt.2
                cases hvarJ : adt.variances[j]
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2 hm2
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte] at hm2 ⊢
                  exact rawInterp_variance hwfΔ m false args[j].2 hwfArg
                    ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                    (fun idx hidx => by
                      have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                      rwa [hvrEq, hvarJ] at hc) hm2
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2 hm1
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte] at hm1 ⊢
                  exact rawInterp_variance hwfΔ m true args[j].2 hwfArg
                    ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                    (fun idx hidx => by
                      have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                      simpa [hvrEq, hvarJ] using hc) hm1
                · rw [hg1, hg2]
                  intro m hm wm hpreWm u1 u2
                  rw [wBase_trunc1] at hpreWm
                  have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
                  simp only [hmlt, ↓reduceDIte]
                  exact ⟨rawInterp_variance hwfΔ m false args[j].2 hwfArg
                      ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                      (fun idx hidx => by
                        have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                        rw [hvrEq, hvarJ] at hc; exact hc.2),
                    rawInterp_variance hwfΔ m true args[j].2 hwfArg
                      ((henv.antiLe (Nat.le_of_lt hmlt)).mono_defs hpreWm)
                      (fun idx hidx => by
                        have hc := checkVarianceDataArgs_getElem hjA (hchk idx hidx)
                        rw [hvrEq, hvarJ] at hc; exact hc.1)⟩
                · trivial
              · have hge : args.length ≤ j := by omega
                simp [argRaws1, argRaws2, List.getD, List.getElem?_map, List.getElem?_eq_none hge,
                  RawFamEqUpTo.refl]
            exact rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
              hSubEnv (fun idx hidx => by simpa using hcfField idx hidx) (hfields.1 i hf h1 h2)
  | .refine rId _ valArgs u => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    have hchkU : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) u = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.2
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_refine, rawInterp_refine])
    · exact fun ⟨hu, hr⟩ => ⟨rawInterp_variance hwfΔ k false u hwfFt.2 henv hchkU hu, hr⟩
    · exact fun ⟨hu, hr⟩ => ⟨rawInterp_variance hwfΔ k true u hwfFt.2 henv hchkU hu, hr⟩
  | .union a b => by
    simp only [wfDataArities, Bool.and_eq_true] at hwfFt
    have hchkA : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) a = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.1
    have hchkB : ∀ idx (hidx : idx < vars.length), checkVariance bpol vars[idx] (depth + idx) b = true :=
      fun idx hidx => by have h := hchk idx hidx; simp [checkVariance] at h; exact h.2
    cases bpol <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [rawInterp_union, rawInterp_union])
    · exact fun h => h.imp
        (rawInterp_variance hwfΔ k false a hwfFt.1 henv hchkA)
        (rawInterp_variance hwfΔ k false b hwfFt.2 henv hchkB)
    · exact fun h => h.imp
        (rawInterp_variance hwfΔ k true a hwfFt.1 henv hchkA)
        (rawInterp_variance hwfΔ k true b hwfFt.2 henv hchkB)
termination_by (k, tyMeasure ft)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_vmap; omega)
    | (apply lex2_le_sub_vmap (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       omega)

mutual
def noLocalValIdx : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => noLocalValIdxList ps && noLocalValIdx r
  | .meth s fn => noLocalValIdx s && noLocalValIdx fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b => noLocalValIdx b
  | .tuple ts => noLocalValIdxList ts
  | .record fs => noLocalValIdxFields fs
  | .openRec s | .table s | .row s => noLocalValIdxSchema s
  | .data _ args => noLocalValIdxVars args
  | .refine _ args vas u =>
    vas.all (fun | .local _ => false | _ => true) &&
    noLocalValIdxVars args &&
    noLocalValIdx u
  | .union a b => noLocalValIdx a && noLocalValIdx b

def noLocalValIdxRowTail : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => noLocalValIdx t

def noLocalValIdxSchema : Schema → Bool
  | .mk es tl _ => noLocalValIdxKeyFields es && noLocalValIdxRowTail tl

def noLocalValIdxKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noLocalValIdx t && noLocalValIdxKeyFields rest

def noLocalValIdxList : List Ty → Bool
  | [] => true
  | t :: ts => noLocalValIdx t && noLocalValIdxList ts

def noLocalValIdxFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noLocalValIdx t && noLocalValIdxFields rest

def noLocalValIdxVars : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => noLocalValIdx t && noLocalValIdxVars rest
end

mutual
theorem wfRefineTy_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {t : Ty},
      WfRefineTy R D 0 ar au t = true → noLocalValIdx t = true
  | _, _, .num, _ | _, _, .str, _ | _, _, .singStr _, _ | _, _, .bool, _
  | _, _, .nothing, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .tvar _, _ => rfl
  | _, _, .arrow ps r, h => by
    simp [WfRefineTy] at h
    simp [noLocalValIdx, wfRefineTyList_zero_noLocalValIdx (ts := ps) h.1,
      wfRefineTy_zero_noLocalValIdx (t := r) h.2]
  | _, _, .meth s fn, h => by
    simp [WfRefineTy] at h
    simp [noLocalValIdx, wfRefineTy_zero_noLocalValIdx (t := s) h.1,
      wfRefineTy_zero_noLocalValIdx (t := fn) h.2]
  | _, _, .forall_ b, h | _, _, .forallKey _ b, h | _, _, .forallRow _ b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_zero_noLocalValIdx (t := b) h
  | _, _, .mu b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_zero_noLocalValIdx (ar := []) (au := false) (t := b) h
  | _, _, .ref b, h | _, _, .rawArray b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_zero_noLocalValIdx (au := false) (t := b) h
  | _, _, .tuple ts, h => by simp [WfRefineTy] at h; exact wfRefineTyList_zero_noLocalValIdx (ts := ts) h
  | _, _, .record fs, h => by simp [WfRefineTy] at h; exact wfRefineTyFields_zero_noLocalValIdx (fs := fs) h
  | _, _, .openRec s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_zero_noLocalValIdx (au := false) (s := s) h
  | _, _, .table s, h | _, _, .row s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_zero_noLocalValIdx (s := s) h
  | _, _, .data _ args, h => by simp [WfRefineTy] at h; exact wfRefineTyVars_zero_noLocalValIdx (vs := args) h
  | _, _, .refine rId args vas u, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h
    cases hrd : R[rId]? with
    | none => simp [hrd] at h
    | some rd =>
      have h0 := h.1.1
      simp only [hrd, Bool.and_eq_true] at h0
      have hvas : vas.all (fun | .local _ => false | _ => true) = true := by
        rw [List.all_eq_true]
        intro vi hvi
        have hwvi := List.all_eq_true.mp h0.1.2 vi hvi
        cases vi <;> first | rfl | (simp [WfRefineValIndex] at hwvi)
      simp [noLocalValIdx, hvas, wfRefineTyVars_zero_noLocalValIdx (vs := args) h.1.2,
        wfRefineTy_zero_noLocalValIdx (t := u) h.2]
  | _, _, .union a b, h => by
    simp [WfRefineTy] at h
    simp [noLocalValIdx, wfRefineTy_zero_noLocalValIdx (t := a) h.1,
      wfRefineTy_zero_noLocalValIdx (t := b) h.2]
termination_by _ _ t _ => sizeOf t

theorem wfRefineRowTail_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {tl : RowTail},
      WfRefineRowTail R D 0 ar au tl = true → noLocalValIdxRowTail tl = true
  | _, _, .closed, _ | _, _, .rvar _, _ => rfl
  | _, _, .slush t, h => wfRefineTy_zero_noLocalValIdx (t := t) h
termination_by _ _ tl _ => sizeOf tl

theorem wfRefineSchema_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {s : Schema},
      WfRefineSchema R D 0 ar au s = true → noLocalValIdxSchema s = true
  | _, _, .mk es tl _, h => by
    simp [WfRefineSchema] at h
    simp [noLocalValIdxSchema, wfRefineKeyFields_zero_noLocalValIdx (es := es) h.1,
      wfRefineRowTail_zero_noLocalValIdx (tl := tl) h.2]
termination_by _ _ s _ => sizeOf s

theorem wfRefineKeyFields_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfRefineKeyFields R D 0 ar au es = true → noLocalValIdxKeyFields es = true
  | _, _, [], _ => rfl
  | _, _, (_, t) :: rest, h => by
    simp [WfRefineKeyFields] at h
    simp [noLocalValIdxKeyFields, wfRefineTy_zero_noLocalValIdx (t := t) h.1,
      wfRefineKeyFields_zero_noLocalValIdx (es := rest) h.2]
termination_by _ _ es _ => sizeOf es

theorem wfRefineTyList_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {ts : List Ty},
      WfRefineTyList R D 0 ar au ts = true → noLocalValIdxList ts = true
  | _, _, [], _ => rfl
  | _, _, t :: ts, h => by
    simp [WfRefineTyList] at h
    simp [noLocalValIdxList, wfRefineTy_zero_noLocalValIdx (t := t) h.1,
      wfRefineTyList_zero_noLocalValIdx (ts := ts) h.2]
termination_by _ _ ts _ => sizeOf ts

theorem wfRefineTyFields_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfRefineTyFields R D 0 ar au fs = true → noLocalValIdxFields fs = true
  | _, _, [], _ => rfl
  | _, _, (_, t) :: rest, h => by
    simp [WfRefineTyFields] at h
    simp [noLocalValIdxFields, wfRefineTy_zero_noLocalValIdx (t := t) h.1,
      wfRefineTyFields_zero_noLocalValIdx (fs := rest) h.2]
termination_by _ _ fs _ => sizeOf fs

theorem wfRefineTyVars_zero_noLocalValIdx {R : Refines} {D : Defs} :
    ∀ {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfRefineTyVars R D 0 ar au vs = true → noLocalValIdxVars vs = true
  | _, _, [], _ => rfl
  | _, _, (_, t) :: rest, h => by
    simp [WfRefineTyVars] at h
    simp [noLocalValIdxVars, wfRefineTy_zero_noLocalValIdx (t := t) h.1,
      wfRefineTyVars_zero_noLocalValIdx (vs := rest) h.2]
termination_by _ _ vs _ => sizeOf vs
end

private theorem noLocalValIdx_getElem_list :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      noLocalValIdxList ts = true → noLocalValIdx ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noLocalValIdxList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noLocalValIdxList] at h
    exact noLocalValIdx_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem noLocalValIdx_lookupField :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      noLocalValIdxFields fs = true → lookupField fs col = some ft → noLocalValIdx ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t) :: rest, col, _, h, hlk => by
    simp [noLocalValIdxFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact noLocalValIdx_lookupField h.2 hlk

private theorem noLocalValIdx_mem_keyFields {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      noLocalValIdxKeyFields es = true → (ck, ft) ∈ es → noLocalValIdx ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [noLocalValIdxKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact noLocalValIdx_mem_keyFields h.2 hrest

private theorem noLocalValIdx_lookupKeyFieldSyntax {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : noLocalValIdxKeyFields es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    noLocalValIdx ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact noLocalValIdx_mem_keyFields hes hm

private theorem noLocalValIdx_getElem_vars :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      noLocalValIdxVars vs = true → noLocalValIdx vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noLocalValIdxVars] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noLocalValIdxVars] at h
    exact noLocalValIdx_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

private theorem resolveRefineValArgs_gamma_indep (defs1 : DynDefs) (γ1 γ2 : List DynExpr)
    (α1 : List (List DynExpr)) :
    ∀ {vas : List ValIndex},
      vas.all (fun | .local _ => false | _ => true) = true →
      resolveRefineValArgs defs1 γ1 α1 vas = resolveRefineValArgs defs1 γ2 α1 vas
  | [], _ => rfl
  | vi :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hvi : resolveRefineValIndex defs1 γ1 α1 vi = resolveRefineValIndex defs1 γ2 α1 vi := by
      match vi with
      | .local _ => cases h.1
      | .param _ _ | .unres => rfl
      | .global _ b => cases b <;> rfl
    dsimp only [resolveRefineValArgs]
    rw [hvi, resolveRefineValArgs_gamma_indep defs1 γ1 γ2 α1 h.2]

theorem rawInterp_gamma_indep {Δ : Adts} {R : Refines}
    (k : Nat) {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    (γ1 γ2 : List DynExpr) {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hnl : noLocalValIdx t = true) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 t w v1 v2 ↔
      rawInterp Δ R k ρT ρK ρR γ2 α1 t w v1 v2 :=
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
    simp only [noLocalValIdx, Bool.and_eq_true] at hnl
    rw [rawInterp_arrow, rawInterp_arrow]
    constructor
    · rintro ⟨hsh, hf1, hf2, hbody⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2
        have hargs1 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          exact (rawInterp_gamma_indep j' γ1 γ2 ps[i] (noLocalValIdx_getElem_list hp hnl.1)).mpr
            (hargs2 i hp h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1)
        intro m hm wm u1 u2 hr1
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr1 ⊢
        exact (rawInterp_gamma_indep m γ1 γ2 r hnl.2).mp hr1
    · rintro ⟨hsh, hf1, hf2, hbody2⟩
      refine ⟨hsh, hf1, hf2, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1
        have hargs2 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ2 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
          intro i hp h1 h2
          have _ := tyMeasure_lt_of_getElem_list hp
          exact (rawInterp_gamma_indep j' γ1 γ2 ps[i] (noLocalValIdx_getElem_list hp hnl.1)).mp
            (hargs1 i hp h1 h2)
        refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ (hbody2 j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2)
        intro m hm wm u1 u2 hr2
        have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        simp only [hmle, ↓reduceDIte] at hr2 ⊢
        exact (rawInterp_gamma_indep m γ1 γ2 r hnl.2).mpr hr2
  | .meth s fn => by
    simp only [noLocalValIdx, Bool.and_eq_true] at hnl
    rw [rawInterp_meth, rawInterp_meth]
    constructor
    · rintro ⟨hsh, hmv, hbody⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2
        have hself1 := (rawInterp_gamma_indep j' γ1 γ2 s hnl.1).mpr hself2
        exact (rawInterp_gamma_indep j' γ1 γ2 fn hnl.2).mp
          (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1)
    · rintro ⟨hsh, hmv, hbody2⟩
      refine ⟨hsh, hmv, ?_⟩
      cases k with
      | zero => trivial
      | succ k' =>
        intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1
        have hself2 := (rawInterp_gamma_indep j' γ1 γ2 s hnl.1).mp hself1
        exact (rawInterp_gamma_indep j' γ1 γ2 fn hnl.2).mpr
          (hbody2 ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2)
  | .forall_ b => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_forall, rawInterp_forall]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop => (rawInterp_gamma_indep k γ1 γ2 b hnl).mp (hb Rf htop)⟩,
           fun ⟨hsh, hb⟩ => ⟨hsh, fun Rf htop => (rawInterp_gamma_indep k γ1 γ2 b hnl).mpr (hb Rf htop)⟩⟩
  | .forallKey _ b => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_forallKey, rawInterp_forallKey]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap => (rawInterp_gamma_indep k γ1 γ2 b hnl).mp (hb s hap)⟩,
           fun ⟨hsh, hb⟩ => ⟨hsh, fun s hap => (rawInterp_gamma_indep k γ1 γ2 b hnl).mpr (hb s hap)⟩⟩
  | .forallRow _ b => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_forallRow, rawInterp_forallRow]
    exact ⟨fun ⟨hsh, hb⟩ => ⟨hsh, fun rs ho hd ha he ht =>
        (rawInterp_gamma_indep k γ1 γ2 b hnl).mp (hb rs ho hd ha he ht)⟩,
      fun ⟨hsh, hb⟩ => ⟨hsh, fun rs ho hd ha he ht =>
        (rawInterp_gamma_indep k γ1 γ2 b hnl).mpr (hb rs ho hd ha he ht)⟩⟩
  | .mu body => by
    have hnlMu : noLocalValIdx (.mu body) = true := hnl
    simp only [noLocalValIdx] at hnl
    rw [rawInterp_mu, rawInterp_mu]
    have hExtEq : ∀ (P : World k → DynExpr → DynExpr → Prop),
        RawFamEqUpTo k
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body)) P)
          (extMuRaw k (fun j _ => rawInterp Δ R j ρT ρK ρR γ2 α1 (.mu body)) P) := by
      intro P j hj wj x1 x2
      by_cases hlt : j < k
      · simp only [extMuRaw_lt _ _ hlt]
        exact rawInterp_gamma_indep j γ1 γ2 (.mu body) hnlMu
      · have heq : j = k := by omega
        subst heq; simp only [extMuRaw_eq]
    constructor
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed2 => hlfp P (fun wk u1 u2 htopK hbody1 => ?_)⟩
      have hb1 := (rawInterp_gamma_indep k γ1 γ2 body hnl).mp hbody1
      exact hclosed2 wk u1 u2 htopK
        ((rawInterp_congr_env (RawEnvEqUpTo.cons (hExtEq P) (RawEnvEqUpTo.refl k ρT))
          (RawRowEnvEqUpTo.refl k ρR)).mp hb1)
    · rintro ⟨htop0, hlfp⟩
      refine ⟨htop0, fun P hclosed1 => hlfp P (fun wk u1 u2 htopK hbody2 => ?_)⟩
      have hb2 := (rawInterp_gamma_indep k γ1 γ2 body hnl).mpr hbody2
      exact hclosed1 wk u1 u2 htopK
        ((rawInterp_congr_env (RawEnvEqUpTo.cons (hExtEq P).symm (RawEnvEqUpTo.refl k ρT))
          (RawRowEnvEqUpTo.refl k ρR)).mp hb2)
  | .tuple ts => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_tuple, rawInterp_tuple]
    exact ⟨fun ⟨hsh, id1, id2, vs1, vs2, e1, e2, l1, l2, hel⟩ =>
        ⟨hsh, id1, id2, vs1, vs2, e1, e2, l1, l2, fun i ht h1 h2 =>
          have _ := tyMeasure_lt_of_getElem_list ht
          (rawInterp_gamma_indep k γ1 γ2 ts[i] (noLocalValIdx_getElem_list ht hnl)).mp (hel i ht h1 h2)⟩,
      fun ⟨hsh, id1, id2, vs1, vs2, e1, e2, l1, l2, hel⟩ =>
        ⟨hsh, id1, id2, vs1, vs2, e1, e2, l1, l2, fun i ht h1 h2 =>
          have _ := tyMeasure_lt_of_getElem_list ht
          (rawInterp_gamma_indep k γ1 γ2 ts[i] (noLocalValIdx_getElem_list ht hnl)).mpr (hel i ht h1 h2)⟩⟩
  | .record fs => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_record, rawInterp_record]
    exact ⟨fun ⟨hsh, id1, id2, vfs1, vfs2, e1, e2, hd, hk, htopF, hf⟩ =>
        ⟨hsh, id1, id2, vfs1, vfs2, e1, e2, hd, hk, htopF, fun col ft hlk => by
          obtain ⟨fv1, fv2, h1, h2, hft⟩ := hf col ft hlk
          have _ := tyMeasure_lt_of_lookupField hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupField hnl hlk)).mp hft⟩⟩,
      fun ⟨hsh, id1, id2, vfs1, vfs2, e1, e2, hd, hk, htopF, hf⟩ =>
        ⟨hsh, id1, id2, vfs1, vfs2, e1, e2, hd, hk, htopF, fun col ft hlk => by
          obtain ⟨fv1, fv2, h1, h2, hft⟩ := hf col ft hlk
          have _ := tyMeasure_lt_of_lookupField hlk
          exact ⟨fv1, fv2, h1, h2, (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupField hnl hlk)).mpr hft⟩⟩⟩
  | .openRec (.mk es tl ord) => by
    have hnlObj : noLocalValIdx (.openRec (.mk es tl ord)) = true := hnl
    simp only [noLocalValIdx, noLocalValIdxSchema, Bool.and_eq_true] at hnl
    refine rawInterp_openRec_congr ?_ ?_
      (fun i' _ _ _ _ _ => rawInterp_gamma_indep i' γ1 γ2 (.openRec (.mk es tl ord)) hnlObj)
    · intro m _ wm _ col
      dsimp only [openRecFieldAt]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro _ _ _ u1 u2
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact rawInterp_gamma_indep m γ1 γ2 ft (noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk)
      | none =>
        cases tl with
        | closed | slush _ => trivial
        | rvar r =>
          dsimp only; cases ρR[r]? with
          | none => trivial
          | some rs =>
            dsimp only; cases lookupRawKey rs.entries col with
            | none => trivial
            | some _ => dsimp only [Option.map, RawOptFamEqUpTo]; intro _ _ _ _ _; exact Iff.rfl
    · intro defs1 _ col; dsimp only [openRecCanBeMeth]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | none => exact Iff.rfl
      | some ft =>
        dsimp only
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        have hnlFt := noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk
        exact ⟨fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0, (rawInterp_gamma_indep 0 γ1 γ2 ft hnlFt).mp h⟩,
               fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0, (rawInterp_gamma_indep 0 γ1 γ2 ft hnlFt).mpr h⟩⟩
  | .row (.mk es tl ord) => by
    simp only [noLocalValIdx, noLocalValIdxSchema, Bool.and_eq_true] at hnl
    rw [rawInterp_row, rawInterp_row]
    constructor
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp, htail⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ft hlk => ?_, ?_⟩
      · obtain ⟨fv1, fv2, h1, h2, hft⟩ := hexp col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk)).mp hft⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hnlUt : noLocalValIdx ut = true := by
            have h2 := hnl.2; simp [htl, noLocalValIdxRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            (rawInterp_gamma_indep k γ1 γ2 ut hnlUt).mp (htail col fv1 fv2 hn h1 h2)
    · rintro ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp2, htail2⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, fun col ft hlk => ?_, ?_⟩
      · obtain ⟨fv1, fv2, h1, h2, hft2⟩ := hexp2 col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨fv1, fv2, h1, h2, (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk)).mpr hft2⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail2; exact htail2
        | slush ut =>
          simp only [htl] at htail2
          have hnlUt : noLocalValIdx ut = true := by
            have h2 := hnl.2; simp [htl, noLocalValIdxRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun col fv1 fv2 hn h1 h2 =>
            (rawInterp_gamma_indep k γ1 γ2 ut hnlUt).mpr (htail2 col fv1 fv2 hn h1 h2)
  | .table (.mk es tl ord) => by
    simp only [noLocalValIdx, noLocalValIdxSchema, Bool.and_eq_true] at hnl
    rw [rawInterp_table, rawInterp_table]
    constructor
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hexp, htail⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho; obtain ⟨htl0, hcols0, hcells0⟩ := hord ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        exact (rawInterp_gamma_indep k γ1 γ2 es[cIdx].2
          (noLocalValIdx_mem_keyFields hnl.1 (List.getElem_mem he))).mp (hcells0 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col ft hlk; obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk)).mp
            (hcells rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail; exact htail
        | slush ut =>
          simp only [htl] at htail
          have hnlUt : noLocalValIdx ut = true := by
            have h2 := hnl.2; simp [htl, noLocalValIdxRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_gamma_indep k γ1 γ2 ut hnlUt).mp (htail cIdx hc hn rIdx hr1 hr2 hc1 hc2)
    · rintro ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord2, hexp2, htail2⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
      · intro ho; obtain ⟨htl0, hcols0, hcells2⟩ := hord2 ho
        refine ⟨htl0, hcols0, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
        exact (rawInterp_gamma_indep k γ1 γ2 es[cIdx].2
          (noLocalValIdx_mem_keyFields hnl.1 (List.getElem_mem he))).mpr (hcells2 cIdx hc he rIdx hr1 hr2 hc1 hc2)
      · intro col ft hlk; obtain ⟨cIdx, hc, hce, hcells2⟩ := hexp2 col ft hlk
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
          (rawInterp_gamma_indep k γ1 γ2 ft (noLocalValIdx_lookupKeyFieldSyntax hnl.1 hlk)).mpr
            (hcells2 rIdx hr1 hr2 hc1 hc2)⟩
      · cases htl : tl with
        | closed | rvar _ => simp only [htl] at htail2; exact htail2
        | slush ut =>
          simp only [htl] at htail2
          have hnlUt : noLocalValIdx ut = true := by
            have h2 := hnl.2; simp [htl, noLocalValIdxRowTail] at h2; exact h2
          have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
          exact fun cIdx hc hn rIdx hr1 hr2 hc1 hc2 =>
            (rawInterp_gamma_indep k γ1 γ2 ut hnlUt).mpr (htail2 cIdx hc hn rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_ref, rawInterp_ref]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 elemTy wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ2 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2; simp only [hj, ↓reduceDIte]
      exact rawInterp_gamma_indep j γ1 γ2 elemTy hnl
    exact ⟨fun ⟨l1, l2, e1, e2, hr, ht⟩ => ⟨l1, l2, e1, e2, HasRefInvRaw.congr hCongr hr, ht⟩,
           fun ⟨l1, l2, e1, e2, hr, ht⟩ =>
             ⟨l1, l2, e1, e2, HasRefInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) hr, ht⟩⟩
  | .rawArray elemTy => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_rawArray, rawInterp_rawArray]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j) (u1 u2 : DynExpr),
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 α1 elemTy wj u1 u2 else False) ↔
        (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ2 α1 elemTy wj u1 u2 else False) := by
      intro j hj wj u1 u2; simp only [hj, ↓reduceDIte]
      exact rawInterp_gamma_indep j γ1 γ2 elemTy hnl
    exact ⟨fun ⟨l1, l2, e1, e2, ha, ht⟩ => ⟨l1, l2, e1, e2, HasArrInvRaw.congr hCongr ha, ht⟩,
           fun ⟨l1, l2, e1, e2, ha, ht⟩ =>
             ⟨l1, l2, e1, e2, HasArrInvRaw.congr (fun j hj wj u1 u2 => (hCongr j hj wj u1 u2).symm) ha, ht⟩⟩
  | .data adtId args => by
    simp only [noLocalValIdx] at hnl; rw [rawInterp_data, rawInterp_data]
    have hFieldsIff :
        (match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∀ (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ↔
             (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k'
                 (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                   if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ2 α1 argTy wm u1 u2 else False))
                 [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i])) := by
      cases k with
      | zero => trivial
      | succ k' =>
        intro vdecl vs1 vs2
        have hArgEq : RawEnvEqUpTo k'
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ2 α1 argTy wm u1 u2 else False)) := by
          intro idx m hm wm x1 x2
          by_cases hidx : idx < args.length
          · have hg1 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ2 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ2 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
            simp only [hmlt, ↓reduceDIte]
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_gamma_indep m γ1 γ2 args[idx].2 (noLocalValIdx_getElem_vars hidx hnl)
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
        exact ⟨fun hf1 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mp (hf1 i hf h1 h2),
          fun hf2 i hf h1 h2 =>
            (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl k' [])).mpr (hf2 i hf h1 h2)⟩
    constructor
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2,
        (dataListClause_congr (Δ := Δ) adtId (wBase w).allocBij v1 v2
          (fun t u1 u2 => rawInterp Δ R k ρT ρK ρR γ1 α1 t w u1 u2)
          (fun t u1 u2 => rawInterp Δ R k ρT ρK ρR γ2 α1 t w u1 u2)
          args args rfl (fun _ t1 t2 he1 he2 _ _ => by
            have ht12 : t1 = t2 := by have := he1.symm.trans he2; injection this with hhd _; injection hhd
            subst ht12
            have hnlEl : noLocalValIdx t1 = true := by
              have h0 := hnl; rw [he1] at h0; simp [noLocalValIdxVars] at h0; exact h0
            have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by
              rw [he1]; simp [tyVarsMeasure]; omega
            exact rawInterp_gamma_indep k γ1 γ2 t1 hnlEl)).mp hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mp hfields.1, hfields.2⟩
    · rintro ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
      refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2,
        (dataListClause_congr (Δ := Δ) adtId (wBase w).allocBij v1 v2
          (fun t u1 u2 => rawInterp Δ R k ρT ρK ρR γ1 α1 t w u1 u2)
          (fun t u1 u2 => rawInterp Δ R k ρT ρK ρR γ2 α1 t w u1 u2)
          args args rfl (fun _ t1 t2 he1 he2 _ _ => by
            have ht12 : t1 = t2 := by have := he1.symm.trans he2; injection this with hhd _; injection hhd
            subst ht12
            have hnlEl : noLocalValIdx t1 = true := by
              have h0 := hnl; rw [he1] at h0; simp [noLocalValIdxVars] at h0; exact h0
            have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by
              rw [he1]; simp [tyVarsMeasure]; omega
            exact rawInterp_gamma_indep k γ1 γ2 t1 hnlEl)).mpr hlist, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact ⟨(hFieldsIff vdecl vs1 vs2).mpr hfields.1, hfields.2⟩
  | .refine rId _ vas u => by
    simp only [noLocalValIdx, Bool.and_eq_true] at hnl
    rw [rawInterp_refine, rawInterp_refine]
    have hRefEq : RefineSide1Holds Δ R rId vas γ1 α1 (wBase w).defs1 v1 =
        RefineSide1Holds Δ R rId vas γ2 α1 (wBase w).defs1 v1 := by
      unfold RefineSide1Holds
      rw [resolveRefineValArgs_gamma_indep (wBase w).defs1 γ1 γ2 α1 hnl.1.1]
    rw [hRefEq]
    exact and_congr_left (fun _ => rawInterp_gamma_indep k γ1 γ2 u hnl.2)
  | .union a b => by
    simp only [noLocalValIdx, Bool.and_eq_true] at hnl
    rw [rawInterp_union, rawInterp_union]
    exact or_congr (rawInterp_gamma_indep k γ1 γ2 a hnl.1) (rawInterp_gamma_indep k γ1 γ2 b hnl.2)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_vmap; omega)
    | (apply lex2_le_sub_vmap (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       omega)

def PolRel : EscapePol → Prop → Prop → Prop
  | .cov, P, Q => P → Q
  | .contra, P, Q => Q → P
  | .inv, P, Q => P ↔ Q

theorem PolRel.of_iff {P Q : Prop} (h : P ↔ Q) (pol : EscapePol) : PolRel pol P Q := by
  cases pol
  · exact h.mp
  · exact h.mpr
  · exact h

theorem PolRel.and {pol : EscapePol} {P1 Q1 P2 Q2 : Prop}
    (h1 : PolRel pol P1 Q1) (h2 : PolRel pol P2 Q2) :
    PolRel pol (P1 ∧ P2) (Q1 ∧ Q2) := by
  cases pol
  · exact fun ⟨p1, p2⟩ => ⟨h1 p1, h2 p2⟩
  · exact fun ⟨q1, q2⟩ => ⟨h1 q1, h2 q2⟩
  · exact and_congr h1 h2

theorem PolRel.or {pol : EscapePol} {P1 Q1 P2 Q2 : Prop}
    (h1 : PolRel pol P1 Q1) (h2 : PolRel pol P2 Q2) :
    PolRel pol (P1 ∨ P2) (Q1 ∨ Q2) := by
  cases pol
  · exact fun h => h.imp h1 h2
  · exact fun h => h.imp h1 h2
  · exact or_congr h1 h2

theorem PolRel.forall {α : Sort u} {pol : EscapePol} {P Q : α → Prop}
    (h : ∀ x, PolRel pol (P x) (Q x)) :
    PolRel pol (∀ x, P x) (∀ x, Q x) := by
  cases pol
  · exact fun hp x => h x (hp x)
  · exact fun hq x => h x (hq x)
  · exact ⟨fun hp x => (h x).mp (hp x), fun hq x => (h x).mpr (hq x)⟩

theorem PolRel.exists {α : Sort u} {pol : EscapePol} {P Q : α → Prop}
    (h : ∀ x, PolRel pol (P x) (Q x)) :
    PolRel pol (∃ x, P x) (∃ x, Q x) := by
  cases pol
  · exact fun ⟨x, px⟩ => ⟨x, h x px⟩
  · exact fun ⟨x, qx⟩ => ⟨x, h x qx⟩
  · exact ⟨fun ⟨x, px⟩ => ⟨x, (h x).mp px⟩, fun ⟨x, qx⟩ => ⟨x, (h x).mpr qx⟩⟩

theorem PolRel.imp {pol : EscapePol} {P1 Q1 P2 Q2 : Prop}
    (h1 : PolRel (flipEscapePol pol) P1 Q1) (h2 : PolRel pol P2 Q2) :
    PolRel pol (P1 → P2) (Q1 → Q2) := by
  cases pol
  · exact fun hp hq1 => h2 (hp (h1 hq1))
  · exact fun hq hp1 => h2 (hq (h1 hp1))
  · exact ⟨fun hp hq1 => h2.mp (hp (h1.mpr hq1)), fun hq hp1 => h2.mpr (hq (h1.mp hp1))⟩

mutual
def genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr ck => .singStr ck
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r =>
    .arrow (genValIdxMapList drop remap (d + 1) (flipEscapePol pol) ps)
      (genValIdxMap drop remap (d + 1) pol r)
  | .meth s fn =>
    .meth (genValIdxMap drop remap d (flipEscapePol pol) s)
      (genValIdxMap drop remap d pol fn)
  | .forall_ b => .forall_ (genValIdxMap drop remap d pol b)
  | .forallKey av b => .forallKey av (genValIdxMap drop remap d pol b)
  | .forallRow av b => .forallRow av (genValIdxMap drop remap d pol b)
  | .mu b => .mu b
  | .tuple ts => .tuple (genValIdxMapList drop remap d pol ts)
  | .record fs =>
    if distinctStrings (fs.map Prod.fst) then .record (genValIdxMapFields drop remap d pol fs)
    else .record fs
  | .openRec s =>
    if !s.ordered && !isSlushTail s.tail then .openRec (genValIdxMapSchema drop remap d .inv s)
    else .openRec s
  | .table s => .table (genValIdxMapSchema drop remap d pol s)
  | .row s => .row (genValIdxMapSchema drop remap d pol s)
  | .ref t => .ref (genValIdxMap drop remap d .inv t)
  | .rawArray t => .rawArray (genValIdxMap drop remap d .inv t)
  | .data id args => .data id (genValIdxMapVarList drop remap d pol args)
  | .refine id args vas u =>
    let u' := genValIdxMap drop remap d pol u
    if drop d vas && pol == .cov then u'
    else .refine id (genValIdxMapVarList drop remap d pol args) (vas.map (remap d)) u'
  | .union a b =>
    .union (genValIdxMap drop remap d pol a) (genValIdxMap drop remap d pol b)

def genValIdxMapRowTail (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (genValIdxMap drop remap d pol t)
  | .rvar i => .rvar i

def genValIdxMapSchema (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : Schema → Schema
  | .mk es tl ord =>
    .mk (genValIdxMapKeyFields drop remap d pol es) (genValIdxMapRowTail drop remap d pol tl) ord

def genValIdxMapKeyFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ck, t) :: fs => (ck, genValIdxMap drop remap d pol t) :: genValIdxMapKeyFields drop remap d pol fs

def genValIdxMapList (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List Ty → List Ty
  | [] => []
  | t :: ts => genValIdxMap drop remap d pol t :: genValIdxMapList drop remap d pol ts

def genValIdxMapFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (nm, t) :: fs => (nm, genValIdxMap drop remap d pol t) :: genValIdxMapFields drop remap d pol fs

def genValIdxMapVarList (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs =>
    (v, genValIdxMap drop remap d (combineEscapePol pol v) t) :: genValIdxMapVarList drop remap d pol vs
end

mutual
theorem mapValIdxInTy_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (t : Ty), mapValIdxInTy f d t = genValIdxMap (fun _ _ => false) f d .inv t
  | _, .num | _, .str | _, .singStr _ | _, .bool | _, .nothing | _, .top | _, .bot | _, .tvar _ | _, .mu _ => rfl
  | d, .arrow ps r => by
    simp [mapValIdxInTy, genValIdxMap, flipEscapePol, mapValIdxInTyList_eq_genVal f (d + 1) ps,
      mapValIdxInTy_eq_genVal f (d + 1) r]
  | d, .meth s fn => by
    simp [mapValIdxInTy, genValIdxMap, flipEscapePol, mapValIdxInTy_eq_genVal f d s, mapValIdxInTy_eq_genVal f d fn]
  | d, .forall_ b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d b]
  | d, .forallKey av b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d b]
  | d, .forallRow av b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d b]
  | d, .tuple ts => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTyList_eq_genVal f d ts]
  | d, .record fs => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInFields_eq_genVal f d fs]
  | d, .openRec s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_genVal f d s]
  | d, .table s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_genVal f d s]
  | d, .row s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_genVal f d s]
  | d, .ref t => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d t]
  | d, .rawArray t => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d t]
  | d, .data id args => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInVarList_eq_genVal f d args]
  | d, .refine id args vas u => by
    simp [mapValIdxInTy, genValIdxMap, mapValIdxInVarList_eq_genVal f d args, mapValIdxInTy_eq_genVal f d u]
  | d, .union a b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_genVal f d a, mapValIdxInTy_eq_genVal f d b]

theorem mapValIdxInRowTail_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (tl : RowTail), mapValIdxInRowTail f d tl = genValIdxMapRowTail (fun _ _ => false) f d .inv tl
  | _, .closed | _, .rvar _ => rfl
  | d, .slush t => by simp [mapValIdxInRowTail, genValIdxMapRowTail, mapValIdxInTy_eq_genVal f d t]

theorem mapValIdxInSchema_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (s : Schema), mapValIdxInSchema f d s = genValIdxMapSchema (fun _ _ => false) f d .inv s
  | d, .mk es tl ord => by
    simp [mapValIdxInSchema, genValIdxMapSchema, mapValIdxInKeyFields_eq_genVal f d es, mapValIdxInRowTail_eq_genVal f d tl]

theorem mapValIdxInKeyFields_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (es : List (ColKey × Ty)), mapValIdxInKeyFields f d es = genValIdxMapKeyFields (fun _ _ => false) f d .inv es
  | _, [] => rfl
  | d, (ck, t) :: rest => by
    simp [mapValIdxInKeyFields, genValIdxMapKeyFields, mapValIdxInTy_eq_genVal f d t, mapValIdxInKeyFields_eq_genVal f d rest]

theorem mapValIdxInTyList_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (ts : List Ty), mapValIdxInTyList f d ts = genValIdxMapList (fun _ _ => false) f d .inv ts
  | _, [] => rfl
  | d, t :: ts => by
    simp [mapValIdxInTyList, genValIdxMapList, mapValIdxInTy_eq_genVal f d t, mapValIdxInTyList_eq_genVal f d ts]

theorem mapValIdxInFields_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (fs : List (PString × Ty)), mapValIdxInFields f d fs = genValIdxMapFields (fun _ _ => false) f d .inv fs
  | _, [] => rfl
  | d, (nm, t) :: rest => by
    simp [mapValIdxInFields, genValIdxMapFields, mapValIdxInTy_eq_genVal f d t, mapValIdxInFields_eq_genVal f d rest]

theorem mapValIdxInVarList_eq_genVal (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (vs : List (Variance × Ty)), mapValIdxInVarList f d vs = genValIdxMapVarList (fun _ _ => false) f d .inv vs
  | _, [] => rfl
  | d, (v, t) :: rest => by
    simp [mapValIdxInVarList, genValIdxMapVarList, combineEscapePol, mapValIdxInTy_eq_genVal f d t,
      mapValIdxInVarList_eq_genVal f d rest]
end

def exitDropValFn (k : Nat) : Nat → List ValIndex → Bool :=
  fun _ vas => vas.any (fun | .local i => i < k | _ => false)

def exitRemapValFn (k : Nat) : Nat → ValIndex → ValIndex :=
  fun _ vi =>
    match vi with
    | .local i => if i < k then .unres else .local (i - k)
    | _ => vi

mutual
theorem exitValBindersInTy_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (t : Ty),
      exitValBindersInTy k pol t = genValIdxMap (exitDropValFn k) (exitRemapValFn k) d pol t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .mu _ => rfl
  | d, pol, .arrow ps r => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTyList_eq_genVal k (d + 1) (flipEscapePol pol) ps,
      exitValBindersInTy_eq_genVal k (d + 1) pol r]
  | d, pol, .meth s fn => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d (flipEscapePol pol) s,
      exitValBindersInTy_eq_genVal k d pol fn]
  | d, pol, .forall_ b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d pol b]
  | d, pol, .forallKey av b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d pol b]
  | d, pol, .forallRow av b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d pol b]
  | d, pol, .tuple ts => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTyList_eq_genVal k d pol ts]
  | d, pol, .record fs => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInFields_eq_genVal k d pol fs]
  | d, pol, .openRec s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_genVal k d .inv s]
  | d, pol, .table s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_genVal k d pol s]
  | d, pol, .row s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_genVal k d pol s]
  | d, pol, .ref t => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d .inv t]
  | d, pol, .rawArray t => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d .inv t]
  | d, pol, .data id args => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInVarList_eq_genVal k d pol args]
  | d, pol, .refine id args vas u => by
    have hvas : vas.map (fun | .local i => if i < k then .unres else .local (i - k) | vi => vi) =
        vas.map (exitRemapValFn k d) := List.map_congr_left (fun vi _ => by cases vi <;> rfl)
    change (if ((exitDropValFn k d vas && (pol == .cov)) = true) then exitValBindersInTy k pol u
        else .refine id (exitValBindersInVarList k pol args)
          (vas.map (fun | .local i => if i < k then .unres else .local (i - k) | vi => vi))
          (exitValBindersInTy k pol u)) =
      (if ((exitDropValFn k d vas && (pol == .cov)) = true) then genValIdxMap (exitDropValFn k) (exitRemapValFn k) d pol u
        else .refine id (genValIdxMapVarList (exitDropValFn k) (exitRemapValFn k) d pol args)
          (vas.map (exitRemapValFn k d))
          (genValIdxMap (exitDropValFn k) (exitRemapValFn k) d pol u))
    rw [hvas, exitValBindersInVarList_eq_genVal k d pol args, exitValBindersInTy_eq_genVal k d pol u]
  | d, pol, .union a b => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_genVal k d pol a, exitValBindersInTy_eq_genVal k d pol b]

theorem exitValBindersInRowTail_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (tl : RowTail),
      exitValBindersInRowTail k pol tl = genValIdxMapRowTail (exitDropValFn k) (exitRemapValFn k) d pol tl
  | _, _, .closed | _, _, .rvar _ => rfl
  | d, pol, .slush t => by simp [exitValBindersInRowTail, genValIdxMapRowTail, exitValBindersInTy_eq_genVal k d pol t]

theorem exitValBindersInSchema_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (s : Schema),
      exitValBindersInSchema k pol s = genValIdxMapSchema (exitDropValFn k) (exitRemapValFn k) d pol s
  | d, pol, .mk es tl ord => by
    simp [exitValBindersInSchema, genValIdxMapSchema, exitValBindersInKeyFields_eq_genVal k d pol es,
      exitValBindersInRowTail_eq_genVal k d pol tl]

theorem exitValBindersInKeyFields_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (es : List (ColKey × Ty)),
      exitValBindersInKeyFields k pol es = genValIdxMapKeyFields (exitDropValFn k) (exitRemapValFn k) d pol es
  | _, _, [] => rfl
  | d, pol, (ck, t) :: rest => by
    simp [exitValBindersInKeyFields, genValIdxMapKeyFields, exitValBindersInTy_eq_genVal k d pol t,
      exitValBindersInKeyFields_eq_genVal k d pol rest]

theorem exitValBindersInTyList_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (ts : List Ty),
      exitValBindersInTyList k pol ts = genValIdxMapList (exitDropValFn k) (exitRemapValFn k) d pol ts
  | _, _, [] => rfl
  | d, pol, t :: ts => by
    simp [exitValBindersInTyList, genValIdxMapList, exitValBindersInTy_eq_genVal k d pol t,
      exitValBindersInTyList_eq_genVal k d pol ts]

theorem exitValBindersInFields_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (fs : List (PString × Ty)),
      exitValBindersInFields k pol fs = genValIdxMapFields (exitDropValFn k) (exitRemapValFn k) d pol fs
  | _, _, [] => rfl
  | d, pol, (nm, t) :: rest => by
    simp [exitValBindersInFields, genValIdxMapFields, exitValBindersInTy_eq_genVal k d pol t,
      exitValBindersInFields_eq_genVal k d pol rest]

theorem exitValBindersInVarList_eq_genVal (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (vs : List (Variance × Ty)),
      exitValBindersInVarList k pol vs = genValIdxMapVarList (exitDropValFn k) (exitRemapValFn k) d pol vs
  | _, _, [] => rfl
  | d, pol, (v, t) :: rest => by
    simp [exitValBindersInVarList, genValIdxMapVarList,
      exitValBindersInTy_eq_genVal k d (combineEscapePol pol v) t,
      exitValBindersInVarList_eq_genVal k d pol rest]
end

def substParamDropValFn (actuals : List (Option ValIndex)) : Nat → List ValIndex → Bool :=
  fun td vas => vas.any (fun
    | .param ad p =>
      if ad == td then
        match actuals[p]? with
        | some (some _) => false
        | _ => true
      else false
    | _ => false)

def substParamRemapValFn (actuals : List (Option ValIndex)) : Nat → ValIndex → ValIndex :=
  fun td vi =>
    match vi with
    | .param ad p =>
      if ad < td then .param ad p
      else if ad == td then
        match actuals[p]? with
        | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
        | some (some repl) => repl
        | _ => .unres
      else .param (ad - 1) p
    | _ => vi

mutual
theorem substArrowParamsInTy_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (t : Ty),
      substArrowParamsInTy actuals td pol t =
        genValIdxMap (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .mu _ => rfl
  | td, pol, .arrow ps r => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTyList_eq_genVal actuals (td + 1) (flipEscapePol pol) ps,
      substArrowParamsInTy_eq_genVal actuals (td + 1) pol r]
  | td, pol, .meth s fn => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTy_eq_genVal actuals td (flipEscapePol pol) s,
      substArrowParamsInTy_eq_genVal actuals td pol fn]
  | td, pol, .forall_ b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_genVal actuals td pol b]
  | td, pol, .forallKey av b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_genVal actuals td pol b]
  | td, pol, .forallRow av b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_genVal actuals td pol b]
  | td, pol, .tuple ts => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTyList_eq_genVal actuals td pol ts]
  | td, pol, .record fs => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInFields_eq_genVal actuals td pol fs]
  | td, pol, .openRec s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_genVal actuals td .inv s]
  | td, pol, .table s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_genVal actuals td pol s]
  | td, pol, .row s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_genVal actuals td pol s]
  | td, pol, .ref t => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_genVal actuals td .inv t]
  | td, pol, .rawArray t => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_genVal actuals td .inv t]
  | td, pol, .data id args => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInVarList_eq_genVal actuals td pol args]
  | td, pol, .refine id args vas u => by
    have hvas : vas.map (fun
          | .param ad p =>
            if ad < td then .param ad p
            else if ad == td then
              match actuals[p]? with
              | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
              | some (some repl) => repl
              | _ => .unres
            else .param (ad - 1) p
          | vi => vi) = vas.map (substParamRemapValFn actuals td) :=
      List.map_congr_left (fun vi _ => by cases vi <;> rfl)
    change (if ((substParamDropValFn actuals td vas && (pol == .cov)) = true) then substArrowParamsInTy actuals td pol u
        else .refine id (substArrowParamsInVarList actuals td pol args)
          (vas.map (fun
            | .param ad p =>
              if ad < td then .param ad p
              else if ad == td then
                match actuals[p]? with
                | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
                | some (some repl) => repl
                | _ => .unres
              else .param (ad - 1) p
            | vi => vi))
          (substArrowParamsInTy actuals td pol u)) =
      (if ((substParamDropValFn actuals td vas && (pol == .cov)) = true) then
          genValIdxMap (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol u
        else .refine id (genValIdxMapVarList (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol args)
          (vas.map (substParamRemapValFn actuals td))
          (genValIdxMap (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol u))
    rw [hvas, substArrowParamsInVarList_eq_genVal actuals td pol args, substArrowParamsInTy_eq_genVal actuals td pol u]
  | td, pol, .union a b => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTy_eq_genVal actuals td pol a, substArrowParamsInTy_eq_genVal actuals td pol b]

theorem substArrowParamsInRowTail_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (tl : RowTail),
      substArrowParamsInRowTail actuals td pol tl =
        genValIdxMapRowTail (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol tl
  | _, _, .closed | _, _, .rvar _ => rfl
  | td, pol, .slush t => by simp [substArrowParamsInRowTail, genValIdxMapRowTail, substArrowParamsInTy_eq_genVal actuals td pol t]

theorem substArrowParamsInSchema_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (s : Schema),
      substArrowParamsInSchema actuals td pol s =
        genValIdxMapSchema (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol s
  | td, pol, .mk es tl ord => by
    simp [substArrowParamsInSchema, genValIdxMapSchema,
      substArrowParamsInKeyFields_eq_genVal actuals td pol es,
      substArrowParamsInRowTail_eq_genVal actuals td pol tl]

theorem substArrowParamsInKeyFields_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (es : List (ColKey × Ty)),
      substArrowParamsInKeyFields actuals td pol es =
        genValIdxMapKeyFields (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol es
  | _, _, [] => rfl
  | td, pol, (ck, t) :: rest => by
    simp [substArrowParamsInKeyFields, genValIdxMapKeyFields,
      substArrowParamsInTy_eq_genVal actuals td pol t,
      substArrowParamsInKeyFields_eq_genVal actuals td pol rest]

theorem substArrowParamsInTyList_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (ts : List Ty),
      substArrowParamsInTyList actuals td pol ts =
        genValIdxMapList (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol ts
  | _, _, [] => rfl
  | td, pol, t :: ts => by
    simp [substArrowParamsInTyList, genValIdxMapList,
      substArrowParamsInTy_eq_genVal actuals td pol t,
      substArrowParamsInTyList_eq_genVal actuals td pol ts]

theorem substArrowParamsInFields_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (fs : List (PString × Ty)),
      substArrowParamsInFields actuals td pol fs =
        genValIdxMapFields (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol fs
  | _, _, [] => rfl
  | td, pol, (nm, t) :: rest => by
    simp [substArrowParamsInFields, genValIdxMapFields,
      substArrowParamsInTy_eq_genVal actuals td pol t,
      substArrowParamsInFields_eq_genVal actuals td pol rest]

theorem substArrowParamsInVarList_eq_genVal (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (vs : List (Variance × Ty)),
      substArrowParamsInVarList actuals td pol vs =
        genValIdxMapVarList (substParamDropValFn actuals) (substParamRemapValFn actuals) td pol vs
  | _, _, [] => rfl
  | td, pol, (v, t) :: rest => by
    simp [substArrowParamsInVarList, genValIdxMapVarList,
      substArrowParamsInTy_eq_genVal actuals td (combineEscapePol pol v) t,
      substArrowParamsInVarList_eq_genVal actuals td pol rest]
end

mutual
def wfValMapTy (Δ : Adts) (optM : Option Nat) (d : Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfValMapList Δ optM (d + 1) ps && wfValMapTy Δ optM (d + 1) r
  | .meth s fn => wfValMapTy Δ optM d s && wfValMapTy Δ optM d fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => wfValMapTy Δ optM d b
  | .mu b => wfDataArities Δ b && noOrderedRvar b && noLocalValIdx b && noFreeArrowParam 0 b
  | .tuple ts => wfValMapList Δ optM d ts
  | .record fs => distinctStrings (fs.map Prod.fst) && wfValMapFields Δ optM d fs
  | .openRec s => !s.ordered && !isSlushTail s.tail && wfValMapSchema Δ optM d s
  | .table s | .row s => wfValMapSchema Δ optM d s
  | .ref t | .rawArray t => wfValMapTy Δ optM d t
  | .data id args =>
    (match Δ[id]? with
     | some adt => args.map Prod.fst == adt.variances
     | none => false) &&
    wfValMapVars Δ optM d args
  | .refine _ args vas u =>
    (match optM with
     | none => true
     | some m => vas.all (fun | .param ad p => if ad == d then decide (p < m) else true | _ => true)) &&
    wfValMapVars Δ optM d args &&
    wfValMapTy Δ optM d u
  | .union a b => wfValMapTy Δ optM d a && wfValMapTy Δ optM d b

def wfValMapRowTail (Δ : Adts) (optM : Option Nat) (d : Nat) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfValMapTy Δ optM d t

def wfValMapSchema (Δ : Adts) (optM : Option Nat) (d : Nat) : Schema → Bool
  | .mk es tl _ => wfValMapKeyFields Δ optM d es && wfValMapRowTail Δ optM d tl

def wfValMapKeyFields (Δ : Adts) (optM : Option Nat) (d : Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfValMapTy Δ optM d t && wfValMapKeyFields Δ optM d rest

def wfValMapList (Δ : Adts) (optM : Option Nat) (d : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => wfValMapTy Δ optM d t && wfValMapList Δ optM d ts

def wfValMapFields (Δ : Adts) (optM : Option Nat) (d : Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfValMapTy Δ optM d t && wfValMapFields Δ optM d rest

def wfValMapVars (Δ : Adts) (optM : Option Nat) (d : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfValMapTy Δ optM d t && wfValMapVars Δ optM d rest
end

mutual
theorem wfTy_wfValMapTy_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true →
      WfRefineTy R D vd ar au t = true →
      wfValMapTy Δ none d t = true
  | _, _, _, _, _, _, _, .num, _, _ | _, _, _, _, _, _, _, .str, _, _
  | _, _, _, _, _, _, _, .singStr _, _, _ | _, _, _, _, _, _, _, .bool, _, _
  | _, _, _, _, _, _, _, .nothing, _, _ | _, _, _, _, _, _, _, .top, _, _
  | _, _, _, _, _, _, _, .bot, _, _ | _, _, _, _, _, _, _, .tvar _, _, _ => rfl
  | _, _, _, _, _, _, d, .arrow ps r, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, wfTyList_wfValMapList_none (d + 1) (ts := ps) hw.1 hr.1,
      wfTy_wfValMapTy_none (d + 1) (t := r) hw.2 hr.2]
  | _, _, _, _, _, _, d, .meth s fn, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, wfTy_wfValMapTy_none d (t := s) hw.1.1 hr.1,
      wfTy_wfValMapTy_none d (t := fn) hw.1.2 hr.2]
  | _, _, _, _, _, _, d, .forall_ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_none d (t := b) hw hr
  | _, _, _, _, _, _, d, .forallKey _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_none d (t := b) hw.2 hr
  | _, _, _, _, _, _, d, .forallRow _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_none d (t := b) hw.2 hr
  | _, _, _, _, _, _, _, .mu b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    have hnf : noFreeArrowParam 0 b = true := wfRefineTy_noFreeArrowParam (ar := []) b hr
    simp [wfValMapTy, wfTy_wfDataArities (t := b) hw.1, wfTy_noOrderedRvar hw.1,
      wfRefineTy_zero_noLocalValIdx (t := b) hr, hnf]
  | _, _, _, _, _, _, d, .tuple ts, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTyList_wfValMapList_none d (ts := ts) hw hr
  | _, _, _, _, _, _, d, .record fs, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, hw.1, wfTyFields_wfValMapFields_none d (fs := fs) hw.2 hr]
  | _, _, _, _, _, _, d, .openRec s, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, hw.1.2, hw.2, wfSchema_wfValMapSchema_none d (s := s) hw.1.1 hr]
  | _, _, _, _, _, _, d, .table s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfSchema_wfValMapSchema_none d (s := s) hw hr
  | _, _, _, _, _, _, d, .row s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfSchema_wfValMapSchema_none d (s := s) hw.1 hr
  | _, _, _, _, _, _, d, .ref t, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_none d (t := t) hw.1 hr
  | _, _, _, _, _, _, d, .rawArray t, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_none d (t := t) hw.1 hr
  | _, _, _, _, _, _, d, .data _ args, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw; simp [WfRefineTy] at hr
    simp only [wfValMapTy, Bool.and_eq_true]
    exact ⟨hw.1, wfTyVars_wfValMapVars_none d (vs := args) hw.2 hr⟩
  | _, _, _, _, _, _, d, .refine _ args _ u, hw, hr => by
    simp [WfTy] at hw; simp only [WfRefineTy, Bool.and_eq_true] at hr
    simp [wfValMapTy, wfTyVars_wfValMapVars_none d (vs := args) hw.1 hr.1.2,
      wfTy_wfValMapTy_none d (t := u) hw.2 hr.2]
  | _, _, _, _, _, _, d, .union a b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, wfTy_wfValMapTy_none d (t := a) hw.1 hr.1,
      wfTy_wfValMapTy_none d (t := b) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ t _ _ => sizeOf t

theorem wfSchema_wfValMapSchema_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true →
      WfRefineSchema R D vd ar au s = true →
      wfValMapSchema Δ none d s = true
  | _, _, _, _, _, _, d, .mk es tl _, hw, hr => by
    simp only [WfRefineSchema, Bool.and_eq_true] at hr
    cases tl with
    | closed | rvar _ =>
      simp only [WfSchema, Bool.and_eq_true] at hw
      simp [wfValMapSchema, wfValMapRowTail, wfKeyFields_wfValMapKeyFields_none d (es := es) hw.1.2 hr.1]
    | slush ut =>
      simp only [WfSchema, Bool.and_eq_true] at hw
      simp [wfValMapSchema, wfValMapRowTail, wfKeyFields_wfValMapKeyFields_none d (es := es) hw.1.2 hr.1,
        wfTy_wfValMapTy_none d (t := ut) hw.2.1.2 hr.2]
termination_by _ _ _ _ _ _ _ s _ _ => sizeOf s

theorem wfKeyFields_wfValMapKeyFields_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true →
      WfRefineKeyFields R D vd ar au es = true →
      wfValMapKeyFields Δ none d es = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, d, (_, t) :: rest, hw, hr => by
    simp [WfKeyFields] at hw; simp [WfRefineKeyFields] at hr
    simp [wfValMapKeyFields, wfTy_wfValMapTy_none d (t := t) hw.1.2 hr.1,
      wfKeyFields_wfValMapKeyFields_none d (es := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ es _ _ => sizeOf es

theorem wfTyList_wfValMapList_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true →
      WfRefineTyList R D vd ar au ts = true →
      wfValMapList Δ none d ts = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, d, t :: ts, hw, hr => by
    simp [WfTyList] at hw; simp [WfRefineTyList] at hr
    simp [wfValMapList, wfTy_wfValMapTy_none d (t := t) hw.1 hr.1,
      wfTyList_wfValMapList_none d (ts := ts) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ ts _ _ => sizeOf ts

theorem wfTyFields_wfValMapFields_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true →
      WfRefineTyFields R D vd ar au fs = true →
      wfValMapFields Δ none d fs = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, d, (_, t) :: rest, hw, hr => by
    simp [WfTyFields] at hw; simp [WfRefineTyFields] at hr
    simp [wfValMapFields, wfTy_wfValMapTy_none d (t := t) hw.1 hr.1,
      wfTyFields_wfValMapFields_none d (fs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ fs _ _ => sizeOf fs

theorem wfTyVars_wfValMapVars_none {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool}
      (d : Nat) {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true →
      WfRefineTyVars R D vd ar au vs = true →
      wfValMapVars Δ none d vs = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, d, (_, t) :: rest, hw, hr => by
    simp [WfTyVars] at hw; simp [WfRefineTyVars] at hr
    simp [wfValMapVars, wfTy_wfValMapTy_none d (t := t) hw.1 hr.1,
      wfTyVars_wfValMapVars_none d (vs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ vs _ _ => sizeOf vs
end

mutual
theorem wfTy_wfValMapTy_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true →
      WfRefineTy R D vd (ar_pre ++ m :: ar_rest) au t = true →
      wfValMapTy Δ (some m) ar_pre.length t = true
  | _, _, _, _, _, _, _, .num, _, _ | _, _, _, _, _, _, _, .str, _, _
  | _, _, _, _, _, _, _, .singStr _, _, _ | _, _, _, _, _, _, _, .bool, _, _
  | _, _, _, _, _, _, _, .nothing, _, _ | _, _, _, _, _, _, _, .top, _, _
  | _, _, _, _, _, _, _, .bot, _, _ | _, _, _, _, _, _, _, .tvar _, _, _ => rfl
  | _, _, _, _, ar_pre, ar_rest, _, .arrow ps r, hw, hr => by
    simp [WfTy] at hw; simp only [WfRefineTy, Bool.and_eq_true] at hr
    have hps := wfTyList_wfValMapList_some (ar_pre := ps.length :: ar_pre) (ar_rest := ar_rest) (ts := ps) hw.1 hr.1
    have hrr := wfTy_wfValMapTy_some (ar_pre := ps.length :: ar_pre) (ar_rest := ar_rest) (t := r) hw.2 hr.2
    simp only [List.length_cons] at hps hrr
    simp [wfValMapTy, hps, hrr]
  | _, _, _, _, _, _, _, .meth s fn, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, wfTy_wfValMapTy_some (t := s) hw.1.1 hr.1,
      wfTy_wfValMapTy_some (t := fn) hw.1.2 hr.2]
  | _, _, _, _, _, _, _, .forall_ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_some (t := b) hw hr
  | _, _, _, _, _, _, _, .forallKey _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_some (t := b) hw.2 hr
  | _, _, _, _, _, _, _, .forallRow _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_some (t := b) hw.2 hr
  | _, _, _, _, _, _, _, .mu b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    have hnf : noFreeArrowParam 0 b = true := wfRefineTy_noFreeArrowParam (ar := []) b hr
    simp [wfValMapTy, wfTy_wfDataArities (t := b) hw.1, wfTy_noOrderedRvar hw.1,
      wfRefineTy_zero_noLocalValIdx (t := b) hr, hnf]
  | _, _, _, _, _, _, _, .tuple ts, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTyList_wfValMapList_some (ts := ts) hw hr
  | _, _, _, _, _, _, _, .record fs, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, hw.1, wfTyFields_wfValMapFields_some (fs := fs) hw.2 hr]
  | _, _, _, _, _, _, _, .openRec s, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, hw.1.2, hw.2, wfSchema_wfValMapSchema_some (s := s) hw.1.1 hr]
  | _, _, _, _, _, _, _, .table s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfSchema_wfValMapSchema_some (s := s) hw hr
  | _, _, _, _, _, _, _, .row s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfSchema_wfValMapSchema_some (s := s) hw.1 hr
  | _, _, _, _, _, _, _, .ref t, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_some (t := t) hw.1 hr
  | _, _, _, _, _, _, _, .rawArray t, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr; exact wfTy_wfValMapTy_some (t := t) hw.1 hr
  | _, _, _, _, _, _, _, .data _ args, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw; simp [WfRefineTy] at hr
    simp only [wfValMapTy, Bool.and_eq_true]
    exact ⟨hw.1, wfTyVars_wfValMapVars_some (vs := args) hw.2 hr⟩
  | _, _, _, _, ar_pre, _, _, .refine rId args vas u, hw, hr => by
    simp [WfTy] at hw; simp only [WfRefineTy, Bool.and_eq_true] at hr
    cases hrd : R[rId]? with
    | none => simp [hrd] at hr
    | some rd =>
      have h0 := hr.1.1
      simp only [hrd, Bool.and_eq_true] at h0
      have hvas : vas.all (fun | .param ad p => if ad == ar_pre.length then decide (p < m) else true | _ => true) = true := by
        rw [List.all_eq_true]
        intro vi hvi
        have hwvi := List.all_eq_true.mp h0.1.2 vi hvi
        cases vi with
        | param ad p =>
          by_cases had : (ad == ar_pre.length) = true
          · have hadeq : ad = ar_pre.length := LawfulBEq.eq_of_beq had
            subst hadeq
            dsimp only [WfRefineValIndex] at hwvi
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hwvi
            simp [hwvi]
          · simp [had]
        | _ => rfl
      simp only [wfValMapTy, Bool.and_eq_true]
      exact ⟨⟨hvas, wfTyVars_wfValMapVars_some (vs := args) hw.1 hr.1.2⟩,
        wfTy_wfValMapTy_some (t := u) hw.2 hr.2⟩
  | _, _, _, _, _, _, _, .union a b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfValMapTy, wfTy_wfValMapTy_some (t := a) hw.1 hr.1,
      wfTy_wfValMapTy_some (t := b) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ t _ _ => sizeOf t

theorem wfSchema_wfValMapSchema_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true →
      WfRefineSchema R D vd (ar_pre ++ m :: ar_rest) au s = true →
      wfValMapSchema Δ (some m) ar_pre.length s = true
  | _, _, _, _, _, _, _, .mk es tl _, hw, hr => by
    simp only [WfRefineSchema, Bool.and_eq_true] at hr
    cases tl with
    | closed | rvar _ =>
      simp only [WfSchema, Bool.and_eq_true] at hw
      simp [wfValMapSchema, wfValMapRowTail, wfKeyFields_wfValMapKeyFields_some (es := es) hw.1.2 hr.1]
    | slush ut =>
      simp only [WfSchema, Bool.and_eq_true] at hw
      simp [wfValMapSchema, wfValMapRowTail, wfKeyFields_wfValMapKeyFields_some (es := es) hw.1.2 hr.1,
        wfTy_wfValMapTy_some (t := ut) hw.2.1.2 hr.2]
termination_by _ _ _ _ _ _ _ s _ _ => sizeOf s

theorem wfKeyFields_wfValMapKeyFields_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool}
      {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true →
      WfRefineKeyFields R D vd (ar_pre ++ m :: ar_rest) au es = true →
      wfValMapKeyFields Δ (some m) ar_pre.length es = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfKeyFields] at hw; simp [WfRefineKeyFields] at hr
    simp [wfValMapKeyFields, wfTy_wfValMapTy_some (t := t) hw.1.2 hr.1,
      wfKeyFields_wfValMapKeyFields_some (es := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ es _ _ => sizeOf es

theorem wfTyList_wfValMapList_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool}
      {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true →
      WfRefineTyList R D vd (ar_pre ++ m :: ar_rest) au ts = true →
      wfValMapList Δ (some m) ar_pre.length ts = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, _, t :: ts, hw, hr => by
    simp [WfTyList] at hw; simp [WfRefineTyList] at hr
    simp [wfValMapList, wfTy_wfValMapTy_some (t := t) hw.1 hr.1,
      wfTyList_wfValMapList_some (ts := ts) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ ts _ _ => sizeOf ts

theorem wfTyFields_wfValMapFields_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool}
      {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true →
      WfRefineTyFields R D vd (ar_pre ++ m :: ar_rest) au fs = true →
      wfValMapFields Δ (some m) ar_pre.length fs = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyFields] at hw; simp [WfRefineTyFields] at hr
    simp [wfValMapFields, wfTy_wfValMapTy_some (t := t) hw.1 hr.1,
      wfTyFields_wfValMapFields_some (fs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ fs _ _ => sizeOf fs

theorem wfTyVars_wfValMapVars_some {Δ : Adts} {R : Refines} {D : Defs} {m : Nat} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar_pre ar_rest : List Nat} {au : Bool}
      {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true →
      WfRefineTyVars R D vd (ar_pre ++ m :: ar_rest) au vs = true →
      wfValMapVars Δ (some m) ar_pre.length vs = true
  | _, _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyVars] at hw; simp [WfRefineTyVars] at hr
    simp [wfValMapVars, wfTy_wfValMapTy_some (t := t) hw.1 hr.1,
      wfTyVars_wfValMapVars_some (vs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ _ vs _ _ => sizeOf vs
end

private theorem genValIdxMapList_length (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (ts : List Ty), (genValIdxMapList drop remap d pol ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (genValIdxMapList_length drop remap d pol rest)

private theorem genValIdxMapList_getElem (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (ts : List Ty) (i : Nat) (hi : i < ts.length) (hi' : i < (genValIdxMapList drop remap d pol ts).length),
      (genValIdxMapList drop remap d pol ts)[i] = genValIdxMap drop remap d pol ts[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, hi, hi' =>
    genValIdxMapList_getElem drop remap d pol rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem lookupField_genValIdxMapFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (fs : List (PString × Ty)) (col : PString),
      lookupField (genValIdxMapFields drop remap d pol fs) col =
        (lookupField fs col).map (genValIdxMap drop remap d pol)
  | [], _ => rfl
  | (k, _) :: rest, col => by
    dsimp only [genValIdxMapFields, lookupField]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupField_genValIdxMapFields drop remap d pol rest col]

private theorem lookupKeyFieldSyntax_genValIdxMapKeyFields (ρK : List PString)
    (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)) (col : PString),
      lookupKeyFieldSyntax ρK (genValIdxMapKeyFields drop remap d pol es) col =
        (lookupKeyFieldSyntax ρK es col).map (genValIdxMap drop remap d pol)
  | [], _ => rfl
  | (ck, _) :: rest, col => by
    dsimp only [genValIdxMapKeyFields, lookupKeyFieldSyntax]
    by_cases heq : (evalColKey ρK ck == col) = true
    · simp [heq]
    · simp [heq, lookupKeyFieldSyntax_genValIdxMapKeyFields ρK drop remap d pol rest col]

private theorem genValIdxMapKeyFields_length (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)), (genValIdxMapKeyFields drop remap d pol es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (genValIdxMapKeyFields_length drop remap d pol rest)

private theorem genValIdxMapKeyFields_getElem (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)) (i : Nat) (hi : i < es.length)
      (hi' : i < (genValIdxMapKeyFields drop remap d pol es).length),
      (genValIdxMapKeyFields drop remap d pol es)[i] = (es[i].1, genValIdxMap drop remap d pol es[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    genValIdxMapKeyFields_getElem drop remap d pol rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem genValIdxMapKeyFields_map_eval (ρK : List PString)
    (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)),
      (genValIdxMapKeyFields drop remap d pol es).map (fun (ck, _) => evalColKey ρK ck) =
        es.map (fun (ck, _) => evalColKey ρK ck)
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (genValIdxMapKeyFields_map_eval ρK drop remap d pol rest)

private theorem genValIdxMapVarList_length (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (vs : List (Variance × Ty)), (genValIdxMapVarList drop remap d pol vs).length = vs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (genValIdxMapVarList_length drop remap d pol rest)

private theorem genValIdxMapVarList_getElem (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (vs : List (Variance × Ty)) (i : Nat) (hi : i < vs.length)
      (hi' : i < (genValIdxMapVarList drop remap d pol vs).length),
      (genValIdxMapVarList drop remap d pol vs)[i] =
        (vs[i].1, genValIdxMap drop remap d (combineEscapePol pol vs[i].1) vs[i].2)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, hi, hi' =>
    genValIdxMapVarList_getElem drop remap d pol rest i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem wfValMap_getElem_list {Δ : Adts} {optM : Option Nat} {d : Nat} :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      wfValMapList Δ optM d ts = true → wfValMapTy Δ optM d ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [wfValMapList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [wfValMapList] at h
    exact wfValMap_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem wfValMap_lookupField {Δ : Adts} {optM : Option Nat} {d : Nat} :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      wfValMapFields Δ optM d fs = true → lookupField fs col = some ft → wfValMapTy Δ optM d ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, _) :: rest, col, _, h, hlk => by
    simp [wfValMapFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact wfValMap_lookupField h.2 hlk

private theorem wfValMap_mem_keyFields {Δ : Adts} {optM : Option Nat} {d : Nat} {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      wfValMapKeyFields Δ optM d es = true → (ck, ft) ∈ es → wfValMapTy Δ optM d ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [wfValMapKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact wfValMap_mem_keyFields h.2 hrest

private theorem wfValMap_lookupKeyFieldSyntax {Δ : Adts} {optM : Option Nat} {d : Nat} {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : wfValMapKeyFields Δ optM d es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    wfValMapTy Δ optM d ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact wfValMap_mem_keyFields hes hm

private theorem wfValMap_getElem_vars {Δ : Adts} {optM : Option Nat} {d : Nat} :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      wfValMapVars Δ optM d vs = true → wfValMapTy Δ optM d vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [wfValMapVars] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [wfValMapVars] at h
    exact wfValMap_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

private theorem noInvUnres_getElem_list {inInv : Bool} :
    ∀ {ts : List Ty} {i : Nat} (hi : i < ts.length),
      noInvUnresTyList inInv ts = true → noInvUnresTy inInv ts[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noInvUnresTyList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noInvUnresTyList] at h
    exact noInvUnres_getElem_list (Nat.lt_of_succ_lt_succ hi) h.2

private theorem noInvUnres_lookupField {inInv : Bool} :
    ∀ {fs : List (PString × Ty)} {col : PString} {ft : Ty},
      noInvUnresFields inInv fs = true → lookupField fs col = some ft → noInvUnresTy inInv ft = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, _) :: rest, col, _, h, hlk => by
    simp [noInvUnresFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == col) = true
    · simp [heq] at hlk; subst hlk; exact h.1
    · simp [heq] at hlk; exact noInvUnres_lookupField h.2 hlk

private theorem noInvUnres_mem_keyFields {inInv : Bool} {ck : ColKey} {ft : Ty} :
    ∀ {es : List (ColKey × Ty)},
      noInvUnresKeyFields inInv es = true → (ck, ft) ∈ es → noInvUnresTy inInv ft = true
  | [], _, hm => by cases hm
  | (_, _) :: rest, h, hm => by
    simp [noInvUnresKeyFields] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h.1
    · exact noInvUnres_mem_keyFields h.2 hrest

private theorem noInvUnres_lookupKeyFieldSyntax {inInv : Bool} {ρK : List PString}
    {es : List (ColKey × Ty)} {col : PString} {ft : Ty}
    (hes : noInvUnresKeyFields inInv es = true)
    (hlk : lookupKeyFieldSyntax ρK es col = some ft) :
    noInvUnresTy inInv ft = true := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem hlk
  exact noInvUnres_mem_keyFields hes hm

private theorem noInvUnres_getElem_vars {inInv : Bool} :
    ∀ {vs : List (Variance × Ty)} {i : Nat} (hi : i < vs.length),
      noInvUnresVarList inInv vs = true → noInvUnresTy (inInv || vs[i].1 == .inv) vs[i].2 = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by simp [noInvUnresVarList] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [noInvUnresVarList] at h
    exact noInvUnres_getElem_vars (Nat.lt_of_succ_lt_succ hi) h.2

mutual
private theorem noInvUnresTy_mono_false :
    ∀ {t : Ty}, noInvUnresTy true t = true → noInvUnresTy false t = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .top, _ | .bot, _ | .tvar _, _ => rfl
  | .mu _, hm => hm
  | .openRec _, hm => hm
  | .ref _, hm | .rawArray _, hm => hm
  | .arrow ps r, hm => by
    simp [noInvUnresTy] at hm ⊢
    exact ⟨noInvUnresTyList_mono_false (ts := ps) hm.1, noInvUnresTy_mono_false (t := r) hm.2⟩
  | .meth s fn, hm => by
    simp [noInvUnresTy] at hm ⊢
    exact ⟨noInvUnresTy_mono_false (t := s) hm.1, noInvUnresTy_mono_false (t := fn) hm.2⟩
  | .forall_ b, hm | .forallKey _ b, hm | .forallRow _ b, hm => by
    simp [noInvUnresTy] at hm ⊢; exact noInvUnresTy_mono_false (t := b) hm
  | .tuple ts, hm => noInvUnresTyList_mono_false (ts := ts) hm
  | .record fs, hm => noInvUnresFields_mono_false (fs := fs) hm
  | .table s, hm | .row s, hm => noInvUnresSchema_mono_false (s := s) hm
  | .data _ args, hm => noInvUnresVarList_mono_false (vs := args) hm
  | .refine _ args _ u, hm => by
    simp [noInvUnresTy] at hm ⊢
    exact ⟨noInvUnresVarList_mono_false (vs := args) hm.1.2, noInvUnresTy_mono_false (t := u) hm.2⟩
  | .union a b, hm => by
    simp [noInvUnresTy] at hm ⊢
    exact ⟨noInvUnresTy_mono_false (t := a) hm.1, noInvUnresTy_mono_false (t := b) hm.2⟩
termination_by t _ => sizeOf t

private theorem noInvUnresRowTail_mono_false :
    ∀ {tl : RowTail}, noInvUnresRowTail true tl = true → noInvUnresRowTail false tl = true
  | .closed, _ | .rvar _, _ => rfl
  | .slush t, hm => noInvUnresTy_mono_false (t := t) hm
termination_by tl _ => sizeOf tl

private theorem noInvUnresSchema_mono_false :
    ∀ {s : Schema}, noInvUnresSchema true s = true → noInvUnresSchema false s = true
  | .mk es tl _, hm => by
    simp [noInvUnresSchema] at hm ⊢
    exact ⟨noInvUnresKeyFields_mono_false (es := es) hm.1, noInvUnresRowTail_mono_false (tl := tl) hm.2⟩
termination_by s _ => sizeOf s

private theorem noInvUnresKeyFields_mono_false :
    ∀ {es : List (ColKey × Ty)}, noInvUnresKeyFields true es = true → noInvUnresKeyFields false es = true
  | [], _ => rfl
  | (_, t) :: rest, hm => by
    simp [noInvUnresKeyFields] at hm ⊢
    exact ⟨noInvUnresTy_mono_false (t := t) hm.1, noInvUnresKeyFields_mono_false (es := rest) hm.2⟩
termination_by es _ => sizeOf es

private theorem noInvUnresTyList_mono_false :
    ∀ {ts : List Ty}, noInvUnresTyList true ts = true → noInvUnresTyList false ts = true
  | [], _ => rfl
  | t :: rest, hm => by
    simp [noInvUnresTyList] at hm ⊢
    exact ⟨noInvUnresTy_mono_false (t := t) hm.1, noInvUnresTyList_mono_false (ts := rest) hm.2⟩
termination_by ts _ => sizeOf ts

private theorem noInvUnresFields_mono_false :
    ∀ {fs : List (PString × Ty)}, noInvUnresFields true fs = true → noInvUnresFields false fs = true
  | [], _ => rfl
  | (_, t) :: rest, hm => by
    simp [noInvUnresFields] at hm ⊢
    exact ⟨noInvUnresTy_mono_false (t := t) hm.1, noInvUnresFields_mono_false (fs := rest) hm.2⟩
termination_by fs _ => sizeOf fs

private theorem noInvUnresVarList_mono_false :
    ∀ {vs : List (Variance × Ty)}, noInvUnresVarList true vs = true → noInvUnresVarList false vs = true
  | [], _ => rfl
  | (v, t) :: rest, hm => by
    simp [noInvUnresVarList] at hm ⊢
    refine ⟨?_, noInvUnresVarList_mono_false (vs := rest) hm.2⟩
    cases v == .inv
    · exact noInvUnresTy_mono_false (t := t) hm.1
    · exact hm.1
termination_by vs _ => sizeOf vs
end

private theorem noInvUnresTy_flip (pol : EscapePol) (t : Ty) :
    noInvUnresTy (flipEscapePol pol == .inv) t = noInvUnresTy (pol == .inv) t := by
  cases pol <;> rfl

private theorem noInvUnresTy_combine {pol : EscapePol} {v : Variance} {t : Ty}
    (h : noInvUnresTy ((pol == .inv) || (v == .inv)) t = true) :
    noInvUnresTy (combineEscapePol pol v == .inv) t = true := by
  cases pol <;> cases v <;> first | exact h | exact noInvUnresTy_mono_false h

def OptMBound (optM : Option Nat) (d : Nat) (vi : ValIndex) : Prop :=
  match optM with
  | none => True
  | some m => ∀ p, vi = .param d p → p < m

def ValMapSpec (optM : Option Nat) (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (γ1' : List DynExpr) (α1' : List (List DynExpr))
    (defs1_bound : DynDefs) : Prop :=
  (∀ (defs1 : DynDefs), defs1_bound <+: defs1 →
    ∀ (α_pre : List (List DynExpr)) (vi : ValIndex),
      OptMBound optM α_pre.length vi →
      (∀ e, resolveRefineValIndex defs1 γ1' (α_pre ++ α1') (remap α_pre.length vi) = some e →
            resolveRefineValIndex defs1 γ1 (α_pre ++ α1) vi = some e) ∧
      (remap α_pre.length vi ≠ .unres →
        ∀ e, resolveRefineValIndex defs1 γ1 (α_pre ++ α1) vi = some e →
             resolveRefineValIndex defs1 γ1' (α_pre ++ α1') (remap α_pre.length vi) = some e)) ∧
  (∀ (d : Nat) (vas : List ValIndex),
    drop d vas = false →
    ∀ vi ∈ vas, vi ≠ .unres →
      OptMBound optM d vi →
      remap d vi ≠ .unres)

theorem ValMapSpec.mono_defs {optM : Option Nat} {drop : Nat → List ValIndex → Bool}
    {remap : Nat → ValIndex → ValIndex}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {γ1' : List DynExpr} {α1' : List (List DynExpr)}
    {d0 d1 : DynDefs} (hpre : d0 <+: d1)
    (h : ValMapSpec optM drop remap γ1 α1 γ1' α1' d0) :
    ValMapSpec optM drop remap γ1 α1 γ1' α1' d1 :=
  ⟨fun defs1 hp => h.1 defs1 (hpre.trans hp), h.2⟩

private theorem resolveRefineValArgs_bwd {defs1 : DynDefs} {f : ValIndex → ValIndex}
    {γ1 γ1' : List DynExpr} {α_cur α_cur' : List (List DynExpr)} :
    ∀ {vas : List ValIndex} {es : List DynExpr},
      (∀ vi ∈ vas, ∀ e, resolveRefineValIndex defs1 γ1' α_cur' (f vi) = some e →
        resolveRefineValIndex defs1 γ1 α_cur vi = some e) →
      resolveRefineValArgs defs1 γ1' α_cur' (vas.map f) = some es →
      resolveRefineValArgs defs1 γ1 α_cur vas = some es
  | [], _, _, h => h
  | vi :: rest, _, hall, h => by
    dsimp only [List.map, resolveRefineValArgs] at h
    cases h1 : resolveRefineValIndex defs1 γ1' α_cur' (f vi) with
    | none => rw [h1] at h; cases h
    | some e =>
      rw [h1] at h
      cases h2 : resolveRefineValArgs defs1 γ1' α_cur' (rest.map f) with
      | none => rw [h2] at h; cases h
      | some tail =>
        rw [h2] at h
        dsimp only [resolveRefineValArgs]
        rw [hall vi List.mem_cons_self e h1,
            resolveRefineValArgs_bwd (fun v hv => hall v (List.mem_cons_of_mem _ hv)) h2]
        exact h

private theorem resolveRefineValArgs_fwd {defs1 : DynDefs} {f : ValIndex → ValIndex}
    {γ1 γ1' : List DynExpr} {α_cur α_cur' : List (List DynExpr)} :
    ∀ {vas : List ValIndex} {es : List DynExpr},
      (∀ vi ∈ vas, ∀ e, resolveRefineValIndex defs1 γ1 α_cur vi = some e →
        resolveRefineValIndex defs1 γ1' α_cur' (f vi) = some e) →
      resolveRefineValArgs defs1 γ1 α_cur vas = some es →
      resolveRefineValArgs defs1 γ1' α_cur' (vas.map f) = some es
  | [], _, _, h => h
  | vi :: rest, _, hall, h => by
    dsimp only [resolveRefineValArgs] at h
    cases h1 : resolveRefineValIndex defs1 γ1 α_cur vi with
    | none => rw [h1] at h; cases h
    | some e =>
      rw [h1] at h
      cases h2 : resolveRefineValArgs defs1 γ1 α_cur rest with
      | none => rw [h2] at h; cases h
      | some tail =>
        rw [h2] at h
        dsimp only [List.map, resolveRefineValArgs]
        rw [hall vi List.mem_cons_self e h1,
            resolveRefineValArgs_fwd (fun v hv => hall v (List.mem_cons_of_mem _ hv)) h2]
        exact h

private theorem genValIdxMapVarList_map_fst (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) (d : Nat) (pol : EscapePol) :
    ∀ (vs : List (Variance × Ty)),
      (genValIdxMapVarList drop remap d pol vs).map Prod.fst = vs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (genValIdxMapVarList_map_fst drop remap d pol rest)

private theorem dataListClause_polRel {Δ : Adts} (adtId : Nat) (b : PartialBij)
    (v1 v2 : DynExpr) (pol : EscapePol) (P1 P2 : Ty → DynExpr → DynExpr → Prop) :
    ∀ (args1 args2 : List (Variance × Ty)),
      args1.map Prod.fst = args2.map Prod.fst →
      (∀ vr t1 t2, args1 = [(vr, t1)] → args2 = [(vr, t2)] →
        (vr == .cov || vr == .inv) = true →
        ∀ u1 u2, PolRel pol (P1 t1 u1 u2) (P2 t2 u1 u2)) →
      PolRel pol
        (match args1 with
         | [(vr, elemTy)] =>
           (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
           ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
             ∀ p ∈ pairs, P1 elemTy p.1 p.2
         | _ => True)
        (match args2 with
         | [(vr, elemTy)] =>
           (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
           ∃ pairs, extractDynListPairs adtId b v1 v2 = some pairs ∧
             ∀ p ∈ pairs, P2 elemTy p.1 p.2
         | _ => True) := by
  intro args1 args2 hvr hElem
  cases pol with
  | cov => exact dataListClause_imp (Δ := Δ) adtId b v1 v2 P1 P2 args1 args2 hvr hElem
  | contra =>
    exact dataListClause_imp (Δ := Δ) adtId b v1 v2 P2 P1 args2 args1 hvr.symm
      (fun vr t2 t1 h2 h1 hvc u1 u2 => hElem vr t1 t2 h1 h2 hvc u1 u2)
  | inv =>
    exact ⟨dataListClause_imp (Δ := Δ) adtId b v1 v2 P1 P2 args1 args2 hvr
        (fun vr t1 t2 h1 h2 hvc u1 u2 => (hElem vr t1 t2 h1 h2 hvc u1 u2).mp),
      dataListClause_imp (Δ := Δ) adtId b v1 v2 P2 P1 args2 args1 hvr.symm
        (fun vr t2 t1 h2 h1 hvc u1 u2 => (hElem vr t1 t2 h1 h2 hvc u1 u2).mpr)⟩

private theorem PolRel.forall_option_map {pol : EscapePol} {f : Ty → Ty}
    {opt opt' : PString → Option Ty}
    {Q1 Q2 : PString → Ty → Prop}
    (heq : ∀ col, opt' col = (opt col).map f)
    (h : ∀ col ft, opt col = some ft → PolRel pol (Q1 col ft) (Q2 col (f ft))) :
    PolRel pol
      (∀ col ft, opt col = some ft → Q1 col ft)
      (∀ col ft', opt' col = some ft' → Q2 col ft') := by
  have hRhsIff : (∀ col ft', opt' col = some ft' → Q2 col ft') ↔
      (∀ col ft, opt col = some ft → Q2 col (f ft)) := by
    constructor
    · intro hr col ft hlk
      exact hr col (f ft) (by rw [heq col, hlk]; rfl)
    · intro hr col ft' hlk'
      rw [heq col] at hlk'
      rcases Option.map_eq_some_iff.mp hlk' with ⟨ft, hlk, rfl⟩
      exact hr col ft hlk
  cases pol
  · exact fun hl col ft' hlk' =>
      hRhsIff.mpr (fun c ft hlk => h c ft hlk (hl c ft hlk)) col ft' hlk'
  · exact fun hr col ft hlk => h col ft hlk (hRhsIff.mp hr col ft hlk)
  · exact ⟨fun hl => hRhsIff.mpr (fun c ft hlk => (h c ft hlk).mp (hl c ft hlk)),
           fun hr col ft hlk => (h col ft hlk).mpr (hRhsIff.mp hr col ft hlk)⟩

private theorem wfValMap_refine_optM {optM : Option Nat} {d : Nat} {vas : List ValIndex}
    (h : (match optM with
          | none => true
          | some m => vas.all (fun | .param ad p => if ad == d then decide (p < m) else true | _ => true)) = true) :
    ∀ vi ∈ vas, OptMBound optM d vi := by
  intro vi hvi
  cases optM with
  | none => trivial
  | some m =>
    intro p hveq
    subst hveq
    have hall := List.all_eq_true.mp h (.param d p) hvi
    simpa using hall

private theorem resolveRefineValArgs_ne_unres {defs1 : DynDefs} {γ1 : List DynExpr}
    {α_cur : List (List DynExpr)} :
    ∀ {vas : List ValIndex} {es : List DynExpr},
      resolveRefineValArgs defs1 γ1 α_cur vas = some es →
      ∀ vi ∈ vas, vi ≠ .unres
  | [], _, _, _, hvi => nomatch hvi
  | vi :: rest, _, h, v, hv => by
    dsimp only [resolveRefineValArgs] at h
    cases h1 : resolveRefineValIndex defs1 γ1 α_cur vi with
    | none => rw [h1] at h; cases h
    | some _ =>
      rw [h1] at h
      cases h2 : resolveRefineValArgs defs1 γ1 α_cur rest with
      | none => rw [h2] at h; cases h
      | some _ =>
        rcases List.mem_cons.mp hv with rfl | hmem
        · intro hc; subst hc; simp [resolveRefineValIndex] at h1
        · exact resolveRefineValArgs_ne_unres h2 v hmem

theorem rawInterp_genValIdxMap {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    (k : Nat) (pol : EscapePol) {optM : Option Nat}
    {drop : Nat → List ValIndex → Bool} {remap : Nat → ValIndex → ValIndex}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 γ1' : List DynExpr} (α_pre : List (List DynExpr)) {α1 α1' : List (List DynExpr)}
    (t : Ty) {w : World k} {v1 v2 : DynExpr}
    (hspec : ValMapSpec optM drop remap γ1 α1 γ1' α1' (wBase w).defs1)
    (hwf : wfValMapTy Δ optM α_pre.length t = true)
    (hnun : (∀ d vas, drop d vas = false) ∨
      noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol t) = true) :
    PolRel pol
      (rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) t w v1 v2)
      (rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1') (genValIdxMap drop remap α_pre.length pol t) w v1 v2) :=
  match t with
  | .bot => by dsimp only [genValIdxMap]; rw [rawInterp_bot, rawInterp_bot]; exact PolRel.of_iff Iff.rfl pol
  | .num => by dsimp only [genValIdxMap]; rw [rawInterp_num, rawInterp_num]; exact PolRel.of_iff Iff.rfl pol
  | .str => by dsimp only [genValIdxMap]; rw [rawInterp_str, rawInterp_str]; exact PolRel.of_iff Iff.rfl pol
  | .singStr _ => by dsimp only [genValIdxMap]; rw [rawInterp_singStr, rawInterp_singStr]; exact PolRel.of_iff Iff.rfl pol
  | .bool => by dsimp only [genValIdxMap]; rw [rawInterp_bool, rawInterp_bool]; exact PolRel.of_iff Iff.rfl pol
  | .nothing => by dsimp only [genValIdxMap]; rw [rawInterp_nothing, rawInterp_nothing]; exact PolRel.of_iff Iff.rfl pol
  | .top => by
    dsimp only [genValIdxMap]
    exact PolRel.of_iff (rawInterp_top_both ..) pol
  | .tvar _ => by dsimp only [genValIdxMap]; rw [rawInterp_tvar, rawInterp_tvar]; exact PolRel.of_iff Iff.rfl pol
  | .mu body => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    dsimp only [genValIdxMap]
    have hnlMu : noLocalValIdx (.mu body) = true := hwf.1.2
    have hnfMu : noFreeArrowParam 0 (.mu body) = true := hwf.2
    exact PolRel.of_iff
      ((rawInterp_gamma_indep k γ1 γ1' (.mu body) hnlMu).trans
        (rawInterp_alpha_indep (α_pre ++ α1) (α_pre ++ α1') hnfMu)) pol
  | .arrow ps r => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    dsimp only [genValIdxMap]
    rw [rawInterp_arrow, rawInterp_arrow]
    have hPsLen : (genValIdxMapList drop remap (α_pre.length + 1) (flipEscapePol pol) ps).length = ps.length :=
      genValIdxMapList_length drop remap (α_pre.length + 1) (flipEscapePol pol) ps
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.and (PolRel.of_iff Iff.rfl pol)
        (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_))
    cases k with
    | zero => exact PolRel.of_iff Iff.rfl pol
    | succ k' =>
      refine PolRel.forall (fun j' => PolRel.forall (fun hj => PolRel.forall (fun wj =>
        PolRel.forall (fun hwj => PolRel.forall (fun _ =>
          PolRel.forall (fun vs1 => PolRel.forall (fun vs2 =>
            PolRel.imp (PolRel.of_iff (by rw [hPsLen]) (flipEscapePol pol))
              (PolRel.imp (PolRel.of_iff (by rw [hPsLen]) (flipEscapePol pol))
                (PolRel.imp ?_ ?_)))))))))
      · have hArgsIff :
            (∀ (i : Nat) (hp' : i < (genValIdxMapList drop remap (α_pre.length + 1) (flipEscapePol pol) ps).length)
              (h1 : i < vs1.length) (h2 : i < vs2.length),
              rawInterp Δ R j' ρT ρK ρR γ1' (vs1 :: (α_pre ++ α1'))
                (genValIdxMapList drop remap (α_pre.length + 1) (flipEscapePol pol) ps)[i]
                (trunc1 wj) vs1[i] vs2[i]) ↔
            (∀ (i : Nat) (hp0 : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              rawInterp Δ R j' ρT ρK ρR γ1' (vs1 :: (α_pre ++ α1'))
                (genValIdxMap drop remap (α_pre.length + 1) (flipEscapePol pol) ps[i])
                (trunc1 wj) vs1[i] vs2[i]) := by
          constructor
          · intro h2 i hp0 h1 h2v
            have hp' : i < (genValIdxMapList drop remap (α_pre.length + 1) (flipEscapePol pol) ps).length := hPsLen ▸ hp0
            have hg := h2 i hp' h1 h2v
            rwa [genValIdxMapList_getElem drop remap (α_pre.length + 1) (flipEscapePol pol) ps i hp0 hp'] at hg
          · intro h2 i hp' h1 h2v
            have hp0 : i < ps.length := hPsLen ▸ hp'
            rw [genValIdxMapList_getElem drop remap (α_pre.length + 1) (flipEscapePol pol) ps i hp0 hp']
            exact h2 i hp0 h1 h2v
        have hPolCore : PolRel (flipEscapePol pol)
            (∀ (i : Nat) (hp0 : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: (α_pre ++ α1)) ps[i] (trunc1 wj) vs1[i] vs2[i])
            (∀ (i : Nat) (hp0 : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              rawInterp Δ R j' ρT ρK ρR γ1' (vs1 :: (α_pre ++ α1'))
                (genValIdxMap drop remap (α_pre.length + 1) (flipEscapePol pol) ps[i])
                (trunc1 wj) vs1[i] vs2[i]) := by
          refine PolRel.forall (fun i => PolRel.forall (fun hp0 =>
            PolRel.forall (fun _ => PolRel.forall (fun _ => ?_))))
          have hp' : i < (genValIdxMapList drop remap (α_pre.length + 1) (flipEscapePol pol) ps).length := hPsLen ▸ hp0
          have hpreTrWj : (wBase w).defs1 <+: (wBase (trunc1 wj)).defs1 := by
            simpa only [wBase_trunc1, wBase_truncLe] using hwj.base.defs1Pre
          have hnunPi : (∀ d vas, drop d vas = false) ∨
              noInvUnresTy (flipEscapePol pol == .inv)
                (genValIdxMap drop remap (vs1 :: α_pre).length (flipEscapePol pol) ps[i]) = true :=
            hnun.imp id (fun hn => by
              simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn
              rw [noInvUnresTy_flip]
              have hn0 := noInvUnres_getElem_list hp' hn.1
              rwa [genValIdxMapList_getElem drop remap (α_pre.length + 1) (flipEscapePol pol) ps i hp0 hp'] at hn0)
          have _ := tyMeasure_lt_of_getElem_list hp0
          exact rawInterp_genValIdxMap hwfΔ j' (flipEscapePol pol) (vs1 :: α_pre) ps[i]
            (hspec.mono_defs hpreTrWj) (wfValMap_getElem_list hp0 hwf.1) hnunPi
        cases pol <;> dsimp only [flipEscapePol, PolRel] at hPolCore ⊢
        · exact fun h2 => hPolCore (hArgsIff.mp h2)
        · exact fun h1 => hArgsIff.mpr (hPolCore h1)
        · exact hPolCore.trans hArgsIff.symm
      · have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe] using hwj.base.defs1Pre
        have hnunR : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (pol == .inv) (genValIdxMap drop remap (vs1 :: α_pre).length pol r) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn
            exact hn.2)
        cases pol with
        | cov =>
          intro hexpr1
          refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ hexpr1
          intro m hm wm hdm u1 u2 hr1
          have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
          simp only [hmle, ↓reduceDIte] at hr1 ⊢
          exact rawInterp_genValIdxMap hwfΔ m .cov (vs1 :: α_pre) r
            (hspec.mono_defs (hdm ▸ hpreWj)) hwf.2 hnunR hr1
        | contra =>
          intro hexpr2
          refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ hexpr2
          intro m hm wm hdm u1 u2 hr2
          have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
          simp only [hmle, ↓reduceDIte] at hr2 ⊢
          exact rawInterp_genValIdxMap hwfΔ m .contra (vs1 :: α_pre) r
            (hspec.mono_defs (hdm ▸ hpreWj)) hwf.2 hnunR hr2
        | inv =>
          constructor
          · intro hexpr1
            refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ hexpr1
            intro m hm wm hdm u1 u2 hr1
            have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
            simp only [hmle, ↓reduceDIte] at hr1 ⊢
            exact (rawInterp_genValIdxMap hwfΔ m .inv (vs1 :: α_pre) r
              (hspec.mono_defs (hdm ▸ hpreWj)) hwf.2 hnunR).mp hr1
          · intro hexpr2
            refine exprRelWith_congr_keepDefs (fun _ _ _ _ _ _ he => he) ?_ hexpr2
            intro m hm wm hdm u1 u2 hr2
            have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
            simp only [hmle, ↓reduceDIte] at hr2 ⊢
            exact (rawInterp_genValIdxMap hwfΔ m .inv (vs1 :: α_pre) r
              (hspec.mono_defs (hdm ▸ hpreWj)) hwf.2 hnunR).mpr hr2
  | .meth s fn => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    dsimp only [genValIdxMap]
    rw [rawInterp_meth, rawInterp_meth]
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_)
    cases k with
    | zero => exact PolRel.of_iff Iff.rfl pol
    | succ k' =>
      refine PolRel.forall (fun ar => PolRel.forall (fun b1 => PolRel.forall (fun b2 =>
        PolRel.forall (fun _ => PolRel.forall (fun _ => PolRel.forall (fun j' =>
          PolRel.forall (fun hj => PolRel.forall (fun wj => PolRel.forall (fun hwj =>
            PolRel.forall (fun self1 => PolRel.forall (fun self2 => PolRel.imp ?_ ?_)))))))))))
      · have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hnunS : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (flipEscapePol pol == .inv) (genValIdxMap drop remap α_pre.length (flipEscapePol pol) s) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn
            rw [noInvUnresTy_flip]; exact hn.1)
        exact rawInterp_genValIdxMap hwfΔ j' (flipEscapePol pol) α_pre s
          (hspec.mono_defs hpreWj) hwf.1 hnunS
      · have hpreWj : (wBase w).defs1 <+: (wBase wj).defs1 := by
          simpa only [wBase_truncLe, wBase_trunc1] using hwj.base.defs1Pre
        have hnunFn : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol fn) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn
            exact hn.2)
        exact rawInterp_genValIdxMap hwfΔ j' pol α_pre fn
          (hspec.mono_defs hpreWj) hwf.2 hnunFn
  | .forall_ b => by
    simp only [wfValMapTy] at hwf
    have hnunB : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol b) = true :=
      hnun.imp id (fun hn => by simpa only [genValIdxMap, noInvUnresTy] using hn)
    dsimp only [genValIdxMap]
    rw [rawInterp_forall, rawInterp_forall]
    exact PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.forall (fun Rf => PolRel.forall (fun _ =>
        rawInterp_genValIdxMap hwfΔ k pol α_pre b hspec hwf hnunB)))
  | .forallKey av b => by
    simp only [wfValMapTy] at hwf
    have hnunB : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol b) = true :=
      hnun.imp id (fun hn => by simpa only [genValIdxMap, noInvUnresTy] using hn)
    dsimp only [genValIdxMap]
    rw [rawInterp_forallKey, rawInterp_forallKey]
    exact PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.forall (fun s => PolRel.forall (fun _ =>
        rawInterp_genValIdxMap hwfΔ k pol α_pre b hspec hwf hnunB)))
  | .forallRow av b => by
    simp only [wfValMapTy] at hwf
    have hnunB : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol b) = true :=
      hnun.imp id (fun hn => by simpa only [genValIdxMap, noInvUnresTy] using hn)
    dsimp only [genValIdxMap]
    rw [rawInterp_forallRow, rawInterp_forallRow]
    exact PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.forall (fun rs => PolRel.forall (fun _ => PolRel.forall (fun _ =>
        PolRel.forall (fun _ => PolRel.forall (fun _ => PolRel.forall (fun _ =>
          rawInterp_genValIdxMap hwfΔ k pol α_pre b hspec hwf hnunB)))))))
  | .tuple ts => by
    simp only [wfValMapTy] at hwf
    dsimp only [genValIdxMap]
    rw [rawInterp_tuple, rawInterp_tuple]
    have hTsLen : (genValIdxMapList drop remap α_pre.length pol ts).length = ts.length :=
      genValIdxMapList_length drop remap α_pre.length pol ts
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.exists (fun _ => PolRel.exists (fun _ => PolRel.exists (fun vs1 =>
        PolRel.exists (fun vs2 => PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.and (PolRel.of_iff Iff.rfl pol)
            (PolRel.and (PolRel.of_iff (by rw [hTsLen]) pol)
              (PolRel.and (PolRel.of_iff (by rw [hTsLen]) pol) ?_))))))))
    have hElemsIff :
        (∀ (i : Nat) (ht' : i < (genValIdxMapList drop remap α_pre.length pol ts).length)
          (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
            (genValIdxMapList drop remap α_pre.length pol ts)[i] w vs1[i] vs2[i]) ↔
        (∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
            (genValIdxMap drop remap α_pre.length pol ts[i]) w vs1[i] vs2[i]) := by
      constructor
      · intro h2 i ht h1 h2v
        have ht' : i < (genValIdxMapList drop remap α_pre.length pol ts).length := hTsLen ▸ ht
        have hg := h2 i ht' h1 h2v
        rwa [genValIdxMapList_getElem drop remap α_pre.length pol ts i ht ht'] at hg
      · intro h2 i ht' h1 h2v
        have ht : i < ts.length := hTsLen ▸ ht'
        rw [genValIdxMapList_getElem drop remap α_pre.length pol ts i ht ht']
        exact h2 i ht h1 h2v
    have hPolCore : PolRel pol
        (∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) ts[i] w vs1[i] vs2[i])
        (∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
            (genValIdxMap drop remap α_pre.length pol ts[i]) w vs1[i] vs2[i]) := by
      refine PolRel.forall (fun i => PolRel.forall (fun ht =>
        PolRel.forall (fun _ => PolRel.forall (fun _ => ?_))))
      have ht' : i < (genValIdxMapList drop remap α_pre.length pol ts).length := hTsLen ▸ ht
      have hnunI : (∀ d vas, drop d vas = false) ∨
          noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ts[i]) = true :=
        hnun.imp id (fun hn => by
          simp only [genValIdxMap, noInvUnresTy] at hn
          have hn0 := noInvUnres_getElem_list ht' hn
          rwa [genValIdxMapList_getElem drop remap α_pre.length pol ts i ht ht'] at hn0)
      have _ := tyMeasure_lt_of_getElem_list ht
      exact rawInterp_genValIdxMap hwfΔ k pol α_pre ts[i] hspec (wfValMap_getElem_list ht hwf) hnunI
    cases pol
    · exact fun h1 => hElemsIff.mpr (hPolCore h1)
    · exact fun h2 => hPolCore (hElemsIff.mp h2)
    · exact hPolCore.trans hElemsIff.symm
  | .record fs => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    simp only [genValIdxMap, hwf.1, ↓reduceIte] at hnun ⊢
    rw [rawInterp_record, rawInterp_record]
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.exists (fun _ => PolRel.exists (fun _ => PolRel.exists (fun _ =>
        PolRel.exists (fun _ => PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.and (PolRel.of_iff Iff.rfl pol)
            (PolRel.and (PolRel.of_iff Iff.rfl pol)
              (PolRel.and (PolRel.of_iff Iff.rfl pol)
                (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_)))))))))
    refine PolRel.forall_option_map (lookupField_genValIdxMapFields drop remap α_pre.length pol fs)
      (fun col ft hlk => ?_)
    refine PolRel.exists (fun _ => PolRel.exists (fun _ =>
      PolRel.and (PolRel.of_iff Iff.rfl pol)
        (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_)))
    have hnunFt : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ft) = true :=
      hnun.imp id (fun hn => by
        simp only [noInvUnresTy] at hn
        exact noInvUnres_lookupField hn (by rw [lookupField_genValIdxMapFields, hlk]; rfl))
    have _ := tyMeasure_lt_of_lookupField hlk
    exact rawInterp_genValIdxMap hwfΔ k pol α_pre ft hspec (wfValMap_lookupField hwf.2 hlk) hnunFt
  | .openRec (.mk es tl ord) => by
    have hwfObj : wfValMapTy Δ optM α_pre.length (.openRec (.mk es tl ord)) = true := hwf
    simp only [wfValMapTy, wfValMapSchema, Schema.ordered, Schema.tail, Bool.not_eq_true', Bool.and_eq_true] at hwf
    have hcond : (!ord && !isSlushTail tl) = true := by simp [hwf.1.1, hwf.1.2]
    simp only [genValIdxMap, genValIdxMapSchema, Schema.ordered, Schema.tail, hcond, ↓reduceIte] at hnun ⊢
    have htlEq : genValIdxMapRowTail drop remap α_pre.length .inv tl = tl := by
      cases tl with
      | closed | rvar _ => rfl
      | slush _ => have h2 := hwf.1.2; simp [isSlushTail] at h2
    rw [htlEq] at hnun ⊢
    have hnunInv : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (EscapePol.inv == .inv)
          (genValIdxMap drop remap α_pre.length .inv (.openRec (.mk es tl ord))) = true :=
      hnun.imp id (fun hn => by
        simpa only [genValIdxMap, genValIdxMapSchema, Schema.ordered, Schema.tail, hcond, ↓reduceIte, htlEq, noInvUnresTy] using hn)
    refine PolRel.of_iff (rawInterp_openRec_congr ?_ ?_ (fun i' hilt wi hpreWi s1 s2 => ?_)) pol
    · intro m hm wm hpreWm col
      dsimp only [openRecFieldAt]
      rw [lookupKeyFieldSyntax_genValIdxMapKeyFields ρK drop remap α_pre.length .inv es col]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro _ _ _ u1 u2
        have hnunFt : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (EscapePol.inv == .inv) (genValIdxMap drop remap α_pre.length .inv ft) = true :=
          hnun.imp id (fun hn => by
            simp only [noInvUnresTy, noInvUnresSchema, Bool.and_eq_true] at hn
            exact noInvUnres_lookupKeyFieldSyntax hn.1
              (by rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, hlk]; rfl))
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        exact rawInterp_genValIdxMap hwfΔ m .inv α_pre ft
          (hspec.mono_defs hpreWm) (wfValMap_lookupKeyFieldSyntax hwf.2.1 hlk) hnunFt
      | none =>
        dsimp only [Option.map]
        cases tl with
        | closed | slush _ => trivial
        | rvar r =>
          dsimp only; cases ρR[r]? with
          | none => trivial
          | some rs =>
            dsimp only; cases lookupRawKey rs.entries col with
            | none => trivial
            | some _ => dsimp only [Option.map, RawOptFamEqUpTo]; intro _ _ _ _ _; exact Iff.rfl
    · intro defs1 hpreD col
      dsimp only [openRecCanBeMeth]
      rw [lookupKeyFieldSyntax_genValIdxMapKeyFields ρK drop remap α_pre.length .inv es col]
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | none => exact Iff.rfl
      | some ft =>
        dsimp only [Option.map]
        have hnunFt : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (EscapePol.inv == .inv) (genValIdxMap drop remap α_pre.length .inv ft) = true :=
          hnun.imp id (fun hn => by
            simp only [noInvUnresTy, noInvUnresSchema, Bool.and_eq_true] at hn
            exact noInvUnres_lookupKeyFieldSyntax hn.1
              (by rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, hlk]; rfl))
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        have hwfFt := wfValMap_lookupKeyFieldSyntax hwf.2.1 hlk
        exact ⟨fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0,
            (rawInterp_genValIdxMap hwfΔ 0 .inv α_pre ft (hspec.mono_defs (hd0 ▸ hpreD)) hwfFt hnunFt).mp h⟩,
          fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0,
            (rawInterp_genValIdxMap hwfΔ 0 .inv α_pre ft (hspec.mono_defs (hd0 ▸ hpreD)) hwfFt hnunFt).mpr h⟩⟩
    · have hOut := rawInterp_genValIdxMap (R := R) hwfΔ i' .inv (ρT := ρT) (ρK := ρK) (ρR := ρR)
        α_pre (.openRec (.mk es tl ord))
        (hspec.mono_defs hpreWi) hwfObj hnunInv (v1 := s1) (v2 := s2)
      simpa only [PolRel, genValIdxMap, genValIdxMapSchema, Schema.ordered, Schema.tail, hcond, ↓reduceIte, htlEq] using hOut
  | .row (.mk es tl ord) => by
    simp only [wfValMapTy, wfValMapSchema, Bool.and_eq_true] at hwf
    dsimp only [genValIdxMap, genValIdxMapSchema]
    rw [rawInterp_row, rawInterp_row]
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.exists (fun _ => PolRel.exists (fun _ => PolRel.exists (fun _ =>
        PolRel.exists (fun _ => PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.and (PolRel.of_iff Iff.rfl pol)
            (PolRel.and (PolRel.of_iff Iff.rfl pol)
              (PolRel.and (PolRel.of_iff Iff.rfl pol)
                (PolRel.and (PolRel.of_iff Iff.rfl pol)
                  (PolRel.and ?_ ?_))))))))))
    · refine PolRel.forall_option_map
        (lookupKeyFieldSyntax_genValIdxMapKeyFields ρK drop remap α_pre.length pol es)
        (fun col ft hlk => ?_)
      refine PolRel.exists (fun _ => PolRel.exists (fun _ =>
        PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_)))
      have hnunFt : (∀ d vas, drop d vas = false) ∨
          noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ft) = true :=
        hnun.imp id (fun hn => by
          simp only [genValIdxMap, genValIdxMapSchema, noInvUnresTy, noInvUnresSchema, Bool.and_eq_true] at hn
          exact noInvUnres_lookupKeyFieldSyntax hn.1
            (by rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, hlk]; rfl))
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      exact rawInterp_genValIdxMap hwfΔ k pol α_pre ft hspec
        (wfValMap_lookupKeyFieldSyntax hwf.1 hlk) hnunFt
    · cases htl : tl with
      | closed =>
        dsimp only [genValIdxMapRowTail]
        refine PolRel.of_iff ?_ pol
        simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.isSome_map]
      | slush ut =>
        dsimp only [genValIdxMapRowTail]
        have hwfUt : wfValMapTy Δ optM α_pre.length ut = true := by
          have h2 := hwf.2; simp [htl, wfValMapRowTail] at h2; exact h2
        have hnunUt : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ut) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, genValIdxMapSchema, htl, genValIdxMapRowTail,
              noInvUnresTy, noInvUnresSchema, noInvUnresRowTail, Bool.and_eq_true] at hn
            exact hn.2)
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        refine PolRel.forall (fun col => PolRel.forall (fun fv1 => PolRel.forall (fun fv2 => ?_)))
        have hNoneEq : (lookupKeyFieldSyntax ρK (genValIdxMapKeyFields drop remap α_pre.length pol es) col = none) ↔
            (lookupKeyFieldSyntax ρK es col = none) := by
          rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.map_eq_none_iff]
        exact PolRel.imp (PolRel.of_iff hNoneEq.symm (flipEscapePol pol))
          (PolRel.forall (fun _ => PolRel.forall (fun _ =>
            rawInterp_genValIdxMap hwfΔ k pol α_pre ut hspec hwfUt hnunUt)))
      | rvar r =>
        dsimp only [genValIdxMapRowTail]
        refine PolRel.of_iff ?_ pol
        cases ρR[r]? with
        | none => simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.isSome_map]
        | some rs =>
          dsimp only
          cases rs.tail <;>
            simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.map_eq_none_iff, Option.isSome_map]
  | .table (.mk es tl ord) => by
    simp only [wfValMapTy, wfValMapSchema, Bool.and_eq_true] at hwf
    dsimp only [genValIdxMap, genValIdxMapSchema]
    rw [rawInterp_table, rawInterp_table]
    refine PolRel.and (PolRel.of_iff Iff.rfl pol)
      (PolRel.exists (fun _ => PolRel.exists (fun _ => PolRel.exists (fun cols =>
        PolRel.exists (fun rs1 => PolRel.exists (fun rs2 =>
          PolRel.and (PolRel.of_iff Iff.rfl pol)
            (PolRel.and (PolRel.of_iff Iff.rfl pol)
              (PolRel.and (PolRel.of_iff Iff.rfl pol)
                (PolRel.and (PolRel.of_iff Iff.rfl pol)
                  (PolRel.and (PolRel.of_iff Iff.rfl pol)
                    (PolRel.and ?_ (PolRel.and ?_ ?_))))))))))))
    · refine PolRel.forall (fun _ => ?_)
      have hTailClosed : (genValIdxMapRowTail drop remap α_pre.length pol tl = .closed) ↔ (tl = .closed) := by
        cases tl <;> simp [genValIdxMapRowTail]
      rw [genValIdxMapKeyFields_map_eval]
      refine PolRel.and (PolRel.of_iff hTailClosed.symm pol)
        (PolRel.and (PolRel.of_iff Iff.rfl pol) ?_)
      have hLenEq : (genValIdxMapKeyFields drop remap α_pre.length pol es).length = es.length :=
        genValIdxMapKeyFields_length drop remap α_pre.length pol es
      have hIdxIff :
          (∀ (cIdx : Nat) (hc : cIdx < cols.length) (he : cIdx < (genValIdxMapKeyFields drop remap α_pre.length pol es).length)
            (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
              (genValIdxMapKeyFields drop remap α_pre.length pol es)[cIdx].2 w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ↔
          (∀ (cIdx : Nat) (hc : cIdx < cols.length) (he0 : cIdx < es.length)
            (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
              (genValIdxMap drop remap α_pre.length pol es[cIdx].2) w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) := by
        constructor
        · intro h2 cIdx hc he0 rIdx hr1 hr2 hc1 hc2
          have he' : cIdx < (genValIdxMapKeyFields drop remap α_pre.length pol es).length := hLenEq ▸ he0
          have hget := h2 cIdx hc he' rIdx hr1 hr2 hc1 hc2
          rwa [genValIdxMapKeyFields_getElem drop remap α_pre.length pol es cIdx he0 he'] at hget
        · intro h2 cIdx hc he' rIdx hr1 hr2 hc1 hc2
          have he0 : cIdx < es.length := hLenEq ▸ he'
          rw [genValIdxMapKeyFields_getElem drop remap α_pre.length pol es cIdx he0 he']
          exact h2 cIdx hc he0 rIdx hr1 hr2 hc1 hc2
      have hPolCore : PolRel pol
          (∀ (cIdx : Nat) (hc : cIdx < cols.length) (he0 : cIdx < es.length)
            (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) es[cIdx].2 w rs1[rIdx][cIdx] rs2[rIdx][cIdx])
          (∀ (cIdx : Nat) (hc : cIdx < cols.length) (he0 : cIdx < es.length)
            (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1')
              (genValIdxMap drop remap α_pre.length pol es[cIdx].2) w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) := by
        refine PolRel.forall (fun cIdx => PolRel.forall (fun _ => PolRel.forall (fun he0 =>
          PolRel.forall (fun _ => PolRel.forall (fun _ => PolRel.forall (fun _ =>
            PolRel.forall (fun _ => PolRel.forall (fun _ => ?_))))))))
        have he' : cIdx < (genValIdxMapKeyFields drop remap α_pre.length pol es).length := hLenEq ▸ he0
        have hnunE : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol es[cIdx].2) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, genValIdxMapSchema, noInvUnresTy, noInvUnresSchema, Bool.and_eq_true] at hn
            have hmem' : (genValIdxMapKeyFields drop remap α_pre.length pol es)[cIdx] ∈
                genValIdxMapKeyFields drop remap α_pre.length pol es := List.getElem_mem he'
            have hm := noInvUnres_mem_keyFields
              (ck := (genValIdxMapKeyFields drop remap α_pre.length pol es)[cIdx].1)
              (ft := (genValIdxMapKeyFields drop remap α_pre.length pol es)[cIdx].2) hn.1 hmem'
            rwa [genValIdxMapKeyFields_getElem drop remap α_pre.length pol es cIdx he0 he'] at hm)
        have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he0)
        exact rawInterp_genValIdxMap hwfΔ k pol α_pre es[cIdx].2 hspec
          (wfValMap_mem_keyFields hwf.1 (List.getElem_mem he0)) hnunE
      cases pol
      · exact fun h1 => hIdxIff.mpr (hPolCore h1)
      · exact fun h2 => hPolCore (hIdxIff.mp h2)
      · exact hPolCore.trans hIdxIff.symm
    · refine PolRel.forall_option_map
        (lookupKeyFieldSyntax_genValIdxMapKeyFields ρK drop remap α_pre.length pol es)
        (fun col ft hlk => ?_)
      refine PolRel.exists (fun _ => PolRel.exists (fun _ =>
        PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.forall (fun _ => PolRel.forall (fun _ => PolRel.forall (fun _ =>
            PolRel.forall (fun _ => PolRel.forall (fun _ => ?_))))))))
      have hnunFt : (∀ d vas, drop d vas = false) ∨
          noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ft) = true :=
        hnun.imp id (fun hn => by
          simp only [genValIdxMap, genValIdxMapSchema, noInvUnresTy, noInvUnresSchema, Bool.and_eq_true] at hn
          exact noInvUnres_lookupKeyFieldSyntax hn.1
            (by rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, hlk]; rfl))
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      exact rawInterp_genValIdxMap hwfΔ k pol α_pre ft hspec
        (wfValMap_lookupKeyFieldSyntax hwf.1 hlk) hnunFt
    · cases htl : tl with
      | closed =>
        dsimp only [genValIdxMapRowTail]
        refine PolRel.of_iff ?_ pol
        simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.isSome_map]
      | slush ut =>
        dsimp only [genValIdxMapRowTail]
        have hwfUt : wfValMapTy Δ optM α_pre.length ut = true := by
          have h2 := hwf.2; simp [htl, wfValMapRowTail] at h2; exact h2
        have hnunUt : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol ut) = true :=
          hnun.imp id (fun hn => by
            simp only [genValIdxMap, genValIdxMapSchema, htl, genValIdxMapRowTail,
              noInvUnresTy, noInvUnresSchema, noInvUnresRowTail, Bool.and_eq_true] at hn
            exact hn.2)
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        refine PolRel.forall (fun cIdx => PolRel.forall (fun hc => ?_))
        have hNoneEq : (lookupKeyFieldSyntax ρK (genValIdxMapKeyFields drop remap α_pre.length pol es) cols[cIdx] = none) ↔
            (lookupKeyFieldSyntax ρK es cols[cIdx] = none) := by
          rw [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.map_eq_none_iff]
        exact PolRel.imp (PolRel.of_iff hNoneEq.symm (flipEscapePol pol))
          (PolRel.forall (fun _ => PolRel.forall (fun _ => PolRel.forall (fun _ =>
            PolRel.forall (fun _ => PolRel.forall (fun _ =>
              rawInterp_genValIdxMap hwfΔ k pol α_pre ut hspec hwfUt hnunUt))))))
      | rvar r =>
        dsimp only [genValIdxMapRowTail]
        refine PolRel.of_iff ?_ pol
        cases ρR[r]? with
        | none => simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.isSome_map]
        | some rs =>
          dsimp only
          cases rs.tail <;>
            simp only [lookupKeyFieldSyntax_genValIdxMapKeyFields, Option.map_eq_none_iff, Option.isSome_map]
  | .ref elemTy => by
    simp only [wfValMapTy] at hwf
    have hinvT : (EscapePol.inv == .inv) = true := rfl
    have hnunEl : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (EscapePol.inv == .inv) (genValIdxMap drop remap α_pre.length .inv elemTy) = true :=
      hnun.imp id (fun hn => by rw [hinvT]; simpa only [genValIdxMap, noInvUnresTy] using hn)
    dsimp only [genValIdxMap]
    rw [rawInterp_ref, rawInterp_ref]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j), (wBase w).defs1 <+: (wBase wj).defs1 →
        ∀ (u1 u2 : DynExpr),
          (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) elemTy wj u1 u2 else False) ↔
          (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1' (α_pre ++ α1')
            (genValIdxMap drop remap α_pre.length .inv elemTy) wj u1 u2 else False) := by
      intro j hj wj hpre u1 u2
      simp only [hj, ↓reduceDIte]
      exact rawInterp_genValIdxMap hwfΔ j .inv α_pre elemTy (hspec.mono_defs hpre) hwf hnunEl
    refine PolRel.of_iff ?_ pol
    exact ⟨fun ⟨l1, l2, e1, e2, hr, ht⟩ => ⟨l1, l2, e1, e2, HasRefInvRaw.congr_defs hCongr hr, ht⟩,
           fun ⟨l1, l2, e1, e2, hr, ht⟩ =>
             ⟨l1, l2, e1, e2, HasRefInvRaw.congr_defs (fun j hj wj hp u1 u2 => (hCongr j hj wj hp u1 u2).symm) hr, ht⟩⟩
  | .rawArray elemTy => by
    simp only [wfValMapTy] at hwf
    have hinvT : (EscapePol.inv == .inv) = true := rfl
    have hnunEl : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (EscapePol.inv == .inv) (genValIdxMap drop remap α_pre.length .inv elemTy) = true :=
      hnun.imp id (fun hn => by rw [hinvT]; simpa only [genValIdxMap, noInvUnresTy] using hn)
    dsimp only [genValIdxMap]
    rw [rawInterp_rawArray, rawInterp_rawArray]
    have hCongr : ∀ (j : Nat) (hj : j < k) (wj : World j), (wBase w).defs1 <+: (wBase wj).defs1 →
        ∀ (u1 u2 : DynExpr),
          (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1 (α_pre ++ α1) elemTy wj u1 u2 else False) ↔
          (if _ : j < k then rawInterp Δ R j ρT ρK ρR γ1' (α_pre ++ α1')
            (genValIdxMap drop remap α_pre.length .inv elemTy) wj u1 u2 else False) := by
      intro j hj wj hpre u1 u2
      simp only [hj, ↓reduceDIte]
      exact rawInterp_genValIdxMap hwfΔ j .inv α_pre elemTy (hspec.mono_defs hpre) hwf hnunEl
    refine PolRel.of_iff ?_ pol
    exact ⟨fun ⟨l1, l2, e1, e2, ha, ht⟩ => ⟨l1, l2, e1, e2, HasArrInvRaw.congr_defs hCongr ha, ht⟩,
           fun ⟨l1, l2, e1, e2, ha, ht⟩ =>
             ⟨l1, l2, e1, e2, HasArrInvRaw.congr_defs (fun j hj wj hp u1 u2 => (hCongr j hj wj hp u1 u2).symm) ha, ht⟩⟩
  | .data adtId args => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    cases hadt0 : Δ[adtId]? with
    | none => simp [hadt0] at hwf
    | some adtDecl =>
      have hArity : args.map Prod.fst = adtDecl.variances := by
        have h1 := hwf.1; simp [hadt0] at h1; exact h1
      have hArgsLen : args.length = adtDecl.variances.length := by
        have := congrArg List.length hArity; rwa [List.length_map] at this
      dsimp only [genValIdxMap]
      rw [rawInterp_data, rawInterp_data]
      refine PolRel.and (PolRel.of_iff Iff.rfl pol)
        (PolRel.exists (fun adt => PolRel.exists (fun varIdx => PolRel.exists (fun id1 =>
          PolRel.exists (fun id2 => PolRel.exists (fun vdecl => PolRel.exists (fun vs1 =>
            PolRel.exists (fun vs2 => ?_))))))))
      by_cases hAdtEq : Δ[adtId]? = some adt ∧ adt.variants[varIdx]? = some vdecl
      · rcases hAdtEq with ⟨hadt, hvar⟩
        have hadtDecl : adt = adtDecl := Option.some.inj (hadt.symm.trans hadt0)
        subst hadtDecl
        refine PolRel.and (PolRel.of_iff Iff.rfl pol)
          (PolRel.and (PolRel.of_iff Iff.rfl pol)
            (PolRel.and (PolRel.of_iff Iff.rfl pol)
              (PolRel.and (PolRel.of_iff Iff.rfl pol)
                (PolRel.and (PolRel.of_iff Iff.rfl pol)
                  (PolRel.and (PolRel.of_iff Iff.rfl pol)
                    (PolRel.and ?_ ?_))))))
        · refine dataListClause_polRel adtId (wBase w).allocBij v1 v2 pol
            (fun ft u1 u2 => rawInterp Δ R k ρT ρK ρR γ1 (α_pre ++ α1) ft w u1 u2)
            (fun ft' u1 u2 => rawInterp Δ R k ρT ρK ρR γ1' (α_pre ++ α1') ft' w u1 u2)
            args (genValIdxMapVarList drop remap α_pre.length pol args)
            (genValIdxMapVarList_map_fst drop remap α_pre.length pol args).symm
            (fun vr t1 t2 he1 he2 hvc u1 u2 => ?_)
          have ht2 : t2 = genValIdxMap drop remap α_pre.length (combineEscapePol pol vr) t1 := by
            rw [he1] at he2
            dsimp only [genValIdxMapVarList] at he2
            injection he2 with hhd _
            injection hhd with _ hteq
            exact hteq.symm
          subst ht2
          have hwfEl : wfValMapTy Δ optM α_pre.length t1 = true := by
            have h2 := hwf.2; rw [he1] at h2; simp [wfValMapVars] at h2; exact h2
          have hnunEl : (∀ d vas, drop d vas = false) ∨
              noInvUnresTy (combineEscapePol pol vr == .inv)
                (genValIdxMap drop remap α_pre.length (combineEscapePol pol vr) t1) = true :=
            hnun.imp id (fun hn => by
              simp only [genValIdxMap, he1, genValIdxMapVarList, noInvUnresTy, noInvUnresVarList,
                Bool.and_eq_true] at hn
              exact noInvUnresTy_combine hn.1)
          have _ : tyMeasure t1 < 1 + tyVarsMeasure args := by
            rw [he1]; simp [tyVarsMeasure]; omega
          have hih := rawInterp_genValIdxMap (R := R) hwfΔ k (combineEscapePol pol vr)
            (ρT := ρT) (ρK := ρK) (ρR := ρR) α_pre t1 hspec hwfEl hnunEl
            (v1 := u1) (v2 := u2)
          cases vr
          · cases pol <;> exact hih
          · simp at hvc
          · exact PolRel.of_iff (by cases pol <;> exact hih) pol
          · simp at hvc
        · cases k with
          | zero => exact PolRel.of_iff Iff.rfl pol
          | succ k' =>
            refine PolRel.and ?_ (PolRel.of_iff Iff.rfl pol)
            refine PolRel.forall (fun i => PolRel.forall (fun hf =>
              PolRel.forall (fun _ => PolRel.forall (fun _ => ?_))))
            obtain ⟨hwfField, _, hcfField⟩ := wfAdts_variantField_wf hwfΔ hadt hvar i hf
            let args' := genValIdxMapVarList drop remap α_pre.length pol args
            let argRaws1 : List RawFam :=
              args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) argTy wm u1 u2 else False)
            let argRaws2 : List RawFam :=
              args'.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1' (α_pre ++ α1') argTy wm u1 u2 else False)
            have hArgsLen' : args'.length = args.length :=
              genValIdxMapVarList_length drop remap α_pre.length pol args
            have hArgPol : ∀ (j : Nat) (hj : j < adt.variances.length)
                (m : Nat) (_ : m ≤ k') (wm : World m), (wBase (trunc1 w)).defs1 <+: (wBase wm).defs1 →
                ∀ (u1 u2 : DynExpr),
                  PolRel (combineEscapePol pol adt.variances[j])
                    ((argRaws1.getD j botRawFam) m wm u1 u2)
                    ((argRaws2.getD j botRawFam) m wm u1 u2) := by
              intro j hj m hm wm hpreWm u1 u2
              rw [wBase_trunc1] at hpreWm
              have hjA : j < args.length := hArgsLen ▸ hj
              have hjA' : j < args'.length := hArgsLen' ▸ hjA
              have hvrEq : args[j].1 = adt.variances[j] := by
                have := congrArg (·[j]?) hArity
                simp [List.getElem?_map, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hj] at this
                exact this
              have hg1 : argRaws1.getD j botRawFam =
                  (fun m wm u1 u2 => if _ : m < k' + 1 then
                    rawInterp Δ R m ρT ρK ρR γ1 (α_pre ++ α1) args[j].2 wm u1 u2 else False) := by
                simp [argRaws1, List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA]
              have hg2 : argRaws2.getD j botRawFam =
                  (fun m wm u1 u2 => if _ : m < k' + 1 then
                    rawInterp Δ R m ρT ρK ρR γ1' (α_pre ++ α1')
                      (genValIdxMap drop remap α_pre.length (combineEscapePol pol args[j].1) args[j].2) wm u1 u2
                    else False) := by
                have hget' := genValIdxMapVarList_getElem drop remap α_pre.length pol args j hjA hjA'
                simp [argRaws2, args', List.getD, List.getElem?_map, List.getElem?_eq_getElem hjA', hget']
              rw [hg1, hg2, ← hvrEq]
              have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
              simp only [hmlt, ↓reduceDIte]
              have hnunJ : (∀ d vas, drop d vas = false) ∨
                  noInvUnresTy (combineEscapePol pol args[j].1 == .inv)
                    (genValIdxMap drop remap α_pre.length (combineEscapePol pol args[j].1) args[j].2) = true :=
                hnun.imp id (fun hn => by
                  simp only [genValIdxMap, noInvUnresTy] at hn
                  have hn0 := noInvUnres_getElem_vars hjA' hn
                  have hget' := genValIdxMapVarList_getElem drop remap α_pre.length pol args j hjA hjA'
                  rw [hget'] at hn0
                  exact noInvUnresTy_combine hn0)
              have _ : tyMeasure args[j].2 < 1 + tyVarsMeasure args :=
                tyMeasure_lt_of_mem_vars (vr := args[j].1) (List.getElem_mem hjA)
              exact rawInterp_genValIdxMap hwfΔ m (combineEscapePol pol args[j].1) α_pre args[j].2
                (hspec.mono_defs hpreWm) (wfValMap_getElem_vars hjA hwf.2) hnunJ
            cases pol with
            | cov =>
              have hSubEnv : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws1 argRaws2 := by
                refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
                · have hp := hArgPol j hj
                  rw [Nat.zero_add]
                  cases hvarJ : adt.variances[j]
                  · rw [hvarJ] at hp; exact hp
                  · rw [hvarJ] at hp; exact hp
                  · rw [hvarJ] at hp; exact hp
                  · trivial
                · have hge1 : args.length ≤ j := by omega
                  have hge2 : args'.length ≤ j := by omega
                  simp [argRaws1, argRaws2, List.getD, List.getElem?_map,
                    List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, RawFamEqUpTo.refl]
              exact rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
                hSubEnv (fun idx hidx => by simpa using hcfField idx hidx)
            | contra =>
              have hSubEnv : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws2 argRaws1 := by
                refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
                · have hp := hArgPol j hj
                  rw [Nat.zero_add]
                  cases hvarJ : adt.variances[j]
                  · rw [hvarJ] at hp; exact hp
                  · rw [hvarJ] at hp; exact hp
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).symm
                  · trivial
                · have hge1 : args.length ≤ j := by omega
                  have hge2 : args'.length ≤ j := by omega
                  simp [argRaws1, argRaws2, List.getD, List.getElem?_map,
                    List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, RawFamEqUpTo.refl]
              exact rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
                hSubEnv (fun idx hidx => by simpa using hcfField idx hidx)
            | inv =>
              have hSub12 : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws1 argRaws2 := by
                refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
                · have hp := hArgPol j hj
                  rw [Nat.zero_add]
                  cases hvarJ : adt.variances[j]
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).mp
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).mpr
                  · rw [hvarJ] at hp; exact hp
                  · trivial
                · have hge1 : args.length ≤ j := by omega
                  have hge2 : args'.length ≤ j := by omega
                  simp [argRaws1, argRaws2, List.getD, List.getElem?_map,
                    List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, RawFamEqUpTo.refl]
              have hSub21 : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws2 argRaws1 := by
                refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
                · have hp := hArgPol j hj
                  rw [Nat.zero_add]
                  cases hvarJ : adt.variances[j]
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).mpr
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).mp
                  · rw [hvarJ] at hp; exact fun m hm wm hpre u1 u2 => (hp m hm wm hpre u1 u2).symm
                  · trivial
                · have hge1 : args.length ≤ j := by omega
                  have hge2 : args'.length ≤ j := by omega
                  simp [argRaws1, argRaws2, List.getD, List.getElem?_map,
                    List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, RawFamEqUpTo.refl]
              exact ⟨rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
                  hSub12 (fun idx hidx => by simpa using hcfField idx hidx),
                rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
                  hSub21 (fun idx hidx => by simpa using hcfField idx hidx)⟩
      · refine PolRel.of_iff ?_ pol
        exact ⟨fun h => False.elim (hAdtEq ⟨h.1, h.2.1⟩), fun h => False.elim (hAdtEq ⟨h.1, h.2.1⟩)⟩
  | .refine rId args vas u => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    have hopt := wfValMap_refine_optM hwf.1.1
    cases pol with
    | cov =>
      by_cases hdrop : drop α_pre.length vas = true
      · simp only [genValIdxMap, hdrop, Bool.true_and] at hnun ⊢
        rw [rawInterp_refine]
        intro ⟨hu, _⟩
        exact rawInterp_genValIdxMap hwfΔ k .cov α_pre u hspec hwf.2 hnun hu
      · have hdropF : drop α_pre.length vas = false := Bool.eq_false_iff.mpr hdrop
        simp only [genValIdxMap, hdropF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnun ⊢
        have hnunU : (∀ d vas, drop d vas = false) ∨
            noInvUnresTy (EscapePol.cov == .inv) (genValIdxMap drop remap α_pre.length .cov u) = true :=
          hnun.imp id (fun hn => by simp only [noInvUnresTy, Bool.and_eq_true] at hn; exact hn.2)
        rw [rawInterp_refine, rawInterp_refine]
        rintro ⟨hu, href⟩
        refine ⟨rawInterp_genValIdxMap hwfΔ k .cov α_pre u hspec hwf.2 hnunU hu, ?_⟩
        unfold RefineSide1Holds at href ⊢
        cases hr : resolveRefineValArgs (wBase w).defs1 γ1 (α_pre ++ α1) vas with
        | none => rw [hr] at href; exact False.elim href
        | some argExprs =>
          rw [hr] at href
          have hne := resolveRefineValArgs_ne_unres hr
          have hfwd := resolveRefineValArgs_fwd (f := remap α_pre.length)
            (γ1' := γ1') (α_cur' := α_pre ++ α1')
            (fun vi hvi e he =>
              (hspec.1 (wBase w).defs1 (List.prefix_refl _) α_pre vi (hopt vi hvi)).2
                (hspec.2 α_pre.length vas hdropF vi hvi (hne vi hvi) (hopt vi hvi)) e he) hr
          rw [hfwd]; exact href
    | contra =>
      have hcF : (EscapePol.contra == .cov) = false := rfl
      simp only [genValIdxMap, hcF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnun ⊢
      have hnunU : (∀ d vas, drop d vas = false) ∨
          noInvUnresTy (EscapePol.contra == .inv) (genValIdxMap drop remap α_pre.length .contra u) = true :=
        hnun.imp id (fun hn => by simp only [noInvUnresTy, Bool.and_eq_true] at hn; exact hn.2)
      rw [rawInterp_refine, rawInterp_refine]
      rintro ⟨hu', href'⟩
      refine ⟨rawInterp_genValIdxMap hwfΔ k .contra α_pre u hspec hwf.2 hnunU hu', ?_⟩
      unfold RefineSide1Holds at href' ⊢
      cases hr' : resolveRefineValArgs (wBase w).defs1 γ1' (α_pre ++ α1') (vas.map (remap α_pre.length)) with
      | none => rw [hr'] at href'; exact False.elim href'
      | some argExprs =>
        rw [hr'] at href'
        have hbwd := resolveRefineValArgs_bwd
          (fun vi hvi e he =>
            (hspec.1 (wBase w).defs1 (List.prefix_refl _) α_pre vi (hopt vi hvi)).1 e he) hr'
        rw [hbwd]; exact href'
    | inv =>
      have hcF : (EscapePol.inv == .cov) = false := rfl
      simp only [genValIdxMap, hcF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnun ⊢
      have hnunU : (∀ d vas, drop d vas = false) ∨
          noInvUnresTy (EscapePol.inv == .inv) (genValIdxMap drop remap α_pre.length .inv u) = true :=
        hnun.imp id (fun hn => by simp only [noInvUnresTy, Bool.and_eq_true] at hn; exact hn.2)
      rw [rawInterp_refine, rawInterp_refine]
      refine PolRel.and (rawInterp_genValIdxMap hwfΔ k .inv α_pre u hspec hwf.2 hnunU) ?_
      constructor
      · intro href
        unfold RefineSide1Holds at href ⊢
        cases hr : resolveRefineValArgs (wBase w).defs1 γ1 (α_pre ++ α1) vas with
        | none => rw [hr] at href; exact False.elim href
        | some argExprs =>
          rw [hr] at href
          have hne := resolveRefineValArgs_ne_unres hr
          have hRemapNe : ∀ vi ∈ vas, remap α_pre.length vi ≠ .unres := by
            intro vi hvi
            rcases hnun with hNoDrop | hNoInv
            · exact hspec.2 α_pre.length vas (hNoDrop α_pre.length vas) vi hvi (hne vi hvi) (hopt vi hvi)
            · have hinvT : (EscapePol.inv == .inv) = true := rfl
              simp only [noInvUnresTy, hinvT, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hNoInv
              have hmem' : remap α_pre.length vi ∈ vas.map (remap α_pre.length) :=
                List.mem_map_of_mem hvi
              have hok := List.all_eq_true.mp hNoInv.1.1 _ hmem'
              intro hc; rw [hc] at hok; cases hok
          have hfwd := resolveRefineValArgs_fwd (f := remap α_pre.length)
            (γ1' := γ1') (α_cur' := α_pre ++ α1')
            (fun vi hvi e he =>
              (hspec.1 (wBase w).defs1 (List.prefix_refl _) α_pre vi (hopt vi hvi)).2
                (hRemapNe vi hvi) e he) hr
          rw [hfwd]; exact href
      · intro href'
        unfold RefineSide1Holds at href' ⊢
        cases hr' : resolveRefineValArgs (wBase w).defs1 γ1' (α_pre ++ α1') (vas.map (remap α_pre.length)) with
        | none => rw [hr'] at href'; exact False.elim href'
        | some argExprs =>
          rw [hr'] at href'
          have hbwd := resolveRefineValArgs_bwd
            (fun vi hvi e he =>
              (hspec.1 (wBase w).defs1 (List.prefix_refl _) α_pre vi (hopt vi hvi)).1 e he) hr'
          rw [hbwd]; exact href'
  | .union a b => by
    simp only [wfValMapTy, Bool.and_eq_true] at hwf
    have hnunA : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol a) = true :=
      hnun.imp id (fun hn => by simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn; exact hn.1)
    have hnunB : (∀ d vas, drop d vas = false) ∨
        noInvUnresTy (pol == .inv) (genValIdxMap drop remap α_pre.length pol b) = true :=
      hnun.imp id (fun hn => by simp only [genValIdxMap, noInvUnresTy, Bool.and_eq_true] at hn; exact hn.2)
    dsimp only [genValIdxMap]
    rw [rawInterp_union, rawInterp_union]
    exact PolRel.or
      (rawInterp_genValIdxMap hwfΔ k pol α_pre a hspec hwf.1 hnunA)
      (rawInterp_genValIdxMap hwfΔ k pol α_pre b hspec hwf.2 hnunB)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k_vmap; omega)
    | (apply lex2_le_sub_vmap (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       omega)

private theorem valMapSpec_shiftVal (γ_pre γ1 : List DynExpr) (α1 : List (List DynExpr))
    (defs0 : DynDefs) :
    ValMapSpec none (fun _ _ => false) (fun _ => shiftValIdx γ_pre.length)
      γ1 α1 (γ_pre ++ γ1) α1 defs0 := by
  refine ⟨fun defs1 _ α_pre vi _ => ?_, fun _ _ _ vi _ hne _ => ?_⟩
  · have hEq : resolveRefineValIndex defs1 (γ_pre ++ γ1) (α_pre ++ α1) (shiftValIdx γ_pre.length vi) =
        resolveRefineValIndex defs1 γ1 (α_pre ++ α1) vi := by
      match vi with
      | .local i =>
        dsimp only [shiftValIdx, resolveRefineValIndex]
        have hadd : i + γ_pre.length = γ_pre.length + i := Nat.add_comm _ _
        rw [hadd, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      | .param _ _ => rfl
      | .global _ b => cases b <;> rfl
      | .unres => rfl
    exact ⟨fun _ h => hEq ▸ h, fun _ _ h => hEq.symm ▸ h⟩
  · match vi with
    | .local _ => intro hc; cases hc
    | .param _ _ | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)

theorem interpSlice_shiftValTy_iff {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    (γ_pre : List DynExpr) {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hwf : wfValMapTy Δ none 0 t = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR (γ_pre ++ γ1) α1 (shiftValTy γ_pre.length t) w v1 v2 := by
  cases γ_pre with
  | nil =>
    simp [shiftValTy]
  | cons hd tl =>
    have hne0 : ((hd :: tl).length == 0) = false := rfl
    simp only [shiftValTy, hne0, Bool.false_eq_true, ↓reduceIte, mapValIdxInTy_eq_genVal]
    exact rawInterp_genValIdxMap hwfΔ k .inv [] t
      (valMapSpec_shiftVal (hd :: tl) γ1 α1 (wBase w).defs1) hwf (Or.inl (fun _ _ => rfl))

private theorem valMapSpec_openArrow (ps1 γ1 : List DynExpr) (α1 : List (List DynExpr))
    (defs0 : DynDefs) :
    ValMapSpec (some ps1.length) (fun _ _ => false) (openArrowValIdx ps1.length 0)
      γ1 (ps1 :: α1) (ps1 ++ γ1) α1 defs0 := by
  refine ⟨fun defs1 _ α_pre vi hopt => ?_, fun d _ _ vi _ hne _ => ?_⟩
  · have hEq : resolveRefineValIndex defs1 (ps1 ++ γ1) (α_pre ++ α1)
        (openArrowValIdx ps1.length 0 α_pre.length vi) =
        resolveRefineValIndex defs1 γ1 (α_pre ++ ps1 :: α1) vi := by
      match vi with
      | .local i =>
        dsimp only [openArrowValIdx, resolveRefineValIndex]
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      | .param ad p =>
        dsimp only [openArrowValIdx]
        rw [Nat.zero_add]
        by_cases hlt : ad < α_pre.length
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex, List.getElem?_append_left hlt]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (ad == α_pre.length) = true
          · have hadeq : ad = α_pre.length := LawfulBEq.eq_of_beq heq
            subst hadeq
            have hp : p < ps1.length := hopt p rfl
            simp only [beq_self_eq_true, ↓reduceIte, resolveRefineValIndex]
            rw [List.getElem?_append_left hp,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            rfl
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, resolveRefineValIndex]
            have hneAd : ad ≠ α_pre.length := fun hc => heq (by simp [hc])
            have hgt : α_pre.length < ad := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hneAd.symm
            have hge1 : α_pre.length ≤ ad - 1 := by omega
            have hge0 : α_pre.length ≤ ad := Nat.le_of_lt hgt
            rw [List.getElem?_append_right hge1, List.getElem?_append_right hge0]
            have hsub : ad - α_pre.length = (ad - 1 - α_pre.length) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
      | .global _ b => cases b <;> rfl
      | .unres => rfl
    exact ⟨fun _ h => hEq ▸ h, fun _ _ h => hEq.symm ▸ h⟩
  · match vi with
    | .local _ => intro hc; cases hc
    | .param ad p =>
      dsimp only [openArrowValIdx]
      split
      · intro hc; cases hc
      · split <;> (intro hc; cases hc)
    | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)

theorem interpSlice_openArrowTy_iff {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    (ps1 : List DynExpr) {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hwf : wfValMapTy Δ (some ps1.length) 0 t = true) :
    interpSlice Δ R k ρT ρK ρR γ1 (ps1 :: α1) t w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR (ps1 ++ γ1) α1 (openArrowTy ps1.length 0 t) w v1 v2 := by
  dsimp only [openArrowTy]
  rw [mapValIdxInTy_eq_genVal]
  exact rawInterp_genValIdxMap hwfΔ k .inv [] t
    (valMapSpec_openArrow ps1 γ1 α1 (wBase w).defs1) hwf (Or.inl (fun _ _ => rfl))

private theorem valMapSpec_closeArrow (ps1 γ1 : List DynExpr) (α1 : List (List DynExpr))
    (defs0 : DynDefs) :
    ValMapSpec none (fun _ _ => false) (closeArrowValIdx ps1.length 0)
      (ps1 ++ γ1) α1 γ1 (ps1 :: α1) defs0 := by
  refine ⟨fun defs1 _ α_pre vi _ => ?_, fun _ _ _ vi _ hne _ => ?_⟩
  · have hEq : resolveRefineValIndex defs1 γ1 (α_pre ++ ps1 :: α1)
        (closeArrowValIdx ps1.length 0 α_pre.length vi) =
        resolveRefineValIndex defs1 (ps1 ++ γ1) (α_pre ++ α1) vi := by
      match vi with
      | .local i =>
        dsimp only [closeArrowValIdx]
        rw [Nat.zero_add]
        by_cases hlt : i < ps1.length
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              List.getElem?_append_left hlt]
          rfl
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex]
          rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
      | .param ad p =>
        dsimp only [closeArrowValIdx]
        rw [Nat.zero_add]
        by_cases hlt : ad < α_pre.length
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex, List.getElem?_append_left hlt]
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex]
          have hge0 : α_pre.length ≤ ad := Nat.le_of_not_lt hlt
          have hge1 : α_pre.length ≤ ad + 1 := Nat.le_succ_of_le hge0
          rw [List.getElem?_append_right hge1, List.getElem?_append_right hge0]
          have hsub : ad + 1 - α_pre.length = (ad - α_pre.length) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
      | .global _ b => cases b <;> rfl
      | .unres => rfl
    exact ⟨fun _ h => hEq ▸ h, fun _ _ h => hEq.symm ▸ h⟩
  · match vi with
    | .local _ =>
      dsimp only [closeArrowValIdx]
      split <;> (intro hc; cases hc)
    | .param _ _ =>
      dsimp only [closeArrowValIdx]
      split <;> (intro hc; cases hc)
    | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)

theorem interpSlice_closeArrowTy_iff {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    (ps1 : List DynExpr) {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hwf : wfValMapTy Δ none 0 t = true) :
    interpSlice Δ R k ρT ρK ρR (ps1 ++ γ1) α1 t w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 (ps1 :: α1) (closeArrowTy ps1.length 0 t) w v1 v2 := by
  dsimp only [closeArrowTy]
  rw [mapValIdxInTy_eq_genVal]
  exact rawInterp_genValIdxMap hwfΔ k .inv [] t
    (valMapSpec_closeArrow ps1 γ1 α1 (wBase w).defs1) hwf (Or.inl (fun _ _ => rfl))

private theorem resolveRefineValIndex_shiftAlpha {defs1 : DynDefs} {γ1 : List DynExpr}
    (α_pre α1 : List (List DynExpr)) (repl : ValIndex) :
    resolveRefineValIndex defs1 γ1 (α_pre ++ α1)
      (match repl with
       | .param outerAd outerP => .param (outerAd + α_pre.length) outerP
       | r => r) =
    resolveRefineValIndex defs1 γ1 α1 repl := by
  match repl with
  | .param outerAd outerP =>
    dsimp only [resolveRefineValIndex]
    have hadd : outerAd + α_pre.length = α_pre.length + outerAd := Nat.add_comm _ _
    rw [hadd, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  | .local _ => rfl
  | .global _ b => cases b <;> rfl
  | .unres => rfl

private theorem resolveRefineValArgs_length_getElem {defs0 : DynDefs} {γ1 : List DynExpr}
    {α1 : List (List DynExpr)} :
    ∀ {vas : List ValIndex} {vs1 : List DynExpr},
      resolveRefineValArgs defs0 γ1 α1 vas = some vs1 →
      vs1.length = vas.length ∧
      ∀ (p : Nat) (hp : p < vas.length) (hp' : p < vs1.length),
        resolveRefineValIndex defs0 γ1 α1 vas[p] = some vs1[p]
  | [], _, h => by
    simp only [resolveRefineValArgs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩
  | vi :: rest, _, h => by
    dsimp only [resolveRefineValArgs] at h
    cases h1 : resolveRefineValIndex defs0 γ1 α1 vi with
    | none => rw [h1] at h; cases h
    | some e =>
      rw [h1] at h
      cases h2 : resolveRefineValArgs defs0 γ1 α1 rest with
      | none => rw [h2] at h; cases h
      | some tail =>
        rw [h2] at h
        rcases Option.some.inj h with rfl
        obtain ⟨hlen, hget⟩ := resolveRefineValArgs_length_getElem h2
        refine ⟨congrArg (· + 1) hlen, fun p hp hp' => ?_⟩
        cases p with
        | zero => exact h1
        | succ p0 =>
          exact hget p0 (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hp')

private theorem valMapSpec_substRefineDecl {valArgs : List ValIndex} {vs1 γ1 : List DynExpr}
    {α1 : List (List DynExpr)} {defs0 : DynDefs}
    (hres : resolveRefineValArgs defs0 γ1 α1 valArgs = some vs1) :
    ValMapSpec (some vs1.length) (fun _ _ => false) (substRefineDeclValIdx valArgs)
      γ1 (vs1 :: α1) γ1 α1 defs0 := by
  obtain ⟨hlen, hget⟩ := resolveRefineValArgs_length_getElem hres
  refine ⟨fun defs1 hpre α_pre vi hopt => ?_, fun d _ _ vi _ hne hopt => ?_⟩
  · have hEq : resolveRefineValIndex defs1 γ1 (α_pre ++ α1)
        (substRefineDeclValIdx valArgs α_pre.length vi) =
        resolveRefineValIndex defs1 γ1 (α_pre ++ vs1 :: α1) vi := by
      match vi with
      | .local _ => rfl
      | .global _ b => cases b <;> rfl
      | .unres => rfl
      | .param ad p =>
        dsimp only [substRefineDeclValIdx]
        by_cases hlt : ad < α_pre.length
        · simp only [hlt, ↓reduceIte, resolveRefineValIndex, List.getElem?_append_left hlt]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (ad == α_pre.length) = true
          · have hadeq : ad = α_pre.length := LawfulBEq.eq_of_beq heq
            subst hadeq
            have hpVs : p < vs1.length := hopt p rfl
            have hpVa : p < valArgs.length := hlen ▸ hpVs
            simp only [beq_self_eq_true, ↓reduceIte]
            have hmono := resolveRefineValIndex_mono_defs hpre γ1 α1 (hget p hpVa hpVs)
            have hRhs : resolveRefineValIndex defs1 γ1 (α_pre ++ vs1 :: α1) (.param α_pre.length p) =
                some vs1[p] := by
              simp only [resolveRefineValIndex, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero]
              exact List.getElem?_eq_getElem hpVs
            rw [hRhs, ← hmono]
            cases hvp : valArgs[p]? with
            | none => simp [List.getElem?_eq_getElem hpVa] at hvp
            | some vp =>
              have hvpeq : vp = valArgs[p] :=
                Option.some.inj (hvp.symm.trans (List.getElem?_eq_getElem hpVa))
              rw [← hvpeq]
              exact match vp with
                | .param a b => resolveRefineValIndex_shiftAlpha α_pre α1 (.param a b)
                | .local _ => rfl
                | .unres => rfl
                | .global _ false => rfl
                | .global _ true => rfl
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, resolveRefineValIndex]
            have hneAd : ad ≠ α_pre.length := fun hc => heq (by simp [hc])
            have hgt : α_pre.length < ad := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hneAd.symm
            have hge1 : α_pre.length ≤ ad - 1 := by omega
            have hge0 : α_pre.length ≤ ad := Nat.le_of_lt hgt
            rw [List.getElem?_append_right hge1, List.getElem?_append_right hge0]
            have hsub : ad - α_pre.length = (ad - 1 - α_pre.length) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
    exact ⟨fun _ h => hEq ▸ h, fun _ _ h => hEq.symm ▸ h⟩
  · match vi with
    | .local _ => exact hne
    | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)
    | .param ad p =>
      dsimp only [substRefineDeclValIdx]
      by_cases hlt : ad < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (ad == d) = true
        · have hadeq : ad = d := LawfulBEq.eq_of_beq heq
          subst hadeq
          have hpVs : p < vs1.length := hopt p rfl
          have hpVa : p < valArgs.length := hlen ▸ hpVs
          have hneP : valArgs[p] ≠ .unres :=
            resolveRefineValArgs_ne_unres hres valArgs[p] (List.getElem_mem hpVa)
          simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_eq_getElem hpVa]
          cases hvp : valArgs[p] <;> simp [hvp] at hneP ⊢
        · simp [heq]

theorem interpSlice_substRefineDeclValParams_iff {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {valArgs : List ValIndex} {vs1 γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hres : resolveRefineValArgs (wBase w).defs1 γ1 α1 valArgs = some vs1)
    (hwf : wfValMapTy Δ (some vs1.length) 0 t = true) :
    interpSlice Δ R k ρT ρK ρR γ1 (vs1 :: α1) t w v1 v2 ↔
      interpSlice Δ R k ρT ρK ρR γ1 α1 (substRefineDeclValParams valArgs t) w v1 v2 := by
  dsimp only [substRefineDeclValParams]
  rw [mapValIdxInTy_eq_genVal]
  exact rawInterp_genValIdxMap hwfΔ k .inv [] t
    (valMapSpec_substRefineDecl hres) hwf (Or.inl (fun _ _ => rfl))

private theorem valMapSpec_exitValBinders (γ_pre γ1 : List DynExpr) (α1 : List (List DynExpr))
    (defs0 : DynDefs) :
    ValMapSpec none (exitDropValFn γ_pre.length) (exitRemapValFn γ_pre.length)
      (γ_pre ++ γ1) α1 γ1 α1 defs0 := by
  refine ⟨fun defs1 _ α_pre vi _ => ?_, fun d vas hdrop vi hvi hne _ => ?_⟩
  · match vi with
    | .local i =>
      dsimp only [exitRemapValFn]
      by_cases hlt : i < γ_pre.length
      · simp only [hlt, ↓reduceIte]
        exact ⟨fun _ h => by simp [resolveRefineValIndex] at h, fun h => False.elim (h rfl)⟩
      · simp only [hlt, ↓reduceIte, resolveRefineValIndex]
        rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
        exact ⟨fun _ h => h, fun _ _ h => h⟩
    | .param _ _ | .unres =>
      dsimp only [exitRemapValFn]
      exact ⟨fun _ h => h, fun _ _ h => h⟩
    | .global _ b =>
      dsimp only [exitRemapValFn]
      cases b <;> exact ⟨fun _ h => h, fun _ _ h => h⟩
  · match vi with
    | .local i =>
      have hany := List.any_eq_false.mp hdrop (.local i) hvi
      dsimp only at hany
      have hnlt : ¬ (i < γ_pre.length) := fun h => hany (decide_eq_true h)
      simp [exitRemapValFn, hnlt]
    | .param _ _ | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)

theorem interpSlice_exitValBinders_cov {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    (γ_pre : List DynExpr) {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hwf : wfValMapTy Δ none 0 t = true)
    (hnun : noInvUnresTy false (exitValBindersInTy γ_pre.length .cov t) = true) :
    interpSlice Δ R k ρT ρK ρR (γ_pre ++ γ1) α1 t w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (exitValBindersInTy γ_pre.length .cov t) w v1 v2 := by
  rw [exitValBindersInTy_eq_genVal γ_pre.length 0 .cov t] at hnun ⊢
  exact rawInterp_genValIdxMap hwfΔ k .cov [] t
    (valMapSpec_exitValBinders γ_pre γ1 α1 (wBase w).defs1) hwf (Or.inr hnun)

theorem interpSlice_exitValBinders_contra {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    (γ_pre : List DynExpr) {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hwf : wfValMapTy Δ none 0 t = true)
    (hnun : noInvUnresTy false (exitValBindersInTy γ_pre.length .contra t) = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (exitValBindersInTy γ_pre.length .contra t) w v1 v2 →
      interpSlice Δ R k ρT ρK ρR (γ_pre ++ γ1) α1 t w v1 v2 := by
  rw [exitValBindersInTy_eq_genVal γ_pre.length 0 .contra t] at hnun ⊢
  exact rawInterp_genValIdxMap hwfΔ k .contra [] t
    (valMapSpec_exitValBinders γ_pre γ1 α1 (wBase w).defs1) hwf (Or.inr hnun)

private theorem valMapSpec_substArrowParams {actuals : List (Option ValIndex)}
    {ps1 γ1 : List DynExpr} {α1 : List (List DynExpr)} {defs0 : DynDefs}
    (hact : ∀ (p : Nat) (hp : p < ps1.length) (repl : ValIndex),
      actuals[p]? = some (some repl) →
      resolveRefineValIndex defs0 γ1 α1 repl = some ps1[p]) :
    ValMapSpec (some ps1.length) (substParamDropValFn actuals) (substParamRemapValFn actuals)
      γ1 (ps1 :: α1) γ1 α1 defs0 := by
  refine ⟨fun defs1 hpre α_pre vi hopt => ?_, fun d vas hdrop vi hvi hne hopt => ?_⟩
  · match vi with
    | .local _ | .unres =>
      dsimp only [substParamRemapValFn]
      exact ⟨fun _ h => h, fun _ _ h => h⟩
    | .global _ b =>
      dsimp only [substParamRemapValFn]
      cases b <;> exact ⟨fun _ h => h, fun _ _ h => h⟩
    | .param ad p =>
      dsimp only [substParamRemapValFn]
      by_cases hlt : ad < α_pre.length
      · simp only [hlt, ↓reduceIte, resolveRefineValIndex, List.getElem?_append_left hlt]
        exact ⟨fun _ h => h, fun _ _ h => h⟩
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (ad == α_pre.length) = true
        · have hadeq : ad = α_pre.length := LawfulBEq.eq_of_beq heq
          subst hadeq
          have hpPs : p < ps1.length := hopt p rfl
          simp only [beq_self_eq_true, ↓reduceIte]
          cases hactP : actuals[p]? with
          | none =>
            exact ⟨fun _ h => by simp [resolveRefineValIndex] at h, fun h => False.elim (h rfl)⟩
          | some optR =>
            cases optR with
            | none =>
              exact ⟨fun _ h => by simp [resolveRefineValIndex] at h, fun h => False.elim (h rfl)⟩
            | some repl =>
              have hmono := resolveRefineValIndex_mono_defs hpre γ1 α1 (hact p hpPs repl hactP)
              have hshift : resolveRefineValIndex defs1 γ1 (α_pre ++ α1)
                  (match some (some repl) with
                   | some (some (.param outerAd outerP)) => .param (outerAd + α_pre.length) outerP
                   | some (some r) => r
                   | _ => .unres) =
                  resolveRefineValIndex defs1 γ1 α1 repl := by
                exact match repl with
                  | .param a b => resolveRefineValIndex_shiftAlpha α_pre α1 (.param a b)
                  | .local _ => rfl
                  | .unres => rfl
                  | .global _ false => rfl
                  | .global _ true => rfl
              have hLhs : resolveRefineValIndex defs1 γ1 (α_pre ++ ps1 :: α1) (.param α_pre.length p) =
                  some ps1[p] := by
                simp only [resolveRefineValIndex, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero]
                exact List.getElem?_eq_getElem hpPs
              rw [hshift, hmono, hLhs]
              exact ⟨fun _ h => h, fun _ _ h => h⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, resolveRefineValIndex]
          have hneAd : ad ≠ α_pre.length := fun hc => heq (by simp [hc])
          have hgt : α_pre.length < ad := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hneAd.symm
          have hge1 : α_pre.length ≤ ad - 1 := by omega
          have hge0 : α_pre.length ≤ ad := Nat.le_of_lt hgt
          rw [List.getElem?_append_right hge1, List.getElem?_append_right hge0]
          have hsub : ad - α_pre.length = (ad - 1 - α_pre.length) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact ⟨fun _ h => h, fun _ _ h => h⟩
  · match vi with
    | .local _ | .global _ _ => exact hne
    | .unres => exact False.elim (hne rfl)
    | .param ad p =>
      dsimp only [substParamRemapValFn]
      by_cases hlt : ad < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (ad == d) = true
        · have hadeq : ad = d := LawfulBEq.eq_of_beq heq
          subst hadeq
          have hpPs : p < ps1.length := hopt p rfl
          have hany := List.any_eq_false.mp hdrop (.param ad p) hvi
          simp only [beq_self_eq_true, ↓reduceIte] at hany ⊢
          cases hactP : actuals[p]? with
          | none => simp [hactP] at hany
          | some optR =>
            cases optR with
            | none => simp [hactP] at hany
            | some repl =>
              have hres := hact p hpPs repl hactP
              have hneR : repl ≠ .unres := by
                intro hc; subst hc; simp [resolveRefineValIndex] at hres
              cases hrepl : repl <;> simp [hrepl] at hneR ⊢
        · simp [heq]

theorem interpSlice_substArrowParams_cov {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {actuals : List (Option ValIndex)} {ps1 γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hact : ∀ (p : Nat) (hp : p < ps1.length) (repl : ValIndex),
      actuals[p]? = some (some repl) →
      resolveRefineValIndex (wBase w).defs1 γ1 α1 repl = some ps1[p])
    (hwf : wfValMapTy Δ (some ps1.length) 0 t = true)
    (hnun : noInvUnresTy false (substArrowParamsInTy actuals 0 .cov t) = true) :
    interpSlice Δ R k ρT ρK ρR γ1 (ps1 :: α1) t w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (substArrowParamsInTy actuals 0 .cov t) w v1 v2 := by
  rw [substArrowParamsInTy_eq_genVal actuals 0 .cov t] at hnun ⊢
  exact rawInterp_genValIdxMap hwfΔ k .cov [] t
    (valMapSpec_substArrowParams hact) hwf (Or.inr hnun)

theorem interpSlice_substArrowParams_contra {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {actuals : List (Option ValIndex)} {ps1 γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hact : ∀ (p : Nat) (hp : p < ps1.length) (repl : ValIndex),
      actuals[p]? = some (some repl) →
      resolveRefineValIndex (wBase w).defs1 γ1 α1 repl = some ps1[p])
    (hwf : wfValMapTy Δ (some ps1.length) 0 t = true)
    (hnun : noInvUnresTy false (substArrowParamsInTy actuals 0 .contra t) = true) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (substArrowParamsInTy actuals 0 .contra t) w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 (ps1 :: α1) t w v1 v2 := by
  rw [substArrowParamsInTy_eq_genVal actuals 0 .contra t] at hnun ⊢
  exact rawInterp_genValIdxMap hwfΔ k .contra [] t
    (valMapSpec_substArrowParams hact) hwf (Or.inr hnun)

theorem substArrowParamsInTyList_eq_map (actuals : List (Option ValIndex)) (td : Nat) (pol : EscapePol) :
    ∀ (ts : List Ty), substArrowParamsInTyList actuals td pol ts = ts.map (substArrowParamsInTy actuals td pol)
  | [] => rfl
  | t :: rest => congrArg (substArrowParamsInTy actuals td pol t :: ·)
      (substArrowParamsInTyList_eq_map actuals td pol rest)

end StaticPyretVerify
