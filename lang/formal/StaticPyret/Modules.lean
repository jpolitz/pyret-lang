import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker
import StaticPyret.ModuleCheck
import StaticPyret.Semantics
import StaticPyret.Eval
import StaticPyret.Soundness

namespace StaticPyret

section
set_option linter.unusedSectionVars false
variable [RI : RefineTypeInv] [RSI : RefineSubstInv]

private theorem getElem?_append_of_some {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  have hi : i < xs.length := by
    cases hlt : decide (i < xs.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at h
      cases h
  rw [List.getElem?_append_left hi]
  exact h

mutual
theorem wfTy_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → WfTy (Δ ++ Δ') tvars ΓK ΓR t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ => rfl
  | _, _, _, .singStr _, h => h
  | _, _, _, .tvar _, h => h
  | _, _, _, .arrow ps r, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTyList_adtsExt (l := ps) h.1, wfTy_adtsExt (t := r) h.2⟩
  | _, _, _, .meth s fn, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨wfTy_adtsExt (t := s) h.1.1, wfTy_adtsExt (t := fn) h.1.2⟩, h.2⟩
  | _, _, _, .forall_ b, h => by
    simp only [WfTy] at h ⊢
    exact wfTy_adtsExt (t := b) h
  | _, _, _, .forallKey _ b, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfTy_adtsExt (t := b) h.2⟩
  | _, _, _, .forallRow _ b, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfTy_adtsExt (t := b) h.2⟩
  | _, _, _, .mu b, h => by
    simp only [WfTy] at h ⊢
    exact wfTy_adtsExt (t := b) h
  | _, _, _, .tuple ts, h => by
    simp only [WfTy] at h ⊢
    exact wfTyList_adtsExt (l := ts) h
  | _, _, _, .ref t, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := t) h.1, h.2⟩
  | _, _, _, .rawArray t, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := t) h.1, h.2⟩
  | _, _, _, .record fs, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfTyFields_adtsExt (f := fs) h.2⟩
  | _, _, _, .openRec s, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨wfSchema_adtsExt (s := s) h.1.1, h.1.2⟩, h.2⟩
  | _, _, _, .table s, h => by
    simp only [WfTy] at h ⊢
    exact wfSchema_adtsExt (s := s) h
  | _, _, _, .row s, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfSchema_adtsExt (s := s) h.1, h.2⟩
  | _, _, _, .data id args, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    rcases h with ⟨h1, h2⟩
    refine ⟨?_, wfTyVars_adtsExt (v := args) h2⟩
    cases hget : Δ[id]? with
    | none => simp [hget] at h1
    | some adt =>
      simp only [hget] at h1
      rw [getElem?_append_of_some hget]
      exact h1
  | _, _, _, .refine _ args _ u, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTyVars_adtsExt (v := args) h.1, wfTy_adtsExt (t := u) h.2⟩
  | _, _, _, .union a b, h => by
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := a) h.1, wfTy_adtsExt (t := b) h.2⟩

theorem wfSchema_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → WfSchema (Δ ++ Δ') tvars ΓK ΓR s = true
  | _, _, _, .mk es tl _, h => by
    cases tl with
    | closed =>
      simp only [WfSchema, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, wfKeyFields_adtsExt (es := es) h.1.2⟩, trivial⟩
    | slush t =>
      simp only [WfSchema, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, wfKeyFields_adtsExt (es := es) h.1.2⟩,
        ⟨h.2.1.1, wfTy_adtsExt (t := t) h.2.1.2⟩, h.2.2⟩
    | rvar _ =>
      simp only [WfSchema, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, wfKeyFields_adtsExt (es := es) h.1.2⟩, h.2⟩

theorem wfKeyFields_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → WfKeyFields (Δ ++ Δ') tvars ΓK ΓR es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp only [WfKeyFields, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfTy_adtsExt (t := t) h.1.2⟩, wfKeyFields_adtsExt (es := rest) h.2⟩

theorem wfTyList_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {l : List Ty},
      WfTyList Δ tvars ΓK ΓR l = true → WfTyList (Δ ++ Δ') tvars ΓK ΓR l = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp only [WfTyList, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := t) h.1, wfTyList_adtsExt (l := ts) h.2⟩

theorem wfTyFields_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {f : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR f = true → WfTyFields (Δ ++ Δ') tvars ΓK ΓR f = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: fs, h => by
    simp only [WfTyFields, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := t) h.1, wfTyFields_adtsExt (f := fs) h.2⟩

theorem wfTyVars_adtsExt {Δ Δ' : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {v : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR v = true → WfTyVars (Δ ++ Δ') tvars ΓK ΓR v = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: vs, h => by
    simp only [WfTyVars, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := t) h.1, wfTyVars_adtsExt (v := vs) h.2⟩
end

theorem isEqResAdt_adtsExt {Δ Δ' : Adts} {rId : Nat}
    (h : isEqResAdt Δ rId = true) : isEqResAdt (Δ ++ Δ') rId = true := by
  unfold isEqResAdt at h ⊢
  cases hg : Δ[rId]? with
  | none => simp [hg] at h
  | some adt =>
    rw [hg] at h
    rw [getElem?_append_of_some hg]
    exact h

theorem isEqModeAdt_adtsExt {Δ Δ' : Adts} {mId : Nat}
    (h : isEqModeAdt Δ mId = true) : isEqModeAdt (Δ ++ Δ') mId = true := by
  unfold isEqModeAdt at h ⊢
  cases hg : Δ[mId]? with
  | none => simp [hg] at h
  | some adt =>
    rw [hg] at h
    rw [getElem?_append_of_some hg]
    exact h

theorem isEqStepAdt_adtsExt {Δ Δ' : Adts} {sId rId mId : Nat}
    (h : isEqStepAdt Δ sId rId mId = true) : isEqStepAdt (Δ ++ Δ') sId rId mId = true := by
  simp only [isEqStepAdt, Bool.and_eq_true] at h ⊢
  refine ⟨⟨isEqResAdt_adtsExt h.1.1, isEqModeAdt_adtsExt h.1.2⟩, ?_⟩
  cases hg : Δ[sId]? with
  | none => simp [hg] at h
  | some adt =>
    rw [hg] at h
    rw [getElem?_append_of_some hg]
    exact h.2

mutual
private theorem noEqualsHookPoly_adtsExt {Δ Δ' : Adts} (isNow : Bool) :
    ∀ (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) {t : Ty},
      noEqualsHookPoly Δ isNow allowTVars seenAdts fuel t = true →
      noEqualsHookPoly (Δ ++ Δ') isNow allowTVars seenAdts fuel t = true
  | _, _, 0, _, h => by simp [noEqualsHookPoly] at h
  | _, _, _ + 1, .num, _ | _, _, _ + 1, .str, _ | _, _, _ + 1, .singStr _, _ | _, _, _ + 1, .bool, _
  | _, _, _ + 1, .nothing, _ | _, _, _ + 1, .bot, _ | _, _, _ + 1, .arrow _ _, _ | _, _, _ + 1, .meth _ _, _
  | _, _, _ + 1, .forall_ _, _ | _, _, _ + 1, .forallKey _ _, _ | _, _, _ + 1, .forallRow _ _, _ => by
    simp [noEqualsHookPoly]
  | _, _, _ + 1, .tvar _, h => by simp [noEqualsHookPoly] at h ⊢; exact h
  | _, _, _ + 1, .top, h | _, _, _ + 1, .mu _, h | _, _, _ + 1, .record _, h | _, _, _ + 1, .openRec _, h
  | _, _, _ + 1, .row (.mk _ (.rvar _) _), h | _, _, _ + 1, .table (.mk _ (.rvar _) _), h => by
    simp [noEqualsHookPoly] at h
  | allowTVars, seenAdts, fuel + 1, .ref elem, h => by
    simp [noEqualsHookPoly] at h ⊢
    exact h.imp id (noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel)
  | allowTVars, seenAdts, fuel + 1, .rawArray elem, h => by
    simp [noEqualsHookPoly] at h ⊢
    exact h.imp id (noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel)
  | allowTVars, seenAdts, fuel + 1, .tuple ts, h => by
    simp [noEqualsHookPoly] at h ⊢
    exact noEqualsHookPolyList_adtsExt isNow allowTVars seenAdts fuel h
  | allowTVars, seenAdts, fuel + 1, .row (.mk es .closed _), h => by
    simp [noEqualsHookPoly] at h ⊢
    exact noEqualsHookPolyKeyFields_adtsExt isNow allowTVars seenAdts fuel h
  | allowTVars, seenAdts, fuel + 1, .table (.mk es .closed _), h => by
    simp [noEqualsHookPoly] at h ⊢
    exact noEqualsHookPolyKeyFields_adtsExt isNow allowTVars seenAdts fuel h
  | allowTVars, seenAdts, fuel + 1, .row (.mk es (.slush u) _), h => by
    simp [noEqualsHookPoly] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyKeyFields_adtsExt isNow allowTVars seenAdts fuel h.2⟩
  | allowTVars, seenAdts, fuel + 1, .table (.mk es (.slush u) _), h => by
    simp [noEqualsHookPoly] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyKeyFields_adtsExt isNow allowTVars seenAdts fuel h.2⟩
  | allowTVars, seenAdts, fuel + 1, .data adtId args, h => by
    simp only [noEqualsHookPoly] at h ⊢
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt, getElem?_append_of_some hadt, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, noEqualsHookPolyDataArgs_adtsExt isNow allowTVars seenAdts fuel h.1.2⟩,
        h.2.imp id (noEqualsHookPolyVariants_adtsExt isNow adt.variances.length (adtId :: seenAdts) fuel)⟩
  | allowTVars, seenAdts, fuel + 1, .refine _ _ _ u, h => by
    simp [noEqualsHookPoly] at h ⊢
    exact noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h
  | allowTVars, seenAdts, fuel + 1, .union a b, h => by
    simp [noEqualsHookPoly] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.2⟩

private theorem noEqualsHookPolyList_adtsExt {Δ Δ' : Adts} (isNow : Bool)
    (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    ∀ {ts : List Ty},
      noEqualsHookPolyList Δ isNow allowTVars seenAdts fuel ts = true →
      noEqualsHookPolyList (Δ ++ Δ') isNow allowTVars seenAdts fuel ts = true
  | [], _ => by simp [noEqualsHookPolyList]
  | _ :: _, h => by
    simp [noEqualsHookPolyList] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyList_adtsExt isNow allowTVars seenAdts fuel h.2⟩

private theorem noEqualsHookPolyKeyFields_adtsExt {Δ Δ' : Adts} (isNow : Bool)
    (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    ∀ {es : List (ColKey × Ty)},
      noEqualsHookPolyKeyFields Δ isNow allowTVars seenAdts fuel es = true →
      noEqualsHookPolyKeyFields (Δ ++ Δ') isNow allowTVars seenAdts fuel es = true
  | [], _ => by simp [noEqualsHookPolyKeyFields]
  | (_, _) :: _, h => by
    simp [noEqualsHookPolyKeyFields] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyKeyFields_adtsExt isNow allowTVars seenAdts fuel h.2⟩

private theorem noEqualsHookPolyDataArgs_adtsExt {Δ Δ' : Adts} (isNow : Bool)
    (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    ∀ {args : List (Variance × Ty)},
      noEqualsHookPolyDataArgs Δ isNow allowTVars seenAdts fuel args = true →
      noEqualsHookPolyDataArgs (Δ ++ Δ') isNow allowTVars seenAdts fuel args = true
  | [], _ => by simp [noEqualsHookPolyDataArgs]
  | (_, _) :: _, h => by
    simp only [noEqualsHookPolyDataArgs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1.2⟩,
      noEqualsHookPolyDataArgs_adtsExt isNow allowTVars seenAdts fuel h.2⟩

private theorem noEqualsHookPolyFields_adtsExt {Δ Δ' : Adts} (isNow : Bool)
    (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    ∀ {fs : List (PString × Ty)},
      noEqualsHookPolyFields Δ isNow allowTVars seenAdts fuel fs = true →
      noEqualsHookPolyFields (Δ ++ Δ') isNow allowTVars seenAdts fuel fs = true
  | [], _ => by simp [noEqualsHookPolyFields]
  | (_, _) :: _, h => by
    simp [noEqualsHookPolyFields] at h ⊢
    exact ⟨noEqualsHookPoly_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyFields_adtsExt isNow allowTVars seenAdts fuel h.2⟩

private theorem noEqualsHookPolyVariants_adtsExt {Δ Δ' : Adts} (isNow : Bool)
    (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    ∀ {vs : List VariantDecl},
      noEqualsHookPolyVariants Δ isNow allowTVars seenAdts fuel vs = true →
      noEqualsHookPolyVariants (Δ ++ Δ') isNow allowTVars seenAdts fuel vs = true
  | [], _ => by simp [noEqualsHookPolyVariants]
  | _ :: _, h => by
    simp [noEqualsHookPolyVariants] at h ⊢
    exact ⟨noEqualsHookPolyFields_adtsExt isNow allowTVars seenAdts fuel h.1,
      noEqualsHookPolyVariants_adtsExt isNow allowTVars seenAdts fuel h.2⟩
end

theorem noEqualsHook_adtsExt {Δ Δ' : Adts} {isNow : Bool} {t : Ty}
    (h : noEqualsHook Δ isNow t = true) : noEqualsHook (Δ ++ Δ') isNow t = true :=
  noEqualsHookPoly_adtsExt isNow 0 [] noEqualsHookFuel h

theorem hasType_envExt {Δ Δ' : Adts} {D D' : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ e T →
      HasType (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ => HasType (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => HasTypeArgs (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => HasTypeFields (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => HasTypeRows (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => HasTypeSelectCols (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => HasTypeBodies (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      HasTypeBranches (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ adt tyArgs retTy branches)
  apply hrec
  case t_bvar => intro _ _ _ _ _ _ hg; exact .t_bvar hg
  case t_gvar => intro _ _ _ _ _ _ hd hf hs; exact .t_gvar (getElem?_append_of_some hd) hf hs
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_lam h1 h2 ih
  case t_recLam => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ ih; exact .t_recLam h1 h2 h3 h4 h5 h6 h7 ih
  case t_letrec => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_letrec h1 h2 h3 ih1 ih2
  case t_methVal => intro _ _ _ _ _ _ _ h1 hv h2 hc _ ih; exact .t_methVal h1 hv h2 hc ih
  case t_tyLam => intro _ _ _ _ _ _ hp _ ih; exact .t_tyLam hp ih
  case t_tyApp => intro _ _ _ _ _ _ _ _ h1 h2 h3 ih; exact .t_tyApp ih h1 h2 h3
  case t_keyLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_keyLam hp hw ih
  case t_keyApp => intro _ _ _ _ _ _ _ _ _ hw ha ih; exact .t_keyApp ih hw ha
  case t_rowLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_rowLam hp hw ih
  case t_rowApp => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 ih; exact .t_rowApp ih h1 h2 h3 h4
  case t_fold => intro _ _ _ _ _ _ h1 h2 _ ih; exact .t_fold h1 h2 ih
  case t_unfold => intro _ _ _ _ _ _ _ ih; exact .t_unfold ih
  case t_tuple => intro _ _ _ _ _ _ _ _ ih; exact .t_tuple ih
  case t_tupleGet => intro _ _ _ _ _ _ _ _ _ hg ih; exact .t_tupleGet ih hg
  case t_record => intro _ _ _ _ _ _ _ hd _ ih; exact .t_record hd ih
  case t_record_val => intro _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ _ ih1 ih2; exact .t_record_val h1 h2 h3 h4 h5 ih1 ih2
  case t_getField => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField ih h1 h2
  case t_getFieldDirect => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getFieldDirect ih h1 h2
  case t_getField_meth => intro _ _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField_meth ih h1 h2
  case t_getField_open => intro _ _ _ _ _ _ _ _ h1 _ h2 h3 ih; exact .t_getField_open h1 ih h2 h3
  case t_recExtend_rec => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_recExtend_rec h1 ih1 ih2
  case t_recExtend_open => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_recExtend_open h1 h2 h3 ih1 ih2
  case t_instFields => intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ ih; exact .t_instFields h0 h1 h2 h3 ih
  case t_rowLit => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_rowLit h1 h2 ih
  case t_rowLit1_static => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_static h1 ih1 ih2
  case t_rowLit1_slush => intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_slush h1 ih1 ih2
  case t_rowGet_static => intro _ _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_rowGet_static h1 h2 ih1 ih2
  case t_rowGet_slush => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowGet_slush ih1 ih2
  case t_rowGet_slush_apart => intro _ _ _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowGet_slush_apart h1 ih1 ih2
  case t_rowHas => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowHas ih1 ih2
  case t_rowColCount => intro _ _ _ _ _ _ _ ih; exact .t_rowColCount ih
  case t_rowColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowColNameN ih1 ih2
  case t_tableLit => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih; exact .t_tableLit h1 h2 h3 h4 h5 ih
  case t_tableEmpty1_static => intro _ _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_static h1 h2 h3 ih
  case t_tableEmpty1_slush => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_slush h1 h2 h3 ih
  case t_tableEmptyFromRow => intro _ _ _ _ _ _ _ ih; exact .t_tableEmptyFromRow ih
  case t_tableLen => intro _ _ _ _ _ _ _ ih; exact .t_tableLen ih
  case t_tableColCount => intro _ _ _ _ _ _ _ ih; exact .t_tableColCount ih
  case t_tableColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableColNameN ih1 ih2
  case t_tableRowN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRowN ih1 ih2
  case t_tableCell_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableCell_static h1 h2 ih1 ih2 ih3
  case t_tableCell_slush => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush ih1 ih2 ih3
  case t_tableCell_slush_apart => intro _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush_apart h1 ih1 ih2 ih3
  case t_tableCellIndex => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCellIndex ih1 ih2 ih3
  case t_tableRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRow ih1 ih2
  case t_tableEmpty => intro _ _ _ _ _ _ _ ih; exact .t_tableEmpty ih
  case t_tableAddRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableAddRow ih1 ih2
  case t_tableStack => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableStack ih1 ih2
  case t_tableHConcat_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableHConcat_static h1 h2 h3 ih1 ih2
  case t_tableHConcat_slush => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_tableHConcat_slush h1 ih1 ih2
  case t_tableReplaceCol_static => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_static h1 h2 h3 ih1 ih2 ih3
  case t_tableReplaceCol_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_slush h1 h2 ih1 ih2 ih3
  case t_tableDrop_static => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_static h1 h2 ih1 ih2
  case t_tableDrop_slush => intro _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_slush h1 h2 ih1 ih2
  case t_tableRename_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableRename_static h1 h2 h3 ih1 ih2 ih3
  case t_tableRename_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableRename_slush h1 h2 ih1 ih2 ih3
  case t_tableSelect_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2; exact .t_tableSelect_static h1 h2 h3 h4 ih1 ih2
  case t_tableSelect_slush => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableSelect_slush h1 h2 h3 ih1 ih2
  case t_refVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_refVal hloc h1 h2 h3
  case t_allocRef => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_allocRef h1 h2 h3 ih
  case t_allocUninit => intro _ _ _ _ _ h1 h2 h3; exact .t_allocUninit h1 h2 h3
  case t_deref => intro _ _ _ _ _ _ _ ih; exact .t_deref ih
  case t_setRef => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_setRef ih1 ih2
  case t_arrVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_arrVal hloc h1 h2 h3
  case t_rawArrayLit => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_rawArrayLit h1 h2 h3 ih
  case t_rawArrayOf => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_rawArrayOf h1 h2 h3 ih1 ih2
  case t_rawArrayGet => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rawArrayGet ih1 ih2
  case t_rawArraySet => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_rawArraySet ih1 ih2 ih3
  case t_rawArrayLen => intro _ _ _ _ _ _ _ ih; exact .t_rawArrayLen ih
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ ih
    exact .t_adtCtor (getElem?_append_of_some h1) h2 h3 h4 h5 h6 ih
  case t_cases_exhaustive =>
    intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ hc ih1 ih2
    exact .t_cases_exhaustive (getElem?_append_of_some h1) h2 h3 h4 h5 h6 h7 ih1 ih2 hc
  case t_cases_else =>
    intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ _ ih1 ih2 ih3
    exact .t_cases_else (getElem?_append_of_some h1) h2 h3 h4 h5 h6 h7 ih1 ih2 ih3
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ih
    exact .t_isAdt (Nat.lt_of_lt_of_le hlt (by simp)) ih
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ h1 h2 _ ih
    exact .t_isVariant (getElem?_append_of_some h1) h2 ih
  case t_asTag =>
    intro _ _ _ _ tag _ _ hvalid _ _ ih1 ih2
    have hvalid' : validGroundTag (Δ ++ Δ') tag = true := by
      cases tag with
      | adt0 adtId =>
        simp [validGroundTag] at hvalid ⊢
        cases hadt : Δ[adtId]? with
        | none => simp [hadt] at hvalid
        | some adt =>
          simp [hadt] at hvalid
          simp [getElem?_append_of_some hadt, hvalid]
      | _ => rfl
    exact .t_asTag hvalid' ih1 ih2
  case t_app => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_app ih1 ih2
  case t_primApp => intro _ _ _ _ _ _ _ _ h0 h1 _ ih; exact .t_primApp h0 h1 ih
  case t_structEq2 =>
    intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2
    refine .t_structEq2 h1 ?_ h3 h4 ih1 ih2
    simp only [Bool.or_eq_true] at h2 ⊢
    exact h2.imp noEqualsHook_adtsExt noEqualsHook_adtsExt
  case t_structWithin3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih0 ih1 ih2
    refine .t_structWithin3 h1 ?_ h3 h4 ih0 ih1 ih2
    simp only [Bool.or_eq_true] at h2 ⊢
    exact h2.imp noEqualsHook_adtsExt noEqualsHook_adtsExt
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ h1 _ ih
    exact .t_eqStep (isEqStepAdt_adtsExt h1) ih
  case t_let => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_let h1 h2 ih1 ih2
  case t_if => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_if ih1 ih2 ih3
  case t_seq => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_seq ih1 ih2
  case t_sub => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_sub ih h1 h2
  case t_tryCatch => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tryCatch ih1 ih2
  case t_raise => intro _ _ _ _ _ _ ih; exact .t_raise ih
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ hri ih1 ih2
    exact .t_refineCast h1 h2 ih1 ih2 (RefineTypeInv.cast_adtsExt hri)
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 _ _ hri ih1 ih2
    exact .t_refineCheck hv h1 h2 ih1 ih2 (RefineTypeInv.check_adtsExt hri)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv h1 h2 _ hri ih
    exact .t_refine_val hv h1 h2 ih (RefineTypeInv.val_adtsExt hri)
  case t_subsumption => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_subsumption ih h1 h2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ hp _ _ ih1 ih2; exact .cons hp ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ hv _ _ ih1 ih2; exact .cons hv ih1 ih2
  exact h

theorem hasTypeArgs_envExt {Δ Δ' : Adts} {D D' : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es ts →
      HasTypeArgs (Δ ++ Δ') (D ++ D') ST tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [], .nil => .nil
  | _, _, _, _, _ :: _, _ :: _, .cons h hs => .cons (hasType_envExt h) (hasTypeArgs_envExt hs)

theorem hasType_adtsExt {Δ Δ' : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : HasType Δ D ST tvars ΓK ΓR Γ e T) :
    HasType (Δ ++ Δ') D ST tvars ΓK ΓR Γ e T := by
  have h' : HasType (Δ ++ Δ') (D ++ []) ST tvars ΓK ΓR Γ e T := hasType_envExt h
  simpa using h'

theorem hasType_defsExt {Δ : Adts} {D D' : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : HasType Δ D ST tvars ΓK ΓR Γ e T) :
    HasType Δ (D ++ D') ST tvars ΓK ΓR Γ e T := by
  have h' : HasType (Δ ++ []) (D ++ D') ST tvars ΓK ΓR Γ e T := hasType_envExt h
  simpa using h'

private theorem lookup_sameDefTys :
    ∀ {D1 D2 : Defs} {i : Nat} {d1 : DefEntry},
      D1.map (·.ty) = D2.map (·.ty) → D1[i]? = some d1 →
      ∃ d2, D2[i]? = some d2 ∧ d2.ty = d1.ty
  | [], _, _, _, _, hd1 => by simp at hd1
  | _ :: _, [], _, _, hsame, _ => by simp at hsame
  | _ :: _, x2 :: _, 0, _, hsame, hd1 => by
    simp only [List.map_cons, List.cons.injEq] at hsame
    simp at hd1; subst hd1
    exact ⟨x2, rfl, hsame.1.symm⟩
  | _ :: xs1, _ :: xs2, _ + 1, _, hsame, hd1 => by
    simp only [List.map_cons, List.cons.injEq] at hsame
    simp at hd1
    exact lookup_sameDefTys (D1 := xs1) (D2 := xs2) hsame.2 hd1

theorem hasType_sameDefTys {Δ : Adts} {D1 D2 : Defs} {ST : StoreTy}
    (hsame : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ D1 ST tvars ΓK ΓR Γ e T →
      HasType Δ D2 ST tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ D1 ST RI
    (fun tvars ΓK ΓR Γ e T _ => HasType Δ D2 ST tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => HasTypeArgs Δ D2 ST tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => HasTypeFields Δ D2 ST tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => HasTypeRows Δ D2 ST tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => HasTypeSelectCols Δ D2 ST tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => HasTypeBodies Δ D2 ST tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      HasTypeBranches Δ D2 ST tvars ΓK ΓR Γ adt tyArgs retTy branches)
  apply hrec
  case t_bvar => intro _ _ _ _ _ _ hg; exact .t_bvar hg
  case t_gvar =>
    intro _ _ _ _ _ _ hd hf hs
    obtain ⟨d2, hd2, hty⟩ := lookup_sameDefTys hsame hd
    rw [← hty] at hf hs ⊢
    exact .t_gvar hd2 hf hs
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_lam h1 h2 ih
  case t_recLam => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ ih; exact .t_recLam h1 h2 h3 h4 h5 h6 h7 ih
  case t_letrec => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_letrec h1 h2 h3 ih1 ih2
  case t_methVal => intro _ _ _ _ _ _ _ h1 hv h2 hc _ ih; exact .t_methVal h1 hv h2 hc ih
  case t_tyLam => intro _ _ _ _ _ _ hp _ ih; exact .t_tyLam hp ih
  case t_tyApp => intro _ _ _ _ _ _ _ _ h1 h2 h3 ih; exact .t_tyApp ih h1 h2 h3
  case t_keyLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_keyLam hp hw ih
  case t_keyApp => intro _ _ _ _ _ _ _ _ _ hw ha ih; exact .t_keyApp ih hw ha
  case t_rowLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_rowLam hp hw ih
  case t_rowApp => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 ih; exact .t_rowApp ih h1 h2 h3 h4
  case t_fold => intro _ _ _ _ _ _ h1 h2 _ ih; exact .t_fold h1 h2 ih
  case t_unfold => intro _ _ _ _ _ _ _ ih; exact .t_unfold ih
  case t_tuple => intro _ _ _ _ _ _ _ _ ih; exact .t_tuple ih
  case t_tupleGet => intro _ _ _ _ _ _ _ _ _ hg ih; exact .t_tupleGet ih hg
  case t_record => intro _ _ _ _ _ _ _ hd _ ih; exact .t_record hd ih
  case t_record_val => intro _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ _ ih1 ih2; exact .t_record_val h1 h2 h3 h4 h5 ih1 ih2
  case t_getField => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField ih h1 h2
  case t_getFieldDirect => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getFieldDirect ih h1 h2
  case t_getField_meth => intro _ _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField_meth ih h1 h2
  case t_getField_open => intro _ _ _ _ _ _ _ _ h1 _ h2 h3 ih; exact .t_getField_open h1 ih h2 h3
  case t_recExtend_rec => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_recExtend_rec h1 ih1 ih2
  case t_recExtend_open => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_recExtend_open h1 h2 h3 ih1 ih2
  case t_instFields => intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ ih; exact .t_instFields h0 h1 h2 h3 ih
  case t_rowLit => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_rowLit h1 h2 ih
  case t_rowLit1_static => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_static h1 ih1 ih2
  case t_rowLit1_slush => intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_slush h1 ih1 ih2
  case t_rowGet_static => intro _ _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_rowGet_static h1 h2 ih1 ih2
  case t_rowGet_slush => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowGet_slush ih1 ih2
  case t_rowGet_slush_apart => intro _ _ _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowGet_slush_apart h1 ih1 ih2
  case t_rowHas => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowHas ih1 ih2
  case t_rowColCount => intro _ _ _ _ _ _ _ ih; exact .t_rowColCount ih
  case t_rowColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowColNameN ih1 ih2
  case t_tableLit => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih; exact .t_tableLit h1 h2 h3 h4 h5 ih
  case t_tableEmpty1_static => intro _ _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_static h1 h2 h3 ih
  case t_tableEmpty1_slush => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_slush h1 h2 h3 ih
  case t_tableEmptyFromRow => intro _ _ _ _ _ _ _ ih; exact .t_tableEmptyFromRow ih
  case t_tableLen => intro _ _ _ _ _ _ _ ih; exact .t_tableLen ih
  case t_tableColCount => intro _ _ _ _ _ _ _ ih; exact .t_tableColCount ih
  case t_tableColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableColNameN ih1 ih2
  case t_tableRowN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRowN ih1 ih2
  case t_tableCell_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableCell_static h1 h2 ih1 ih2 ih3
  case t_tableCell_slush => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush ih1 ih2 ih3
  case t_tableCell_slush_apart => intro _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush_apart h1 ih1 ih2 ih3
  case t_tableCellIndex => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCellIndex ih1 ih2 ih3
  case t_tableRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRow ih1 ih2
  case t_tableEmpty => intro _ _ _ _ _ _ _ ih; exact .t_tableEmpty ih
  case t_tableAddRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableAddRow ih1 ih2
  case t_tableStack => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableStack ih1 ih2
  case t_tableHConcat_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableHConcat_static h1 h2 h3 ih1 ih2
  case t_tableHConcat_slush => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_tableHConcat_slush h1 ih1 ih2
  case t_tableReplaceCol_static => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_static h1 h2 h3 ih1 ih2 ih3
  case t_tableReplaceCol_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_slush h1 h2 ih1 ih2 ih3
  case t_tableDrop_static => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_static h1 h2 ih1 ih2
  case t_tableDrop_slush => intro _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_slush h1 h2 ih1 ih2
  case t_tableRename_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableRename_static h1 h2 h3 ih1 ih2 ih3
  case t_tableRename_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableRename_slush h1 h2 ih1 ih2 ih3
  case t_tableSelect_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2; exact .t_tableSelect_static h1 h2 h3 h4 ih1 ih2
  case t_tableSelect_slush => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableSelect_slush h1 h2 h3 ih1 ih2
  case t_refVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_refVal hloc h1 h2 h3
  case t_allocRef => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_allocRef h1 h2 h3 ih
  case t_allocUninit => intro _ _ _ _ _ h1 h2 h3; exact .t_allocUninit h1 h2 h3
  case t_deref => intro _ _ _ _ _ _ _ ih; exact .t_deref ih
  case t_setRef => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_setRef ih1 ih2
  case t_arrVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_arrVal hloc h1 h2 h3
  case t_rawArrayLit => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_rawArrayLit h1 h2 h3 ih
  case t_rawArrayOf => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_rawArrayOf h1 h2 h3 ih1 ih2
  case t_rawArrayGet => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rawArrayGet ih1 ih2
  case t_rawArraySet => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_rawArraySet ih1 ih2 ih3
  case t_rawArrayLen => intro _ _ _ _ _ _ _ ih; exact .t_rawArrayLen ih
  case t_adtCtor => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ ih; exact .t_adtCtor h1 h2 h3 h4 h5 h6 ih
  case t_cases_exhaustive => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ hc ih1 ih2; exact .t_cases_exhaustive h1 h2 h3 h4 h5 h6 h7 ih1 ih2 hc
  case t_cases_else => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ _ ih1 ih2 ih3; exact .t_cases_else h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3
  case t_isAdt => intro _ _ _ _ _ _ hlt _ ih; exact .t_isAdt hlt ih
  case t_isVariant => intro _ _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_isVariant h1 h2 ih
  case t_asTag => intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_asTag h1 ih1 ih2
  case t_app => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_app ih1 ih2
  case t_primApp => intro _ _ _ _ _ _ _ _ h0 h1 _ ih; exact .t_primApp h0 h1 ih
  case t_structEq2 => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2; exact .t_structEq2 h1 h2 h3 h4 ih1 ih2
  case t_structWithin3 => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih0 ih1 ih2; exact .t_structWithin3 h1 h2 h3 h4 ih0 ih1 ih2
  case t_eqStep => intro _ _ _ _ _ _ _ _ h1 _ ih; exact .t_eqStep h1 ih
  case t_let => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_let h1 h2 ih1 ih2
  case t_if => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_if ih1 ih2 ih3
  case t_seq => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_seq ih1 ih2
  case t_sub => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_sub ih h1 h2
  case t_tryCatch => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tryCatch ih1 ih2
  case t_raise => intro _ _ _ _ _ _ ih; exact .t_raise ih
  case t_refineCast => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ hri ih1 ih2; exact .t_refineCast h1 h2 ih1 ih2 hri
  case t_refineCheck => intro _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 _ _ hri ih1 ih2; exact .t_refineCheck hv h1 h2 ih1 ih2 hri
  case t_refine_val => intro _ _ _ _ _ _ _ _ _ hv h1 h2 _ hri ih; exact .t_refine_val hv h1 h2 ih hri
  case t_subsumption => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_subsumption ih h1 h2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ hp _ _ ih1 ih2; exact .cons hp ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ hv _ _ ih1 ih2; exact .cons hv ih1 ih2
  exact h

private theorem wellTypedCell_envExt {Δ Δ' : Adts} {D D' : Defs} {ST : StoreTy}
    {ct : CellTy} {cell : StoreCell}
    (hc : WellTypedCell Δ D ST ct cell) : WellTypedCell (Δ ++ Δ') (D ++ D') ST ct cell := by
  cases hc with
  | wt_ref_none h1 h2 h3 => exact .wt_ref_none h1 h2 h3
  | wt_ref_some h1 h2 h3 hv ht => exact .wt_ref_some h1 h2 h3 hv (hasType_envExt ht)
  | wt_arr h1 h2 h3 hvs hts => exact .wt_arr h1 h2 h3 hvs (hasTypeArgs_envExt hts)

theorem wellTypedStore_envExt {Δ Δ' : Adts} {D D' : Defs} {ST : StoreTy} {σ : Store}
    (hwt : WellTypedStore Δ D ST σ) : WellTypedStore (Δ ++ Δ') (D ++ D') ST σ := by
  refine ⟨hwt.1, fun loc ct hloc => ?_⟩
  obtain ⟨cell, hcell, hc⟩ := hwt.2 loc ct hloc
  exact ⟨cell, hcell, wellTypedCell_envExt hc⟩

theorem wellTypedStore_defsExt {Δ : Adts} {D D' : Defs} {ST : StoreTy} {σ : Store}
    (hwt : WellTypedStore Δ D ST σ) : WellTypedStore Δ (D ++ D') ST σ := by
  have hwt' : WellTypedStore (Δ ++ []) (D ++ D') ST σ := wellTypedStore_envExt hwt
  simpa using hwt'

theorem wfDefsAt_adtsExt {Δ Δ' : Adts} {D : Defs} {ST : StoreTy}
    (h : WfDefsAt Δ D ST) : WfDefsAt (Δ ++ Δ') D ST := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  exact ⟨h1, h2, wfTy_adtsExt h3, hasType_adtsExt h4⟩

theorem wfDefsAt_envExt {Δ Δ' : Adts} {D D' : Defs} {ST : StoreTy}
    (hD : WfDefsAt Δ D ST)
    (hD' : ∀ d ∈ D',
      isVal d.body = true ∧
      freeFrom 0 0 0 d.ty = true ∧
      WfTy (Δ ++ Δ') 0 [] [] d.ty = true ∧
      HasType (Δ ++ Δ') (D ++ D') ST 0 [] [] [] d.body d.ty) :
    WfDefsAt (Δ ++ Δ') (D ++ D') ST := by
  intro d hd
  cases List.mem_append.mp hd with
  | inl hm =>
    obtain ⟨h1, h2, h3, h4⟩ := hD d hm
    exact ⟨h1, h2, wfTy_adtsExt h3, hasType_envExt h4⟩
  | inr hm =>
    exact hD' d hm

theorem wfDefsAt_defsExt {Δ : Adts} {D D' : Defs} {ST : StoreTy}
    (hD : WfDefsAt Δ D ST)
    (hD' : ∀ d ∈ D',
      isVal d.body = true ∧
      freeFrom 0 0 0 d.ty = true ∧
      WfTy Δ 0 [] [] d.ty = true ∧
      HasType Δ (D ++ D') ST 0 [] [] [] d.body d.ty) :
    WfDefsAt Δ (D ++ D') ST := by
  intro d hd
  cases List.mem_append.mp hd with
  | inl hm =>
    obtain ⟨h1, h2, h3, h4⟩ := hD d hm
    exact ⟨h1, h2, h3, hasType_defsExt h4⟩
  | inr hm =>
    exact hD' d hm

end

def evalStepsRem : Nat → Adts → Defs → Store → Nat → Expr → EvalResult × Nat × Nat
  | 0, _, _, σ, alloc, e =>
    if isVal e then (.val σ e, 0, alloc) else (.outOfFuel, 0, alloc)
  | fuel + 1, Δ, D, σ, alloc, e =>
    if isVal e then (.val σ e, fuel + 1, alloc)
    else
      match stepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => evalStepsRem fuel Δ D σ' alloc' e'
      | some (_, alloc', .err err _) => (.dynErr err, fuel, alloc')
      | none => (.stuck, fuel, alloc)

def evalTopDecls : Nat → Adts → Defs → Store → Nat → List TopDecl →
    Except EvalResult (Defs × Store × Nat × Nat)
  | fuel, _, D_rt, σ, alloc, [] => .ok (D_rt, σ, fuel, alloc)
  | fuel, Δ, D_rt, σ, alloc, .funGroup fg :: rest =>
    evalTopDecls fuel Δ (D_rt ++ fg) σ alloc rest
  | fuel, Δ, D_rt, σ, alloc, .valDecl ty init :: rest =>
    match evalStepsRem fuel Δ D_rt σ alloc (.sub init ty) with
    | (.val σ' v, remFuel, alloc') =>
      evalTopDecls remFuel Δ (D_rt ++ [{ ty := ty, body := v }]) σ' alloc' rest
    | (other, _, _) => .error other

def evalDAG (fuel : Nat) (mods : List ModuleUnit) (leaf : ModuleUnit) : EvalResult :=
  let allMods := mods ++ [leaf]
  let Δ_all := allMods.foldl (fun acc m => acc ++ m.adts) []
  let allDecls := allMods.foldl (fun acc m => acc ++ m.decls) []
  match evalTopDecls fuel Δ_all [] [] 1 allDecls with
  | .error r => r
  | .ok (D_rt, σ', remFuel, alloc') =>
    match leaf.main with
    | some (mainE, _) => evalSteps remFuel Δ_all D_rt σ' alloc' mainE
    | none => .val σ' (.lit .nothing)

section
set_option linter.unusedSectionVars false
variable [RI : RefineTypeInv] [RSI : RefineSubstInv]

inductive WfTopDecls (Δ : Adts) : Defs → List TopDecl → Defs → Prop where
  | nil {D_sig} :
      WfTopDecls Δ D_sig [] D_sig
  | cons_funGroup {D_sig fg rest D_out} :
      (∀ d ∈ fg,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ (D_sig ++ fg) [] 0 [] [] [] d.body d.ty) →
      WfTopDecls Δ (D_sig ++ fg) rest D_out →
      WfTopDecls Δ D_sig (.funGroup fg :: rest) D_out
  | cons_valDecl {D_sig ty init rest D_out} :
      freeFrom 0 0 0 ty = true →
      WfTy Δ 0 [] [] ty = true →
      HasType Δ D_sig [] 0 [] [] [] init ty →
      WfTopDecls Δ (D_sig ++ [{ ty := ty, body := .lit .nothing }]) rest D_out →
      WfTopDecls Δ D_sig (.valDecl ty init :: rest) D_out

def WfModuleMain (Δ : Adts) (D : Defs) : Option (Expr × Ty) → Prop
  | none => True
  | some (mainE, mainTy) =>
    freeFrom 0 0 0 mainTy = true ∧
    WfTy Δ 0 [] [] mainTy = true ∧
    HasType Δ D [] 0 [] [] [] mainE mainTy

theorem wfTopDecls_adtsExt {Δ Δ' : Adts} :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      WfTopDecls Δ D_sig decls D_out →
      WfTopDecls (Δ ++ Δ') D_sig decls D_out
  | _, [], _, .nil => .nil
  | _, .funGroup _ :: _, _, .cons_funGroup hfg hrest =>
    .cons_funGroup
      (fun d hd =>
        let ⟨h1, h2, h3, h4⟩ := hfg d hd
        ⟨h1, h2, wfTy_adtsExt h3, hasType_adtsExt h4⟩)
      (wfTopDecls_adtsExt hrest)
  | _, .valDecl _ _ :: _, _, .cons_valDecl hf hw hi hrest =>
    .cons_valDecl hf (wfTy_adtsExt hw) (hasType_adtsExt hi) (wfTopDecls_adtsExt hrest)

theorem wfTopDecls_append {Δ : Adts} :
    ∀ {D0 D1 D2 : Defs} {ds1 ds2 : List TopDecl},
      WfTopDecls Δ D0 ds1 D1 →
      WfTopDecls Δ D1 ds2 D2 →
      WfTopDecls Δ D0 (ds1 ++ ds2) D2
  | _, _, _, [], _, .nil, h2 => h2
  | _, _, _, .funGroup _ :: _, _, .cons_funGroup hfg hrest, h2 =>
    .cons_funGroup hfg (wfTopDecls_append hrest h2)
  | _, _, _, .valDecl _ _ :: _, _, .cons_valDecl hf hw hi hrest, h2 =>
    .cons_valDecl hf hw hi (wfTopDecls_append hrest h2)

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem checkerRefineInv_of_prefix {R R_ext : Refines} [CheckerRefineInv (R ++ R_ext)] :
    CheckerRefineInv R :=
  { cast_ok := fun hrd => CheckerRefineInv.cast_ok (R := R ++ R_ext) (getElem?_append_of_some hrd) }

theorem checkTopDecls_sound {Δ : Adts} {R : Refines} [CheckerRefineInv R] (hwfΔ : WfAdts Δ) :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      checkTopDecls Δ R D_sig decls = .ok D_out →
      WfTopDecls Δ D_sig decls D_out
  | _, [], _, h => by
    cases h
    exact .nil
  | _, .funGroup fg :: rest, _, h => by
    unfold checkTopDecls at h
    obtain ⟨_, hdefs, hrest⟩ := bind_ok_inv h
    exact .cons_funGroup (checkDefList_sound hwfΔ hdefs) (checkTopDecls_sound hwfΔ hrest)
  | _, .valDecl ty init :: rest, _, h => by
    unfold checkTopDecls at h
    split at h
    · rename_i hcond0
      simp only [Bool.and_eq_true] at hcond0
      rcases hcond0 with ⟨⟨⟨_, hfree⟩, hwfT⟩, _⟩
      obtain ⟨actual, hsynth, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        obtain ⟨htInit, hsepAct⟩ := synthExpr_sound hwfΔ rfl rfl rfl hsynth
        have htSub : HasType Δ _ [] 0 [] [] [] init ty :=
          .t_subsumption htInit hfree (strictSubCheck_sepSub rfl hsepAct (wfTy_to_sepTy hwfT) hsub)
        exact .cons_valDecl hfree hwfT htSub (checkTopDecls_sound hwfΔ hrest)
      · cases hrest
    · cases h

theorem wfTopDecls_prefixTys {Δ : Adts} :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      WfTopDecls Δ D_sig decls D_out →
      ∃ tail, D_sig.map (·.ty) ++ tail = D_out.map (·.ty)
  | _, [], _, .nil => ⟨[], List.append_nil _⟩
  | _, .funGroup fg :: _, _, .cons_funGroup _ hrest => by
    obtain ⟨tail, h⟩ := wfTopDecls_prefixTys hrest
    exact ⟨fg.map (·.ty) ++ tail, by rw [← List.append_assoc, ← List.map_append, h]⟩
  | _, .valDecl ty _ :: _, _, .cons_valDecl _ _ _ hrest => by
    obtain ⟨tail, h⟩ := wfTopDecls_prefixTys hrest
    exact ⟨[ty] ++ tail, by rw [← List.append_assoc, ← h]; simp [List.map_append]⟩

theorem wfHooksAt_of_prefixTys {Δ : Adts} {D_sub D_full : Defs} {tail : List Ty}
    (hfull : WfHooksAt Δ D_full)
    (hpre : D_sub.map (·.ty) ++ tail = D_full.map (·.ty)) :
    WfHooksAt Δ D_sub := by
  intro adtId adt hk d hadt hhook hd
  have hsubTy : (D_sub.map (·.ty))[hk.defIdx]? = some d.ty := by simp [hd]
  have hfullTy : (D_full.map (·.ty))[hk.defIdx]? = some d.ty := by
    rw [← hpre]; exact getElem?_append_of_some hsubTy
  simp only [List.getElem?_map] at hfullTy
  cases hdf : D_full[hk.defIdx]? with
  | none => simp [hdf] at hfullTy
  | some df =>
    simp only [hdf, Option.map_some, Option.some.injEq] at hfullTy
    exact hfullTy.symm.trans (hfull adtId adt hk df hadt hhook hdf)

theorem checkModuleInEnv_sound {Δ : Adts} {R : Refines} {D_sig : Defs} {m : ModuleUnit}
    {Δ_out : Adts} {R_out : Refines} {D_out : Defs} [hCRI : CheckerRefineInv R_out]
    (h : checkModuleInEnv Δ R D_sig m = .ok (Δ_out, R_out, D_out)) :
    m.baseAdts = Δ.length ∧
    m.baseRefines = R.length ∧
    m.baseDefs = D_sig.length ∧
    Δ_out = Δ ++ m.adts ∧
    R_out = R ++ m.refines ∧
    WfAdts Δ_out ∧
    WfRefines Δ_out R_out ∧
    WfHooksAt Δ_out D_out ∧
    WfRefinePredsAt R_out D_out ∧
    WfTopDecls Δ_out D_sig m.decls D_out ∧
    WfModuleMain Δ_out D_out m.main := by
  dsimp only [checkModuleInEnv] at h
  split at h
  · rename_i hoff0
    simp only [Bool.and_eq_true, beq_iff_eq] at hoff0
    rcases hoff0 with ⟨⟨hoffA, hoffR⟩, hoffD⟩
    split at h
    · rename_i hwfAR
      simp only [Bool.and_eq_true] at hwfAR
      rcases hwfAR with ⟨hwfΔ', hwfR'⟩
      obtain ⟨D_top, htop, hhookB⟩ := bind_ok_inv h
      have hRoutEq : R_out = R ++ m.refines := by
        split at hhookB
        · cases hm0 : m.main with
          | none => rw [hm0] at hhookB; cases hhookB; rfl
          | some p0 =>
            rcases p0 with ⟨me0, mt0⟩
            rw [hm0] at hhookB
            dsimp only at hhookB
            split at hhookB
            · obtain ⟨_, _, hmsB0⟩ := bind_ok_inv hhookB
              split at hmsB0 <;> cases hmsB0; rfl
            · cases hhookB
        · cases hhookB
      have _ : CheckerRefineInv (R ++ m.refines) := hRoutEq ▸ hCRI
      have hwfTop := checkTopDecls_sound hwfΔ' htop
      split at hhookB
      · rename_i hpost
        simp only [Bool.and_eq_true] at hpost
        rcases hpost with ⟨⟨_, hhooks⟩, hrefDefs⟩
        have hwfHooks := checkHooksInDefs_sound hhooks
        have hwfRefPreds := checkRefinesInDefs_sound hrefDefs
        cases hm : m.main with
        | none =>
          rw [hm] at hhookB
          cases hhookB
          exact ⟨hoffA, hoffR, hoffD, rfl, rfl, hwfΔ', hwfR', hwfHooks, hwfRefPreds, hwfTop, trivial⟩
        | some pair =>
          rcases pair with ⟨mainE, mainTy⟩
          rw [hm] at hhookB
          dsimp only at hhookB
          split at hhookB
          · rename_i hmcond0
            simp only [Bool.and_eq_true] at hmcond0
            rcases hmcond0 with ⟨⟨⟨_, hmfree⟩, hmwf⟩, _⟩
            obtain ⟨mTy, hmsynth, hmsubB⟩ := bind_ok_inv hhookB
            split at hmsubB
            · rename_i hmsub
              cases hmsubB
              obtain ⟨htM, hsepM⟩ := synthExpr_sound hwfΔ' rfl rfl rfl hmsynth
              have htMain : HasType (Δ ++ m.adts) D_out [] 0 [] [] [] mainE mainTy :=
                .t_subsumption htM hmfree (strictSubCheck_sepSub rfl hsepM (wfTy_to_sepTy hmwf) hmsub)
              exact ⟨hoffA, hoffR, hoffD, rfl, rfl, hwfΔ', hwfR', hwfHooks, hwfRefPreds, hwfTop, hmfree, hmwf, htMain⟩
            · cases hmsubB
          · cases hhookB
      · cases hhookB
    · cases h
  · cases h

private theorem checkModuleList_sound {R_out : Refines} [hCRIOut : CheckerRefineInv R_out] :
    ∀ {ms : List ModuleUnit} {Δ Δ_out : Adts} {R : Refines} {D_sig D_out : Defs} {accDecls : List TopDecl},
      WfAdts Δ →
      WfRefines Δ R →
      WfHooksAt Δ D_sig →
      WfRefinePredsAt R D_sig →
      WfTopDecls Δ [] accDecls D_sig →
      checkModuleList Δ R D_sig ms = .ok (Δ_out, R_out, D_out) →
      Δ_out = ms.foldl (fun acc m => acc ++ m.adts) Δ ∧
      R_out = ms.foldl (fun acc m => acc ++ m.refines) R ∧
      WfAdts Δ_out ∧
      WfRefines Δ_out R_out ∧
      WfHooksAt Δ_out D_out ∧
      WfRefinePredsAt R_out D_out ∧
      WfTopDecls Δ_out [] (ms.foldl (fun acc m => acc ++ m.decls) accDecls) D_out
  | [], _, _, _, _, _, _, hwfΔ, hwfR, hwfH, hwfRP, hacc, h => by
    cases h
    exact ⟨rfl, rfl, hwfΔ, hwfR, hwfH, hwfRP, hacc⟩
  | m :: ms, Δ, Δ_out, R, D_sig, D_out, accDecls, _, _, _, _, hacc, h => by
    unfold checkModuleList at h
    obtain ⟨⟨Δ', R', D'⟩, hm, hrest⟩ := bind_ok_inv h
    dsimp only at hrest
    have hRoutTail : ∃ tail, R' ++ tail = R_out := by
      clear h hacc hm
      induction ms generalizing Δ' R' D' with
      | nil => cases hrest; exact ⟨[], List.append_nil _⟩
      | cons m2 ms2 ih =>
        unfold checkModuleList at hrest
        obtain ⟨⟨Δ2, R2, D2⟩, hm2, hrest2⟩ := bind_ok_inv hrest
        dsimp only at hrest2
        have hR2 : R2 = R' ++ m2.refines := by
          dsimp only [checkModuleInEnv] at hm2
          split at hm2
          · split at hm2
            · obtain ⟨_, _, hb2⟩ := bind_ok_inv hm2
              split at hb2
              · cases hmn : m2.main with
                | none => rw [hmn] at hb2; cases hb2; rfl
                | some p2 =>
                  rcases p2 with ⟨_, _⟩; rw [hmn] at hb2; dsimp only at hb2
                  split at hb2
                  · obtain ⟨_, _, hs2⟩ := bind_ok_inv hb2; split at hs2 <;> cases hs2; rfl
                  · cases hb2
              · cases hb2
            · cases hm2
          · cases hm2
        obtain ⟨t2, ht2⟩ := ih Δ2 R2 D2 hrest2
        exact ⟨m2.refines ++ t2, by rw [← List.append_assoc, ← hR2]; exact ht2⟩
    obtain ⟨rTail, hrTail⟩ := hRoutTail
    have _ : CheckerRefineInv (R' ++ rTail) := hrTail ▸ hCRIOut
    have _ : CheckerRefineInv R' := checkerRefineInv_of_prefix (R := R') (R_ext := rTail)
    obtain ⟨_, _, _, rfl, rfl, hwfΔ', hwfR', hwfH', hwfRP', htopM, _⟩ := checkModuleInEnv_sound hm
    have hacc' : WfTopDecls (Δ ++ m.adts) [] (accDecls ++ m.decls) D' :=
      wfTopDecls_append (wfTopDecls_adtsExt hacc) htopM
    exact checkModuleList_sound (ms := ms) (Δ := Δ ++ m.adts) (R := R ++ m.refines) hwfΔ' hwfR' hwfH' hwfRP' hacc' hrest

private theorem checkModuleList_append :
    ∀ (ms1 ms2 : List ModuleUnit) (Δ : Adts) (R : Refines) (D_sig : Defs),
      checkModuleList Δ R D_sig (ms1 ++ ms2) =
        (do let (Δ1, R1, D1) ← checkModuleList Δ R D_sig ms1; checkModuleList Δ1 R1 D1 ms2)
  | [], _, _, _, _ => rfl
  | m :: ms1, ms2, Δ, R, D_sig => by
    simp only [List.cons_append, checkModuleList]
    cases checkModuleInEnv Δ R D_sig m with
    | error _ => rfl
    | ok triple => exact checkModuleList_append ms1 ms2 triple.1 triple.2.1 triple.2.2

theorem checkDAG_sound {mods : List ModuleUnit} {leaf : ModuleUnit}
    [hCRI : CheckerRefineInv ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) [])]
    (h : checkDAG mods leaf = .ok ()) :
    let allMods := mods ++ [leaf]
    let Δ_all := allMods.foldl (fun acc m => acc ++ m.adts) []
    let R_all := allMods.foldl (fun acc m => acc ++ m.refines) []
    let allDecls := allMods.foldl (fun acc m => acc ++ m.decls) []
    ∃ D_all,
      WfAdts Δ_all ∧
      WfRefines Δ_all R_all ∧
      WfHooksAt Δ_all D_all ∧
      WfRefinePredsAt R_all D_all ∧
      WfTopDecls Δ_all [] allDecls D_all ∧
      WfModuleMain Δ_all D_all leaf.main := by
  unfold checkDAG at h
  obtain ⟨⟨Δ_out, R_out, D_out⟩, hlist, _⟩ := bind_ok_inv h
  have hRoutEq : R_out = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) [] := by
    let _ : RefineTypeInv := trivialRefineInv
    have _ : RefineSubstInv := trivialRefineSubstInv
    have _ : CheckerRefineInv R_out := trivialCheckerRefineInv R_out
    exact (checkModuleList_sound (RI := trivialRefineInv)
      (rfl : WfAdts []) (rfl : WfRefines [] [])
      (fun _ _ _ _ hadt => by simp at hadt)
      (fun _ _ _ _ hr => by simp at hr)
      .nil hlist).2.1
  have _ : CheckerRefineInv R_out := hRoutEq.symm ▸ hCRI
  have hwfEmpty : WfAdts [] := rfl
  have hwfRefEmpty : WfRefines [] [] := rfl
  have hwfHooksEmpty : WfHooksAt [] [] := fun _ _ _ _ hadt => by simp at hadt
  have hwfRefPredsEmpty : WfRefinePredsAt [] [] := fun _ _ _ _ hr => by simp at hr
  obtain ⟨hΔeq, hReq, hwfOut, hwfROut, hwfHooksOut, hwfRPOut, htopOut⟩ :=
    checkModuleList_sound hwfEmpty hwfRefEmpty hwfHooksEmpty hwfRefPredsEmpty .nil hlist
  rw [checkModuleList_append] at hlist
  obtain ⟨⟨Δ_mods, R_mods, D_mods⟩, _, hleafList⟩ := bind_ok_inv hlist
  dsimp only [checkModuleList] at hleafList
  obtain ⟨⟨Δ_leaf, R_leaf, D_leaf⟩, hleaf, hnil⟩ := bind_ok_inv hleafList
  dsimp only [checkModuleList] at hnil
  cases hnil
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmainLeaf⟩ := checkModuleInEnv_sound hleaf
  subst hΔeq; subst hReq
  exact ⟨D_out, hwfOut, hwfROut, hwfHooksOut, hwfRPOut, htopOut, hmainLeaf⟩

private theorem stepArgList_allVals (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) :
    ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) → stepArgList Δ D σ alloc vs = .allVals
  | [], _ => rfl
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := stepArgList_allVals Δ D σ alloc (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepArgList, hv, hrest]

private theorem stepArgList_step (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    {e e' : Expr} (rest : List Expr)
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) →
      stepArgList Δ D σ alloc (vs ++ e :: rest) = .stepped σ' alloc' vs e' rest
  | [], _ => by simp [stepArgList, he, hs]
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := stepArgList_step Δ D σ σ' alloc alloc' rest he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepArgList, hv, hrest]

private theorem stepArgList_err (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    {e : Expr} {err : DynErr} {optV : Option Expr} (rest : List Expr)
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) →
      stepArgList Δ D σ alloc (vs ++ e :: rest) = .errored σ' alloc' err optV
  | [], _ => by simp [stepArgList, he, hs]
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := stepArgList_err Δ D σ σ' alloc alloc' rest he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepArgList, hv, hrest]

private theorem stepFieldList_allVals (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) :
    ∀ {vfs : List (PString × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) → stepFieldList Δ D σ alloc vfs = .allVals
  | [], _ => rfl
  | (k, v) :: vfs, hall => by
    have hv := hall (k, v) List.mem_cons_self
    have hrest := stepFieldList_allVals Δ D σ alloc (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [stepFieldList, hv, hrest]

private theorem stepFieldList_step (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    (k : PString) {e e' : Expr} (rest : List (PString × Expr))
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vfs : List (PString × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) →
      stepFieldList Δ D σ alloc (vfs ++ (k, e) :: rest) = .stepped σ' alloc' vfs k e' rest
  | [], _ => by simp [stepFieldList, he, hs]
  | (k0, v0) :: vfs, hall => by
    have hv := hall (k0, v0) List.mem_cons_self
    have hrest := stepFieldList_step Δ D σ σ' alloc alloc' k rest he hs
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [stepFieldList, hv, hrest]

private theorem stepFieldList_err (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    (k : PString) {e : Expr} {err : DynErr} {optV : Option Expr} (rest : List (PString × Expr))
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vfs : List (PString × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) →
      stepFieldList Δ D σ alloc (vfs ++ (k, e) :: rest) = .errored σ' alloc' err optV
  | [], _ => by simp [stepFieldList, he, hs]
  | (k0, v0) :: vfs, hall => by
    have hv := hall (k0, v0) List.mem_cons_self
    have hrest := stepFieldList_err Δ D σ σ' alloc alloc' k rest he hs
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [stepFieldList, hv, hrest]

private theorem stepRowList_allVals (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) :
    ∀ {rows : List (List Expr)}, (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) → stepRowList Δ D σ alloc rows = .allVals
  | [], _ => rfl
  | r :: rs, hall => by
    have hr := stepArgList_allVals Δ D σ alloc (hall r List.mem_cons_self)
    have hrs := stepRowList_allVals Δ D σ alloc (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepRowList, hr, hrs]

private theorem stepRowList_step (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    {vs : List Expr} {e e' : Expr} (restCells : List Expr) (restRows : List (List Expr))
    (hvs : ∀ v ∈ vs, isVal v = true)
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vrows : List (List Expr)}, (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      stepRowList Δ D σ alloc (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .stepped σ' alloc' vrows vs e' restCells restRows
  | [], _ => by simp [stepRowList, stepArgList_step Δ D σ σ' alloc alloc' restCells he hs hvs]
  | r0 :: vrows, hall => by
    have hr0 := stepArgList_allVals Δ D σ alloc (hall r0 List.mem_cons_self)
    have hrest := stepRowList_step Δ D σ σ' alloc alloc' restCells restRows hvs he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepRowList, hr0, hrest]

private theorem stepRowList_err (Δ : Adts) (D : Defs) (σ σ' : Store) (alloc alloc' : Nat)
    {vs : List Expr} {e : Expr} {err : DynErr} {optV : Option Expr}
    (restCells : List Expr) (restRows : List (List Expr))
    (hvs : ∀ v ∈ vs, isVal v = true)
    (he : isVal e = false) (hs : stepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vrows : List (List Expr)}, (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      stepRowList Δ D σ alloc (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .errored σ' alloc' err optV
  | [], _ => by simp [stepRowList, stepArgList_err Δ D σ σ' alloc alloc' restCells he hs hvs]
  | r0 :: vrows, hall => by
    have hr0 := stepArgList_allVals Δ D σ alloc (hall r0 List.mem_cons_self)
    have hrest := stepRowList_err Δ D σ σ' alloc alloc' restCells restRows hvs he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [stepRowList, hr0, hrest]

private theorem stepFn_getField_nonMeth {Δ : Adts} {D : Defs} {σ : Store} {alloc id : Nat}
    {vfs : List (PString × Expr)} {k : PString} {fv : Expr}
    (hvfs : ∀ p ∈ vfs, isVal p.2 = true)
    (hlk : lookupFieldExpr vfs k = some fv)
    (hnm : ∀ selfTy fnBody, fv ≠ .methVal selfTy fnBody) :
    stepFn Δ D σ alloc (.getField (.record (some id) vfs) k) = some (σ, alloc, .step fv) := by
  cases fv <;> simp [stepFn, isVal, forall_to_isValFields hvfs, hlk]
  case methVal s b => exact False.elim (hnm s b rfl)

private theorem stepFn_getFieldDirect_nonMeth {Δ : Adts} {D : Defs} {σ : Store} {alloc id : Nat}
    {vfs : List (PString × Expr)} {k : PString} {fv : Expr}
    (hvfs : ∀ p ∈ vfs, isVal p.2 = true)
    (hlk : lookupFieldExpr vfs k = some fv)
    (hnm : ∀ selfTy fnBody, fv ≠ .methVal selfTy fnBody) :
    stepFn Δ D σ alloc (.getFieldDirect (.record (some id) vfs) k) = some (σ, alloc, .step fv) := by
  cases fv <;> simp [stepFn, isVal, forall_to_isValFields hvfs, hlk]
  case methVal s b => exact False.elim (hnm s b rfl)

set_option maxHeartbeats 1600000 in
theorem stepFn_complete {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {out : StepOutcome}
    (hs : Step Δ D σ alloc e σ' alloc' out) :
    stepFn Δ D σ alloc e = some (σ', alloc', out) := by
  induction hs with
  | s_gvar hd => simp [stepFn, hd]
  | s_letrec => rfl
  | s_fold_step hs ih | s_fold_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_unfold_step hs ih | s_unfold_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_unfold_val hv => simp [stepFn, isVal, hv]
  | s_tyApp_step hs ih | s_tyApp_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tyApp_tyLam => simp [stepFn, isVal]
  | s_tyApp_recLam hsig hlt => simp [stepFn, isVal, hsig, hlt]
  | s_keyApp_step hs ih | s_keyApp_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_keyApp_keyLam => simp [stepFn, isVal]
  | s_keyApp_recLam hsig hlt => simp [stepFn, isVal, hsig, hlt]
  | s_rowApp_step hs ih | s_rowApp_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowApp_rowLam => simp [stepFn, isVal]
  | s_rowApp_recLam hsig hlt => simp [stepFn, isVal, hsig, hlt]
  | s_tuple_elem_step hvs hs ih =>
    simp [stepFn, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tuple_elem_err hvs hs ih =>
    simp [stepFn, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tuple_alloc hvs => simp [stepFn, stepArgList_allVals _ _ _ _ hvs]
  | s_tupleGet_step hs ih | s_tupleGet_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tupleGet_val hvs hget => simp [stepFn, isVal, forall_to_isValList hvs, hget]
  | s_record_field_step hvfs hs ih =>
    simp [stepFn, stepFieldList_step _ _ _ _ _ _ _ _ (step_not_val hs) ih hvfs]
  | s_record_field_err hvfs hs ih =>
    simp [stepFn, stepFieldList_err _ _ _ _ _ _ _ _ (step_not_val hs) ih hvfs]
  | s_record_alloc hvfs => simp [stepFn, stepFieldList_allVals _ _ _ _ hvfs]
  | s_recExtend_base_step hs ih | s_recExtend_base_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_recExtend_upd_step hvb huvs hs ih =>
    simp [stepFn, hvb, stepFieldList_step _ _ _ _ _ _ _ _ (step_not_val hs) ih huvs]
  | s_recExtend_upd_err hvb huvs hs ih =>
    simp [stepFn, hvb, stepFieldList_err _ _ _ _ _ _ _ _ (step_not_val hs) ih huvs]
  | s_recExtend_val hvfs huvs =>
    simp [stepFn, isVal, forall_to_isValFields hvfs, stepFieldList_allVals _ _ _ _ huvs]
  | s_instFields_step hs ih | s_instFields_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_instFields_val hvfs => simp [stepFn, isVal, forall_to_isValFields hvfs]
  | s_getField_step hs ih | s_getField_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_getField_meth hvfs hlk => simp [stepFn, isVal, forall_to_isValFields hvfs, hlk]
  | s_getField_val hvfs hlk hnm => exact stepFn_getField_nonMeth hvfs hlk hnm
  | s_getFieldDirect_step hs ih | s_getFieldDirect_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_getFieldDirect_val hvfs hlk hnm => exact stepFn_getFieldDirect_nonMeth hvfs hlk hnm
  | s_rowLit_field_step hvfs hs ih =>
    simp [stepFn, stepFieldList_step _ _ _ _ _ _ _ _ (step_not_val hs) ih hvfs]
  | s_rowLit_field_err hvfs hs ih =>
    simp [stepFn, stepFieldList_err _ _ _ _ _ _ _ _ (step_not_val hs) ih hvfs]
  | s_rowLit_alloc hvfs => simp [stepFn, stepFieldList_allVals _ _ _ _ hvfs]
  | s_rowLit1_col_step hs ih | s_rowLit1_col_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowLit1_val_step hvc hs ih | s_rowLit1_val_err hvc hs ih =>
    simp [stepFn, hvc, step_not_val hs, ih]
  | s_rowLit1_alloc hvv => simp [stepFn, isVal, hvv]
  | s_rowGet_row_step hs ih | s_rowGet_row_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowGet_col_step hvr hs ih | s_rowGet_col_err hvr hs ih =>
    simp [stepFn, hvr, step_not_val hs, ih]
  | s_rowGet_val hvfs hlk => simp [stepFn, isVal, forall_to_isValFields hvfs, hlk]
  | s_rowGet_missing hvfs hlk => simp [stepFn, isVal, forall_to_isValFields hvfs, hlk]
  | s_rowHas_row_step hs ih | s_rowHas_row_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowHas_col_step hvr hs ih | s_rowHas_col_err hvr hs ih =>
    simp [stepFn, hvr, step_not_val hs, ih]
  | s_rowHas_val hvfs => simp [stepFn, isVal, forall_to_isValFields hvfs]
  | s_rowColCount_step hs ih | s_rowColCount_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowColCount_val hvfs => simp [stepFn, isVal, forall_to_isValFields hvfs]
  | s_rowColNameN_row_step hs ih | s_rowColNameN_row_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rowColNameN_idx_step hvr hs ih | s_rowColNameN_idx_err hvr hs ih =>
    simp [stepFn, hvr, step_not_val hs, ih]
  | s_rowColNameN_ok hvfs hev | s_rowColNameN_err hvfs hev =>
    simp [stepFn, isVal, forall_to_isValFields hvfs, hev]
  | s_tableLit_cell_step hvr hvs hs ih =>
    simp [stepFn, stepRowList_step _ _ _ _ _ _ _ _ hvs (step_not_val hs) ih hvr]
  | s_tableLit_cell_err hvr hvs hs ih =>
    simp [stepFn, stepRowList_err _ _ _ _ _ _ _ _ hvs (step_not_val hs) ih hvr]
  | s_tableLit_alloc hvr => simp [stepFn, stepRowList_allVals _ _ _ _ hvr]
  | s_tableEmpty1_step hs ih | s_tableEmpty1_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableEmpty1_val => simp [stepFn, isVal]
  | s_tableEmptyFromRow_step hs ih | s_tableEmptyFromRow_err hs ih =>
    simp [stepFn, step_not_val hs, ih]
  | s_tableEmptyFromRow_val hvfs => simp [stepFn, isVal, forall_to_isValFields hvfs]
  | s_tableLen_step hs ih | s_tableLen_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableLen_val hvr => simp [stepFn, isVal, forall_to_isValRows hvr]
  | s_tableColCount_step hs ih | s_tableColCount_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableColCount_val hvr => simp [stepFn, isVal, forall_to_isValRows hvr]
  | s_tableColNameN_tbl_step hs ih | s_tableColNameN_tbl_err hs ih =>
    simp [stepFn, step_not_val hs, ih]
  | s_tableColNameN_idx_step hvt hs ih | s_tableColNameN_idx_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableColNameN_ok hvr hev | s_tableColNameN_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableRowN_tbl_step hs ih | s_tableRowN_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableRowN_idx_step hvt hs ih | s_tableRowN_idx_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableRowN_ok hvr hev | s_tableRowN_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableCell_tbl_step hs ih | s_tableCell_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableCell_ridx_step hvt hs ih | s_tableCell_ridx_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableCell_col_step hvt hvr hs ih | s_tableCell_col_err hvt hvr hs ih =>
    simp [stepFn, hvt, hvr, step_not_val hs, ih]
  | s_tableCell_ok hvr hev | s_tableCell_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableCellIndex_tbl_step hs ih | s_tableCellIndex_tbl_err hs ih =>
    simp [stepFn, step_not_val hs, ih]
  | s_tableCellIndex_ridx_step hvt hs ih | s_tableCellIndex_ridx_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableCellIndex_cidx_step hvt hvr hs ih | s_tableCellIndex_cidx_err hvt hvr hs ih =>
    simp [stepFn, hvt, hvr, step_not_val hs, ih]
  | s_tableCellIndex_ok hvr hev | s_tableCellIndex_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableRow_tbl_step hs ih | s_tableRow_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableRow_arg_step hvt hvs hs ih =>
    simp [stepFn, hvt, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tableRow_arg_err hvt hvs hs ih =>
    simp [stepFn, hvt, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tableRow_ok hvr hvs hev | s_tableRow_err hvr hvs hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, stepArgList_allVals _ _ _ _ hvs, hev]
  | s_tableEmpty_step hs ih | s_tableEmpty_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableEmpty_val hvr => simp [stepFn, isVal, forall_to_isValRows hvr]
  | s_tableAddRow_tbl_step hs ih | s_tableAddRow_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableAddRow_row_step hvt hs ih | s_tableAddRow_row_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableAddRow_ok hvr hvfs hev | s_tableAddRow_err hvr hvfs hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, forall_to_isValFields hvfs, hev]
  | s_tableStack_t1_step hs ih | s_tableStack_t1_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableStack_t2_step hvt hs ih | s_tableStack_t2_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableStack_ok hvr1 hvr2 hev | s_tableStack_err hvr1 hvr2 hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr1, forall_to_isValRows hvr2, hev]
  | s_tableHConcat_t1_step hs ih | s_tableHConcat_t1_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableHConcat_t2_step hvt hs ih | s_tableHConcat_t2_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableHConcat_ok hvr1 hvr2 hev | s_tableHConcat_err hvr1 hvr2 hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr1, forall_to_isValRows hvr2, hev]
  | s_tableReplaceCol_tbl_step hs ih | s_tableReplaceCol_tbl_err hs ih =>
    simp [stepFn, step_not_val hs, ih]
  | s_tableReplaceCol_col_step hvt hs ih | s_tableReplaceCol_col_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableReplaceCol_vals_step hvt hvc hs ih | s_tableReplaceCol_vals_err hvt hvc hs ih =>
    simp [stepFn, hvt, hvc, step_not_val hs, ih]
  | s_tableReplaceCol_ok hvr1 hvr2 hev | s_tableReplaceCol_err hvr1 hvr2 hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr1, forall_to_isValRows hvr2, hev]
  | s_tableDrop_tbl_step hs ih | s_tableDrop_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableDrop_col_step hvt hs ih | s_tableDrop_col_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableDrop_ok hvr hev | s_tableDrop_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableRename_tbl_step hs ih | s_tableRename_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableRename_old_step hvt hs ih | s_tableRename_old_err hvt hs ih =>
    simp [stepFn, hvt, step_not_val hs, ih]
  | s_tableRename_new_step hvt hvo hs ih | s_tableRename_new_err hvt hvo hs ih =>
    simp [stepFn, hvt, hvo, step_not_val hs, ih]
  | s_tableRename_ok hvr hev | s_tableRename_err hvr hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, hev]
  | s_tableSelect_tbl_step hs ih | s_tableSelect_tbl_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tableSelect_col_step hvt hvs hs ih =>
    simp [stepFn, hvt, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tableSelect_col_err hvt hvs hs ih =>
    simp [stepFn, hvt, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_tableSelect_ok hvr hvs hev | s_tableSelect_err hvr hvs hev =>
    simp [stepFn, isVal, forall_to_isValRows hvr, stepArgList_allVals _ _ _ _ hvs, hev]
  | s_allocRef_step hs ih | s_allocRef_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_allocRef_val hv => simp [stepFn, hv]
  | s_allocUninit => rfl
  | s_deref_step hs ih | s_deref_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_deref_some hloc => simp [stepFn, isVal, hloc]
  | s_deref_uninit hloc => simp [stepFn, isVal, hloc]
  | s_setRef_ref_step hs ih | s_setRef_ref_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_setRef_val_step hvr hs ih | s_setRef_val_err hvr hs ih =>
    simp [stepFn, hvr, step_not_val hs, ih]
  | s_setRef_ok hloc hv => simp [stepFn, isVal, hv, hloc]
  | s_rawArrayLit_elem_step hvs hs ih =>
    simp [stepFn, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_rawArrayLit_elem_err hvs hs ih =>
    simp [stepFn, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_rawArrayLit_alloc hvs => simp [stepFn, stepArgList_allVals _ _ _ _ hvs]
  | s_rawArrayOf_init_step hs ih | s_rawArrayOf_init_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rawArrayOf_cnt_step hvi hs ih | s_rawArrayOf_cnt_err hvi hs ih =>
    simp [stepFn, hvi, step_not_val hs, ih]
  | s_rawArrayOf_ok hvv hev | s_rawArrayOf_err hvv hev => simp [stepFn, isVal, hvv, hev]
  | s_rawArrayGet_arr_step hs ih | s_rawArrayGet_arr_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rawArrayGet_idx_step hva hs ih | s_rawArrayGet_idx_err hva hs ih =>
    simp [stepFn, hva, step_not_val hs, ih]
  | s_rawArrayGet_ok hloc hev | s_rawArrayGet_err hloc hev => simp [stepFn, isVal, hloc, hev]
  | s_rawArraySet_arr_step hs ih | s_rawArraySet_arr_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rawArraySet_idx_step hva hs ih | s_rawArraySet_idx_err hva hs ih =>
    simp [stepFn, hva, step_not_val hs, ih]
  | s_rawArraySet_val_step hva hvi hs ih | s_rawArraySet_val_err hva hvi hs ih =>
    simp [stepFn, hva, hvi, step_not_val hs, ih]
  | s_rawArraySet_ok hloc hvv hev | s_rawArraySet_err hloc hvv hev =>
    simp [stepFn, isVal, hloc, hvv, hev]
  | s_rawArrayLen_step hs ih | s_rawArrayLen_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_rawArrayLen_ok hloc => simp [stepFn, isVal, hloc]
  | s_adtCtor_arg_step hvs hs ih =>
    simp [stepFn, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_adtCtor_arg_err hvs hs ih =>
    simp [stepFn, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_adtCtor_alloc hvs => simp [stepFn, stepArgList_allVals _ _ _ _ hvs]
  | s_cases_step hs ih | s_cases_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_cases_match hvs hbr => simp [stepFn, isVal, forall_to_isValList hvs, hbr]
  | s_cases_else hvs hbr => simp [stepFn, isVal, forall_to_isValList hvs, hbr]
  | s_isAdt_step hs ih | s_isAdt_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_isAdt_val hv => simp [stepFn, hv]
  | s_isVariant_step hs ih | s_isVariant_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_isVariant_val hv => simp [stepFn, hv]
  | s_asTag_step hs ih | s_asTag_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_asTag_hit hv hex | s_asTag_miss hv hex => simp [stepFn, hv, hex]
  | s_app_fn_step hs ih | s_app_fn_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_app_arg_step hvf hvs hs ih =>
    simp [stepFn, hvf, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_app_arg_err hvf hvs hs ih =>
    simp [stepFn, hvf, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_app_lam hvs hlen => simp [stepFn, isVal, stepArgList_allVals _ _ _ _ hvs, hlen]
  | s_app_recLam hvs hslen hsig hbody hplen halen =>
    simp [stepFn, isVal, stepArgList_allVals _ _ _ _ hvs, hslen, hsig, hbody, hplen, halen]
  | s_prim_arg_step hvs hs ih =>
    simp [stepFn, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_prim_arg_err hvs hs ih =>
    simp [stepFn, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_prim_ok hvs hδ | s_prim_err hvs hδ =>
    simp [stepFn, stepArgList_allVals _ _ _ _ hvs, hδ]
  | s_eqStep_arg_step hvs hs ih =>
    simp [stepFn, stepArgList_step _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_eqStep_arg_err hvs hs ih =>
    simp [stepFn, stepArgList_err _ _ _ _ _ _ _ (step_not_val hs) ih hvs]
  | s_eqStep_ok hvs hev | s_eqStep_err hvs hev =>
    simp [stepFn, stepArgList_allVals _ _ _ _ hvs, hev]
  | s_let_step hs ih | s_let_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_let_val hv => simp [stepFn, hv]
  | s_if_step hs ih | s_if_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_if_true | s_if_false => simp [stepFn, isVal]
  | s_seq_step hs ih | s_seq_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_seq_val hv => simp [stepFn, hv]
  | s_sub_step hs ih | s_sub_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_sub_val hv => simp [stepFn, hv]
  | s_tryCatch_val hv => simp [stepFn, hv]
  | s_tryCatch_step hs ih => simp [stepFn, step_not_val hs, ih]
  | s_tryCatch_host hunc hs ih => simp [stepFn, step_not_val hs, ih, hunc]
  | s_tryCatch_catch hunc hs ih => simp [stepFn, step_not_val hs, ih, hunc] <;> rfl
  | s_raise_step hs ih | s_raise_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_raise_val hv => simp [stepFn, hv]
  | s_refineCast_step hs ih | s_refineCast_err hs ih => simp [stepFn, step_not_val hs, ih]
  | s_refineCast_val hv => simp [stepFn, hv]
  | s_refineCheck_step hv hs ih | s_refineCheck_err hv hs ih => simp [stepFn, hv, step_not_val hs, ih]
  | s_refineCheck_true hv | s_refineCheck_false hv => simp [stepFn, hv, isVal]

theorem evalStepsRem_fst (fuel : Nat) (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) (e : Expr) :
    (evalStepsRem fuel Δ D σ alloc e).1 = evalSteps fuel Δ D σ alloc e := by
  induction fuel generalizing σ alloc e with
  | zero =>
    unfold evalStepsRem evalSteps
    cases isVal e <;> rfl
  | succ f ih =>
    unfold evalStepsRem evalSteps
    cases isVal e with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsf : stepFn Δ D σ alloc e with
      | none => rfl
      | some triple =>
        rcases triple with ⟨σ', alloc', out⟩
        cases out with
        | step e' => exact ih σ' alloc' e'
        | err _ _ => rfl

theorem evalStepsRem_sound {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D] {σ : Store}
    (fuel alloc : Nat) {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ)
    (hwfHooks : WfHooksAt Δ D)
    (hwfDefs : WfDefsAt Δ D ST)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T) :
    (evalStepsRem fuel Δ D σ alloc e).1 ≠ .stuck ∧
    ∀ σ' v, (evalStepsRem fuel Δ D σ alloc e).1 = .val σ' v →
      isVal v = true ∧
      ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧ HasType Δ D ST' 0 [] [] [] v T := by
  induction fuel generalizing ST σ alloc e with
  | zero =>
    unfold evalStepsRem
    cases hv : isVal e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · intro _ _ h; cases h
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · intro _ _ h
        cases h
        exact ⟨hv, ST, storeTyExt_refl ST, hwt, ht⟩
  | succ f ih =>
    unfold evalStepsRem
    cases hv : isVal e with
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · intro _ _ h
        cases h
        exact ⟨hv, ST, storeTyExt_refl ST, hwt, ht⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases progress_at alloc hwfAdts hwfDefs hwt ht with hve | ⟨σ1, alloc1, out1, hs1⟩
      · rw [hv] at hve; cases hve
      · cases hsf : stepFn Δ D σ alloc e with
        | none =>
          rw [stepFn_complete hs1] at hsf
          cases hsf
        | some triple =>
          rcases triple with ⟨σ', alloc', out⟩
          cases out with
          | err _ _ =>
            refine ⟨?_, ?_⟩
            · intro h; cases h
            · intro _ _ h; cases h
          | step e' =>
            obtain ⟨ST1, hExt1, hwt1, ht1⟩ :=
              preservation_step_at hwfAdts hwfHooks hwfDefs hwt ht (stepFn_sound hsf)
            have hwfDefs1 := wfDefsAt_storeExt hExt1 hwfDefs
            obtain ⟨hns, hval⟩ := ih (alloc := alloc') hwfDefs1 hwt1 ht1
            refine ⟨hns, fun σ'' v hres => ?_⟩
            obtain ⟨hvv, ST2, hExt2, hwt2, ht2⟩ := hval σ'' v hres
            exact ⟨hvv, ST2, storeTyExt_trans hExt1 hExt2, hwt2, ht2⟩

theorem evalSteps_sound {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D] {σ : Store}
    (fuel alloc : Nat) {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ)
    (hwfHooks : WfHooksAt Δ D)
    (hwfDefs : WfDefsAt Δ D ST)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T) :
    evalSteps fuel Δ D σ alloc e ≠ .stuck := by
  rw [← evalStepsRem_fst]
  exact (evalStepsRem_sound fuel alloc hwfAdts hwfHooks hwfDefs hwt ht).1

theorem evalTopDecls_prefix {Δ : Adts} :
    ∀ {decls : List TopDecl} {D_rt D_out : Defs} {σ σ' : Store} {fuel remFuel alloc alloc' : Nat},
      evalTopDecls fuel Δ D_rt σ alloc decls = .ok (D_out, σ', remFuel, alloc') →
      ∃ tail, D_rt ++ tail = D_out
  | [], _, _, _, _, _, _, _, _, h => by
    cases h
    exact ⟨[], List.append_nil _⟩
  | .funGroup fg :: _, D_rt, _, _, _, _, _, _, _, h => by
    unfold evalTopDecls at h
    obtain ⟨tail, ht⟩ := evalTopDecls_prefix h
    exact ⟨fg ++ tail, by rw [← List.append_assoc]; exact ht⟩
  | .valDecl ty init :: _, D_rt, _, σ, _, fuel, _, alloc, _, h => by
    unfold evalTopDecls at h
    cases hres : evalStepsRem fuel Δ D_rt σ alloc (.sub init ty) with
    | mk res pair =>
      rcases pair with ⟨rf1, al1⟩
      rw [hres] at h
      cases res with
      | val σ1 v =>
        obtain ⟨tail, ht⟩ := evalTopDecls_prefix h
        exact ⟨[{ ty := ty, body := v }] ++ tail, by rw [← List.append_assoc]; exact ht⟩
      | dynErr _ => cases h
      | outOfFuel => cases h
      | stuck => cases h

theorem evalTopDecls_sound {Δ : Adts} (hwfAdts : WfAdts Δ)
    (hStepAll : ∀ D_cur, ValidStepRefineInv Δ D_cur) :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs}
      {D_rt : Defs} {ST : StoreTy} {σ : Store} (fuel alloc : Nat),
      WfHooksAt Δ D_out →
      WfTopDecls Δ D_sig decls D_out →
      D_rt.map (·.ty) = D_sig.map (·.ty) →
      WfDefsAt Δ D_rt ST →
      WellTypedStore Δ D_rt ST σ →
      match evalTopDecls fuel Δ D_rt σ alloc decls with
      | .error r => r ≠ .stuck
      | .ok (D_rt', σ', _, _) =>
        D_rt'.map (·.ty) = D_out.map (·.ty) ∧
        ∃ ST', StoreTyExt ST ST' ∧ WfDefsAt Δ D_rt' ST' ∧ WellTypedStore Δ D_rt' ST' σ'
  | _, [], _, _, ST, _, _, _, _, .nil, hsame, hwfRt, hwt =>
    ⟨hsame, ST, storeTyExt_refl ST, hwfRt, hwt⟩
  | D_sig, .funGroup fg :: rest, _, D_rt, ST, σ, fuel, alloc,
    hwfHooksOut, .cons_funGroup hfg hrest, hsame, hwfRt, hwt => by
    unfold evalTopDecls
    have hsame' : (D_rt ++ fg).map (·.ty) = (D_sig ++ fg).map (·.ty) := by
      simp [List.map_append, hsame]
    have hfg' : ∀ d ∈ fg,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ (D_rt ++ fg) ST 0 [] [] [] d.body d.ty := by
      intro d hd
      obtain ⟨h1, h2, h3, h4⟩ := hfg d hd
      have h4_rt := hasType_sameDefTys hsame'.symm h4
      exact ⟨h1, h2, h3, hasType_storeExt (storeTyExt_empty ST) h4_rt⟩
    have hwfRt' : WfDefsAt Δ (D_rt ++ fg) ST := wfDefsAt_defsExt hwfRt hfg'
    have hwt' : WellTypedStore Δ (D_rt ++ fg) ST σ := wellTypedStore_defsExt hwt
    exact evalTopDecls_sound hwfAdts hStepAll fuel alloc hwfHooksOut hrest hsame' hwfRt' hwt'
  | D_sig, .valDecl ty init :: rest, D_out, D_rt, ST, σ, fuel, alloc,
    hwfHooksOut, .cons_valDecl hfTy hwfTy hinit hrest, hsame, hwfRt, hwt => by
    unfold evalTopDecls
    have hinitRt : HasType Δ D_rt ST 0 [] [] [] init ty :=
      hasType_storeExt (storeTyExt_empty ST) (hasType_sameDefTys hsame.symm hinit)
    have hsubExpr : HasType Δ D_rt ST 0 [] [] [] (.sub init ty) ty :=
      .t_sub hinitRt hfTy (.sep_refl (wfTy_to_sepTy hwfTy))
    obtain ⟨tail, hpreSig⟩ := wfTopDecls_prefixTys (WfTopDecls.cons_valDecl hfTy hwfTy hinit hrest)
    have hwfHooksRt : WfHooksAt Δ D_rt :=
      wfHooksAt_of_prefixTys hwfHooksOut (by rw [hsame]; exact hpreSig)
    have _ : ValidStepRefineInv Δ D_rt := hStepAll D_rt
    have hstep := evalStepsRem_sound fuel alloc hwfAdts hwfHooksRt hwfRt hwt hsubExpr
    cases hres : evalStepsRem fuel Δ D_rt σ alloc (.sub init ty) with
    | mk res pair =>
      rcases pair with ⟨remFuel, alloc'⟩
      rw [hres] at hstep
      cases res with
      | val σ' v =>
        obtain ⟨hvv, ST1, hExt1, hwt1, htv⟩ := hstep.2 σ' v rfl
        have hsame' :
            (D_rt ++ [({ ty := ty, body := v } : DefEntry)]).map DefEntry.ty =
              (D_sig ++ [({ ty := ty, body := .lit .nothing } : DefEntry)]).map DefEntry.ty := by
          simp [List.map_append, hsame]
        have hwfRt1 : WfDefsAt Δ D_rt ST1 := wfDefsAt_storeExt hExt1 hwfRt
        have hwfRt' : WfDefsAt Δ (D_rt ++ [{ ty := ty, body := v }]) ST1 := by
          refine wfDefsAt_defsExt hwfRt1 ?_
          intro d hd
          simp at hd
          subst hd
          exact ⟨hvv, hfTy, hwfTy, hasType_defsExt htv⟩
        have hwt' : WellTypedStore Δ (D_rt ++ [{ ty := ty, body := v }]) ST1 σ' :=
          wellTypedStore_defsExt hwt1
        have hrec := evalTopDecls_sound hwfAdts hStepAll remFuel alloc' hwfHooksOut hrest hsame' hwfRt' hwt'
        dsimp only
        cases hevRest : evalTopDecls remFuel Δ (D_rt ++ [{ ty := ty, body := v }]) σ' alloc' rest with
        | error r =>
          rw [hevRest] at hrec
          exact hrec
        | ok quad =>
          rcases quad with ⟨D_rt'', σ'', rf2, al2⟩
          rw [hevRest] at hrec
          obtain ⟨hsame'', ST2, hExt2, hwfRt'', hwt''⟩ := hrec
          exact ⟨hsame'', ST2, storeTyExt_trans hExt1 hExt2, hwfRt'', hwt''⟩
      | dynErr _ => exact hstep.1
      | outOfFuel => exact hstep.1
      | stuck => exact hstep.1

theorem evalTopDecls_ok_sound {Δ : Adts} (hwfAdts : WfAdts Δ) :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs}
      {D_rt D_rt_final : Defs} {ST : StoreTy} {σ σ_final : Store}
      {fuel remFuel alloc alloc_final : Nat},
      (∀ D_cur, (∃ tail, D_cur ++ tail = D_rt_final) → ValidStepRefineInv Δ D_cur) →
      WfHooksAt Δ D_out →
      WfTopDecls Δ D_sig decls D_out →
      D_rt.map (·.ty) = D_sig.map (·.ty) →
      WfDefsAt Δ D_rt ST →
      WellTypedStore Δ D_rt ST σ →
      evalTopDecls fuel Δ D_rt σ alloc decls = .ok (D_rt_final, σ_final, remFuel, alloc_final) →
      D_rt_final.map (·.ty) = D_out.map (·.ty) ∧
      ∃ ST', StoreTyExt ST ST' ∧ WfDefsAt Δ D_rt_final ST' ∧ WellTypedStore Δ D_rt_final ST' σ_final
  | _, [], _, _, _, ST, _, _, _, _, _, _, _, _, .nil, hsame, hwfRt, hwt, hev => by
    cases hev
    exact ⟨hsame, ST, storeTyExt_refl ST, hwfRt, hwt⟩
  | D_sig, .funGroup fg :: rest, _, D_rt, _, ST, σ, _, fuel, _, alloc, _,
    hStepPre, hwfHooksOut, .cons_funGroup hfg hrest, hsame, hwfRt, hwt, hev => by
    unfold evalTopDecls at hev
    have hsame' : (D_rt ++ fg).map (·.ty) = (D_sig ++ fg).map (·.ty) := by
      simp [List.map_append, hsame]
    have hfg' : ∀ d ∈ fg,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ (D_rt ++ fg) ST 0 [] [] [] d.body d.ty := by
      intro d hd
      obtain ⟨h1, h2, h3, h4⟩ := hfg d hd
      have h4_rt := hasType_sameDefTys hsame'.symm h4
      exact ⟨h1, h2, h3, hasType_storeExt (storeTyExt_empty ST) h4_rt⟩
    have hwfRt' : WfDefsAt Δ (D_rt ++ fg) ST := wfDefsAt_defsExt hwfRt hfg'
    have hwt' : WellTypedStore Δ (D_rt ++ fg) ST σ := wellTypedStore_defsExt hwt
    exact evalTopDecls_ok_sound hwfAdts hStepPre hwfHooksOut hrest hsame' hwfRt' hwt' hev
  | D_sig, .valDecl ty init :: rest, _, D_rt, D_rt_final, ST, σ, _, fuel, _, alloc, _,
    hStepPre, hwfHooksOut, .cons_valDecl hfTy hwfTy hinit hrest, hsame, hwfRt, hwt, hev => by
    have hPre0 : ∃ tail, D_rt ++ tail = D_rt_final := evalTopDecls_prefix hev
    have _ : ValidStepRefineInv Δ D_rt := hStepPre D_rt hPre0
    unfold evalTopDecls at hev
    have hinitRt : HasType Δ D_rt ST 0 [] [] [] init ty :=
      hasType_storeExt (storeTyExt_empty ST) (hasType_sameDefTys hsame.symm hinit)
    have hsubExpr : HasType Δ D_rt ST 0 [] [] [] (.sub init ty) ty :=
      .t_sub hinitRt hfTy (.sep_refl (wfTy_to_sepTy hwfTy))
    obtain ⟨tail, hpreSig⟩ := wfTopDecls_prefixTys (WfTopDecls.cons_valDecl hfTy hwfTy hinit hrest)
    have hwfHooksRt : WfHooksAt Δ D_rt :=
      wfHooksAt_of_prefixTys hwfHooksOut (by rw [hsame]; exact hpreSig)
    have hstep := evalStepsRem_sound fuel alloc hwfAdts hwfHooksRt hwfRt hwt hsubExpr
    cases hres : evalStepsRem fuel Δ D_rt σ alloc (.sub init ty) with
    | mk res pair =>
      rcases pair with ⟨rf1, al1⟩
      rw [hres] at hev hstep
      cases res with
      | val σ' v =>
        obtain ⟨hvv, ST1, hExt1, hwt1, htv⟩ := hstep.2 σ' v rfl
        have hsame' :
            (D_rt ++ [({ ty := ty, body := v } : DefEntry)]).map DefEntry.ty =
              (D_sig ++ [({ ty := ty, body := .lit .nothing } : DefEntry)]).map DefEntry.ty := by
          simp [List.map_append, hsame]
        have hwfRt1 : WfDefsAt Δ D_rt ST1 := wfDefsAt_storeExt hExt1 hwfRt
        have hwfRt' : WfDefsAt Δ (D_rt ++ [{ ty := ty, body := v }]) ST1 := by
          refine wfDefsAt_defsExt hwfRt1 ?_
          intro d hd
          simp at hd
          subst hd
          exact ⟨hvv, hfTy, hwfTy, hasType_defsExt htv⟩
        have hwt' : WellTypedStore Δ (D_rt ++ [{ ty := ty, body := v }]) ST1 σ' :=
          wellTypedStore_defsExt hwt1
        obtain ⟨hsame'', ST2, hExt2, hwfRt'', hwt''⟩ :=
          evalTopDecls_ok_sound hwfAdts hStepPre hwfHooksOut hrest hsame' hwfRt' hwt' hev
        exact ⟨hsame'', ST2, storeTyExt_trans hExt1 hExt2, hwfRt'', hwt''⟩
      | dynErr _ => cases hev
      | outOfFuel => cases hev
      | stuck => cases hev

end

theorem evalDAG_sound {fuel : Nat} {mods : List ModuleUnit} {leaf : ModuleUnit}
    (h : checkDAG mods leaf = .ok ()) :
    evalDAG fuel mods leaf ≠ .stuck := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  have _ : CheckerRefineInv ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) []) :=
    trivialCheckerRefineInv _
  obtain ⟨D_all, hwfΔ, _, hwfHooksAll, _, htop, hmain⟩ := checkDAG_sound h
  dsimp only [evalDAG]
  let Δ_all := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []
  have hwfRt0 : WfDefsAt Δ_all [] [] := fun _ hd => by cases hd
  have hwt0 : WellTypedStore Δ_all [] [] [] := wellTypedStore_empty
  have hdecls := evalTopDecls_sound hwfΔ (trivialValidStepRefineInv Δ_all) fuel 1 hwfHooksAll htop rfl hwfRt0 hwt0
  cases hev : evalTopDecls fuel Δ_all [] [] 1
      ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) with
  | error r =>
    rw [hev] at hdecls
    exact hdecls
  | ok quad =>
    rcases quad with ⟨D_rt, σ', remFuel, alloc'⟩
    rw [hev] at hdecls
    obtain ⟨hsame, ST', _, hwfRt', hwt'⟩ := hdecls
    cases hm : leaf.main with
    | none =>
      intro hc; cases hc
    | some pair =>
      rcases pair with ⟨mainE, mainTy⟩
      rw [hm] at hmain
      obtain ⟨_, _, htMain⟩ := hmain
      have htMainRt : HasType Δ_all D_rt ST' 0 [] [] [] mainE mainTy :=
        hasType_storeExt (storeTyExt_empty ST') (hasType_sameDefTys hsame.symm htMain)
      have hwfHooksRt : WfHooksAt Δ_all D_rt :=
        wfHooksAt_of_prefixTys (tail := []) hwfHooksAll (by simp [hsame])
      have _ : ValidStepRefineInv Δ_all D_rt := trivialValidStepRefineInv Δ_all D_rt
      exact evalSteps_sound remFuel alloc' hwfΔ hwfHooksRt hwfRt' hwt' htMainRt

end StaticPyret
