import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.DynSyntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker
import StaticPyret.ModuleCheck

namespace StaticPyret

theorem getElem?_append_of_some {α : Type} {xs ys : List α} {i : Nat} {x : α}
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
    simp only [WfTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfTy_adtsExt (t := b) h.1, h.2⟩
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

mutual
theorem checkInputAllocsWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {e : Expr},
      checkInputAllocsWith allowVerified Δ e = true →
      checkInputAllocsWith allowVerified (Δ ++ Δ') e = true
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .allocUninit _, _ => rfl
  | .refVal _, h | .arrVal _, h | .tuple (some _) _, h | .record (some _) _, h
  | .rowLit (some _) _, h | .tableLit (some _) _ _ _, h => by
    simp [checkInputAllocsWith] at h
  | .lam _ b, h | .methVal _ b, h | .tyLam b, h | .tyApp b _, h
  | .keyLam _ b, h | .keyApp b _, h | .rowLam _ b, h | .rowApp b _, h
  | .fold _ b, h | .unfold b, h | .tupleGet b _, h | .instFields b _, h
  | .getField b _, h | .getFieldDirect b _, h | .rowColCount b, h
  | .tableEmpty1 b _, h | .tableEmptyFromRow b, h | .tableLen b, h
  | .tableColCount b, h | .tableEmpty b, h | .allocRef _ b, h | .deref b, h
  | .rawArrayLen b, h | .isAdt _ b, h | .isVariant _ _ b, h | .sub b _, h | .raise b, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsWith_adtsExt h
  | .recLam _ bs _ _, h | .tuple none bs, h | .rawArrayLit _ bs, h
  | .adtCtor _ _ _ none bs, h | .primApp _ bs, h | .eqStep _ _ _ bs, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsListWith_adtsExt h
  | .adtCtor adtId varIdx _ (some id) args, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      rw [hadt] at h
      rw [getElem?_append_of_some hadt]
      exact h.2
  | .letrec _ bs b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsListWith_adtsExt h.1, checkInputAllocsWith_adtsExt h.2⟩
  | .record none fs, h | .rowLit none fs, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsFieldsWith_adtsExt h
  | .recExtend base updates, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsFieldsWith_adtsExt h.2⟩
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h | .tableDrop a b, h
  | .setRef a b, h | .rawArrayOf _ a b, h | .rawArrayGet a b, h
  | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h | .tryCatch a b, h
  | .unverifiedCast _ _ a b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsWith_adtsExt h.2⟩
  | .verifiedCast _ _ a b, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkInputAllocsWith_adtsExt h.1.2⟩, checkInputAllocsWith_adtsExt h.2⟩
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkInputAllocsWith_adtsExt h.1.1, checkInputAllocsWith_adtsExt h.1.2⟩,
      checkInputAllocsWith_adtsExt h.2⟩
  | .tableRow a bs, h | .tableSelect a bs, h | .app a bs, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsListWith_adtsExt h.2⟩
  | .tableLit none _ _ rows, h => by
    simp only [checkInputAllocsWith] at h ⊢
    exact checkInputAllocsRowsWith_adtsExt h
  | .cases_ _ _ _ scrut brs elseBr, h => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkInputAllocsWith_adtsExt h.1.1, checkInputAllocsBranchesWith_adtsExt h.1.2⟩,
      checkInputAllocsOptWith_adtsExt h.2⟩

theorem checkInputAllocsListWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {es : List Expr},
      checkInputAllocsListWith allowVerified Δ es = true →
      checkInputAllocsListWith allowVerified (Δ ++ Δ') es = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsListWith_adtsExt h.2⟩

theorem checkInputAllocsFieldsWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {fs : List (PString × Expr)},
      checkInputAllocsFieldsWith allowVerified Δ fs = true →
      checkInputAllocsFieldsWith allowVerified (Δ ++ Δ') fs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp only [checkInputAllocsFieldsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsFieldsWith_adtsExt h.2⟩

theorem checkInputAllocsRowsWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {rs : List (List Expr)},
      checkInputAllocsRowsWith allowVerified Δ rs = true →
      checkInputAllocsRowsWith allowVerified (Δ ++ Δ') rs = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [checkInputAllocsRowsWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsListWith_adtsExt h.1, checkInputAllocsRowsWith_adtsExt h.2⟩

theorem checkInputAllocsBranchesWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {bs : List (Nat × Expr)},
      checkInputAllocsBranchesWith allowVerified Δ bs = true →
      checkInputAllocsBranchesWith allowVerified (Δ ++ Δ') bs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp only [checkInputAllocsBranchesWith, Bool.and_eq_true] at h ⊢
    exact ⟨checkInputAllocsWith_adtsExt h.1, checkInputAllocsBranchesWith_adtsExt h.2⟩

theorem checkInputAllocsOptWith_adtsExt {allowVerified : Bool} {Δ Δ' : Adts} :
    ∀ {oe : Option Expr},
      checkInputAllocsOptWith allowVerified Δ oe = true →
      checkInputAllocsOptWith allowVerified (Δ ++ Δ') oe = true
  | none, _ => rfl
  | some _, h => checkInputAllocsWith_adtsExt h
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

theorem hasType_envExt {Δ Δ' : Adts} {R R' : Refines} {D D' : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ R D ST tvars ΓK ΓR Γ e T →
      HasType (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ R D ST
    (fun tvars ΓK ΓR Γ e T _ => HasType (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => HasTypeArgs (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => HasTypeFields (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => HasTypeRows (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => HasTypeSelectCols (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => HasTypeBodies (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      HasTypeBranches (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ adt tyArgs retTy branches)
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
  case t_unverifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hrd h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_unverifiedCast h1 h2 (getElem?_append_of_some hrd) h4 h5 h6 h7 ih1 ih2
  case t_verifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hrd h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_verifiedCast h1 h2 (getElem?_append_of_some hrd) h4 h5 h6 h7 ih1 ih2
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

theorem hasTypeArgs_envExt {Δ Δ' : Adts} {R R' : Refines} {D D' : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ es ts →
      HasTypeArgs (Δ ++ Δ') (R ++ R') (D ++ D') ST tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [], .nil => .nil
  | _, _, _, _, _ :: _, _ :: _, .cons h hs => .cons (hasType_envExt h) (hasTypeArgs_envExt hs)

theorem hasType_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : HasType Δ R D ST tvars ΓK ΓR Γ e T) :
    HasType (Δ ++ Δ') (R ++ R') D ST tvars ΓK ΓR Γ e T := by
  have h' : HasType (Δ ++ Δ') (R ++ R') (D ++ []) ST tvars ΓK ΓR Γ e T := hasType_envExt h
  simpa using h'

theorem hasType_defsExt {Δ : Adts} {R : Refines} {D D' : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : HasType Δ R D ST tvars ΓK ΓR Γ e T) :
    HasType Δ R (D ++ D') ST tvars ΓK ΓR Γ e T := by
  have h' : HasType (Δ ++ []) (R ++ []) (D ++ D') ST tvars ΓK ΓR Γ e T := hasType_envExt h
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

theorem hasType_sameDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs} {ST : StoreTy}
    (hsame : D1.map (·.ty) = D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ R D1 ST tvars ΓK ΓR Γ e T →
      HasType Δ R D2 ST tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ R D1 ST
    (fun tvars ΓK ΓR Γ e T _ => HasType Δ R D2 ST tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => HasTypeArgs Δ R D2 ST tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => HasTypeFields Δ R D2 ST tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => HasTypeRows Δ R D2 ST tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => HasTypeSelectCols Δ R D2 ST tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => HasTypeBodies Δ R D2 ST tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      HasTypeBranches Δ R D2 ST tvars ΓK ΓR Γ adt tyArgs retTy branches)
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
  case t_unverifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_unverifiedCast h1 h2 h3 h4 h5 h6 h7 ih1 ih2
  case t_verifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_verifiedCast h1 h2 h3 h4 h5 h6 h7 ih1 ih2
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

inductive WfTopDeclsWith (allowVerified : Bool) (Δ : Adts) (R : Refines) :
    Defs → List TopDecl → Defs → Prop where
  | nil {D_sig} :
      WfTopDeclsWith allowVerified Δ R D_sig [] D_sig
  | cons_funGroup {D_sig fg rest D_out} :
      (∀ d ∈ fg,
        isVal d.body = true ∧
        checkInputAllocsWith allowVerified Δ d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ R (D_sig ++ fg) [] 0 [] [] [] d.body d.ty) →
      WfTopDeclsWith allowVerified Δ R (D_sig ++ fg) rest D_out →
      WfTopDeclsWith allowVerified Δ R D_sig (.funGroup fg :: rest) D_out
  | cons_valDecl {D_sig ty init rest D_out} :
      checkInputAllocsWith allowVerified Δ init = true →
      freeFrom 0 0 0 ty = true →
      WfTy Δ 0 [] [] ty = true →
      HasType Δ R D_sig [] 0 [] [] [] init ty →
      WfTopDeclsWith allowVerified Δ R (D_sig ++ [{ ty := ty, body := .lit .nothing }]) rest D_out →
      WfTopDeclsWith allowVerified Δ R D_sig (.valDecl ty init :: rest) D_out

abbrev WfTopDecls := WfTopDeclsWith false
abbrev WfUpgradedTopDecls := WfTopDeclsWith true

def WfModuleMainWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D : Defs) :
    Option (Expr × Ty) → Prop
  | none => True
  | some (mainE, mainTy) =>
    checkInputAllocsWith allowVerified Δ mainE = true ∧
    freeFrom 0 0 0 mainTy = true ∧
    WfTy Δ 0 [] [] mainTy = true ∧
    HasType Δ R D [] 0 [] [] [] mainE mainTy

abbrev WfModuleMain := WfModuleMainWith false
abbrev WfUpgradedModuleMain := WfModuleMainWith true

theorem wfTopDeclsWith_adtsRefinesExt {allowVerified : Bool} {Δ Δ' : Adts} {R R' : Refines} :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      WfTopDeclsWith allowVerified Δ R D_sig decls D_out →
      WfTopDeclsWith allowVerified (Δ ++ Δ') (R ++ R') D_sig decls D_out
  | _, [], _, .nil => .nil
  | _, .funGroup _ :: _, _, .cons_funGroup hfg hrest =>
    .cons_funGroup
      (fun d hd =>
        let ⟨h1, h2, h3, h4, h5⟩ := hfg d hd
        ⟨h1, checkInputAllocsWith_adtsExt h2, h3, wfTy_adtsExt h4, hasType_adtsRefinesExt h5⟩)
      (wfTopDeclsWith_adtsRefinesExt hrest)
  | _, .valDecl _ _ :: _, _, .cons_valDecl ha hf hw hi hrest =>
    .cons_valDecl (checkInputAllocsWith_adtsExt ha) hf (wfTy_adtsExt hw) (hasType_adtsRefinesExt hi)
      (wfTopDeclsWith_adtsRefinesExt hrest)

theorem wfTopDeclsWith_append {allowVerified : Bool} {Δ : Adts} {R : Refines} :
    ∀ {D0 D1 D2 : Defs} {ds1 ds2 : List TopDecl},
      WfTopDeclsWith allowVerified Δ R D0 ds1 D1 →
      WfTopDeclsWith allowVerified Δ R D1 ds2 D2 →
      WfTopDeclsWith allowVerified Δ R D0 (ds1 ++ ds2) D2
  | _, _, _, [], _, .nil, h2 => h2
  | _, _, _, .funGroup _ :: _, _, .cons_funGroup hfg hrest, h2 =>
    .cons_funGroup hfg (wfTopDeclsWith_append hrest h2)
  | _, _, _, .valDecl _ _ :: _, _, .cons_valDecl ha hf hw hi hrest, h2 =>
    .cons_valDecl ha hf hw hi (wfTopDeclsWith_append hrest h2)

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem checkTopDeclsWith_sound {allowVerified : Bool} {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ) :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      checkTopDeclsWith allowVerified Δ R D_sig decls = .ok D_out →
      WfTopDeclsWith allowVerified Δ R D_sig decls D_out
  | _, [], _, h => by
    cases h
    exact .nil
  | _, .funGroup fg :: rest, _, h => by
    unfold checkTopDeclsWith at h
    obtain ⟨_, hdefs, hrest⟩ := bind_ok_inv h
    exact .cons_funGroup (checkDefListWith_sound hwfΔ hdefs) (checkTopDeclsWith_sound hwfΔ hrest)
  | _, .valDecl ty init :: rest, _, h => by
    unfold checkTopDeclsWith at h
    split at h
    · rename_i hcond0
      simp only [Bool.and_eq_true] at hcond0
      rcases hcond0 with ⟨⟨⟨halloc, hfree⟩, hwfT⟩, _⟩
      obtain ⟨actual, hsynth, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        obtain ⟨htInit, hsepAct⟩ := synthExpr_sound hwfΔ rfl rfl rfl hsynth
        have htSub : HasType Δ R _ [] 0 [] [] [] init ty :=
          .t_subsumption htInit hfree (strictSubCheck_sepSub rfl hsepAct (wfTy_to_sepTy hwfT) hsub)
        exact .cons_valDecl halloc hfree hwfT htSub (checkTopDeclsWith_sound hwfΔ hrest)
      · cases hrest
    · cases h

theorem wfTopDeclsWith_prefixTys {allowVerified : Bool} {Δ : Adts} {R : Refines} :
    ∀ {D_sig : Defs} {decls : List TopDecl} {D_out : Defs},
      WfTopDeclsWith allowVerified Δ R D_sig decls D_out →
      ∃ tail, D_sig.map (·.ty) ++ tail = D_out.map (·.ty)
  | _, [], _, .nil => ⟨[], List.append_nil _⟩
  | _, .funGroup fg :: _, _, .cons_funGroup _ hrest => by
    obtain ⟨tail, h⟩ := wfTopDeclsWith_prefixTys hrest
    exact ⟨fg.map (·.ty) ++ tail, by rw [← List.append_assoc, ← List.map_append, h]⟩
  | _, .valDecl ty _ :: _, _, .cons_valDecl _ _ _ _ hrest => by
    obtain ⟨tail, h⟩ := wfTopDeclsWith_prefixTys hrest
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

theorem checkModuleInEnvWith_sound {allowVerified : Bool} {Δ : Adts} {R : Refines} {D_sig : Defs} {m : ModuleUnit}
    {Δ_out : Adts} {R_out : Refines} {D_out : Defs}
    (h : checkModuleInEnvWith allowVerified Δ R D_sig m = .ok (Δ_out, R_out, D_out)) :
    m.baseAdts = Δ.length ∧
    m.baseRefines = R.length ∧
    m.baseDefs = D_sig.length ∧
    Δ_out = Δ ++ m.adts ∧
    R_out = R ++ m.refines ∧
    WfAdts Δ_out ∧
    WfRefines Δ_out R_out ∧
    WfHooksAt Δ_out D_out ∧
    WfRefinePredsAt R_out D_out ∧
    WfTopDeclsWith allowVerified Δ_out R_out D_sig m.decls D_out ∧
    WfModuleMainWith allowVerified Δ_out R_out D_out m.main := by
  dsimp only [checkModuleInEnvWith] at h
  split at h
  · rename_i hoff0
    simp only [Bool.and_eq_true, beq_iff_eq] at hoff0
    rcases hoff0 with ⟨⟨hoffA, hoffR⟩, hoffD⟩
    split at h
    · rename_i hwfAR
      simp only [Bool.and_eq_true] at hwfAR
      rcases hwfAR with ⟨hwfΔ', hwfR'⟩
      obtain ⟨D_top, htop, hhookB⟩ := bind_ok_inv h
      have hwfTop := checkTopDeclsWith_sound hwfΔ' htop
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
            rcases hmcond0 with ⟨⟨⟨hmalloc, hmfree⟩, hmwf⟩, _⟩
            obtain ⟨mTy, hmsynth, hmsubB⟩ := bind_ok_inv hhookB
            split at hmsubB
            · rename_i hmsub
              cases hmsubB
              obtain ⟨htM, hsepM⟩ := synthExpr_sound hwfΔ' rfl rfl rfl hmsynth
              have htMain : HasType (Δ ++ m.adts) (R ++ m.refines) D_out [] 0 [] [] [] mainE mainTy :=
                .t_subsumption htM hmfree (strictSubCheck_sepSub rfl hsepM (wfTy_to_sepTy hmwf) hmsub)
              exact ⟨hoffA, hoffR, hoffD, rfl, rfl, hwfΔ', hwfR', hwfHooks, hwfRefPreds, hwfTop,
                hmalloc, hmfree, hmwf, htMain⟩
            · cases hmsubB
          · cases hhookB
      · cases hhookB
    · cases h
  · cases h

private theorem checkModuleListWith_sound {allowVerified : Bool} :
    ∀ {ms : List ModuleUnit} {Δ Δ_out : Adts} {R R_out : Refines} {D_sig D_out : Defs} {accDecls : List TopDecl},
      WfAdts Δ →
      WfRefines Δ R →
      WfHooksAt Δ D_sig →
      WfRefinePredsAt R D_sig →
      WfTopDeclsWith allowVerified Δ R [] accDecls D_sig →
      checkModuleListWith allowVerified Δ R D_sig ms = .ok (Δ_out, R_out, D_out) →
      Δ_out = ms.foldl (fun acc m => acc ++ m.adts) Δ ∧
      R_out = ms.foldl (fun acc m => acc ++ m.refines) R ∧
      WfAdts Δ_out ∧
      WfRefines Δ_out R_out ∧
      WfHooksAt Δ_out D_out ∧
      WfRefinePredsAt R_out D_out ∧
      WfTopDeclsWith allowVerified Δ_out R_out [] (ms.foldl (fun acc m => acc ++ m.decls) accDecls) D_out
  | [], _, _, _, _, _, _, _, hwfΔ, hwfR, hwfH, hwfRP, hacc, h => by
    cases h
    exact ⟨rfl, rfl, hwfΔ, hwfR, hwfH, hwfRP, hacc⟩
  | m :: ms, Δ, Δ_out, R, R_out, D_sig, D_out, accDecls, _, _, _, _, hacc, h => by
    unfold checkModuleListWith at h
    obtain ⟨⟨Δ', R', D'⟩, hm, hrest⟩ := bind_ok_inv h
    dsimp only at hrest
    obtain ⟨_, _, _, rfl, rfl, hwfΔ', hwfR', hwfH', hwfRP', htopM, _⟩ := checkModuleInEnvWith_sound hm
    have hacc' : WfTopDeclsWith allowVerified (Δ ++ m.adts) (R ++ m.refines) [] (accDecls ++ m.decls) D' :=
      wfTopDeclsWith_append (wfTopDeclsWith_adtsRefinesExt hacc) htopM
    exact checkModuleListWith_sound (ms := ms) (Δ := Δ ++ m.adts) (R := R ++ m.refines)
      hwfΔ' hwfR' hwfH' hwfRP' hacc' hrest

private theorem checkModuleListWith_append (allowVerified : Bool) :
    ∀ (ms1 ms2 : List ModuleUnit) (Δ : Adts) (R : Refines) (D_sig : Defs),
      checkModuleListWith allowVerified Δ R D_sig (ms1 ++ ms2) =
        (do let (Δ1, R1, D1) ← checkModuleListWith allowVerified Δ R D_sig ms1
            checkModuleListWith allowVerified Δ1 R1 D1 ms2)
  | [], _, _, _, _ => rfl
  | m :: ms1, ms2, Δ, R, D_sig => by
    simp only [List.cons_append, checkModuleListWith]
    cases checkModuleInEnvWith allowVerified Δ R D_sig m with
    | error _ => rfl
    | ok triple => exact checkModuleListWith_append allowVerified ms1 ms2 triple.1 triple.2.1 triple.2.2

def WfDAGWith (allowVerified : Bool) (mods : List ModuleUnit) (leaf : ModuleUnit) : Prop :=
  let allMods := mods ++ [leaf]
  let Δ_all := allMods.foldl (fun acc m => acc ++ m.adts) []
  let R_all := allMods.foldl (fun acc m => acc ++ m.refines) []
  let allDecls := allMods.foldl (fun acc m => acc ++ m.decls) []
  ∃ D_all,
    WfAdts Δ_all ∧
    WfRefines Δ_all R_all ∧
    WfHooksAt Δ_all D_all ∧
    WfRefinePredsAt R_all D_all ∧
    WfTopDeclsWith allowVerified Δ_all R_all [] allDecls D_all ∧
    WfModuleMainWith allowVerified Δ_all R_all D_all leaf.main

abbrev WfDAG := WfDAGWith false
abbrev WfUpgradedDAG := WfDAGWith true

theorem checkDAGWith_sound {allowVerified : Bool} {mods : List ModuleUnit} {leaf : ModuleUnit}
    (h : checkDAGWith allowVerified mods leaf = .ok ()) :
    WfDAGWith allowVerified mods leaf := by
  unfold checkDAGWith at h
  obtain ⟨⟨Δ_out, R_out, D_out⟩, hlist, _⟩ := bind_ok_inv h
  have hwfEmpty : WfAdts [] := rfl
  have hwfRefEmpty : WfRefines [] [] := rfl
  have hwfHooksEmpty : WfHooksAt [] [] := fun _ _ _ _ hadt => by simp at hadt
  have hwfRefPredsEmpty : WfRefinePredsAt [] [] := fun _ _ _ _ hr => by simp at hr
  obtain ⟨hΔeq, hReq, hwfOut, hwfROut, hwfHooksOut, hwfRPOut, htopOut⟩ :=
    checkModuleListWith_sound hwfEmpty hwfRefEmpty hwfHooksEmpty hwfRefPredsEmpty .nil hlist
  rw [checkModuleListWith_append] at hlist
  obtain ⟨⟨Δ_mods, R_mods, D_mods⟩, _, hleafList⟩ := bind_ok_inv hlist
  dsimp only [checkModuleListWith] at hleafList
  obtain ⟨⟨Δ_leaf, R_leaf, D_leaf⟩, hleaf, hnil⟩ := bind_ok_inv hleafList
  dsimp only [checkModuleListWith] at hnil
  cases hnil
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmainLeaf⟩ := checkModuleInEnvWith_sound hleaf
  subst hΔeq; subst hReq
  exact ⟨D_out, hwfOut, hwfROut, hwfHooksOut, hwfRPOut, htopOut, hmainLeaf⟩

theorem checkDAG_sound {mods : List ModuleUnit} {leaf : ModuleUnit}
    (h : checkDAG mods leaf = .ok ()) : WfDAG mods leaf :=
  checkDAGWith_sound h

theorem checkUpgradedDAG_sound {mods : List ModuleUnit} {leaf : ModuleUnit}
    (h : checkUpgradedDAG mods leaf = .ok ()) : WfUpgradedDAG mods leaf :=
  checkDAGWith_sound h

end StaticPyret
