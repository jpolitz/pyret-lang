import StaticPyretVerify.CastUpgradeCompatData

namespace StaticPyretVerify

open StaticPyret

private theorem applyLetExitExcept_error_pub :
    ∀ (k : Nat) (err : String), applyLetExitExcept k (.error err) = .error err
  | 0, _ => rfl
  | k + 1, err => applyLetExitExcept_error_pub k err

theorem synthExprTR_letExit_pub (Δ : Adts) (R : Refines) (D : Defs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (k : Nat) (e : Expr) :
    synthExprTR Δ R D tvars ΓK ΓR Γ k e =
      applyLetExitExcept k (synthExprTR Δ R D tvars ΓK ΓR Γ 0 e) := by
  cases e with
  | let_ ty val body =>
    have ihK := synthExprTR_letExit_pub Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) (k + 1) body
    have ih1 := synthExprTR_letExit_pub Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) 1 body
    unfold synthExprTR
    by_cases hwf : (WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty) = true
    · simp only [hwf, ↓reduceIte]
      cases synthExprTR Δ R D tvars ΓK ΓR Γ 0 val with
      | error err => dsimp only; exact (applyLetExitExcept_error_pub k err).symm
      | ok valTy =>
        dsimp only
        by_cases hsub : strictSubCheck subCheckFuel valTy ty = true
        · simp only [hsub, ↓reduceIte]
          rw [ihK, ih1]; rfl
        · simp only [hsub, Bool.false_eq_true, ↓reduceIte]; exact (applyLetExitExcept_error_pub k _).symm
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact (applyLetExitExcept_error_pub k _).symm
  | seq e1 e2 =>
    have ih := synthExprTR_letExit_pub Δ R D tvars ΓK ΓR Γ k e2
    unfold synthExprTR
    cases synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1 with
    | error err => dsimp only; exact (applyLetExitExcept_error_pub k err).symm
    | ok _ => exact ih
  | lit l => cases l <;> (unfold synthExprTR; rfl)
  | _ => unfold synthExprTR; rfl

theorem synthExpr_let_eq_pub (Δ : Adts) (R : Refines) (D : Defs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (ty : Ty) (val body : Expr) :
    synthExpr Δ R D tvars ΓK ΓR Γ (.let_ ty val body) =
      (if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty then do
        let valTy ← synthExpr Δ R D tvars ΓK ΓR Γ val
        if strictSubCheck subCheckFuel valTy ty then do
          let Γ_inner := shiftValTy 1 ty :: Γ.map (shiftValTy 1)
          let bodyTyInner ← synthExpr Δ R D tvars ΓK ΓR Γ_inner body
          let outTy := exitValBindersInTy 1 .cov bodyTyInner
          if noInvUnresTy false outTy then .ok outTy
          else .error "invariant refinement value dependency escapes scope"
        else .error "let binding type mismatch"
      else .error "ill-formed let annotation") := by
  conv => lhs; unfold synthExpr synthExprTR
  rw [synthExprTR_letExit_pub Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) 1 body]
  dsimp only [synthExpr]
  by_cases hwf : (WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty) = true
  · simp only [hwf, ↓reduceIte]
    cases synthExprTR Δ R D tvars ΓK ΓR Γ 0 val with
    | error _ => rfl
    | ok valTy =>
      dsimp only [Bind.bind, Except.bind]
      by_cases hsub : strictSubCheck subCheckFuel valTy ty = true
      · simp only [hsub, ↓reduceIte]
        cases synthExprTR Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) 0 body <;> rfl
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte]
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte]

theorem synthExpr_seq_eq_pub (Δ : Adts) (R : Refines) (D : Defs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (e1 e2 : Expr) :
    synthExpr Δ R D tvars ΓK ΓR Γ (.seq e1 e2) =
      (do
        let _ ← synthExpr Δ R D tvars ΓK ΓR Γ e1
        synthExpr Δ R D tvars ΓK ΓR Γ e2) := by
  conv => lhs; unfold synthExpr synthExprTR
  dsimp only [synthExpr]
  cases synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1 <;> rfl

theorem trunc1_truncLe_succ {j' k' : Nat} (hj : j' ≤ k') (w : World (k' + 1)) :
    trunc1 (truncLe (Nat.succ_le_succ hj) w) = truncLe (Nat.le_succ_of_le hj) w := by
  let u := truncLe (Nat.succ_le_succ hj) w
  have h1 : trunc1 u = truncLe (Nat.le_succ j') u := by
    cases j' with
    | zero => rfl
    | succ j0 =>
      dsimp only [truncLe]
      have hne : ¬ (j0 + 1 = j0 + 1 + 1) := by omega
      simp only [hne, ↓reduceDIte]
  change trunc1 u = _
  rw [h1]
  dsimp only [u]
  rw [truncLe_trans]

theorem dynSubstList_dynLiftN_eq_append (Δ : Adts) (vs γ : List DynExpr) (body : DynExpr) :
    dynSubstList Δ vs (dynSubst Δ (dynLiftN Δ vs.length (dynSubstEnv γ)) body) =
      dynSubstList Δ (vs ++ γ) body := by
  dsimp only [dynSubstList]
  rw [dynSubst_comp]
  refine dynSubst_congr Δ (fun i => ?_) body
  dsimp only [dynLiftN]
  by_cases hi : i < vs.length
  · have hiApp : i < (vs ++ γ).length := by simp; omega
    simp only [hi, ↓reduceIte, dynSubst, dynSubstEnv, hiApp, ↓reduceDIte, List.getElem_append_left hi]
  · simp only [hi, ↓reduceIte]
    rw [dynSubst_dynRename]
    have hId : ∀ j, dynSubstEnv vs (j + vs.length) = .bvar j := by
      intro j
      have hnj : ¬ (j + vs.length < vs.length) := by omega
      simp [dynSubstEnv, hnj]
    rw [dynSubst_congr Δ hId, dynSubst_bvar_id]
    by_cases hg : i - vs.length < γ.length
    · have hiApp : i < (vs ++ γ).length := by simp; omega
      simp only [dynSubstEnv, hg, hiApp, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hi)]
    · have hniApp : ¬ (i < (vs ++ γ).length) := by simp; omega
      simp only [dynSubstEnv, hg, hniApp, ↓reduceDIte]
      exact congrArg DynExpr.bvar (by simp; omega)

def isValWrapper : Expr → Bool
  | .lit _ => true
  | .lam _ _ => true
  | .recLam _ _ _ _ => true
  | .methVal _ _ => true
  | .adtCtor _ _ _ (some _) [] => true
  | .tyLam e | .keyLam _ e | .rowLam _ e | .fold _ e | .sub e _ => isValWrapper e
  | .tyApp e _ | .keyApp e _ | .rowApp e _ | .unfold e | .instFields e _ => isValWrapper e
  | _ => false

theorem isValWrapper_of_isPolySafe :
    ∀ {e : Expr}, isPolySafe e = true → isValWrapper e = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _ => rfl
  | .adtCtor _ _ _ (some _) [], _ => rfl
  | .tyLam e, h | .keyLam _ e, h | .rowLam _ e, h | .fold _ e, h | .sub e _, h =>
    isValWrapper_of_isPolySafe (e := e) h
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h | .keyApp _ _, h | .rowApp _ _, h
  | .unfold _, h | .tuple _ _, h | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h
  | .instFields _ _, h | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h
  | .rowLit1 _ _, h | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h
  | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h
  | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h
  | .tableStack _ _, h | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h
  | .tableRename _ _ _, h | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h
  | .allocUninit _, h | .deref _, h | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h
  | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .adtCtor _ _ _ none _, h | .adtCtor _ _ _ (some _) (_ :: _), h
  | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h | .asTag _ _ _, h
  | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h
  | .seq _ _, h | .tryCatch _ _, h | .raise _, h | .unverifiedCast _ _ _ _, h
  | .verifiedCast _ _ _ _, h => by simp [isPolySafe] at h

theorem isValWrapper_of_isMethFnLam :
    ∀ {e : Expr}, isMethFnLam e = true → isValWrapper e = true
  | .lam _ _, _ => rfl
  | .sub e _, h | .instFields e _, h | .tyApp e _, h | .keyApp e _, h | .rowApp e _, h
  | .fold _ e, h | .unfold e, h | .tyLam e, h | .keyLam _ e, h | .rowLam _ e, h =>
    isValWrapper_of_isMethFnLam (e := e) h
  | .bvar _, h | .gvar _, h | .lit _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tuple _ _, h | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h | .rowLit1 _ _, h
  | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h
  | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h
  | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h
  | .tableStack _ _, h | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h
  | .tableRename _ _ _, h | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h
  | .allocUninit _, h | .deref _, h | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h
  | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .adtCtor _ _ _ _ _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h
  | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .tryCatch _ _, h | .raise _, h | .unverifiedCast _ _ _ _, h
  | .verifiedCast _ _ _ _, h => by simp [isMethFnLam] at h

theorem VerifiedUpgrade.eraseExpr_isMethFnLam
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {e1 : Expr} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {facts : List LocalFact} {e2 : Expr}
    (hup : VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2)
    (hm : isMethFnLam e1 = true) :
    ∃ ar fb1 fb2, eraseExpr e1 = .lam ar fb1 ∧ eraseExpr e2 = .lam ar fb2 := by
  cases e1 <;> try (simp [isMethFnLam] at hm)
  case lam _ _ =>
    cases hup; exact ⟨_, _, _, rfl, rfl⟩
  case tyLam _ =>
    cases hup with | tyLam h => exact h.eraseExpr_isMethFnLam hm
  case tyApp _ _ =>
    cases hup with | tyApp h => exact h.eraseExpr_isMethFnLam hm
  case keyLam _ _ =>
    cases hup with | keyLam h => exact h.eraseExpr_isMethFnLam hm
  case keyApp _ _ =>
    cases hup with | keyApp h => exact h.eraseExpr_isMethFnLam hm
  case rowLam _ _ =>
    cases hup with | rowLam h => exact h.eraseExpr_isMethFnLam hm
  case rowApp _ _ =>
    cases hup with | rowApp h => exact h.eraseExpr_isMethFnLam hm
  case fold _ _ =>
    cases hup with | fold h => exact h.eraseExpr_isMethFnLam hm
  case unfold _ =>
    cases hup with | unfold h => exact h.eraseExpr_isMethFnLam hm
  case instFields _ _ =>
    cases hup with | instFields h => exact h.eraseExpr_isMethFnLam hm
  case sub _ _ =>
    cases hup with | sub h => exact h.eraseExpr_isMethFnLam hm

theorem exprRel_bvar {Δ : Adts} {R : Refines}
    {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr} {i : Nat} {T : Ty}
    (hΓ : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hget : Γ[i]? = some T) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
      (dynSubstList Δ γ1 (.bvar i)) (dynSubstList Δ γ2 (.bvar i)) := by
  obtain ⟨v1, v2, hg1, hg2, hv1, hv2, hint⟩ := hΓ.2.2 i T hget
  have hi1 : i < γ1.length := by
    cases hlt : decide (i < γ1.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hg1
      cases hg1
  have hi2 : i < γ2.length := by
    cases hlt : decide (i < γ2.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hg2
      cases hg2
  have he1 : dynSubstList Δ γ1 (.bvar i) = v1 := by
    dsimp only [dynSubstList, dynSubst, dynSubstEnv]
    simp only [hi1, ↓reduceDIte]
    exact Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans hg1)
  have he2 : dynSubstList Δ γ2 (.bvar i) = v2 := by
    dsimp only [dynSubstList, dynSubst, dynSubstEnv]
    simp only [hi2, ↓reduceDIte]
    exact Option.some.inj ((List.getElem?_eq_getElem hi2).symm.trans hg2)
  rw [he1, he2]
  exact exprRelWith_val hv1 hv2 hint

theorem exprRel_gvar {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {i : Nat} {d : DefEntry}
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hget : D[i]? = some d)
    (hfree : freeFrom 0 0 0 d.ty = true)
    (hsep : SepTy [] [] d.ty = true)
    (hnl : noLocalValIdx d.ty = true) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] d.ty wj u1 u2)
      (.gvar i) (.gvar i) := by
  cases k with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ k' =>
    refine exprRelWith_step_pair rfl ?_
    intro k0 heq σ1 σ2 a1 a2 w1 hsat ha1 ha2
    injection heq with hk0; subst hk0
    dsimp only [w1] at hsat ha1 ha2 ⊢
    obtain ⟨v1, v2, hd1, hd2, hv1, hv2, hint⟩ := hG.1 i d hget
    have hs2 : dynStepFn Δ (wBase w).defs2 σ2 a2 (.gvar i) = some (σ2, a2, .step v2) := by
      simp [dynStepFn, hd2]
    have hs1 : dynStepFn Δ (wBase w).defs1 σ1 a1 (.gvar i) = some (σ1, a1, .step v1) := by
      simp [dynStepFn, hd1]
    have hint' : interpSlice Δ R k' [] [] [] [] [] d.ty (trunc1 w) v1 v2 :=
      (interpFam Δ R [] [] [] [] [] d.ty).anti hint
    have hintEnv : interpSlice Δ R k' ρT ρK ρR γ1 [] d.ty (trunc1 w) v1 v2 :=
      (interpSlice_closed_ty_iff (sepTy_noOrderedRvar d.ty hsep) hfree hnl).mp hint'
    exact ⟨σ2, a2, v2, σ1, a1, v1, trunc1 w, hs2, .single rfl hs1,
      WExtKeepDefs.refl k' (trunc1 w), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2,
      exprRelWith_val hv1 hv2 hintEnv⟩

def litTy : Lit → Ty
  | .num _ => .num
  | .str s => .singStr (.lit s)
  | .bool _ => .bool
  | .nothing => .nothing

theorem interpSlice_lit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} (l : Lit) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (litTy l) w (.lit l) (.lit l) := by
  cases l with
  | num nv =>
    dsimp only [litTy, interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨nv, rfl, rfl⟩
  | str s =>
    dsimp only [litTy, interpSlice, interpFam]; rw [rawInterp_singStr]; exact ⟨rfl, rfl⟩
  | bool b =>
    dsimp only [litTy, interpSlice, interpFam]; rw [rawInterp_bool]; exact ⟨b, rfl, rfl⟩
  | nothing =>
    dsimp only [litTy, interpSlice, interpFam]; rw [rawInterp_nothing]; exact ⟨rfl, rfl⟩

theorem exprRel_lit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} (l : Lit) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (litTy l) wj u1 u2)
      (.lit l) (.lit l) :=
  exprRelWith_val rfl rfl (interpSlice_lit l)

private theorem dynStepArgList_allVals_of_forall {Δ : Adts} (D : DynDefs) (σ : DynStore) (a : Nat) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → dynStepArgList Δ D σ a vs = .allVals
  | [], _ => rfl
  | u :: us, h => by
    simp [dynStepArgList, h u List.mem_cons_self,
      dynStepArgList_allVals_of_forall D σ a (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem interpSlice_lam {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {paramTys : List Ty} {retTyInner : Ty} {b1 b2 : DynExpr}
    (hsemPs : WfSemList Δ [paramTys.length] paramTys = true)
    (hsemRet : WfSemTy Δ [] retTyInner = true)
    (hbody : ∀ (j' : Nat) (hj : j' < k) (wj : World j') (vs1 vs2 : List DynExpr),
      WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
      WorldDefsWf Δ R j' wj →
      vs1.length = paramTys.length →
      vs2.length = paramTys.length →
      (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
        isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
      (∀ (i : Nat) (hp : i < paramTys.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT ρK ρR (vs1 ++ γ1) []
          (openArrowTy paramTys.length 0 paramTys[i]) wj vs1[i] vs2[i]) →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR (vs1 ++ γ1) [] retTyInner wn u1 u2)
        (dynSubstList Δ (vs1 ++ γ1) b1) (dynSubstList Δ (vs2 ++ γ2) b2)) :
    interpSlice Δ R k ρT ρK ρR γ1 []
      (.arrow paramTys (closeArrowTy paramTys.length 0 retTyInner)) w
      (dynSubstList Δ γ1 (.lam paramTys.length b1))
      (dynSubstList Δ γ2 (.lam paramTys.length b2)) := by
  let m := paramTys.length
  let b1_γ := dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ1)) b1
  let b2_γ := dynSubst Δ (dynLiftN Δ m (dynSubstEnv γ2)) b2
  change interpSlice Δ R k ρT ρK ρR γ1 [] (.arrow paramTys (closeArrowTy m 0 retTyInner)) w
    (.lam m b1_γ) (.lam m b2_γ)
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_arrow]
  refine ⟨.lam m b1_γ b2_γ, rfl, rfl, ?_⟩
  cases k with
  | zero => trivial
  | succ k' =>
    intro j' hj wj hwj hwfDefs vs1 vs2 hvs1 hvs2 hargs
    have hvals : ∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
        isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true := by
      intro i h1 h2
      have hp : i < paramTys.length := hvs1 ▸ h1
      have hsh := (interpFam Δ R ρT ρK ρR γ1 [vs1] paramTys[i]).shape (hargs i hp h1 h2)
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
      fun D σ a => dynStepArgList_allVals_of_forall D σ a hvList1
    have hall2 : ∀ D σ a, dynStepArgList Δ D σ a vs2 = .allVals :=
      fun D σ a => dynStepArgList_allVals_of_forall D σ a hvList2
    have hwj1 : WExt j' (truncLe (Nat.le_succ_of_le hj) w) (trunc1 wj) := by
      rw [← trunc1_truncLe_succ hj w]
      exact trunc1_mono hwj
    have hargsOpen : ∀ (i : Nat) (hp : i < paramTys.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT ρK ρR (vs1 ++ γ1) [] (openArrowTy m 0 paramTys[i]) (trunc1 wj) vs1[i] vs2[i] := by
      intro i hp h1 h2
      have hsemPi : WfSemTy Δ [m] paramTys[i] = true :=
        wfSemTy_of_getElem hsemPs (List.getElem?_eq_getElem hp)
      have hwfMap : wfValMapTy Δ (some vs1.length) 0 paramTys[i] = true :=
        hvs1 ▸ wfSemTy_to_wfValMapTy_some hsemPi
      have hopen := (interpSlice_openArrowTy_iff hwfΔ vs1 hwfMap).mp (hargs i hp h1 h2)
      rwa [hvs1] at hopen
    have hbodyRel := hbody j' (Nat.lt_succ_of_le hj) (trunc1 wj) vs1 vs2 hwj1 hwfDefs hvs1 hvs2 hvals hargsOpen
    have hwfRetMap : wfValMapTy Δ none 0 retTyInner = true := wfSemTy_to_wfValMapTy_none 0 hsemRet
    have hbodyAdapted := exprRelWith_congr_full
      (err2 := fun n wn u1 u2 => if _ : n < k' + 1 then rawInterp Δ R n [] [] [] [] [] .top wn u1 u2 else False)
      (R2 := fun n wn u1 u2 =>
        if _ : n ≤ k' + 1 then
          rawInterp Δ R n (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [vs1]
            (closeArrowTy m 0 retTyInner) wn u1 u2
        else False)
      (fun n hn _ _ _ htop => by
        have hlt : n < k' + 1 := Nat.lt_trans hn (Nat.lt_succ_of_le hj)
        simp [hlt]; exact htop)
      (fun n hn _ _ _ hret => by
        have hle : n ≤ k' + 1 := Nat.le_trans hn (Nat.le_succ_of_le hj)
        simp only [hle, ↓reduceDIte]
        have hcl := (interpSlice_closeArrowTy_iff hwfΔ vs1 hwfRetMap).mp hret
        rwa [hvs1] at hcl)
      hbodyRel
    refine exprRelWith_step_pair rfl ?_
    intro j0 heq σ1 σ2 a1 a2 wj0 hsat ha1 ha2
    injection heq with hj0Eq; subst hj0Eq
    dsimp only [wj0] at hsat ha1 ha2 ⊢
    have hs2 : dynStepFn Δ (wBase wj).defs2 σ2 a2 (.app (.lam m b2_γ) vs2) =
        some (σ2, a2, .step (dynSubstList Δ (vs2 ++ γ2) b2)) := by
      have hsub2 : dynSubstList Δ vs2 b2_γ = dynSubstList Δ (vs2 ++ γ2) b2 := by
        dsimp only [b2_γ, m]; rw [← hvs2]; exact dynSubstList_dynLiftN_eq_append Δ vs2 γ2 b2
      simp [dynStepFn, isDynVal, hall2, hvs2, hsub2, m]
    have hs1 : dynStepFn Δ (wBase wj).defs1 σ1 a1 (.app (.lam m b1_γ) vs1) =
        some (σ1, a1, .step (dynSubstList Δ (vs1 ++ γ1) b1)) := by
      have hsub1 : dynSubstList Δ vs1 b1_γ = dynSubstList Δ (vs1 ++ γ1) b1 := by
        dsimp only [b1_γ, m]; rw [← hvs1]; exact dynSubstList_dynLiftN_eq_append Δ vs1 γ1 b1
      simp [dynStepFn, isDynVal, hall1, hvs1, hsub1, m]
    exact ⟨σ2, a2, _, σ1, a1, _, trunc1 wj, hs2, .single rfl hs1,
      WExtKeepDefs.refl j' (trunc1 wj), hsat.trunc1,
      by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, hbodyAdapted⟩

theorem exprRel_lam {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {paramTys : List Ty} {retTyInner : Ty} {b1 b2 : DynExpr}
    (hsemPs : WfSemList Δ [paramTys.length] paramTys = true)
    (hsemRet : WfSemTy Δ [] retTyInner = true)
    (hbody : ∀ (j' : Nat) (hj : j' < k) (wj : World j') (vs1 vs2 : List DynExpr),
      WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
      WorldDefsWf Δ R j' wj →
      vs1.length = paramTys.length →
      vs2.length = paramTys.length →
      (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
        isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
      (∀ (i : Nat) (hp : i < paramTys.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R j' ρT ρK ρR (vs1 ++ γ1) []
          (openArrowTy paramTys.length 0 paramTys[i]) wj vs1[i] vs2[i]) →
      exprRel Δ R j' wj
        (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR (vs1 ++ γ1) [] retTyInner wn u1 u2)
        (dynSubstList Δ (vs1 ++ γ1) b1) (dynSubstList Δ (vs2 ++ γ2) b2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 []
          (.arrow paramTys (closeArrowTy paramTys.length 0 retTyInner)) wj u1 u2)
      (dynSubstList Δ γ1 (.lam paramTys.length b1))
      (dynSubstList Δ γ2 (.lam paramTys.length b2)) :=
  exprRelWith_val rfl rfl (interpSlice_lam hwfΔ hsemPs hsemRet hbody)

theorem interpSlice_methVal {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {selfTy fnTyInner : Ty} {ar : Nat} {fb1 fb2 : DynExpr}
    (hsemSelf : WfSemTy Δ [] selfTy = true)
    (hsemFnInner : WfSemTy Δ [] fnTyInner = true)
    (hnun : noInvUnresTy false (exitValBindersInTy 1 .cov fnTyInner) = true)
    (hfn : ∀ (j' : Nat) (hj : j' < k) (wj : World j') (self1 self2 : DynExpr),
      WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
      isDynVal self1 = true →
      isDynVal self2 = true →
      interpSlice Δ R j' ρT ρK ρR (self1 :: γ1) [] (shiftValTy 1 selfTy) wj self1 self2 →
      interpSlice Δ R j' ρT ρK ρR (self1 :: γ1) [] fnTyInner wj
        (dynSubstList Δ (self1 :: γ1) (.lam ar fb1))
        (dynSubstList Δ (self2 :: γ2) (.lam ar fb2))) :
    interpSlice Δ R k ρT ρK ρR γ1 []
      (.meth selfTy (exitValBindersInTy 1 .cov fnTyInner)) w
      (dynSubstList Δ γ1 (.methVal (.lam ar fb1)))
      (dynSubstList Δ γ2 (.methVal (.lam ar fb2))) := by
  let b1' := dynSubst Δ (dynLiftN Δ ar (dynLiftN Δ 1 (dynSubstEnv γ1))) fb1
  let b2' := dynSubst Δ (dynLiftN Δ ar (dynLiftN Δ 1 (dynSubstEnv γ2))) fb2
  change interpSlice Δ R k ρT ρK ρR γ1 []
    (.meth selfTy (exitValBindersInTy 1 .cov fnTyInner)) w
    (.methVal (.lam ar b1')) (.methVal (.lam ar b2'))
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_meth]
  refine ⟨.methVal (.lam ar b1') (.lam ar b2'), ⟨ar, b1', b2', rfl, rfl⟩, ?_⟩
  cases k with
  | zero => trivial
  | succ k' =>
    intro ar0 b10 b20 he1 he2 j' hj wj hwj self1 self2 hself
    injection he1 with he1'; injection he1' with harEq hb1Eq
    injection he2 with he2'; injection he2' with _ hb2Eq
    subst harEq; subst hb1Eq; subst hb2Eq
    have hwj' : WExt j' (truncLe (Nat.le_succ_of_le hj) w) wj := by
      rwa [truncLe_succ_right hj w]
    have hshSelf := (interpFam Δ R ρT ρK ρR γ1 [] selfTy).shape hself
    have hwfSelfMap : wfValMapTy Δ none 0 selfTy = true := wfSemTy_to_wfValMapTy_none 0 hsemSelf
    have hselfShifted : interpSlice Δ R j' ρT ρK ρR ([self1] ++ γ1) [] (shiftValTy 1 selfTy) wj self1 self2 :=
      (interpSlice_shiftValTy_iff hwfΔ [self1] hwfSelfMap).mp hself
    have hbind1 : bindDynMethodSelf Δ self1 (.lam ar b1') = dynSubstList Δ (self1 :: γ1) (.lam ar fb1) := by
      change dynSubstList Δ [self1] (dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (.lam ar fb1)) = _
      exact dynSubstList_singleton_dynLiftN_dynSubstEnv Δ self1 γ1 (.lam ar fb1)
    have hbind2 : bindDynMethodSelf Δ self2 (.lam ar b2') = dynSubstList Δ (self2 :: γ2) (.lam ar fb2) := by
      change dynSubstList Δ [self2] (dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ2)) (.lam ar fb2)) = _
      exact dynSubstList_singleton_dynLiftN_dynSubstEnv Δ self2 γ2 (.lam ar fb2)
    rw [hbind1, hbind2]
    have hinner := hfn j' (Nat.lt_succ_of_le hj) wj self1 self2 hwj'
      hshSelf.isDynVal_left hshSelf.isDynVal_right hselfShifted
    have hwfFnMap : wfValMapTy Δ none 0 fnTyInner = true := wfSemTy_to_wfValMapTy_none 0 hsemFnInner
    exact interpSlice_exitValBinders_cov hwfΔ [self1] hwfFnMap hnun hinner

theorem exprRel_methVal {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    {selfTy fnTyInner : Ty} {ar : Nat} {fb1 fb2 : DynExpr}
    (hsemSelf : WfSemTy Δ [] selfTy = true)
    (hsemFnInner : WfSemTy Δ [] fnTyInner = true)
    (hnun : noInvUnresTy false (exitValBindersInTy 1 .cov fnTyInner) = true)
    (hfn : ∀ (j' : Nat) (hj : j' < k) (wj : World j') (self1 self2 : DynExpr),
      WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
      isDynVal self1 = true →
      isDynVal self2 = true →
      interpSlice Δ R j' ρT ρK ρR (self1 :: γ1) [] (shiftValTy 1 selfTy) wj self1 self2 →
      interpSlice Δ R j' ρT ρK ρR (self1 :: γ1) [] fnTyInner wj
        (dynSubstList Δ (self1 :: γ1) (.lam ar fb1))
        (dynSubstList Δ (self2 :: γ2) (.lam ar fb2))) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 []
          (.meth selfTy (exitValBindersInTy 1 .cov fnTyInner)) wj u1 u2)
      (dynSubstList Δ γ1 (.methVal (.lam ar fb1)))
      (dynSubstList Δ γ2 (.methVal (.lam ar fb2))) :=
  exprRelWith_val rfl rfl (interpSlice_methVal hwfΔ hsemSelf hsemFnInner hnun hfn)

theorem interpSlice_tyLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (Rf : SemTypeFam),
      BoundedByTopUpTo Δ R k Rf →
      interpSlice Δ R k (Rf :: ρT) ρK ρR γ1 [] bodyTy w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.forall_ bodyTy) w v1 v2 := by
  have hsh := (interpFam Δ R (botFam :: ρT) ρK ρR γ1 [] bodyTy).shape
    (hbody botFam (botFam_bounded Δ R k))
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_forall]
  exact ⟨hsh, fun Rf hbnd => hbody Rf hbnd⟩

theorem exprRel_tyLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (Rf : SemTypeFam),
      BoundedByTopUpTo Δ R k Rf →
      interpSlice Δ R k (Rf :: ρT) ρK ρR γ1 [] bodyTy w v1 v2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.forall_ bodyTy) wj u1 u2)
      v1 v2 := by
  have hint := interpSlice_tyLam hbody
  have hsh := (interpFam Δ R ρT ρK ρR γ1 [] (.forall_ bodyTy)).shape hint
  exact exprRelWith_val hsh.isDynVal_left hsh.isDynVal_right hint

theorem interpSlice_tyApp {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {fnTy0 bodyTy argTy : Ty} {v1 v2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forall_ bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hnfArg : noFreeArrowParam 0 argTy = true)
    (hnmArg : noSurfaceMeth argTy = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] fnTy0 w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (substTy0 argTy bodyTy) w v1 v2 := by
  have hfa : interpSlice Δ R k ρT ρK ρR γ1 [] (.forall_ bodyTy) w v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hv
  dsimp only [interpSlice, interpFam] at hfa
  rw [rawInterp_forall] at hfa
  have hbndArg := noSurfaceMeth_bounded (ρK := ρK) (ρR := ρR) (γ1 := γ1) (α1 := []) hnmArg hT
  have hinst : interpSlice Δ R k (interpFam Δ R ρT ρK ρR γ1 [] argTy :: ρT) ρK ρR γ1 [] bodyTy w v1 v2 :=
    hfa.2 (interpFam Δ R ρT ρK ρR γ1 [] argTy) hbndArg
  exact (interpSlice_substTy0_iff hordBody hnfArg).mpr hinst

theorem exprRel_tyApp {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {fnTy0 bodyTy argTy : Ty} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forall_ bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hnfArg : noFreeArrowParam 0 argTy = true)
    (hnmArg : noSurfaceMeth argTy = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] fnTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (substTy0 argTy bodyTy) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _j hj _ _ _ hv =>
      interpSlice_tyApp (fun F hF => (hT F hF).mono_le hj) hunf hordBody hnfArg hnmArg hv)
    he

theorem interpSlice_keyLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {avoid : List ColKey} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (s : PString),
      (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
      interpSlice Δ R k ρT (s :: ρK) ρR γ1 [] bodyTy w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.forallKey avoid bodyTy) w v1 v2 := by
  let s0 := freshPStr (evalColKeyList ρK avoid)
  have hsh := (interpFam Δ R ρT (s0 :: ρK) ρR γ1 [] bodyTy).shape
    (hbody s0 (freshPStr_apart (evalColKeyList ρK avoid)))
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_forallKey]
  exact ⟨hsh, hbody⟩

theorem exprRel_keyLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {avoid : List ColKey} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (s : PString),
      (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
      interpSlice Δ R k ρT (s :: ρK) ρR γ1 [] bodyTy w v1 v2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.forallKey avoid bodyTy) wj u1 u2)
      v1 v2 := by
  have hint := interpSlice_keyLam hbody
  have hsh := (interpFam Δ R ρT ρK ρR γ1 [] (.forallKey avoid bodyTy)).shape hint
  exact exprRelWith_val hsh.isDynVal_left hsh.isDynVal_right hint

theorem interpSlice_keyApp {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    {fnTy0 bodyTy : Ty} {avoid : List ColKey} {ck : ColKey} {v1 v2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forallKey avoid bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hap : avoid.all (KeyApart ΓK ck) = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] fnTy0 w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (substKey0 ck bodyTy) w v1 v2 := by
  have hfk : interpSlice Δ R k ρT ρK ρR γ1 [] (.forallKey avoid bodyTy) w v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hv
  dsimp only [interpSlice, interpFam] at hfk
  rw [rawInterp_forallKey] at hfk
  have hapSem : (evalColKeyList ρK avoid).all (fun ak => evalColKey ρK ck != ak) = true := by
    rw [List.all_eq_true]
    intro ak hak
    rcases List.mem_map.mp hak with ⟨ck0, hmem0, rfl⟩
    exact bne_iff_ne.mpr (henv.keyApart_ne (List.all_eq_true.mp hap ck0 hmem0))
  have hinst : interpSlice Δ R k ρT (evalColKey ρK ck :: ρK) ρR γ1 [] bodyTy w v1 v2 :=
    hfk.2 (evalColKey ρK ck) hapSem
  exact (interpSlice_substKey0_iff hordBody).mpr hinst

theorem exprRel_keyApp {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    {fnTy0 bodyTy : Ty} {avoid : List ColKey} {ck : ColKey} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forallKey avoid bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hap : avoid.all (KeyApart ΓK ck) = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] fnTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (substKey0 ck bodyTy) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hv => interpSlice_keyApp henv hunf hordBody hap hv)
    he

theorem interpSlice_rowLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {avoid : List ColKey} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (rs : SemSchema),
      WfSemSchemaUpTo Δ R k rs →
      (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
      interpSlice Δ R k ρT ρK (rs :: ρR) γ1 [] bodyTy w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.forallRow avoid bodyTy) w v1 v2 := by
  have hsh := (interpFam Δ R ρT ρK (emptySemSchema :: ρR) γ1 [] bodyTy).shape
    (hbody emptySemSchema (emptySemSchema_wf Δ R k) (emptySemSchema_apart_all (evalColKeyList ρK avoid)))
  dsimp only [interpSlice, interpFam]
  rw [rawInterp_forallRow]
  exact ⟨hsh, fun rs hordF hdist hap hbndE hbndT =>
    hbody rs ⟨hordF, hdist, hbndE, hbndT⟩ hap⟩

theorem exprRel_rowLam {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {avoid : List ColKey} {bodyTy : Ty} {v1 v2 : DynExpr}
    (hbody : ∀ (rs : SemSchema),
      WfSemSchemaUpTo Δ R k rs →
      (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
      interpSlice Δ R k ρT ρK (rs :: ρR) γ1 [] bodyTy w v1 v2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.forallRow avoid bodyTy) wj u1 u2)
      v1 v2 := by
  have hint := interpSlice_rowLam hbody
  have hsh := (interpFam Δ R ρT ρK ρR γ1 [] (.forallRow avoid bodyTy)).shape hint
  exact exprRelWith_val hsh.isDynVal_left hsh.isDynVal_right hint

theorem interpSlice_rowApp {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {fnTy0 bodyTy : Ty} {avoid : List ColKey} {sch : Schema} {v1 v2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forallRow avoid bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hsepSch : SepSchema ΓK ΓR sch = true)
    (hordF : sch.ordered = false)
    (hnfSch : noFreeArrowParamSchema 0 sch = true)
    (hap : avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] fnTy0 w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (substRow0 sch bodyTy) w v1 v2 := by
  have hfr : interpSlice Δ R k ρT ρK ρR γ1 [] (.forallRow avoid bodyTy) w v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hv
  dsimp only [interpSlice, interpFam] at hfr
  rw [rawInterp_forallRow] at hfr
  have hwithEq : sch.withOrdered false = sch := by
    cases sch with | mk es tl ord => dsimp only [Schema.ordered] at hordF; subst hordF; rfl
  let rs := evalSemSchema Δ R ρT ρK ρR γ1 [] (sch.withOrdered false)
  have hrsWf : WfSemSchemaUpTo Δ R k rs := by
    dsimp only [rs]; rw [hwithEq]
    exact evalSemSchema_wf henv hT hR_env hsepSch hordF
  have hapSem : (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true := by
    rw [List.all_eq_true]
    intro ak hak
    rcases List.mem_map.mp hak with ⟨ck0, hmem0, rfl⟩
    dsimp only [rs]; rw [hwithEq]
    exact henv.keyApartFromSchema_sem Δ R ρT γ1 [] (List.all_eq_true.mp hap ck0 hmem0)
  have hinst : interpSlice Δ R k ρT ρK (rs :: ρR) γ1 [] bodyTy w v1 v2 :=
    hfr.2 rs hrsWf.1 hrsWf.2.1 hapSem hrsWf.2.2.1 hrsWf.2.2.2
  exact (interpSlice_substRow0_iff hordBody hnfSch).mpr hinst

theorem exprRel_rowApp {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {fnTy0 bodyTy : Ty} {avoid : List ColKey} {sch : Schema} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead fnTy0 = .forallRow avoid bodyTy)
    (hordBody : noOrderedRvar bodyTy = true)
    (hsepSch : SepSchema ΓK ΓR sch = true)
    (hordF : sch.ordered = false)
    (hnfSch : noFreeArrowParamSchema 0 sch = true)
    (hap : avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] fnTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (substRow0 sch bodyTy) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _j hj _ _ _ hv =>
      interpSlice_rowApp henv (fun F hF => (hT F hF).mono_le hj)
        (fun rs hrs => (hR_env rs hrs).mono_le hj)
        hunf hordBody hsepSch hordF hnfSch hap hv)
    he

theorem noSurfaceMeth_renameAll :
    ∀ (fT fK fR : Nat → Nat) (t : Ty), noSurfaceMeth (renameAll fT fK fR t) = noSurfaceMeth t
  | _, _, _, .meth _ _ => rfl
  | fT, fK, fR, .forall_ b => noSurfaceMeth_renameAll (liftRen 1 fT) fK fR b
  | fT, fK, fR, .forallKey _ b => noSurfaceMeth_renameAll fT (liftRen 1 fK) fR b
  | fT, fK, fR, .forallRow _ b => noSurfaceMeth_renameAll fT fK (liftRen 1 fR) b
  | fT, fK, fR, .refine _ _ _ u => noSurfaceMeth_renameAll fT fK fR u
  | fT, fK, fR, .union a b => by
    dsimp only [renameAll, noSurfaceMeth]
    rw [noSurfaceMeth_renameAll fT fK fR a, noSurfaceMeth_renameAll fT fK fR b]
  | _, _, _, .num | _, _, _, .str | _, _, _, .singStr _ | _, _, _, .bool
  | _, _, _, .nothing | _, _, _, .top | _, _, _, .bot | _, _, _, .tvar _
  | _, _, _, .arrow _ _ | _, _, _, .mu _ | _, _, _, .tuple _ | _, _, _, .record _
  | _, _, _, .openRec _ | _, _, _, .table _ | _, _, _, .row _
  | _, _, _, .ref _ | _, _, _, .rawArray _ | _, _, _, .data _ _ => rfl

theorem noSurfaceMeth_liftTySubstAll (dt dk dr : Nat) {σT : Nat → Ty}
    (hT : ∀ i, noSurfaceMeth (σT i) = true) (i : Nat) :
    noSurfaceMeth (liftTySubstAll dt dk dr σT i) = true := by
  dsimp only [liftTySubstAll]
  split
  · rfl
  · rw [shiftAll, noSurfaceMeth_renameAll]; exact hT _

theorem noSurfaceMeth_substAll :
    ∀ {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema),
      (∀ i, noSurfaceMeth (σT i) = true) →
      ∀ {t : Ty}, noSurfaceMeth t = true → noSurfaceMeth (substAll σT σK σR t) = true
  | _, _, _, hT, .tvar i, _ => hT i
  | _, _, _, _, .meth _ _, h => by simp [noSurfaceMeth] at h
  | _, σK, σR, hT, .forall_ b, h =>
    noSurfaceMeth_substAll σK (liftRowSubstAll 1 0 0 σR) (noSurfaceMeth_liftTySubstAll 1 0 0 hT) (t := b) h
  | _, σK, σR, hT, .forallKey _ b, h =>
    noSurfaceMeth_substAll (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR)
      (noSurfaceMeth_liftTySubstAll 0 1 0 hT) (t := b) h
  | _, σK, σR, hT, .forallRow _ b, h =>
    noSurfaceMeth_substAll σK (liftRowSubstAll 0 0 1 σR) (noSurfaceMeth_liftTySubstAll 0 0 1 hT) (t := b) h
  | _, σK, σR, hT, .refine _ _ _ u, h => noSurfaceMeth_substAll σK σR hT (t := u) h
  | _, σK, σR, hT, .union a b, h => by
    simp only [noSurfaceMeth, Bool.and_eq_true] at h
    simp [substAll, noSurfaceMeth, noSurfaceMeth_substAll σK σR hT h.1,
      noSurfaceMeth_substAll σK σR hT h.2]
  | _, _, _, _, .num, _ | _, _, _, _, .str, _ | _, _, _, _, .singStr _, _ | _, _, _, _, .bool, _
  | _, _, _, _, .nothing, _ | _, _, _, _, .top, _ | _, _, _, _, .bot, _
  | _, _, _, _, .arrow _ _, _ | _, _, _, _, .mu _, _
  | _, _, _, _, .tuple _, _ | _, _, _, _, .record _, _ | _, _, _, _, .openRec _, _
  | _, _, _, _, .table _, _ | _, _, _, _, .row _, _
  | _, _, _, _, .ref _, _ | _, _, _, _, .rawArray _, _ | _, _, _, _, .data _ _, _ => rfl

theorem interpSlice_fold {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {body eTy : Ty} {v1 v2 : DynExpr}
    (hwfMu : WfSubTy Δ ΓK ΓR (.mu body) = true)
    (hnmBody : noSurfaceMeth body = true)
    (hnfMu : noFreeArrowParam 0 (.mu body) = true)
    (hwfETy : WfSubTy Δ ΓK ΓR eTy = true)
    (hsub : strictSubCheck subCheckFuel eTy (substTy0 (.mu body) body) = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] eTy w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.mu body) w v1 v2 := by
  have hunfWf := wfSubTy_mu_unfold hwfK hwfMu
  have hunf := strictSubCheck_semSub hwfΔ hwfK hwfETy hunfWf hsub henv hT hR_env hv
  have hnmUnf : noSurfaceMeth (substTy0 (.mu body) body) = true :=
    noSurfaceMeth_substAll _ _ (fun | 0 => rfl | _ + 1 => rfl) hnmBody
  have htop : topSlice Δ R k w v1 v2 := noSurfaceMeth_semTop hnmUnf hT hunf
  have hordBody : noOrderedRvar body = true := by
    simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfMu
    exact sepTy_noOrderedRvar body hwfMu.1
  have hbody := (interpSlice_substTy0_iff (u := .mu body) (t := body) hordBody hnfMu).mp hunf
  dsimp only [interpSlice, interpFam] at hbody ⊢
  exact rawInterp_mu_unfold_iff.mpr ⟨htop, hbody⟩

theorem exprRel_fold {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {body eTy : Ty} {e1 e2 : DynExpr}
    (hwfMu : WfSubTy Δ ΓK ΓR (.mu body) = true)
    (hnmBody : noSurfaceMeth body = true)
    (hnfMu : noFreeArrowParam 0 (.mu body) = true)
    (hwfETy : WfSubTy Δ ΓK ΓR eTy = true)
    (hsub : strictSubCheck subCheckFuel eTy (substTy0 (.mu body) body) = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.mu body) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _j hj _ _ _ hv =>
      interpSlice_fold hwfΔ hwfK henv (fun F hF => (hT F hF).mono_le hj)
        (fun rs hrs => (hR_env rs hrs).mono_le hj)
        hwfMu hnmBody hnfMu hwfETy hsub hv)
    he

theorem interpSlice_unfold {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy0 body : Ty} {v1 v2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .mu body)
    (hordBody : noOrderedRvar body = true)
    (hnfMu : noFreeArrowParam 0 (.mu body) = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] eTy0 w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (substTy0 (.mu body) body) w v1 v2 := by
  have hmu : interpSlice Δ R k ρT ρK ρR γ1 [] (.mu body) w v1 v2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hv
  dsimp only [interpSlice, interpFam] at hmu
  obtain ⟨_, hbody⟩ := rawInterp_mu_unfold_iff.mp hmu
  exact (interpSlice_substTy0_iff (u := .mu body) (t := body) hordBody hnfMu).mpr hbody

theorem exprRel_unfold {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {eTy0 body : Ty} {e1 e2 : DynExpr}
    (hunf : unfoldRefineHead eTy0 = .mu body)
    (hordBody : noOrderedRvar body = true)
    (hnfMu : noFreeArrowParam 0 (.mu body) = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] eTy0).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (substTy0 (.mu body) body) wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hv => interpSlice_unfold hunf hordBody hnfMu hv)
    he

theorem interpSlice_sub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {S T : Ty} {v1 v2 : DynExpr}
    (hwfS : WfSubTy Δ ΓK ΓR S = true)
    (hwfT : WfSubTy Δ ΓK ΓR T = true)
    (hsub : strictSubCheck subCheckFuel S T = true)
    (hv : interpSlice Δ R k ρT ρK ρR γ1 [] S w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] T w v1 v2 :=
  strictSubCheck_semSub hwfΔ hwfK hwfS hwfT hsub henv hT hR_env hv

theorem exprRel_sub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {S T : Ty} {e1 e2 : DynExpr}
    (hwfS : WfSubTy Δ ΓK ΓR S = true)
    (hwfT : WfSubTy Δ ΓK ΓR T = true)
    (hsub : strictSubCheck subCheckFuel S T = true)
    (he : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] S).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
      e1 e2 :=
  exprRelWith_congr_full (fun _ _ _ _ _ h => h)
    (fun _j hj _ _ _ hv =>
      interpSlice_sub hwfΔ hwfK henv (fun F hF => (hT F hF).mono_le hj)
        (fun rs hrs => (hR_env rs hrs).mono_le hj)
        hwfS hwfT hsub hv)
    he

end StaticPyretVerify
