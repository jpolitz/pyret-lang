import StaticPyretVerify.CastUpgrade
import StaticPyretVerify.ElisionSound

namespace StaticPyretVerify

open StaticPyret

private theorem bind_ok_vc {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem applyLetExitOne_ok_vc {x : Except String Ty} {T : Ty}
    (h : applyLetExitOne x = .ok T) : ∃ t0, x = .ok t0 := by
  cases x with
  | error _ => simp [applyLetExitOne] at h
  | ok t0 => exact ⟨t0, rfl⟩

private theorem applyLetExitExcept_ok_vc :
    ∀ {n : Nat} {x : Except String Ty} {T : Ty},
      applyLetExitExcept n x = .ok T → ∃ t0, x = .ok t0
  | 0, _, T, h => ⟨T, h⟩
  | _ + 1, _, _, h => by
    unfold applyLetExitExcept at h
    obtain ⟨_, h1⟩ := applyLetExitExcept_ok_vc h
    exact applyLetExitOne_ok_vc h1

mutual
theorem mem_collectDynFreeBvars_to_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (e : DynExpr) (cutoff y : Nat),
      y ∈ collectDynFreeBvars Δ cutoff e [] →
      ρ y ∈ collectDynFreeBvars Δ cutoff (dynRename Δ (liftRen cutoff ρ) e) []
  | .bvar i, cutoff, y, hy => by
    unfold collectDynFreeBvars at hy
    by_cases hge : i ≥ cutoff
    · simp only [hge, ↓reduceIte, List.contains_nil, Bool.false_eq_true, List.mem_singleton] at hy
      subst hy
      dsimp only [dynRename, liftRen]
      have hnl : ¬ (i < cutoff) := by omega
      simp only [hnl, ↓reduceIte]
      unfold collectDynFreeBvars
      have hge1 : cutoff + ρ (i - cutoff) ≥ cutoff := by omega
      have hsub : cutoff + ρ (i - cutoff) - cutoff = ρ (i - cutoff) := by omega
      simp [hge1, hsub]
    · simp [hge] at hy
  | .gvar _, _, _, hy | .lit _, _, _, hy | .refVal _, _, _, hy
  | .arrVal _, _, _, hy | .allocUninit, _, _, hy => by
    cases hy
  | .lam ar body, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [liftRen_add]
    exact mem_collectDynFreeBvars_to_dynRename Δ ρ body (cutoff + ar) y hy
  | .methVal fnBody, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [liftRen_add]
    exact mem_collectDynFreeBvars_to_dynRename Δ ρ fnBody (cutoff + 1) y hy
  | .recLam ars bodies _, cutoff, y, hy =>
    mem_collectDynFreeBvarsBodies_to_dynRename Δ ρ bodies cutoff ars ars.length y hy
  | .letrec ars bodies body, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [liftRen_add]
    rw [mem_collectDynFreeBvars_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvarsBodies_to_dynRename Δ ρ bodies cutoff ars ars.length y h1)
    · exact Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ body (cutoff + ars.length) y h2)
  | .tupleGet u _, cutoff, y, hy | .getField u _, cutoff, y, hy | .getFieldDirect u _, cutoff, y, hy
  | .rowColCount u, cutoff, y, hy | .tableEmpty1 u, cutoff, y, hy | .tableEmptyFromRow u, cutoff, y, hy
  | .tableLen u, cutoff, y, hy | .tableColCount u, cutoff, y, hy | .tableEmpty u, cutoff, y, hy
  | .allocRef u, cutoff, y, hy | .deref u, cutoff, y, hy | .rawArrayLen u, cutoff, y, hy
  | .isAdt _ u, cutoff, y, hy | .isVariant _ _ u, cutoff, y, hy | .raise u, cutoff, y, hy =>
    mem_collectDynFreeBvars_to_dynRename Δ ρ u cutoff y hy
  | .tuple _ es, cutoff, y, hy | .rawArrayLit es, cutoff, y, hy | .adtCtor _ _ _ es, cutoff, y, hy
  | .primApp _ es, cutoff, y, hy | .eqStep _ _ _ es, cutoff, y, hy =>
    mem_collectDynFreeBvarsList_to_dynRename Δ ρ es cutoff y hy
  | .record _ fs, cutoff, y, hy | .rowLit _ fs, cutoff, y, hy =>
    mem_collectDynFreeBvarsFields_to_dynRename Δ ρ fs cutoff y hy
  | .recExtend base updates, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [mem_collectDynFreeBvarsFields_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ base cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvarsFields_to_dynRename Δ ρ updates cutoff y h2)
  | .rowLit1 a b, cutoff, y, hy | .rowGet a b, cutoff, y, hy | .rowHas a b, cutoff, y, hy
  | .rowColNameN a b, cutoff, y, hy | .tableColNameN a b, cutoff, y, hy | .tableRowN a b, cutoff, y, hy
  | .tableAddRow a b, cutoff, y, hy | .tableStack a b, cutoff, y, hy | .tableHConcat a b, cutoff, y, hy
  | .tableDrop a b, cutoff, y, hy | .setRef a b, cutoff, y, hy | .rawArrayOf a b, cutoff, y, hy
  | .rawArrayGet a b, cutoff, y, hy | .asTag _ a b, cutoff, y, hy | .seq a b, cutoff, y, hy
  | .tryCatch a b, cutoff, y, hy | .refineCheck _ a b, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [mem_collectDynFreeBvars_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ a cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ b cutoff y h2)
  | .tableCell a b c, cutoff, y, hy | .tableCellIndex a b c, cutoff, y, hy
  | .tableReplaceCol a b c, cutoff, y, hy | .tableRename a b c, cutoff, y, hy
  | .rawArraySet a b c, cutoff, y, hy | .if_ a b c, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [mem_collectDynFreeBvars_iff, mem_collectDynFreeBvars_iff] at hy ⊢
    rcases hy with (h1 | h2) | h3
    · exact Or.inl (Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ a cutoff y h1))
    · exact Or.inl (Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ b cutoff y h2))
    · exact Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ c cutoff y h3)
  | .tableRow tbl args, cutoff, y, hy | .tableSelect tbl args, cutoff, y, hy | .app tbl args, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [mem_collectDynFreeBvarsList_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ tbl cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvarsList_to_dynRename Δ ρ args cutoff y h2)
  | .tableLit _ _ rows, cutoff, y, hy =>
    mem_collectDynFreeBvarsRows_to_dynRename Δ ρ rows cutoff y hy
  | .cases_ adtId scrut branches elseBr, cutoff, y, hy => by
    cases elseBr with
    | none =>
      dsimp only [dynRename, dynRenameOpt, collectDynFreeBvars] at hy ⊢
      rw [mem_collectDynFreeBvarsBranches_iff] at hy ⊢
      rcases hy with h1 | h2
      · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ scrut cutoff y h1)
      · exact Or.inr (mem_collectDynFreeBvarsBranches_to_dynRename Δ ρ adtId branches cutoff y h2)
    | some eb =>
      dsimp only [dynRename, dynRenameOpt, collectDynFreeBvars] at hy ⊢
      rw [mem_collectDynFreeBvars_iff, mem_collectDynFreeBvarsBranches_iff] at hy ⊢
      rcases hy with (h1 | h2) | h3
      · exact Or.inl (Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ scrut cutoff y h1))
      · exact Or.inl (Or.inr (mem_collectDynFreeBvarsBranches_to_dynRename Δ ρ adtId branches cutoff y h2))
      · exact Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ eb cutoff y h3)
  | .let_ val body, cutoff, y, hy | .refineCast _ val body, cutoff, y, hy => by
    dsimp only [dynRename, collectDynFreeBvars] at hy ⊢
    rw [liftRen_add]
    rw [mem_collectDynFreeBvars_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ val cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvars_to_dynRename Δ ρ body (cutoff + 1) y h2)

theorem mem_collectDynFreeBvarsList_to_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr) (cutoff y : Nat),
      y ∈ collectDynFreeBvarsList Δ cutoff es [] →
      ρ y ∈ collectDynFreeBvarsList Δ cutoff (dynRenameExprs Δ (liftRen cutoff ρ) es) []
  | [], _, _, hy => by cases hy
  | u :: us, cutoff, y, hy => by
    dsimp only [dynRenameExprs, collectDynFreeBvarsList] at hy ⊢
    rw [mem_collectDynFreeBvarsList_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ u cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvarsList_to_dynRename Δ ρ us cutoff y h2)

theorem mem_collectDynFreeBvarsFields_to_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)) (cutoff y : Nat),
      y ∈ collectDynFreeBvarsFields Δ cutoff fs [] →
      ρ y ∈ collectDynFreeBvarsFields Δ cutoff (dynRenameFields Δ (liftRen cutoff ρ) fs) []
  | [], _, _, hy => by cases hy
  | (_, u) :: us, cutoff, y, hy => by
    dsimp only [dynRenameFields, collectDynFreeBvarsFields] at hy ⊢
    rw [mem_collectDynFreeBvarsFields_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ u cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvarsFields_to_dynRename Δ ρ us cutoff y h2)

theorem mem_collectDynFreeBvarsRows_to_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)) (cutoff y : Nat),
      y ∈ collectDynFreeBvarsRows Δ cutoff rs [] →
      ρ y ∈ collectDynFreeBvarsRows Δ cutoff (dynRenameRows Δ (liftRen cutoff ρ) rs) []
  | [], _, _, hy => by cases hy
  | r :: rs, cutoff, y, hy => by
    dsimp only [dynRenameRows, collectDynFreeBvarsRows] at hy ⊢
    rw [mem_collectDynFreeBvarsRows_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvarsList_to_dynRename Δ ρ r cutoff y h1)
    · exact Or.inr (mem_collectDynFreeBvarsRows_to_dynRename Δ ρ rs cutoff y h2)

theorem mem_collectDynFreeBvarsBranches_to_dynRename (Δ : Adts) (ρ : Nat → Nat) (adtId : Nat) :
    ∀ (bs : List (Nat × DynExpr)) (cutoff y : Nat),
      y ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs [] →
      ρ y ∈ collectDynFreeBvarsBranches Δ cutoff adtId (dynRenameBranches Δ adtId (liftRen cutoff ρ) bs) []
  | [], _, _, hy => by cases hy
  | (vi, b) :: rest, cutoff, y, hy => by
    dsimp only [dynRenameBranches, collectDynFreeBvarsBranches] at hy ⊢
    rw [liftRen_add]
    rw [mem_collectDynFreeBvarsBranches_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ b (cutoff + vcBranchArity Δ adtId vi) y h1)
    · exact Or.inr (mem_collectDynFreeBvarsBranches_to_dynRename Δ ρ adtId rest cutoff y h2)

theorem mem_collectDynFreeBvarsBodies_to_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec y : Nat),
      y ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs [] →
      ρ y ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec (dynRenameBodies Δ ars nRec (liftRen cutoff ρ) bs) []
  | [], _, _, _, _, hy => by cases hy
  | b :: bs, cutoff, [], nRec, y, hy => by
    dsimp only [dynRenameBodies, collectDynFreeBvarsBodies] at hy ⊢
    rw [liftRen_add]
    rw [mem_collectDynFreeBvarsBodies_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ b (cutoff + nRec) y h1)
    · exact Or.inr (mem_collectDynFreeBvarsBodies_to_dynRename Δ ρ bs cutoff [] nRec y h2)
  | b :: bs, cutoff, m :: ms, nRec, y, hy => by
    dsimp only [dynRenameBodies, collectDynFreeBvarsBodies] at hy ⊢
    rw [liftRen_add, ← Nat.add_assoc]
    rw [mem_collectDynFreeBvarsBodies_iff] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl (mem_collectDynFreeBvars_to_dynRename Δ ρ b (cutoff + m + nRec) y h1)
    · exact Or.inr (mem_collectDynFreeBvarsBodies_to_dynRename Δ ρ bs cutoff ms nRec y h2)
end

private theorem isPureValPredSpec_rename (ρ : Nat → Nat) :
    ∀ (p : ValPredSpec), isPureValPredSpec (renameValPredSpec ρ p) = isPureValPredSpec p
  | .anyVal | .num | .str | .bool | .nothing | .adtOther _ _ _ | .record _ | .recordSeedOnly _ => rfl
  | .list _ _ ep => isPureValPredSpec_rename ρ ep
  | .refine base _ _ _ => isPureValPredSpec_rename ρ base

private theorem isPureValPredSpec_shiftTy (dt : Nat) :
    ∀ (p : ValPredSpec), isPureValPredSpec (shiftTyValPredSpec dt p) = isPureValPredSpec p
  | .anyVal | .num | .str | .bool | .nothing | .adtOther _ _ _ | .record _ | .recordSeedOnly _ => rfl
  | .list _ _ ep => isPureValPredSpec_shiftTy dt ep
  | .refine base _ _ _ => isPureValPredSpec_shiftTy dt base

@[simp] private theorem isPureVcBinder_shiftBinderEntry (Δ : Adts) (delta : Nat) (ent : VcBinderEntry) :
    isPureVcBinder (shiftBinderEntry Δ delta ent) = isPureVcBinder ent := by
  unfold shiftBinderEntry
  by_cases hd : delta == 0
  · simp [hd]
  · simp [hd, isPureVcBinder]

@[simp] private theorem isPureVcBinder_shiftTyBinderEntry (dt : Nat) (ent : VcBinderEntry) :
    isPureVcBinder (shiftTyBinderEntry dt ent) = isPureVcBinder ent := by
  unfold shiftTyBinderEntry
  by_cases hd : dt == 0
  · simp [hd]
  · simp [hd, isPureVcBinder, isPureValPredSpec_shiftTy]

private theorem dynExprStoreFreeGiven_dynRename (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) (d : DynExpr) :
    dynExprStoreFreeGiven defPure (dynRename Δ ρ d) = dynExprStoreFreeGiven defPure d := by
  rw [← dynExprStoreFreeParam_false_eq, ← dynExprStoreFreeParam_false_eq,
      dynExprStoreFreeParam_dynRename]

private theorem isExprPureInVcEnv_vcShiftExpr
    (Δ : Adts) (defPure : Nat → Bool) (ents : List VcBinderEntry) (env : List VcBinderEntry) (e : Expr) :
    isExprPureInVcEnv Δ (ents ++ env.map (shiftBinderEntry Δ ents.length)) defPure 0
      (vcShiftExpr Δ ents.length e) =
    isExprPureInVcEnv Δ env defPure 0 e := by
  unfold isExprPureInVcEnv
  rw [eraseExpr_vcShiftExpr]
  by_cases hm0 : ents.length == 0
  · have hm : ents.length = 0 := LawfulBEq.eq_of_beq hm0
    have he : ents = [] := List.eq_nil_of_length_eq_zero hm
    subst he
    simp only [List.length_nil, List.nil_append]
    have hid : env.map (shiftBinderEntry Δ 0) = env := by
      have hf : shiftBinderEntry Δ 0 = id := funext fun x => by simp [shiftBinderEntry]
      simp [hf]
    have hren : dynRename Δ (· + 0) (eraseExpr e) = eraseExpr e := by
      have hf : (fun i : Nat => i + 0) = (fun i => i) := funext fun _ => Nat.add_zero _
      rw [hf]
      exact dynRename_id Δ (eraseExpr e)
    rw [hid, hren]
  · unfold isDynExprPureInVcEnv
    rw [dynExprStoreFreeGiven_dynRename]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h y hy
      have hmem := mem_collectDynFreeBvars_to_dynRename Δ (fun i => i + ents.length) (eraseExpr e) 0 y hy
      rw [liftRen_zero] at hmem
      have hj := h (y + ents.length) hmem
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map] at hj
      cases henv : env[y]? with
      | none => rw [henv] at hj; cases hj
      | some b => rw [henv] at hj; simpa using hj
    · intro h x hx
      have hx' : x ∈ collectDynFreeBvars Δ 0 (dynRename Δ (liftRen 0 (fun i => i + ents.length)) (eraseExpr e)) [] := by
        rwa [liftRen_zero]
      obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ (fun i => i + ents.length) (eraseExpr e) 0 x hx'
      have hj := h y hy
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map]
      cases henv : env[y]? with
      | none => rw [henv] at hj; cases hj
      | some b => rw [henv] at hj; simpa using hj

private theorem isExprPureInVcEnv_vcShiftTyExpr
    (Δ : Adts) (defPure : Nat → Bool) (dt : Nat) (env : List VcBinderEntry) (cutoff : Nat) (e : Expr) :
    isExprPureInVcEnv Δ (env.map (shiftTyBinderEntry dt)) defPure cutoff (vcShiftTyExpr dt e) =
      isExprPureInVcEnv Δ env defPure cutoff e := by
  unfold isExprPureInVcEnv
  rw [eraseExpr_vcShiftTyExpr]
  unfold isDynExprPureInVcEnv
  congr 1
  congr 1
  funext j
  rw [List.getElem?_map]
  cases env[j]? <;> simp

mutual
private theorem synthExprTR_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (e : Expr) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {T : Ty},
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      dynGvarsBelow D.length (eraseExpr e) = true
  | .bvar _, _, _, _, _, _, _, _ | .lit _, _, _, _, _, _, _, _
  | .refVal _, _, _, _, _, _, _, _ | .arrVal _, _, _, _, _, _, _, _
  | .allocUninit _, _, _, _, _, _, _, _ => rfl
  | .gvar i, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases hd : D[i]? with
    | none => rw [hd] at h0; cases h0
    | some _ =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hd
      simp [eraseExpr, dynGvarsBelow, hlt]
  | .let_ _ v b, _, _, _, _, _, _, h => by
    unfold synthExprTR at h
    split at h
    · cases hv : synthExprTR Δ R D _ _ _ _ 0 v with
      | error _ => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h; dsimp only at h
        split at h
        · simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux v hv, synthExprTR_gvarsBelowAux b h]
        · cases h
    · cases h
  | .seq a b, _, _, _, _, _, _, h => by
    unfold synthExprTR at h
    cases ha : synthExprTR Δ R D _ _ _ _ 0 a with
    | error _ => rw [ha] at h; cases h
    | ok _ =>
      rw [ha] at h
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux a ha, synthExprTR_gvarsBelowAux b h]
  | .lam _ b, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux b hb
    · cases h0
  | .recLam sig bs idx pArgs, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · cases hs : sig[idx]? with
      | none => rw [hs] at h0; cases h0
      | some p =>
        rcases p with ⟨pbs, ps, rt⟩
        rw [hs] at h0; dsimp only at h0
        cases hap : applyPolyArgs Δ _ _ _ pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => rw [hap] at h0; cases h0
        | some _ =>
          rw [hap] at h0; dsimp only at h0
          obtain ⟨_, hrec, _⟩ := bind_ok_vc h0
          exact checkRecBodies_gvarsBelowAux bs sig hrec
    · cases h0
  | .letrec sig bs b, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hrec, hrest⟩ := bind_ok_vc h0
      obtain ⟨_, hb, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, checkRecBodies_gvarsBelowAux bs sig hrec, synthExprTR_gvarsBelowAux b hb]
    · cases h0
  | .methVal _ fnBody, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux fnBody hb
    · cases h0
  | .tyLam body, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux body hb
    · cases h0
  | .tyApp e _, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, he, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux e he
    · cases h0
  | .keyLam _ body, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux body hb
    · cases h0
  | .keyApp e _, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, he, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux e he
    · cases h0
  | .rowLam _ body, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux body hb
    · cases h0
  | .rowApp e _, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, he, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux e he
    · cases h0
  | .fold muTy e, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases muTy <;> try (cases h0; done)
    dsimp only at h0
    split at h0
    · obtain ⟨_, he, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux e he
    · cases h0
  | .unfold e, _, _, _, _, letExit, _, h
  | .tupleGet e _, _, _, _, _, letExit, _, h
  | .getField e _, _, _, _, _, letExit, _, h
  | .getFieldDirect e _, _, _, _, _, letExit, _, h
  | .rowColCount e, _, _, _, _, letExit, _, h
  | .tableEmptyFromRow e, _, _, _, _, letExit, _, h
  | .tableLen e, _, _, _, _, letExit, _, h
  | .tableColCount e, _, _, _, _, letExit, _, h
  | .tableEmpty e, _, _, _, _, letExit, _, h
  | .deref e, _, _, _, _, letExit, _, h
  | .rawArrayLen e, _, _, _, _, letExit, _, h
  | .raise e, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨_, he, _⟩ := bind_ok_vc h0
    exact synthExprTR_gvarsBelowAux e he
  | .instFields e _, _, _, _, _, letExit, _, h
  | .tableEmpty1 e _, _, _, _, _, letExit, _, h
  | .allocRef _ e, _, _, _, _, letExit, _, h
  | .isAdt _ e, _, _, _, _, letExit, _, h
  | .sub e _, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, he, _⟩ := bind_ok_vc h0
      exact synthExprTR_gvarsBelowAux e he
    · cases h0
  | .isVariant adtId _ e, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at h0; cases h0
    | some _ =>
      rw [hadt] at h0; dsimp only at h0
      split at h0
      · obtain ⟨_, he, _⟩ := bind_ok_vc h0
        exact synthExprTR_gvarsBelowAux e he
      · cases h0
  | .tuple _ es, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨_, hes, _⟩ := bind_ok_vc h0
    exact synthTupleList_gvarsBelowAux es hes
  | .record _ fs, _, _, _, _, letExit, _, h
  | .rowLit _ fs, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hfs, _⟩ := bind_ok_vc h0
      exact synthFieldList_gvarsBelowAux fs hfs
    · cases h0
  | .recExtend base updates, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hb, hrest⟩ := bind_ok_vc h0
      obtain ⟨_, hu, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux base hb, synthFieldList_gvarsBelowAux updates hu]
    · cases h0
  | .rowLit1 a b, _, _, _, _, letExit, _, h
  | .rowGet a b, _, _, _, _, letExit, _, h
  | .rowHas a b, _, _, _, _, letExit, _, h
  | .rowColNameN a b, _, _, _, _, letExit, _, h
  | .tableColNameN a b, _, _, _, _, letExit, _, h
  | .tableRowN a b, _, _, _, _, letExit, _, h
  | .tableAddRow a b, _, _, _, _, letExit, _, h
  | .tableStack a b, _, _, _, _, letExit, _, h
  | .tableHConcat a b, _, _, _, _, letExit, _, h
  | .tableDrop a b, _, _, _, _, letExit, _, h
  | .setRef a b, _, _, _, _, letExit, _, h
  | .rawArrayGet a b, _, _, _, _, letExit, _, h
  | .tryCatch a b, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨_, ha, hrest⟩ := bind_ok_vc h0
    obtain ⟨_, hb, _⟩ := bind_ok_vc hrest
    simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux a ha, synthExprTR_gvarsBelowAux b hb]
  | .rawArrayOf _ a b, _, _, _, _, letExit, _, h
  | .asTag _ a b, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, ha, hrest⟩ := bind_ok_vc h0
      obtain ⟨_, hb, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux a ha, synthExprTR_gvarsBelowAux b hb]
    · cases h0
  | .tableCell a b c, _, _, _, _, letExit, _, h
  | .tableCellIndex a b c, _, _, _, _, letExit, _, h
  | .tableReplaceCol a b c, _, _, _, _, letExit, _, h
  | .tableRename a b c, _, _, _, _, letExit, _, h
  | .rawArraySet a b c, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0
    obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
    obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
    simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux a ha,
      synthExprTR_gvarsBelowAux b hb, synthExprTR_gvarsBelowAux c hc]
  | .if_ a b c, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0
    split at hr1
    · obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
      obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux a ha,
        synthExprTR_gvarsBelowAux b hb, synthExprTR_gvarsBelowAux c hc]
    · cases hr1
  | .tableLit _ _ _ rows, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hr, _⟩ := bind_ok_vc h0
      exact checkTableRows_gvarsBelowAux rows hr
    · cases h0
  | .tableRow tbl args, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_vc h0
    cases huf : unfoldRefineHead tblTy0 <;> (rw [huf] at hrest; try (cases hrest; done))
    rename_i s
    cases s with
    | mk es tl ord =>
      cases tl <;> cases ord <;> try (cases hrest; done)
      obtain ⟨_, hargs, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux tbl htbl, checkArgList_gvarsBelowAux args _ hargs]
  | .tableSelect tbl cols, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, htbl, hrest⟩ := bind_ok_vc h0
      obtain ⟨_, hcols, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux tbl htbl, synthTupleList_gvarsBelowAux cols hcols]
    · cases h0
  | .rawArrayLit _ elems, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hes, _⟩ := bind_ok_vc h0
      exact checkArgList_gvarsBelowAux elems _ hes
    · cases h0
  | .adtCtor adtId varIdx _ _ args, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at h0; cases h0
    | some adt =>
      rw [hadt] at h0; dsimp only at h0
      cases hvar : adt.variants[varIdx]? with
      | none => rw [hvar] at h0; cases h0
      | some _ =>
        rw [hvar] at h0; dsimp only at h0
        split at h0
        · split at h0
          · obtain ⟨_, hargs, _⟩ := bind_ok_vc h0
            exact checkArgList_gvarsBelowAux args _ hargs
          · cases h0
        · cases h0
  | .cases_ adtId _ _ scrut branches elseBr, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at h0; cases h0
    | some _ =>
      rw [hadt] at h0; dsimp only at h0
      split at h0
      · split at h0
        · obtain ⟨_, hs, hr1⟩ := bind_ok_vc h0
          split at hr1
          · obtain ⟨_, hbrs, hr2⟩ := bind_ok_vc hr1
            obtain ⟨_, helse, _⟩ := bind_ok_vc hr2
            simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux scrut hs,
              checkCasesBranches_gvarsBelowAux branches hbrs, checkCasesElse_gvarsBelowAux elseBr helse]
          · cases hr1
        · cases h0
      · cases h0
  | .app fn args, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    obtain ⟨fnTy0, hfn, hrest⟩ := bind_ok_vc h0
    cases huf : unfoldRefineHead fnTy0 <;> (rw [huf] at hrest; try (cases hrest; done))
    dsimp only at hrest
    split at hrest
    · obtain ⟨_, hargs, _⟩ := bind_ok_vc hrest
      simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux fn hfn, checkArgList_gvarsBelowAux args _ hargs]
    · cases hrest
  | .primApp p args, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases hse : isStructEq2Prim p with
    | some _ =>
      rw [hse] at h0; dsimp only at h0
      cases args with
      | nil => cases h0
      | cons e1 r1 =>
        cases r1 with
        | nil => cases h0
        | cons e2 r2 =>
          cases r2 with
          | cons _ _ => cases h0
          | nil =>
            dsimp only at h0
            obtain ⟨_, h1, hr1⟩ := bind_ok_vc h0
            obtain ⟨_, h2, _⟩ := bind_ok_vc hr1
            simp [eraseExpr, eraseExprList, dynGvarsBelow, dynGvarsBelowList,
              synthExprTR_gvarsBelowAux e1 h1, synthExprTR_gvarsBelowAux e2 h2]
    | none =>
      rw [hse] at h0; dsimp only at h0
      cases hsw : isStructWithin3Prim p with
      | some _ =>
        rw [hsw] at h0; dsimp only at h0
        cases args with
        | nil => cases h0
        | cons e0 r0 =>
          cases r0 with
          | nil => cases h0
          | cons e1 r1 =>
            cases r1 with
            | nil => cases h0
            | cons e2 r2 =>
              cases r2 with
              | cons _ _ => cases h0
              | nil =>
                dsimp only at h0
                obtain ⟨_, h1, hr1⟩ := bind_ok_vc h0
                obtain ⟨_, h2, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, h3, _⟩ := bind_ok_vc hr2
                simp [eraseExpr, eraseExprList, dynGvarsBelow, dynGvarsBelowList,
                  synthExprTR_gvarsBelowAux e0 h1, synthExprTR_gvarsBelowAux e1 h2, synthExprTR_gvarsBelowAux e2 h3]
      | none =>
        rw [hsw] at h0; dsimp only at h0
        obtain ⟨_, hargs, _⟩ := bind_ok_vc h0
        exact checkArgList_gvarsBelowAux args _ hargs
  | .eqStep _ _ _ args, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    split at h0
    · obtain ⟨_, hargs, _⟩ := bind_ok_vc h0
      exact checkArgList_gvarsBelowAux args _ hargs
    · cases h0
  | .unverifiedCast ty _ val cond, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases ty <;> try (cases h0; done)
    rename_i rId _ _ _
    dsimp only at h0
    split at h0
    · cases hrd : R[rId]? with
      | none => rw [hrd] at h0; cases h0
      | some _ =>
        rw [hrd] at h0; dsimp only at h0
        split at h0
        · obtain ⟨_, hv, hr1⟩ := bind_ok_vc h0
          split at hr1
          · obtain ⟨_, hc, _⟩ := bind_ok_vc hr1
            simp [eraseExpr, dynGvarsBelow, synthExprTR_gvarsBelowAux val hv, synthExprTR_gvarsBelowAux cond hc]
          · cases hr1
        · cases h0
    · cases h0
  | .verifiedCast ty _ val _, _, _, _, _, letExit, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc h
    cases ty <;> try (cases h0; done)
    rename_i rId _ _ _
    dsimp only at h0
    split at h0
    · cases hrd : R[rId]? with
      | none => rw [hrd] at h0; cases h0
      | some _ =>
        rw [hrd] at h0; dsimp only at h0
        split at h0
        · obtain ⟨_, hv, _⟩ := bind_ok_vc h0
          exact synthExprTR_gvarsBelowAux val hv
        · cases h0
    · cases h0

private theorem synthTupleList_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (es : List Expr) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {ts : List Ty},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      dynGvarsBelowList D.length (eraseExprList es) = true
  | [], _, _, _, _, _, _ => rfl
  | e :: rest, _, _, _, _, _, h => by
    unfold synthTupleList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_vc h
    obtain ⟨_, hes, _⟩ := bind_ok_vc hrest
    simp [eraseExprList, dynGvarsBelowList, synthExprTR_gvarsBelowAux e he, synthTupleList_gvarsBelowAux rest hes]

private theorem synthFieldList_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (fs : List (PString × Expr)) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      dynGvarsBelowFields D.length (eraseExprFields fs) = true
  | [], _, _, _, _, _, _ => rfl
  | (_, e) :: rest, _, _, _, _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_vc h
    obtain ⟨_, hfs, _⟩ := bind_ok_vc hrest
    simp [eraseExprFields, dynGvarsBelowFields, synthExprTR_gvarsBelowAux e he, synthFieldList_gvarsBelowAux rest hfs]

private theorem checkArgList_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (es : List Expr) (ts : List Ty) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () →
      dynGvarsBelowList D.length (eraseExprList es) = true
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, h => by cases h
  | e :: rest, _ :: ts, _, _, _, _, h => by
    unfold checkArgList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_vc h
    split at hrest
    · simp [eraseExprList, dynGvarsBelowList, synthExprTR_gvarsBelowAux e he, checkArgList_gvarsBelowAux rest ts hrest]
    · cases hrest

private theorem checkTableRows_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (rs : List (List Expr)) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {ts : List Ty},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs ts = .ok () →
      dynGvarsBelowRows D.length (eraseExprRows rs) = true
  | [], _, _, _, _, _, _ => rfl
  | r :: rest, _, _, _, _, _, h => by
    unfold checkTableRows at h
    obtain ⟨_, hr, hrest⟩ := bind_ok_vc h
    simp [eraseExprRows, dynGvarsBelowRows, checkArgList_gvarsBelowAux r _ hr, checkTableRows_gvarsBelowAux rest hrest]

private theorem checkRecBodies_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (bs : List Expr) (ss : List RecSig) {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty},
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok () →
      dynGvarsBelowList D.length (eraseExprList bs) = true
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | b :: rest, (_, _, _) :: ss, _, _, _, _, _, h => by
    unfold checkRecBodies at h
    obtain ⟨_, hb, hrest⟩ := bind_ok_vc h
    split at hrest
    · simp [eraseExprList, dynGvarsBelowList, synthExprTR_gvarsBelowAux b hb, checkRecBodies_gvarsBelowAux rest ss hrest]
    · cases hrest

private theorem checkCasesBranches_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (brs : List (Nat × Expr)) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok () →
      dynGvarsBelowBranches D.length (eraseExprBranches brs) = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | (vIdx, b) :: rest, _, _, _, _, adt, _, _, h => by
    unfold checkCasesBranches at h
    cases hv : adt.variants[vIdx]? with
    | none => rw [hv] at h; cases h
    | some _ =>
      rw [hv] at h; dsimp only at h
      obtain ⟨_, hb, hrest⟩ := bind_ok_vc h
      split at hrest
      · simp [eraseExprBranches, dynGvarsBelowBranches,
          synthExprTR_gvarsBelowAux b hb, checkCasesBranches_gvarsBelowAux rest hrest]
      · cases hrest

private theorem checkCasesElse_gvarsBelowAux {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ (eb : Option Expr) {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {numVars : Nat} {brs : List (Nat × Expr)} {retTy : Ty},
      checkCasesElse Δ R D tvars ΓK ΓR Γ numVars brs retTy eb = .ok () →
      dynGvarsBelowOpt D.length (eraseExprOpt eb) = true
  | none, _, _, _, _, _, _, _, _ => rfl
  | some e, _, _, _, _, _, _, _, h => by
    unfold checkCasesElse at h
    obtain ⟨_, he, _⟩ := bind_ok_vc h
    exact synthExprTR_gvarsBelowAux e he
end

theorem synthExprTR_gvarsBelow {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty}
    (h : synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T) :
    dynGvarsBelow D.length (eraseExpr e) = true :=
  synthExprTR_gvarsBelowAux e h

private instance : ReflBEq ValPredArg where
  rfl {a} := by cases a <;> simp [(· == ·), BEq.beq, instBEqValPredArg.beq]

private instance : LawfulBEq ValPredArg where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [(· == ·), BEq.beq, instBEqValPredArg.beq] at h ⊢ <;> exact h

mutual
def valPredModTyEq : ValPredSpec → ValPredSpec → Bool
  | .anyVal, .anyVal | .num, .num | .str, .str | .bool, .bool | .nothing, .nothing => true
  | .list a1 _ ep1, .list a2 _ ep2 => a1 == a2 && valPredModTyEq ep1 ep2
  | .adtOther _ _ _, .adtOther _ _ _ => true
  | .record fs1, .record fs2 => valPredFieldsModTyEq fs1 fs2
  | .recordSeedOnly _, .recordSeedOnly _ => true
  | .refine b1 p1 _ va1, .refine b2 p2 _ va2 =>
    valPredModTyEq b1 b2 && p1 == p2 && va1 == va2
  | _, _ => false

def valPredFieldsModTyEq : List (PString × ValPredSpec) → List (PString × ValPredSpec) → Bool
  | [], [] => true
  | (k1, p1) :: r1, (k2, p2) :: r2 => k1 == k2 && valPredModTyEq p1 p2 && valPredFieldsModTyEq r1 r2
  | _, _ => false
end

mutual
theorem valPredModTyEq_refl : ∀ (p : ValPredSpec), valPredModTyEq p p = true
  | .anyVal | .num | .str | .bool | .nothing | .adtOther _ _ _ | .recordSeedOnly _ => rfl
  | .list a _ ep => by simp [valPredModTyEq, valPredModTyEq_refl ep]
  | .record fs => valPredFieldsModTyEq_refl fs
  | .refine b p _ va => by simp [valPredModTyEq, valPredModTyEq_refl b]

theorem valPredFieldsModTyEq_refl : ∀ (fs : List (PString × ValPredSpec)), valPredFieldsModTyEq fs fs = true
  | [] => rfl
  | (k, p) :: rest => by simp [valPredFieldsModTyEq, valPredModTyEq_refl p, valPredFieldsModTyEq_refl rest]
end

mutual
theorem valPredModTyEq_symm :
    ∀ {p1 p2 : ValPredSpec}, valPredModTyEq p1 p2 = true → valPredModTyEq p2 p1 = true
  | .anyVal, .anyVal, _ | .num, .num, _ | .str, .str, _ | .bool, .bool, _ | .nothing, .nothing, _
  | .adtOther _ _ _, .adtOther _ _ _, _ | .recordSeedOnly _, .recordSeedOnly _, _ => rfl
  | .list a1 _ ep1, .list a2 _ ep2, h => by
    simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1.symm, valPredModTyEq_symm h.2⟩
  | .record fs1, .record fs2, h => valPredFieldsModTyEq_symm h
  | .refine b1 pr1 _ va1, .refine b2 pr2 _ va2, h => by
    simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨valPredModTyEq_symm h.1.1, h.1.2.symm⟩, h.2.symm⟩
  | .anyVal, .num, h | .anyVal, .str, h | .anyVal, .bool, h | .anyVal, .nothing, h
  | .anyVal, .list _ _ _, h | .anyVal, .adtOther _ _ _, h | .anyVal, .record _, h
  | .anyVal, .recordSeedOnly _, h | .anyVal, .refine _ _ _ _, h
  | .num, .anyVal, h | .num, .str, h | .num, .bool, h | .num, .nothing, h
  | .num, .list _ _ _, h | .num, .adtOther _ _ _, h | .num, .record _, h
  | .num, .recordSeedOnly _, h | .num, .refine _ _ _ _, h
  | .str, .anyVal, h | .str, .num, h | .str, .bool, h | .str, .nothing, h
  | .str, .list _ _ _, h | .str, .adtOther _ _ _, h | .str, .record _, h
  | .str, .recordSeedOnly _, h | .str, .refine _ _ _ _, h
  | .bool, .anyVal, h | .bool, .num, h | .bool, .str, h | .bool, .nothing, h
  | .bool, .list _ _ _, h | .bool, .adtOther _ _ _, h | .bool, .record _, h
  | .bool, .recordSeedOnly _, h | .bool, .refine _ _ _ _, h
  | .nothing, .anyVal, h | .nothing, .num, h | .nothing, .str, h | .nothing, .bool, h
  | .nothing, .list _ _ _, h | .nothing, .adtOther _ _ _, h | .nothing, .record _, h
  | .nothing, .recordSeedOnly _, h | .nothing, .refine _ _ _ _, h
  | .list _ _ _, .anyVal, h | .list _ _ _, .num, h | .list _ _ _, .str, h | .list _ _ _, .bool, h
  | .list _ _ _, .nothing, h | .list _ _ _, .adtOther _ _ _, h | .list _ _ _, .record _, h
  | .list _ _ _, .recordSeedOnly _, h | .list _ _ _, .refine _ _ _ _, h
  | .adtOther _ _ _, .anyVal, h | .adtOther _ _ _, .num, h | .adtOther _ _ _, .str, h
  | .adtOther _ _ _, .bool, h | .adtOther _ _ _, .nothing, h | .adtOther _ _ _, .list _ _ _, h
  | .adtOther _ _ _, .record _, h | .adtOther _ _ _, .recordSeedOnly _, h
  | .adtOther _ _ _, .refine _ _ _ _, h
  | .record _, .anyVal, h | .record _, .num, h | .record _, .str, h | .record _, .bool, h
  | .record _, .nothing, h | .record _, .list _ _ _, h | .record _, .adtOther _ _ _, h
  | .record _, .recordSeedOnly _, h | .record _, .refine _ _ _ _, h
  | .recordSeedOnly _, .anyVal, h | .recordSeedOnly _, .num, h | .recordSeedOnly _, .str, h
  | .recordSeedOnly _, .bool, h | .recordSeedOnly _, .nothing, h | .recordSeedOnly _, .list _ _ _, h
  | .recordSeedOnly _, .adtOther _ _ _, h | .recordSeedOnly _, .record _, h
  | .recordSeedOnly _, .refine _ _ _ _, h
  | .refine _ _ _ _, .anyVal, h | .refine _ _ _ _, .num, h | .refine _ _ _ _, .str, h
  | .refine _ _ _ _, .bool, h | .refine _ _ _ _, .nothing, h | .refine _ _ _ _, .list _ _ _, h
  | .refine _ _ _ _, .adtOther _ _ _, h | .refine _ _ _ _, .record _, h
  | .refine _ _ _ _, .recordSeedOnly _, h => by cases h

theorem valPredFieldsModTyEq_symm :
    ∀ {fs1 fs2 : List (PString × ValPredSpec)},
      valPredFieldsModTyEq fs1 fs2 = true → valPredFieldsModTyEq fs2 fs1 = true
  | [], [], _ => rfl
  | (k1, p1) :: r1, (k2, p2) :: r2, h => by
    simp only [valPredFieldsModTyEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, valPredModTyEq_symm h.1.2⟩, valPredFieldsModTyEq_symm h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
private theorem valPredModTyEq_transAux :
    ∀ (p1 p2 p3 : ValPredSpec),
      valPredModTyEq p1 p2 = true → valPredModTyEq p2 p3 = true → valPredModTyEq p1 p3 = true
  | .anyVal, p2, p3, h12, h23 | .num, p2, p3, h12, h23 | .str, p2, p3, h12, h23
  | .bool, p2, p3, h12, h23 | .nothing, p2, p3, h12, h23
  | .adtOther _ _ _, p2, p3, h12, h23 | .recordSeedOnly _, p2, p3, h12, h23 => by
    cases p2 <;> try (cases h12; done)
    cases p3 <;> try (cases h23; done)
    all_goals rfl
  | .list a1 _ ep1, p2, p3, h12, h23 => by
    cases p2 with
    | list a2 _ ep2 =>
      cases p3 with
      | list a3 _ ep3 =>
        simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
        exact ⟨h12.1.trans h23.1, valPredModTyEq_transAux ep1 ep2 ep3 h12.2 h23.2⟩
      | _ => cases h23
    | _ => cases h12
  | .record fs1, p2, p3, h12, h23 => by
    cases p2 with
    | record fs2 =>
      cases p3 with
      | record fs3 => exact valPredFieldsModTyEq_transAux fs1 fs2 fs3 h12 h23
      | _ => cases h23
    | _ => cases h12
  | .refine b1 pr1 _ va1, p2, p3, h12, h23 => by
    cases p2 with
    | refine b2 pr2 _ va2 =>
      cases p3 with
      | refine b3 pr3 _ va3 =>
        simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
        exact ⟨⟨valPredModTyEq_transAux b1 b2 b3 h12.1.1 h23.1.1, h12.1.2.trans h23.1.2⟩, h12.2.trans h23.2⟩
      | _ => cases h23
    | _ => cases h12

private theorem valPredFieldsModTyEq_transAux :
    ∀ (fs1 fs2 fs3 : List (PString × ValPredSpec)),
      valPredFieldsModTyEq fs1 fs2 = true →
      valPredFieldsModTyEq fs2 fs3 = true →
      valPredFieldsModTyEq fs1 fs3 = true
  | [], [], [], _, _ => rfl
  | (k1, p1) :: r1, (k2, p2) :: r2, (k3, p3) :: r3, h12, h23 => by
    simp only [valPredFieldsModTyEq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    exact ⟨⟨h12.1.1.trans h23.1.1, valPredModTyEq_transAux p1 p2 p3 h12.1.2 h23.1.2⟩,
      valPredFieldsModTyEq_transAux r1 r2 r3 h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by cases h12
  | _ :: _, _ :: _, [], _, h23 => by cases h23
end

theorem valPredModTyEq_trans {p1 p2 p3 : ValPredSpec}
    (h12 : valPredModTyEq p1 p2 = true) (h23 : valPredModTyEq p2 p3 = true) :
    valPredModTyEq p1 p3 = true :=
  valPredModTyEq_transAux p1 p2 p3 h12 h23

private theorem isPureValPredSpec_of_modTyEqAux :
    ∀ (p1 p2 : ValPredSpec), valPredModTyEq p1 p2 = true → isPureValPredSpec p1 = isPureValPredSpec p2
  | .anyVal, b, h | .num, b, h | .str, b, h | .bool, b, h | .nothing, b, h
  | .adtOther _ _ _, b, h | .record _, b, h | .recordSeedOnly _, b, h => by
    cases b <;> try (cases h; done)
    all_goals rfl
  | .list _ _ ep1, b, h => by
    cases b with
    | list _ _ ep2 =>
      simp only [valPredModTyEq, Bool.and_eq_true] at h
      exact isPureValPredSpec_of_modTyEqAux ep1 ep2 h.2
    | _ => cases h
  | .refine b1 _ _ _, b, h => by
    cases b with
    | refine b2 _ _ _ =>
      simp only [valPredModTyEq, Bool.and_eq_true] at h
      exact isPureValPredSpec_of_modTyEqAux b1 b2 h.1.1
    | _ => cases h

theorem isPureValPredSpec_of_modTyEq {p1 p2 : ValPredSpec}
    (h : valPredModTyEq p1 p2 = true) : isPureValPredSpec p1 = isPureValPredSpec p2 :=
  isPureValPredSpec_of_modTyEqAux p1 p2 h

mutual
private theorem FullValPredHolds_of_modTyEqAux
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr} :
    ∀ (p1 p2 : ValPredSpec) {v : DynExpr},
      valPredModTyEq p1 p2 = true →
      FullValPredHolds allAdts canonDefs binders vs p1 v →
      FullValPredHolds allAdts canonDefs binders vs p2 v
  | .anyVal, p2, _, hm, h | .num, p2, _, hm, h | .str, p2, _, hm, h
  | .bool, p2, _, hm, h | .nothing, p2, _, hm, h
  | .adtOther _ _ _, p2, _, hm, h | .recordSeedOnly _, p2, _, hm, h => by
    cases p2 <;> try (cases hm; done)
    all_goals exact h
  | .list a1 _ ep1, p2, _, hm, h => by
    cases p2 with
    | list a2 _ ep2 =>
      simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨rfl, hep⟩
      dsimp only [FullValPredHolds] at h ⊢
      induction h with
      | empty aid => exact .empty aid
      | link aid hhd _ iht => exact .link aid (FullValPredHolds_of_modTyEqAux ep1 ep2 hep hhd) iht
    | _ => cases hm
  | .record fs1, p2, _, hm, h => by
    cases p2 with
    | record fs2 =>
      cases fs1 with
      | nil => cases fs2 with | nil => exact h | cons _ _ => cases hm
      | cons f1 r1 =>
        cases fs2 with
        | nil => cases hm
        | cons f2 r2 =>
          dsimp only [FullValPredHolds] at h ⊢
          exact ⟨h.1, FullValPredRecordFieldsHold_of_modTyEqAux (f1 :: r1) (f2 :: r2) hm h.2⟩
    | _ => cases hm
  | .refine b1 pr1 _ va1, p2, _, hm, h => by
    cases p2 with
    | refine b2 pr2 _ va2 =>
      simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨⟨hb, rfl⟩, rfl⟩
      have hpEq := isPureValPredSpec_of_modTyEq hb
      cases pr1 with
      | none =>
        dsimp only [FullValPredHolds] at h ⊢
        exact FullValPredHolds_of_modTyEqAux b1 b2 hb h
      | some predIdx =>
        dsimp only [FullValPredHolds] at h ⊢
        rw [← hpEq]
        cases hpb : isPureValPredSpec b1
        · simp only [hpb, Bool.not_false, ↓reduceIte] at h ⊢
          exact FullValPredHolds_of_modTyEqAux b1 b2 hb h
        · simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ⟨FullValPredHolds_of_modTyEqAux b1 b2 hb h.1, h.2⟩
    | _ => cases hm

private theorem FullValPredRecordFieldsHold_of_modTyEqAux
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr} :
    ∀ (fs1 fs2 : List (PString × ValPredSpec)) {r : DynExpr},
      valPredFieldsModTyEq fs1 fs2 = true →
      FullValPredRecordFieldsHold allAdts canonDefs binders vs fs1 r →
      FullValPredRecordFieldsHold allAdts canonDefs binders vs fs2 r
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, hm, _ | _ :: _, [], _, hm, _ => by cases hm
  | [(k1, p1)], (k2, p2) :: r2, _, hm, h => by
    cases r2 with
    | cons _ _ =>
      dsimp only [valPredFieldsModTyEq] at hm
      rcases (Bool.and_eq_true _ _).mp hm with ⟨_, htl⟩
      cases htl
    | nil =>
      dsimp only [valPredFieldsModTyEq] at hm
      rcases (Bool.and_eq_true _ _).mp hm with ⟨hhd, _⟩
      rcases (Bool.and_eq_true _ _).mp hhd with ⟨hk, hp⟩
      rw [beq_iff_eq.mp hk] at h
      dsimp only [FullValPredRecordFieldsHold] at h ⊢
      rcases h with ⟨hrv, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hrv, aid, vfs, fv, rfl, hvfs, hlk, hnm, FullValPredHolds_of_modTyEqAux p1 p2 hp hfp⟩
  | (k1, p1) :: a1 :: r1, [(k2, p2)], _, hm, _ => by
    dsimp only [valPredFieldsModTyEq] at hm
    rcases (Bool.and_eq_true _ _).mp hm with ⟨_, htl⟩
    cases htl
  | (k1, p1) :: a1 :: r1, (k2, p2) :: a2 :: r2, _, hm, h => by
    dsimp only [valPredFieldsModTyEq] at hm
    rcases (Bool.and_eq_true _ _).mp hm with ⟨hhd, htl⟩
    rcases (Bool.and_eq_true _ _).mp hhd with ⟨hk, hp⟩
    rw [beq_iff_eq.mp hk] at h
    rcases h with ⟨⟨hrv, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩, hrest⟩
    exact ⟨⟨hrv, aid, vfs, fv, rfl, hvfs, hlk, hnm, FullValPredHolds_of_modTyEqAux p1 p2 hp hfp⟩,
      FullValPredRecordFieldsHold_of_modTyEqAux (a1 :: r1) (a2 :: r2) htl hrest⟩
end

theorem FullValPredHolds_of_modTyEq
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr}
    {p1 p2 : ValPredSpec} {v : DynExpr}
    (hm : valPredModTyEq p1 p2 = true)
    (h : FullValPredHolds allAdts canonDefs binders vs p1 v) :
    FullValPredHolds allAdts canonDefs binders vs p2 v :=
  FullValPredHolds_of_modTyEqAux p1 p2 hm h

mutual
private theorem valPredModTyEq_renameAux (ρ : Nat → Nat) :
    ∀ (p1 p2 : ValPredSpec),
      valPredModTyEq p1 p2 = true →
      valPredModTyEq (renameValPredSpec ρ p1) (renameValPredSpec ρ p2) = true
  | .anyVal, p2, h | .num, p2, h | .str, p2, h | .bool, p2, h | .nothing, p2, h
  | .adtOther _ _ _, p2, h | .recordSeedOnly _, p2, h => by
    cases p2 <;> try (cases h; done)
    all_goals rfl
  | .list a1 _ ep1, p2, h => by
    cases p2 with
    | list a2 _ ep2 =>
      simp only [valPredModTyEq, renameValPredSpec, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, valPredModTyEq_renameAux ρ ep1 ep2 h.2⟩
    | _ => cases h
  | .record fs1, p2, h => by
    cases p2 with
    | record fs2 => exact valPredFieldsModTyEq_renameAux ρ fs1 fs2 h
    | _ => cases h
  | .refine b1 pr1 _ va1, p2, h => by
    cases p2 with
    | refine b2 pr2 _ va2 =>
      simp only [valPredModTyEq, renameValPredSpec, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨valPredModTyEq_renameAux ρ b1 b2 h.1.1, h.1.2⟩, by rw [h.2]⟩
    | _ => cases h

private theorem valPredFieldsModTyEq_renameAux (ρ : Nat → Nat) :
    ∀ (fs1 fs2 : List (PString × ValPredSpec)),
      valPredFieldsModTyEq fs1 fs2 = true →
      valPredFieldsModTyEq (renameValPredSpecFields ρ fs1) (renameValPredSpecFields ρ fs2) = true
  | [], [], _ => rfl
  | (k1, p1) :: r1, (k2, p2) :: r2, h => by
    simp only [valPredFieldsModTyEq, renameValPredSpecFields, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, valPredModTyEq_renameAux ρ p1 p2 h.1.2⟩, valPredFieldsModTyEq_renameAux ρ r1 r2 h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

theorem valPredModTyEq_rename (ρ : Nat → Nat) {p1 p2 : ValPredSpec}
    (h : valPredModTyEq p1 p2 = true) :
    valPredModTyEq (renameValPredSpec ρ p1) (renameValPredSpec ρ p2) = true :=
  valPredModTyEq_renameAux ρ p1 p2 h

mutual
theorem valPredModTyEq_shiftTy (dt : Nat) :
    ∀ (p : ValPredSpec), valPredModTyEq (shiftTyValPredSpec dt p) p = true
  | .anyVal | .num | .str | .bool | .nothing | .adtOther _ _ _ | .recordSeedOnly _ => rfl
  | .list a _ ep => by simp [shiftTyValPredSpec, valPredModTyEq, valPredModTyEq_shiftTy dt ep]
  | .record fs => valPredFieldsModTyEq_shiftTy dt fs
  | .refine b _ _ _ => by simp [shiftTyValPredSpec, valPredModTyEq, valPredModTyEq_shiftTy dt b]

theorem valPredFieldsModTyEq_shiftTy (dt : Nat) :
    ∀ (fs : List (PString × ValPredSpec)),
      valPredFieldsModTyEq (shiftTyValPredSpecFields dt fs) fs = true
  | [] => rfl
  | (_, p) :: rest => by
    simp [shiftTyValPredSpecFields, valPredFieldsModTyEq,
      valPredModTyEq_shiftTy dt p, valPredFieldsModTyEq_shiftTy dt rest]
end

private theorem nonMethFieldTy_renameAll :
    ∀ (ρT ρK ρR : Nat → Nat) (t : Ty), nonMethFieldTy (renameAll ρT ρK ρR t) = nonMethFieldTy t
  | _, _, _, .num | _, _, _, .str | _, _, _, .singStr _ | _, _, _, .bool | _, _, _, .nothing
  | _, _, _, .top | _, _, _, .bot | _, _, _, .tvar _ | _, _, _, .arrow _ _ | _, _, _, .meth _ _
  | _, _, _, .forall_ _ | _, _, _, .forallKey _ _ | _, _, _, .forallRow _ _
  | _, _, _, .tuple _ | _, _, _, .record _ | _, _, _, .openRec _ | _, _, _, .table _
  | _, _, _, .row _ | _, _, _, .ref _ | _, _, _, .rawArray _ | _, _, _, .data _ _ => rfl
  | ρT, ρK, ρR, .mu b => nonMethFieldTy_renameAll (liftTyRen 1 ρT) ρK ρR b
  | ρT, ρK, ρR, .refine _ _ _ u => nonMethFieldTy_renameAll ρT ρK ρR u
  | ρT, ρK, ρR, .union a b => by
    simp [renameAll, nonMethFieldTy, nonMethFieldTy_renameAll ρT ρK ρR a, nonMethFieldTy_renameAll ρT ρK ρR b]

private theorem nonMethFieldTy_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (t : Ty) (d : Nat), nonMethFieldTy (mapValIdxInTy f d t) = nonMethFieldTy t
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _
  | .top, _ | .bot, _ | .tvar _, _ | .arrow _ _, _ | .meth _ _, _
  | .forall_ _, _ | .forallKey _ _, _ | .forallRow _ _, _
  | .tuple _, _ | .table _, _ | .row _, _ | .ref _, _ | .rawArray _, _ | .data _ _, _ | .mu _, _ => rfl
  | .record _, _ => by dsimp only [mapValIdxInTy]; split <;> rfl
  | .openRec _, _ => by dsimp only [mapValIdxInTy]; split <;> rfl
  | .refine _ _ _ u, d => nonMethFieldTy_mapValIdx f u d
  | .union a b, d => by
    simp [mapValIdxInTy, nonMethFieldTy, nonMethFieldTy_mapValIdx f a d, nonMethFieldTy_mapValIdx f b d]

private theorem valPredFieldsModTyEq_length :
    ∀ {fs1 fs2 : List (PString × ValPredSpec)},
      valPredFieldsModTyEq fs1 fs2 = true → fs1.length = fs2.length
  | [], [], _ => rfl
  | _ :: r1, _ :: r2, h => by
    simp only [valPredFieldsModTyEq, Bool.and_eq_true] at h
    exact congrArg (· + 1) (valPredFieldsModTyEq_length h.2)
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem valPredOfCoreTyAllFieldSeeds_len (Δ : Adts) (R : Refines) :
    ∀ (fs : List (PString × Ty)), (valPredOfCoreTyAllFieldSeeds Δ R fs).length = fs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (valPredOfCoreTyAllFieldSeeds_len Δ R rest)

private theorem valPredOfCoreTyAllKeyFieldSeeds_len (Δ : Adts) (R : Refines) :
    ∀ (es : List (ColKey × Ty)), (valPredOfCoreTyAllKeyFieldSeeds Δ R es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (valPredOfCoreTyAllKeyFieldSeeds_len Δ R rest)

mutual
theorem valPredOfCoreTy_renameAll (Δ : Adts) (R : Refines) (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty),
      valPredModTyEq (valPredOfCoreTy Δ R (renameAll ρT ρK ρR t)) (valPredOfCoreTy Δ R t) = true
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _
  | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .mu _ | .tuple _ | .table _ | .row _ | .ref _ | .rawArray _ | .union _ _ => rfl
  | .data adtId args => by
    cases args with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨vr, elemTy⟩
      cases rest with
      | cons _ _ => rfl
      | nil =>
        dsimp only [renameAll, renameAllVarList, valPredOfCoreTy, valPredOfCoreTyVarArgs]
        cases isListLikeAdt Δ adtId
        · rfl
        · simp [valPredModTyEq, valPredOfCoreTy_renameAll Δ R ρT ρK ρR elemTy]
  | .record fs => by
    have hdf := valPredOfCoreTyDirectFields_renameAll Δ R ρT ρK ρR fs
    have hlenDf := valPredFieldsModTyEq_length hdf
    have hlenFs : (renameAllFields ρT ρK ρR fs).length = fs.length := by
      clear hdf hlenDf
      induction fs with
      | nil => rfl
      | cons _ rest ih => exact congrArg (· + 1) ih
    have hempFs : (renameAllFields ρT ρK ρR fs).isEmpty = fs.isEmpty := by
      cases fs <;> rfl
    have hempDf : (valPredOfCoreTyDirectFields Δ R (renameAllFields ρT ρK ρR fs)).isEmpty =
        (valPredOfCoreTyDirectFields Δ R fs).isEmpty := by
      cases h1 : valPredOfCoreTyDirectFields Δ R (renameAllFields ρT ρK ρR fs) <;>
        cases h2 : valPredOfCoreTyDirectFields Δ R fs <;> simp [h1, h2] at hlenDf ⊢
    have hempSeeds : (valPredOfCoreTyAllFieldSeeds Δ R (renameAllFields ρT ρK ρR fs)).isEmpty =
        (valPredOfCoreTyAllFieldSeeds Δ R fs).isEmpty := by
      have hs1 := valPredOfCoreTyAllFieldSeeds_len Δ R (renameAllFields ρT ρK ρR fs)
      have hs2 := valPredOfCoreTyAllFieldSeeds_len Δ R fs
      cases h1 : valPredOfCoreTyAllFieldSeeds Δ R (renameAllFields ρT ρK ρR fs) <;>
        cases h2 : valPredOfCoreTyAllFieldSeeds Δ R fs <;> simp [h1, h2, hlenFs] at hs1 hs2 ⊢
      all_goals omega
    dsimp only [renameAll, valPredOfCoreTy]
    rw [hempFs, hlenDf, hlenFs, hempDf, hempSeeds]
    split
    · rfl
    · split
      · exact hdf
      · split
        · split <;> rfl
        · exact hdf
  | .openRec (.mk es tl ord) => by
    cases tl with
    | slush _ | rvar _ => rfl
    | closed =>
      have hdf := valPredOfCoreTyDirectLitKeyFields_renameAll Δ R ρT ρK ρR es
      have hlenDf := valPredFieldsModTyEq_length hdf
      have hlenEs : (renameAllKeyFields ρT ρK ρR es).length = es.length := by
        clear hdf hlenDf
        induction es with
        | nil => rfl
        | cons _ rest ih => exact congrArg (· + 1) ih
      have hempEs : (renameAllKeyFields ρT ρK ρR es).isEmpty = es.isEmpty := by
        cases es <;> rfl
      have hanyEq : ∀ (g : ColKey × Ty → Bool),
          (∀ ck t1 t2, g (ck, t1) = g (ck, t2)) →
          (∀ i t, g (.kvar (ρK i), t) = g (.kvar i, t)) →
          (renameAllKeyFields ρT ρK ρR es).any g = es.any g := by
        intro g hg1 hg2
        suffices ∀ xs, (renameAllKeyFields ρT ρK ρR xs).any g = xs.any g from this es
        intro xs
        induction xs with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨ck, t⟩
          cases ck with
          | lit s =>
            dsimp only [renameAllKeyFields, renameColKey, List.any]
            rw [hg1 (.lit s) _ t, ih]
          | kvar i =>
            dsimp only [renameAllKeyFields, renameColKey, List.any]
            rw [hg1 (.kvar (ρK i)) _ t, hg2 i t, ih]
      have hempDf : (valPredOfCoreTyDirectLitKeyFields Δ R (renameAllKeyFields ρT ρK ρR es)).isEmpty =
          (valPredOfCoreTyDirectLitKeyFields Δ R es).isEmpty := by
        cases h1 : valPredOfCoreTyDirectLitKeyFields Δ R (renameAllKeyFields ρT ρK ρR es) <;>
          cases h2 : valPredOfCoreTyDirectLitKeyFields Δ R es <;> simp [h1, h2] at hlenDf ⊢
      have hempSeeds : (valPredOfCoreTyAllKeyFieldSeeds Δ R (renameAllKeyFields ρT ρK ρR es)).isEmpty =
          (valPredOfCoreTyAllKeyFieldSeeds Δ R es).isEmpty := by
        have hs1 := valPredOfCoreTyAllKeyFieldSeeds_len Δ R (renameAllKeyFields ρT ρK ρR es)
        have hs2 := valPredOfCoreTyAllKeyFieldSeeds_len Δ R es
        cases h1 : valPredOfCoreTyAllKeyFieldSeeds Δ R (renameAllKeyFields ρT ρK ρR es) <;>
          cases h2 : valPredOfCoreTyAllKeyFieldSeeds Δ R es <;> simp [h1, h2, hlenEs] at hs1 hs2 ⊢
        all_goals omega
      unfold renameAll renameAllSchema renameAllRowTail valPredOfCoreTy valPredOfCoreOpenRecSchema
      dsimp only
      rw [hempEs, hanyEq _ (fun ck _ _ => by cases ck <;> rfl) (fun _ _ => rfl), hempDf, hempSeeds]
      split
      · rfl
      · split
        · split <;> rfl
        · exact hdf
  | .refine _ _ _ u => by
    dsimp only [renameAll, valPredOfCoreTy]
    simp [valPredModTyEq, valPredOfCoreTy_renameAll Δ R ρT ρK ρR u]

theorem valPredOfCoreTyDirectFields_renameAll (Δ : Adts) (R : Refines) (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)),
      valPredFieldsModTyEq
        (valPredOfCoreTyDirectFields Δ R (renameAllFields ρT ρK ρR fs))
        (valPredOfCoreTyDirectFields Δ R fs) = true
  | [] => rfl
  | (k, t) :: rest => by
    dsimp only [renameAllFields, valPredOfCoreTyDirectFields]
    rw [nonMethFieldTy_renameAll ρT ρK ρR t]
    cases nonMethFieldTy t
    · exact valPredOfCoreTyDirectFields_renameAll Δ R ρT ρK ρR rest
    · simp [valPredFieldsModTyEq, valPredOfCoreTy_renameAll Δ R ρT ρK ρR t,
        valPredOfCoreTyDirectFields_renameAll Δ R ρT ρK ρR rest]

theorem valPredOfCoreTyDirectLitKeyFields_renameAll (Δ : Adts) (R : Refines) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)),
      valPredFieldsModTyEq
        (valPredOfCoreTyDirectLitKeyFields Δ R (renameAllKeyFields ρT ρK ρR es))
        (valPredOfCoreTyDirectLitKeyFields Δ R es) = true
  | [] => rfl
  | (ck, t) :: rest => by
    cases ck with
    | kvar _ =>
      dsimp only [renameAllKeyFields, renameColKey, valPredOfCoreTyDirectLitKeyFields]
      exact valPredOfCoreTyDirectLitKeyFields_renameAll Δ R ρT ρK ρR rest
    | lit nm =>
      dsimp only [renameAllKeyFields, renameColKey, valPredOfCoreTyDirectLitKeyFields]
      rw [nonMethFieldTy_renameAll ρT ρK ρR t]
      cases nonMethFieldTy t
      · exact valPredOfCoreTyDirectLitKeyFields_renameAll Δ R ρT ρK ρR rest
      · simp [valPredFieldsModTyEq, valPredOfCoreTy_renameAll Δ R ρT ρK ρR t,
          valPredOfCoreTyDirectLitKeyFields_renameAll Δ R ρT ρK ρR rest]
end

theorem valPredOfCoreTy_shiftAll (Δ : Adts) (R : Refines) (dt dk dr : Nat) (t : Ty) :
    valPredModTyEq (valPredOfCoreTy Δ R (shiftAll dt dk dr t)) (valPredOfCoreTy Δ R t) = true :=
  valPredOfCoreTy_renameAll Δ R _ _ _ t

mutual
private theorem wfRecDistinct_renameAll_eq :
    ∀ (t : Ty) (fT fK fR : Nat → Nat), wfRecDistinct (renameAll fT fK fR t) = wfRecDistinct t
  | .num, _, _, _ | .str, _, _, _ | .singStr _, _, _, _ | .bool, _, _, _
  | .nothing, _, _, _ | .top, _, _, _ | .bot, _, _, _ | .tvar _, _, _, _ => rfl
  | .arrow ps r, fT, fK, fR => by
    simp [renameAll, wfRecDistinct, wfRecDistinctList_renameAll_eq ps fT fK fR, wfRecDistinct_renameAll_eq r fT fK fR]
  | .meth s fn, fT, fK, fR => by
    simp [renameAll, wfRecDistinct, wfRecDistinct_renameAll_eq s fT fK fR, wfRecDistinct_renameAll_eq fn fT fK fR]
  | .forall_ b, fT, fK, fR | .mu b, fT, fK, fR => wfRecDistinct_renameAll_eq b (liftTyRen 1 fT) fK fR
  | .forallKey _ b, fT, fK, fR => wfRecDistinct_renameAll_eq b fT (liftTyRen 1 fK) fR
  | .forallRow _ b, fT, fK, fR => wfRecDistinct_renameAll_eq b fT fK (liftTyRen 1 fR)
  | .ref b, fT, fK, fR | .rawArray b, fT, fK, fR => wfRecDistinct_renameAll_eq b fT fK fR
  | .tuple ts, fT, fK, fR => wfRecDistinctList_renameAll_eq ts fT fK fR
  | .record fs, fT, fK, fR => by
    have hfst : (renameAllFields fT fK fR fs).map Prod.fst = fs.map Prod.fst := by
      induction fs with | nil => rfl | cons kv rest ih => simp [renameAllFields, ih]
    simp [renameAll, wfRecDistinct, hfst, wfRecDistinctFields_renameAll_eq fs fT fK fR]
  | .openRec s, fT, fK, fR | .table s, fT, fK, fR | .row s, fT, fK, fR =>
    wfRecDistinctSchema_renameAll_eq s fT fK fR
  | .data _ args, fT, fK, fR => wfRecDistinctVars_renameAll_eq args fT fK fR
  | .refine _ args _ u, fT, fK, fR => by
    simp [renameAll, wfRecDistinct, wfRecDistinctVars_renameAll_eq args fT fK fR, wfRecDistinct_renameAll_eq u fT fK fR]
  | .union a b, fT, fK, fR => by
    simp [renameAll, wfRecDistinct, wfRecDistinct_renameAll_eq a fT fK fR, wfRecDistinct_renameAll_eq b fT fK fR]

private theorem wfRecDistinctRowTail_renameAll_eq :
    ∀ (tl : RowTail) (fT fK fR : Nat → Nat), wfRecDistinctRowTail (renameAllRowTail fT fK fR tl) = wfRecDistinctRowTail tl
  | .closed, _, _, _ | .rvar _, _, _, _ => rfl
  | .slush t, fT, fK, fR => wfRecDistinct_renameAll_eq t fT fK fR

private theorem wfRecDistinctSchema_renameAll_eq :
    ∀ (s : Schema) (fT fK fR : Nat → Nat), wfRecDistinctSchema (renameAllSchema fT fK fR s) = wfRecDistinctSchema s
  | .mk es tl _, fT, fK, fR => by
    simp [renameAllSchema, wfRecDistinctSchema, wfRecDistinctKeyFields_renameAll_eq es fT fK fR,
      wfRecDistinctRowTail_renameAll_eq tl fT fK fR]

private theorem wfRecDistinctKeyFields_renameAll_eq :
    ∀ (es : List (ColKey × Ty)) (fT fK fR : Nat → Nat),
      wfRecDistinctKeyFields (renameAllKeyFields fT fK fR es) = wfRecDistinctKeyFields es
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllKeyFields, wfRecDistinctKeyFields, wfRecDistinct_renameAll_eq t fT fK fR,
      wfRecDistinctKeyFields_renameAll_eq rest fT fK fR]

private theorem wfRecDistinctList_renameAll_eq :
    ∀ (ts : List Ty) (fT fK fR : Nat → Nat), wfRecDistinctList (renameAllList fT fK fR ts) = wfRecDistinctList ts
  | [], _, _, _ => rfl
  | t :: ts, fT, fK, fR => by
    simp [renameAllList, wfRecDistinctList, wfRecDistinct_renameAll_eq t fT fK fR,
      wfRecDistinctList_renameAll_eq ts fT fK fR]

private theorem wfRecDistinctFields_renameAll_eq :
    ∀ (fs : List (PString × Ty)) (fT fK fR : Nat → Nat),
      wfRecDistinctFields (renameAllFields fT fK fR fs) = wfRecDistinctFields fs
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllFields, wfRecDistinctFields, wfRecDistinct_renameAll_eq t fT fK fR,
      wfRecDistinctFields_renameAll_eq rest fT fK fR]

private theorem wfRecDistinctVars_renameAll_eq :
    ∀ (vs : List (Variance × Ty)) (fT fK fR : Nat → Nat),
      wfRecDistinctVars (renameAllVarList fT fK fR vs) = wfRecDistinctVars vs
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllVarList, wfRecDistinctVars, wfRecDistinct_renameAll_eq t fT fK fR,
      wfRecDistinctVars_renameAll_eq rest fT fK fR]
end

mutual
private theorem wfClosedMuBody_renameAll_eq :
    ∀ (t : Ty) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBody ar (renameAll fT fK fR t) = wfClosedMuBody ar t
  | .num, _, _, _, _ | .str, _, _, _, _ | .singStr _, _, _, _, _ | .bool, _, _, _, _
  | .nothing, _, _, _, _ | .top, _, _, _, _ | .bot, _, _, _, _ | .tvar _, _, _, _, _ => rfl
  | .arrow ps r, ar, fT, fK, fR => by
    have hlen : (renameAllList fT fK fR ps).length = ps.length := by
      induction ps with | nil => rfl | cons _ r' ih => exact congrArg (· + 1) ih
    simp [renameAll, wfClosedMuBody, hlen,
      wfClosedMuBodyList_renameAll_eq ps (ps.length :: ar) fT fK fR,
      wfClosedMuBody_renameAll_eq r (ps.length :: ar) fT fK fR]
  | .meth s fn, ar, fT, fK, fR => by
    simp [renameAll, wfClosedMuBody, wfClosedMuBody_renameAll_eq s ar fT fK fR,
      wfClosedMuBody_renameAll_eq fn ar fT fK fR]
  | .forall_ b, ar, fT, fK, fR => wfClosedMuBody_renameAll_eq b ar (liftTyRen 1 fT) fK fR
  | .forallKey _ b, ar, fT, fK, fR => wfClosedMuBody_renameAll_eq b ar fT (liftTyRen 1 fK) fR
  | .forallRow _ b, ar, fT, fK, fR => wfClosedMuBody_renameAll_eq b ar fT fK (liftTyRen 1 fR)
  | .mu b, _, fT, fK, fR => wfClosedMuBody_renameAll_eq b [] (liftTyRen 1 fT) fK fR
  | .tuple ts, ar, fT, fK, fR => wfClosedMuBodyList_renameAll_eq ts ar fT fK fR
  | .record fs, ar, fT, fK, fR => wfClosedMuBodyFields_renameAll_eq fs ar fT fK fR
  | .openRec (.mk es tl ord), ar, fT, fK, fR => by
    have hsl : isSlushTail (renameAllRowTail fT fK fR tl) = isSlushTail tl := by cases tl <;> rfl
    have hsc := wfClosedMuBodySchema_renameAll_eq (.mk es tl ord) ar fT fK fR
    dsimp only [renameAll, renameAllSchema, wfClosedMuBody, Schema.ordered, Schema.tail] at hsc ⊢
    rw [hsl, hsc]
  | .table s, ar, fT, fK, fR | .row s, ar, fT, fK, fR => wfClosedMuBodySchema_renameAll_eq s ar fT fK fR
  | .ref t, ar, fT, fK, fR | .rawArray t, ar, fT, fK, fR => wfClosedMuBody_renameAll_eq t ar fT fK fR
  | .data _ args, ar, fT, fK, fR => wfClosedMuBodyVars_renameAll_eq args ar fT fK fR
  | .refine _ args vas u, ar, fT, fK, fR => by
    simp [renameAll, wfClosedMuBody, wfClosedMuBodyVars_renameAll_eq args ar fT fK fR,
      wfClosedMuBody_renameAll_eq u ar fT fK fR]
  | .union a b, ar, fT, fK, fR => by
    simp [renameAll, wfClosedMuBody, wfClosedMuBody_renameAll_eq a ar fT fK fR,
      wfClosedMuBody_renameAll_eq b ar fT fK fR]

private theorem wfClosedMuBodyRowTail_renameAll_eq :
    ∀ (tl : RowTail) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodyRowTail ar (renameAllRowTail fT fK fR tl) = wfClosedMuBodyRowTail ar tl
  | .closed, _, _, _, _ | .rvar _, _, _, _, _ => rfl
  | .slush t, ar, fT, fK, fR => wfClosedMuBody_renameAll_eq t ar fT fK fR

private theorem wfClosedMuBodySchema_renameAll_eq :
    ∀ (s : Schema) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodySchema ar (renameAllSchema fT fK fR s) = wfClosedMuBodySchema ar s
  | .mk es tl _, ar, fT, fK, fR => by
    simp [renameAllSchema, wfClosedMuBodySchema, wfClosedMuBodyKeyFields_renameAll_eq es ar fT fK fR,
      wfClosedMuBodyRowTail_renameAll_eq tl ar fT fK fR]

private theorem wfClosedMuBodyKeyFields_renameAll_eq :
    ∀ (es : List (ColKey × Ty)) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodyKeyFields ar (renameAllKeyFields fT fK fR es) = wfClosedMuBodyKeyFields ar es
  | [], _, _, _, _ => rfl
  | (_, t) :: rest, ar, fT, fK, fR => by
    simp [renameAllKeyFields, wfClosedMuBodyKeyFields, wfClosedMuBody_renameAll_eq t ar fT fK fR,
      wfClosedMuBodyKeyFields_renameAll_eq rest ar fT fK fR]

private theorem wfClosedMuBodyList_renameAll_eq :
    ∀ (ts : List Ty) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodyList ar (renameAllList fT fK fR ts) = wfClosedMuBodyList ar ts
  | [], _, _, _, _ => rfl
  | t :: ts, ar, fT, fK, fR => by
    simp [renameAllList, wfClosedMuBodyList, wfClosedMuBody_renameAll_eq t ar fT fK fR,
      wfClosedMuBodyList_renameAll_eq ts ar fT fK fR]

private theorem wfClosedMuBodyFields_renameAll_eq :
    ∀ (fs : List (PString × Ty)) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodyFields ar (renameAllFields fT fK fR fs) = wfClosedMuBodyFields ar fs
  | [], _, _, _, _ => rfl
  | (_, t) :: rest, ar, fT, fK, fR => by
    simp [renameAllFields, wfClosedMuBodyFields, wfClosedMuBody_renameAll_eq t ar fT fK fR,
      wfClosedMuBodyFields_renameAll_eq rest ar fT fK fR]

private theorem wfClosedMuBodyVars_renameAll_eq :
    ∀ (vs : List (Variance × Ty)) (ar : List Nat) (fT fK fR : Nat → Nat),
      wfClosedMuBodyVars ar (renameAllVarList fT fK fR vs) = wfClosedMuBodyVars ar vs
  | [], _, _, _, _ => rfl
  | (_, t) :: rest, ar, fT, fK, fR => by
    simp [renameAllVarList, wfClosedMuBodyVars, wfClosedMuBody_renameAll_eq t ar fT fK fR,
      wfClosedMuBodyVars_renameAll_eq rest ar fT fK fR]
end

mutual
private theorem wfMuValClosed_renameAll_eq :
    ∀ (t : Ty) (fT fK fR : Nat → Nat), wfMuValClosed (renameAll fT fK fR t) = wfMuValClosed t
  | .num, _, _, _ | .str, _, _, _ | .singStr _, _, _, _ | .bool, _, _, _
  | .nothing, _, _, _ | .top, _, _, _ | .bot, _, _, _ | .tvar _, _, _, _ => rfl
  | .arrow ps r, fT, fK, fR => by
    simp [renameAll, wfMuValClosed, wfMuValClosedList_renameAll_eq ps fT fK fR, wfMuValClosed_renameAll_eq r fT fK fR]
  | .meth s fn, fT, fK, fR => by
    simp [renameAll, wfMuValClosed, wfMuValClosed_renameAll_eq s fT fK fR, wfMuValClosed_renameAll_eq fn fT fK fR]
  | .forall_ b, fT, fK, fR => wfMuValClosed_renameAll_eq b (liftTyRen 1 fT) fK fR
  | .forallKey _ b, fT, fK, fR => wfMuValClosed_renameAll_eq b fT (liftTyRen 1 fK) fR
  | .forallRow _ b, fT, fK, fR => wfMuValClosed_renameAll_eq b fT fK (liftTyRen 1 fR)
  | .mu b, fT, fK, fR => wfClosedMuBody_renameAll_eq b [] (liftTyRen 1 fT) fK fR
  | .tuple ts, fT, fK, fR => wfMuValClosedList_renameAll_eq ts fT fK fR
  | .record fs, fT, fK, fR => wfMuValClosedFields_renameAll_eq fs fT fK fR
  | .openRec (.mk es tl ord), fT, fK, fR => by
    have hsl : isSlushTail (renameAllRowTail fT fK fR tl) = isSlushTail tl := by cases tl <;> rfl
    have hsc := wfMuValClosedSchema_renameAll_eq (.mk es tl ord) fT fK fR
    dsimp only [renameAll, renameAllSchema, wfMuValClosed, Schema.ordered, Schema.tail] at hsc ⊢
    rw [hsl, hsc]
  | .table s, fT, fK, fR | .row s, fT, fK, fR => wfMuValClosedSchema_renameAll_eq s fT fK fR
  | .ref t, fT, fK, fR | .rawArray t, fT, fK, fR => wfMuValClosed_renameAll_eq t fT fK fR
  | .data _ args, fT, fK, fR => wfMuValClosedVars_renameAll_eq args fT fK fR
  | .refine _ args _ u, fT, fK, fR => by
    simp [renameAll, wfMuValClosed, wfMuValClosedVars_renameAll_eq args fT fK fR, wfMuValClosed_renameAll_eq u fT fK fR]
  | .union a b, fT, fK, fR => by
    simp [renameAll, wfMuValClosed, wfMuValClosed_renameAll_eq a fT fK fR, wfMuValClosed_renameAll_eq b fT fK fR]

private theorem wfMuValClosedRowTail_renameAll_eq :
    ∀ (tl : RowTail) (fT fK fR : Nat → Nat), wfMuValClosedRowTail (renameAllRowTail fT fK fR tl) = wfMuValClosedRowTail tl
  | .closed, _, _, _ | .rvar _, _, _, _ => rfl
  | .slush t, fT, fK, fR => wfMuValClosed_renameAll_eq t fT fK fR

private theorem wfMuValClosedSchema_renameAll_eq :
    ∀ (s : Schema) (fT fK fR : Nat → Nat), wfMuValClosedSchema (renameAllSchema fT fK fR s) = wfMuValClosedSchema s
  | .mk es tl _, fT, fK, fR => by
    simp [renameAllSchema, wfMuValClosedSchema, wfMuValClosedKeyFields_renameAll_eq es fT fK fR,
      wfMuValClosedRowTail_renameAll_eq tl fT fK fR]

private theorem wfMuValClosedKeyFields_renameAll_eq :
    ∀ (es : List (ColKey × Ty)) (fT fK fR : Nat → Nat),
      wfMuValClosedKeyFields (renameAllKeyFields fT fK fR es) = wfMuValClosedKeyFields es
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllKeyFields, wfMuValClosedKeyFields, wfMuValClosed_renameAll_eq t fT fK fR,
      wfMuValClosedKeyFields_renameAll_eq rest fT fK fR]

private theorem wfMuValClosedList_renameAll_eq :
    ∀ (ts : List Ty) (fT fK fR : Nat → Nat), wfMuValClosedList (renameAllList fT fK fR ts) = wfMuValClosedList ts
  | [], _, _, _ => rfl
  | t :: ts, fT, fK, fR => by
    simp [renameAllList, wfMuValClosedList, wfMuValClosed_renameAll_eq t fT fK fR,
      wfMuValClosedList_renameAll_eq ts fT fK fR]

private theorem wfMuValClosedFields_renameAll_eq :
    ∀ (fs : List (PString × Ty)) (fT fK fR : Nat → Nat),
      wfMuValClosedFields (renameAllFields fT fK fR fs) = wfMuValClosedFields fs
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllFields, wfMuValClosedFields, wfMuValClosed_renameAll_eq t fT fK fR,
      wfMuValClosedFields_renameAll_eq rest fT fK fR]

private theorem wfMuValClosedVars_renameAll_eq :
    ∀ (vs : List (Variance × Ty)) (fT fK fR : Nat → Nat),
      wfMuValClosedVars (renameAllVarList fT fK fR vs) = wfMuValClosedVars vs
  | [], _, _, _ => rfl
  | (_, t) :: rest, fT, fK, fR => by
    simp [renameAllVarList, wfMuValClosedVars, wfMuValClosed_renameAll_eq t fT fK fR,
      wfMuValClosedVars_renameAll_eq rest fT fK fR]
end

mutual
private theorem wfRecDistinct_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (t : Ty) (d : Nat), wfRecDistinct (mapValIdxInTy f d t) = wfRecDistinct t
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _
  | .top, _ | .bot, _ | .tvar _, _ | .mu _, _ => rfl
  | .arrow ps r, d => by
    simp [mapValIdxInTy, wfRecDistinct, wfRecDistinctList_mapValIdx_eq f ps (d + 1),
      wfRecDistinct_mapValIdx_eq f r (d + 1)]
  | .meth s fn, d => by
    simp [mapValIdxInTy, wfRecDistinct, wfRecDistinct_mapValIdx_eq f s d, wfRecDistinct_mapValIdx_eq f fn d]
  | .forall_ b, d | .forallKey _ b, d | .forallRow _ b, d | .ref b, d | .rawArray b, d =>
    wfRecDistinct_mapValIdx_eq f b d
  | .tuple ts, d => wfRecDistinctList_mapValIdx_eq f ts d
  | .record fs, d => by
    have hfst : ∀ (xs : List (PString × Ty)), (mapValIdxInFields f d xs).map Prod.fst = xs.map Prod.fst := by
      intro xs; induction xs with | nil => rfl | cons kv rest ih => simp [mapValIdxInFields, ih]
    dsimp only [mapValIdxInTy]
    split
    · simp [wfRecDistinct, hfst fs, wfRecDistinctFields_mapValIdx_eq f fs d]
    · rfl
  | .openRec s, d => by
    dsimp only [mapValIdxInTy]
    split
    · exact wfRecDistinctSchema_mapValIdx_eq f s d
    · rfl
  | .table s, d | .row s, d => wfRecDistinctSchema_mapValIdx_eq f s d
  | .data _ args, d => wfRecDistinctVars_mapValIdx_eq f args d
  | .refine _ args _ u, d => by
    simp [mapValIdxInTy, wfRecDistinct, wfRecDistinctVars_mapValIdx_eq f args d, wfRecDistinct_mapValIdx_eq f u d]
  | .union a b, d => by
    simp [mapValIdxInTy, wfRecDistinct, wfRecDistinct_mapValIdx_eq f a d, wfRecDistinct_mapValIdx_eq f b d]

private theorem wfRecDistinctRowTail_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (tl : RowTail) (d : Nat), wfRecDistinctRowTail (mapValIdxInRowTail f d tl) = wfRecDistinctRowTail tl
  | .closed, _ | .rvar _, _ => rfl
  | .slush t, d => wfRecDistinct_mapValIdx_eq f t d

private theorem wfRecDistinctSchema_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (s : Schema) (d : Nat), wfRecDistinctSchema (mapValIdxInSchema f d s) = wfRecDistinctSchema s
  | .mk es tl _, d => by
    simp [mapValIdxInSchema, wfRecDistinctSchema, wfRecDistinctKeyFields_mapValIdx_eq f es d,
      wfRecDistinctRowTail_mapValIdx_eq f tl d]

private theorem wfRecDistinctKeyFields_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (es : List (ColKey × Ty)) (d : Nat),
      wfRecDistinctKeyFields (mapValIdxInKeyFields f d es) = wfRecDistinctKeyFields es
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInKeyFields, wfRecDistinctKeyFields, wfRecDistinct_mapValIdx_eq f t d,
      wfRecDistinctKeyFields_mapValIdx_eq f rest d]

private theorem wfRecDistinctList_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (ts : List Ty) (d : Nat), wfRecDistinctList (mapValIdxInTyList f d ts) = wfRecDistinctList ts
  | [], _ => rfl
  | t :: ts, d => by
    simp [mapValIdxInTyList, wfRecDistinctList, wfRecDistinct_mapValIdx_eq f t d,
      wfRecDistinctList_mapValIdx_eq f ts d]

private theorem wfRecDistinctFields_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (fs : List (PString × Ty)) (d : Nat),
      wfRecDistinctFields (mapValIdxInFields f d fs) = wfRecDistinctFields fs
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInFields, wfRecDistinctFields, wfRecDistinct_mapValIdx_eq f t d,
      wfRecDistinctFields_mapValIdx_eq f rest d]

private theorem wfRecDistinctVars_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (vs : List (Variance × Ty)) (d : Nat),
      wfRecDistinctVars (mapValIdxInVarList f d vs) = wfRecDistinctVars vs
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInVarList, wfRecDistinctVars, wfRecDistinct_mapValIdx_eq f t d,
      wfRecDistinctVars_mapValIdx_eq f rest d]
end

mutual
private theorem wfMuValClosed_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (t : Ty) (d : Nat), wfMuValClosed (mapValIdxInTy f d t) = wfMuValClosed t
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _
  | .top, _ | .bot, _ | .tvar _, _ | .mu _, _ => rfl
  | .arrow ps r, d => by
    simp [mapValIdxInTy, wfMuValClosed, wfMuValClosedList_mapValIdx_eq f ps (d + 1),
      wfMuValClosed_mapValIdx_eq f r (d + 1)]
  | .meth s fn, d => by
    simp [mapValIdxInTy, wfMuValClosed, wfMuValClosed_mapValIdx_eq f s d, wfMuValClosed_mapValIdx_eq f fn d]
  | .forall_ b, d | .forallKey _ b, d | .forallRow _ b, d | .ref b, d | .rawArray b, d =>
    wfMuValClosed_mapValIdx_eq f b d
  | .tuple ts, d => wfMuValClosedList_mapValIdx_eq f ts d
  | .record fs, d => by
    dsimp only [mapValIdxInTy]
    split
    · exact wfMuValClosedFields_mapValIdx_eq f fs d
    · rfl
  | .openRec (.mk es tl ord), d => by
    dsimp only [mapValIdxInTy]
    split
    · have hsl : isSlushTail (mapValIdxInRowTail f d tl) = isSlushTail tl := by cases tl <;> rfl
      have hsc := wfMuValClosedSchema_mapValIdx_eq f (.mk es tl ord) d
      dsimp only [mapValIdxInSchema, wfMuValClosed, Schema.ordered, Schema.tail] at hsc ⊢
      rw [hsl, hsc]
    · rfl
  | .table s, d | .row s, d => wfMuValClosedSchema_mapValIdx_eq f s d
  | .data _ args, d => wfMuValClosedVars_mapValIdx_eq f args d
  | .refine _ args _ u, d => by
    simp [mapValIdxInTy, wfMuValClosed, wfMuValClosedVars_mapValIdx_eq f args d, wfMuValClosed_mapValIdx_eq f u d]
  | .union a b, d => by
    simp [mapValIdxInTy, wfMuValClosed, wfMuValClosed_mapValIdx_eq f a d, wfMuValClosed_mapValIdx_eq f b d]

private theorem wfMuValClosedRowTail_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (tl : RowTail) (d : Nat), wfMuValClosedRowTail (mapValIdxInRowTail f d tl) = wfMuValClosedRowTail tl
  | .closed, _ | .rvar _, _ => rfl
  | .slush t, d => wfMuValClosed_mapValIdx_eq f t d

private theorem wfMuValClosedSchema_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (s : Schema) (d : Nat), wfMuValClosedSchema (mapValIdxInSchema f d s) = wfMuValClosedSchema s
  | .mk es tl _, d => by
    simp [mapValIdxInSchema, wfMuValClosedSchema, wfMuValClosedKeyFields_mapValIdx_eq f es d,
      wfMuValClosedRowTail_mapValIdx_eq f tl d]

private theorem wfMuValClosedKeyFields_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (es : List (ColKey × Ty)) (d : Nat),
      wfMuValClosedKeyFields (mapValIdxInKeyFields f d es) = wfMuValClosedKeyFields es
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInKeyFields, wfMuValClosedKeyFields, wfMuValClosed_mapValIdx_eq f t d,
      wfMuValClosedKeyFields_mapValIdx_eq f rest d]

private theorem wfMuValClosedList_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (ts : List Ty) (d : Nat), wfMuValClosedList (mapValIdxInTyList f d ts) = wfMuValClosedList ts
  | [], _ => rfl
  | t :: ts, d => by
    simp [mapValIdxInTyList, wfMuValClosedList, wfMuValClosed_mapValIdx_eq f t d,
      wfMuValClosedList_mapValIdx_eq f ts d]

private theorem wfMuValClosedFields_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (fs : List (PString × Ty)) (d : Nat),
      wfMuValClosedFields (mapValIdxInFields f d fs) = wfMuValClosedFields fs
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInFields, wfMuValClosedFields, wfMuValClosed_mapValIdx_eq f t d,
      wfMuValClosedFields_mapValIdx_eq f rest d]

private theorem wfMuValClosedVars_mapValIdx_eq (f : Nat → ValIndex → ValIndex) :
    ∀ (vs : List (Variance × Ty)) (d : Nat),
      wfMuValClosedVars (mapValIdxInVarList f d vs) = wfMuValClosedVars vs
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInVarList, wfMuValClosedVars, wfMuValClosed_mapValIdx_eq f t d,
      wfMuValClosedVars_mapValIdx_eq f rest d]
end

mutual
theorem valPredOfCoreTy_mapShiftVal (Δ : Adts) (R : Refines) (m : Nat) :
    ∀ (t : Ty) (d : Nat),
      wfRecDistinct t = true →
      wfMuValClosed t = true →
      valPredModTyEq
        (valPredOfCoreTy Δ R (mapValIdxInTy (fun _ => shiftValIdx m) d t))
        (renameValPredSpec (· + m) (valPredOfCoreTy Δ R t)) = true
  | .num, _, _, _ | .str, _, _, _ | .singStr _, _, _, _ | .bool, _, _, _ | .nothing, _, _, _
  | .top, _, _, _ | .bot, _, _, _ | .tvar _, _, _, _ | .arrow _ _, _, _, _ | .meth _ _, _, _, _
  | .forall_ _, _, _, _ | .forallKey _ _, _, _, _ | .forallRow _ _, _, _, _ | .mu _, _, _, _
  | .tuple _, _, _, _ | .table _, _, _, _ | .row _, _, _, _ | .ref _, _, _, _
  | .rawArray _, _, _, _ | .union _ _, _, _, _ => rfl
  | .data adtId args, d, hrec, hmu => by
    cases args with
    | nil => rfl
    | cons p rest =>
      rcases p with ⟨vr, elemTy⟩
      cases rest with
      | cons _ _ => rfl
      | nil =>
        simp only [wfRecDistinct, wfRecDistinctVars, Bool.and_true] at hrec
        simp only [wfMuValClosed, wfMuValClosedVars, Bool.and_true] at hmu
        dsimp only [mapValIdxInTy, mapValIdxInVarList, valPredOfCoreTy, valPredOfCoreTyVarArgs]
        cases isListLikeAdt Δ adtId
        · rfl
        · simp [renameValPredSpec, valPredModTyEq, valPredOfCoreTy_mapShiftVal Δ R m elemTy d hrec hmu]
  | .record fs, d, hrec, hmu => by
    simp only [wfRecDistinct, Bool.and_eq_true] at hrec
    simp only [wfMuValClosed] at hmu
    have hdf := valPredOfCoreTyDirectFields_mapShiftVal Δ R m fs d hrec.2 hmu
    have hlenRen : ∀ (xs : List (PString × ValPredSpec)),
        (renameValPredSpecFields (· + m) xs).length = xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
    have hlenDf : (valPredOfCoreTyDirectFields Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs)).length =
        (valPredOfCoreTyDirectFields Δ R fs).length :=
      (valPredFieldsModTyEq_length hdf).trans (hlenRen _)
    have hlenFs : (mapValIdxInFields (fun _ => shiftValIdx m) d fs).length = fs.length := by
      suffices ∀ xs, (mapValIdxInFields (fun _ => shiftValIdx m) d xs).length = xs.length from this fs
      intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
    have hempFs : (mapValIdxInFields (fun _ => shiftValIdx m) d fs).isEmpty = fs.isEmpty := by
      cases fs <;> rfl
    have hempDf : (valPredOfCoreTyDirectFields Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs)).isEmpty =
        (valPredOfCoreTyDirectFields Δ R fs).isEmpty := by
      cases h1 : valPredOfCoreTyDirectFields Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs) <;>
        cases h2 : valPredOfCoreTyDirectFields Δ R fs <;> simp [h1, h2] at hlenDf ⊢
    have hempSeeds : (valPredOfCoreTyAllFieldSeeds Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs)).isEmpty =
        (valPredOfCoreTyAllFieldSeeds Δ R fs).isEmpty := by
      have hs1 := valPredOfCoreTyAllFieldSeeds_len Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs)
      have hs2 := valPredOfCoreTyAllFieldSeeds_len Δ R fs
      cases h1 : valPredOfCoreTyAllFieldSeeds Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs) <;>
        cases h2 : valPredOfCoreTyAllFieldSeeds Δ R fs <;> simp [h1, h2, hlenFs] at hs1 hs2 ⊢
      all_goals omega
    dsimp only [mapValIdxInTy]
    simp only [hrec.1, ↓reduceIte]
    dsimp only [valPredOfCoreTy]
    rw [hempFs, hlenDf, hlenFs, hempDf, hempSeeds]
    split
    · rfl
    · split
      · exact hdf
      · split
        · split <;> rfl
        · exact hdf
  | .openRec (.mk es tl ord), d, hrec, hmu => by
    simp only [wfRecDistinct, wfRecDistinctSchema, Bool.and_eq_true] at hrec
    simp only [wfMuValClosed, wfMuValClosedSchema, Bool.and_eq_true] at hmu
    have hguard : (!(Schema.mk es tl ord).ordered && !isSlushTail (Schema.mk es tl ord).tail) = true :=
      (Bool.and_eq_true _ _).mpr hmu.1
    dsimp only [mapValIdxInTy]
    simp only [hguard, ↓reduceIte]
    cases tl with
    | slush _ | rvar _ => rfl
    | closed =>
      have hdf := valPredOfCoreTyDirectLitKeyFields_mapShiftVal Δ R m es d hrec.1 hmu.2.1
      have hlenRen : ∀ (xs : List (PString × ValPredSpec)),
          (renameValPredSpecFields (· + m) xs).length = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
      have hlenDf : (valPredOfCoreTyDirectLitKeyFields Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es)).length =
          (valPredOfCoreTyDirectLitKeyFields Δ R es).length :=
        (valPredFieldsModTyEq_length hdf).trans (hlenRen _)
      have hlenEs : (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es).length = es.length := by
        suffices ∀ xs, (mapValIdxInKeyFields (fun _ => shiftValIdx m) d xs).length = xs.length from this es
        intro xs; induction xs with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
      have hempEs : (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es).isEmpty = es.isEmpty := by
        cases es <;> rfl
      have hanyEq : ∀ (g : ColKey × Ty → Bool),
          (∀ ck t1 t2, g (ck, t1) = g (ck, t2)) →
          (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es).any g = es.any g := by
        intro g hg
        suffices ∀ xs, (mapValIdxInKeyFields (fun _ => shiftValIdx m) d xs).any g = xs.any g from this es
        intro xs
        induction xs with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨ck, t⟩
          dsimp only [mapValIdxInKeyFields, List.any]
          rw [hg ck _ t, ih]
      have hempDf : (valPredOfCoreTyDirectLitKeyFields Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es)).isEmpty =
          (valPredOfCoreTyDirectLitKeyFields Δ R es).isEmpty := by
        cases h1 : valPredOfCoreTyDirectLitKeyFields Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es) <;>
          cases h2 : valPredOfCoreTyDirectLitKeyFields Δ R es <;> simp [h1, h2] at hlenDf ⊢
      have hempSeeds : (valPredOfCoreTyAllKeyFieldSeeds Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es)).isEmpty =
          (valPredOfCoreTyAllKeyFieldSeeds Δ R es).isEmpty := by
        have hs1 := valPredOfCoreTyAllKeyFieldSeeds_len Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es)
        have hs2 := valPredOfCoreTyAllKeyFieldSeeds_len Δ R es
        cases h1 : valPredOfCoreTyAllKeyFieldSeeds Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es) <;>
          cases h2 : valPredOfCoreTyAllKeyFieldSeeds Δ R es <;> simp [h1, h2, hlenEs] at hs1 hs2 ⊢
        all_goals omega
      unfold mapValIdxInSchema mapValIdxInRowTail valPredOfCoreTy valPredOfCoreOpenRecSchema
      dsimp only
      rw [hempEs, hanyEq _ (fun ck _ _ => by cases ck <;> rfl), hempDf, hempSeeds]
      split
      · rfl
      · split
        · split <;> rfl
        · exact hdf
  | .refine _ _ vas u, d, hrec, hmu => by
    simp only [wfRecDistinct, Bool.and_eq_true] at hrec
    simp only [wfMuValClosed, Bool.and_eq_true] at hmu
    dsimp only [mapValIdxInTy, valPredOfCoreTy, renameValPredSpec]
    simp only [valPredModTyEq, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨valPredOfCoreTy_mapShiftVal Δ R m u d hrec.2 hmu.2, trivial⟩, ?_⟩
    rw [List.map_map, List.map_map]
    congr 1; funext vi
    cases vi with
    | «local» _ => rfl
    | global _ b => cases b <;> rfl
    | param _ _ | unres => rfl

theorem valPredOfCoreTyDirectFields_mapShiftVal (Δ : Adts) (R : Refines) (m : Nat) :
    ∀ (fs : List (PString × Ty)) (d : Nat),
      wfRecDistinctFields fs = true →
      wfMuValClosedFields fs = true →
      valPredFieldsModTyEq
        (valPredOfCoreTyDirectFields Δ R (mapValIdxInFields (fun _ => shiftValIdx m) d fs))
        (renameValPredSpecFields (· + m) (valPredOfCoreTyDirectFields Δ R fs)) = true
  | [], _, _, _ => rfl
  | (_, t) :: rest, d, hrec, hmu => by
    simp only [wfRecDistinctFields, Bool.and_eq_true] at hrec
    simp only [wfMuValClosedFields, Bool.and_eq_true] at hmu
    dsimp only [mapValIdxInFields, valPredOfCoreTyDirectFields]
    rw [nonMethFieldTy_mapValIdx _ t d]
    cases nonMethFieldTy t
    · exact valPredOfCoreTyDirectFields_mapShiftVal Δ R m rest d hrec.2 hmu.2
    · simp [renameValPredSpecFields, valPredFieldsModTyEq,
        valPredOfCoreTy_mapShiftVal Δ R m t d hrec.1 hmu.1,
        valPredOfCoreTyDirectFields_mapShiftVal Δ R m rest d hrec.2 hmu.2]

theorem valPredOfCoreTyDirectLitKeyFields_mapShiftVal (Δ : Adts) (R : Refines) (m : Nat) :
    ∀ (es : List (ColKey × Ty)) (d : Nat),
      wfRecDistinctKeyFields es = true →
      wfMuValClosedKeyFields es = true →
      valPredFieldsModTyEq
        (valPredOfCoreTyDirectLitKeyFields Δ R (mapValIdxInKeyFields (fun _ => shiftValIdx m) d es))
        (renameValPredSpecFields (· + m) (valPredOfCoreTyDirectLitKeyFields Δ R es)) = true
  | [], _, _, _ => rfl
  | (ck, t) :: rest, d, hrec, hmu => by
    simp only [wfRecDistinctKeyFields, Bool.and_eq_true] at hrec
    simp only [wfMuValClosedKeyFields, Bool.and_eq_true] at hmu
    cases ck with
    | kvar _ =>
      dsimp only [mapValIdxInKeyFields, valPredOfCoreTyDirectLitKeyFields]
      exact valPredOfCoreTyDirectLitKeyFields_mapShiftVal Δ R m rest d hrec.2 hmu.2
    | lit _ =>
      dsimp only [mapValIdxInKeyFields, valPredOfCoreTyDirectLitKeyFields]
      rw [nonMethFieldTy_mapValIdx _ t d]
      cases nonMethFieldTy t
      · exact valPredOfCoreTyDirectLitKeyFields_mapShiftVal Δ R m rest d hrec.2 hmu.2
      · simp [renameValPredSpecFields, valPredFieldsModTyEq,
          valPredOfCoreTy_mapShiftVal Δ R m t d hrec.1 hmu.1,
          valPredOfCoreTyDirectLitKeyFields_mapShiftVal Δ R m rest d hrec.2 hmu.2]
end

mutual
private theorem renameValPredSpec_id_of (ρ : Nat → Nat) (hρ : ∀ i, ρ i = i) :
    ∀ (p : ValPredSpec), renameValPredSpec ρ p = p
  | .anyVal | .num | .str | .bool | .nothing => rfl
  | .list a t ep => congrArg (ValPredSpec.list a t) (renameValPredSpec_id_of ρ hρ ep)
  | .adtOther a t ps => congrArg (ValPredSpec.adtOther a t) (renameValPredSpecList_id_of ρ hρ ps)
  | .record fs => congrArg ValPredSpec.record (renameValPredSpecFields_id_of ρ hρ fs)
  | .recordSeedOnly ps => congrArg ValPredSpec.recordSeedOnly (renameValPredSpecList_id_of ρ hρ ps)
  | .refine b pr ts vas => by
    dsimp only [renameValPredSpec]
    rw [renameValPredSpec_id_of ρ hρ b]
    congr 1
    induction vas with
    | nil => rfl
    | cons va rest ih =>
      cases va with
      | localBvar i => dsimp only [List.map]; rw [hρ i, ih]
      | globalDef _ | unresolvable => dsimp only [List.map]; rw [ih]

private theorem renameValPredSpecList_id_of (ρ : Nat → Nat) (hρ : ∀ i, ρ i = i) :
    ∀ (ps : List ValPredSpec), renameValPredSpecList ρ ps = ps
  | [] => rfl
  | p :: rest => by
    dsimp only [renameValPredSpecList]
    rw [renameValPredSpec_id_of ρ hρ p, renameValPredSpecList_id_of ρ hρ rest]

private theorem renameValPredSpecFields_id_of (ρ : Nat → Nat) (hρ : ∀ i, ρ i = i) :
    ∀ (fs : List (PString × ValPredSpec)), renameValPredSpecFields ρ fs = fs
  | [] => rfl
  | (k, p) :: rest => by
    dsimp only [renameValPredSpecFields]
    rw [renameValPredSpec_id_of ρ hρ p, renameValPredSpecFields_id_of ρ hρ rest]
end

theorem valPredOfCoreTy_shiftValTy (Δ : Adts) (R : Refines) (m : Nat) (t : Ty)
    (hrec : wfRecDistinct t = true) (hmu : wfMuValClosed t = true) :
    valPredModTyEq (valPredOfCoreTy Δ R (shiftValTy m t))
      (renameValPredSpec (· + m) (valPredOfCoreTy Δ R t)) = true := by
  unfold shiftValTy
  by_cases hm0 : m == 0
  · have hm : m = 0 := LawfulBEq.eq_of_beq hm0
    subst hm
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [renameValPredSpec_id_of (· + 0) Nat.add_zero]
    exact valPredModTyEq_refl _
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    exact valPredOfCoreTy_mapShiftVal Δ R m t 0 hrec hmu

private theorem isListLikeAdt_variance_cov_or_inv
    {Δ : Adts} {adtId : Nat} {vr : Variance} {elemTy : Ty}
    (hwfΔ : WfAdts Δ)
    (hsem : WfSemTy Δ [] (.data adtId [(vr, elemTy)]) = true)
    (hll : isListLikeAdt Δ adtId = true) :
    (vr == .cov || vr == .inv) = true := by
  unfold isListLikeAdt at hll
  cases hadt : Δ[adtId]? with
  | none => rw [hadt] at hll; cases hll
  | some adt =>
    rw [hadt] at hll
    dsimp only at hll
    by_cases hlen : adt.variances.length != 1
    · simp [hlen] at hll
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hll
      cases hvs : adt.variants with
      | nil => rw [hvs] at hll; cases hll
      | cons v0 vs1 =>
        cases vs1 with
        | nil => rw [hvs] at hll; cases hll
        | cons v1 vs2 =>
          cases vs2 with
          | cons _ _ => rw [hvs] at hll; cases hll
          | nil =>
            rw [hvs] at hll
            dsimp only at hll
            cases hf0 : v0.fields <;> rw [hf0] at hll <;> try (cases hll; done)
            cases hf1 : v1.fields with
            | nil => rw [hf1] at hll; cases hll
            | cons f0 fs1 =>
              rcases f0 with ⟨nm0, t0⟩
              cases t0 <;> rw [hf1] at hll <;> try (cases hll; done)
              rename_i tvIdx
              cases tvIdx <;> try (cases hll; done)
              cases fs1 with
              | nil => cases hll
              | cons f1 fs2 =>
                rcases f1 with ⟨_, t1⟩
                cases t1 <;> try (cases hll; done)
                rename_i aid dargs
                cases dargs with
                | nil => cases hll
                | cons da1 daRest =>
                  rcases da1 with ⟨_, dt1⟩
                  cases dt1 <;> try (cases hll; done)
                  rename_i dtv
                  cases dtv <;> try (cases hll; done)
                  cases daRest <;> try (cases hll; done)
                  cases fs2 <;> try (cases hll; done)
                  have hda : wfDataArities Δ (.data adtId [(vr, elemTy)]) = true := by
                    simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hsem
                    exact hsem.1.1.1.1
                  simp only [wfDataArities, hadt, List.map, Bool.and_eq_true, beq_iff_eq] at hda
                  have hvarsEq : adt.variances = [vr] := hda.1.symm
                  unfold WfAdts checkWfAdts at hwfΔ
                  have hadtWf : checkAdtWf Δ adt = true :=
                    List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)
                  simp only [checkAdtWf, hvs, List.all_cons, Bool.and_eq_true] at hadtWf
                  have hv1Wf : checkVariantWf Δ adt.variances v1 = true := hadtWf.1.2.2.1
                  simp only [checkVariantWf, hf1, hvarsEq, List.all_cons, Bool.and_eq_true] at hv1Wf
                  have hcf : checkFieldVariances [vr] (.tvar 0) = true := hv1Wf.2.1.2
                  simp only [checkFieldVariances, List.length_singleton, List.range_one,
                    List.all_cons, List.all_nil, Bool.and_true, List.getElem?_cons_zero] at hcf
                  cases vr <;> simp [checkVariance] at hcf ⊢

private theorem valList_pure_wf {adtId : Nat} {v : DynExpr}
    (h : ValList adtId (fun u => isDynVal u = true ∧ (∀ d, rtDynStoreFree d u = true) ∧ noDynCodeRefs u = true) v) :
    isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
  induction h with
  | empty _ => exact ⟨rfl, fun _ => rfl, rfl⟩
  | link _ hhd _ iht =>
    exact ⟨by simp [isDynVal, isDynValList, hhd.1, iht.1],
      fun d => by simp [rtDynStoreFree, dynExprStoreFreeParam, dynExprListStoreFreeParam, hhd.2.1 d, iht.2.1 d],
      by simp [noDynCodeRefs, noDynCodeRefsList, hhd.2.2, iht.2.2]⟩

theorem pureBase_wf {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ) :
    ∀ (t : Ty) {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
      {γ1 : List DynExpr} {w : World k} {v1 v2 : DynExpr},
      isPureValPredSpec (valPredOfCoreTy Δ R t) = true →
      WfSemTy Δ [] t = true →
      interpSlice Δ R k ρT ρK ρR γ1 [] t w v1 v2 →
      isDynVal v1 = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v1 = true) ∧ noDynCodeRefs v1 = true
  | .num, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_num] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
  | .str, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_str] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
  | .singStr _, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_singStr] at h; rcases h with ⟨rfl, _⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
  | .bool, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_bool] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
  | .nothing, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_nothing] at h; rcases h with ⟨rfl, _⟩; exact ⟨rfl, fun _ => rfl, rfl⟩
  | .top, _, _, _, _, _, _, _, _, hp, _, _
  | .bot, _, _, _, _, _, _, _, _, hp, _, _
  | .tvar _, _, _, _, _, _, _, _, _, hp, _, _
  | .arrow _ _, _, _, _, _, _, _, _, _, hp, _, _
  | .meth _ _, _, _, _, _, _, _, _, _, hp, _, _
  | .forall_ _, _, _, _, _, _, _, _, _, hp, _, _
  | .forallKey _ _, _, _, _, _, _, _, _, _, hp, _, _
  | .forallRow _ _, _, _, _, _, _, _, _, _, hp, _, _
  | .mu _, _, _, _, _, _, _, _, _, hp, _, _
  | .tuple _, _, _, _, _, _, _, _, _, hp, _, _
  | .table _, _, _, _, _, _, _, _, _, hp, _, _
  | .row _, _, _, _, _, _, _, _, _, hp, _, _
  | .ref _, _, _, _, _, _, _, _, _, hp, _, _
  | .rawArray _, _, _, _, _, _, _, _, _, hp, _, _
  | .union _ _, _, _, _, _, _, _, _, _, hp, _, _ => by cases hp
  | .record fs, _, _, _, _, _, _, _, _, hp, _, _ => by
    dsimp only [valPredOfCoreTy] at hp
    split at hp
    · cases hp
    · split at hp
      · cases hp
      · split at hp
        · split at hp <;> cases hp
        · cases hp
  | .openRec (.mk es tl ord), _, _, _, _, _, _, _, _, hp, _, _ => by
    dsimp only [valPredOfCoreTy, valPredOfCoreOpenRecSchema] at hp
    cases tl with
    | slush _ | rvar _ => cases hp
    | closed =>
      dsimp only at hp
      split at hp
      · cases hp
      · split at hp
        · split at hp <;> cases hp
        · cases hp
  | .refine _ _ _ u, _, _, _, _, _, _, _, _, hp, hsem, h => by
    dsimp only [valPredOfCoreTy, isPureValPredSpec] at hp
    have hsemU : WfSemTy Δ [] u = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
        wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsem
      simp [WfSemTy, WfSemPreTy, WfExtraTy, hsem]
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_refine] at h
    exact pureBase_wf hwfΔ u hp hsemU h.1
  | .data adtId args, _, _, _, _, _, _, _, _, hp, hsem, h => by
    cases args with
    | nil => cases hp
    | cons p rest =>
      rcases p with ⟨vr, elemTy⟩
      cases rest with
      | cons _ _ => cases hp
      | nil =>
        dsimp only [valPredOfCoreTy, valPredOfCoreTyVarArgs] at hp
        by_cases hll : isListLikeAdt Δ adtId = true
        · simp only [hll, ↓reduceIte, isPureValPredSpec] at hp
          have hcov := isListLikeAdt_variance_cov_or_inv hwfΔ hsem hll
          have hsemE : WfSemTy Δ [] elemTy = true := by
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesVars,
              wfMuClosed, wfMuClosedVars, wfRecDistinct, wfRecDistinctVars,
              wfArrowParams, wfArrowParamsVars, wfMuValClosed, wfMuValClosedVars,
              Bool.and_eq_true] at hsem
            simp [WfSemTy, WfSemPreTy, WfExtraTy, hsem]
          dsimp only [interpSlice, interpFam] at h
          rw [rawInterp_data] at h
          obtain ⟨pairs, hpairs, hall⟩ := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 ⟨hll, hcov⟩
          exact valList_pure_wf (extractDynListPairs_to_valList hpairs (fun pr hpr =>
            pureBase_wf hwfΔ elemTy hp hsemE (hall pr hpr)))
        · simp [hll, isPureValPredSpec] at hp

private theorem nonMethFieldTy_not_methVal {Δ : Adts} {R : Refines} :
    ∀ (t : Ty) {k : Nat} {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {fv1 fv2 : DynExpr},
      nonMethFieldTy t = true →
      rawInterp Δ R k ρT ρK ρR γ1 α1 t w fv1 fv2 →
      (match fv1 with | .methVal _ => false | _ => true) = true
  | .top, _, _, _, _, _, _, _, _, _, hnm, _
  | .tvar _, _, _, _, _, _, _, _, _, _, hnm, _
  | .arrow _ _, _, _, _, _, _, _, _, _, _, hnm, _
  | .meth _ _, _, _, _, _, _, _, _, _, _, hnm, _
  | .forall_ _, _, _, _, _, _, _, _, _, _, hnm, _
  | .forallKey _ _, _, _, _, _, _, _, _, _, _, hnm, _
  | .forallRow _ _, _, _, _, _, _, _, _, _, _, hnm, _ => by simp [nonMethFieldTy] at hnm
  | .bot, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_bot] at h; exact False.elim h
  | .num, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_num] at h; rcases h with ⟨_, rfl, _⟩; rfl
  | .str, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_str] at h; rcases h with ⟨_, rfl, _⟩; rfl
  | .singStr _, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_singStr] at h; rcases h with ⟨rfl, _⟩; rfl
  | .bool, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_bool] at h; rcases h with ⟨_, rfl, _⟩; rfl
  | .nothing, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_nothing] at h; rcases h with ⟨rfl, _⟩; rfl
  | .tuple _, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_tuple] at h; rcases h.2 with ⟨_, _, _, _, rfl, _⟩; rfl
  | .record _, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_record] at h; rcases h.2 with ⟨_, _, _, _, rfl, _⟩; rfl
  | .openRec (.mk _ _ _), _, _, _, _, _, _, _, _, _, _, h => by
    rw [rawInterp_openRec_iff] at h; rcases h.2 with ⟨_, _, _, _, rfl, _⟩; rfl
  | .row (.mk _ _ _), _, _, _, _, _, _, _, _, _, _, h => by
    rw [rawInterp_row] at h; rcases h.2 with ⟨_, _, _, _, rfl, _⟩; rfl
  | .table (.mk _ _ _), _, _, _, _, _, _, _, _, _, _, h => by
    rw [rawInterp_table] at h; rcases h.2 with ⟨_, _, _, _, _, rfl, _⟩; rfl
  | .ref _, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_ref] at h; rcases h with ⟨_, _, rfl, _⟩; rfl
  | .rawArray _, _, _, _, _, _, _, _, _, _, _, h => by rw [rawInterp_rawArray] at h; rcases h with ⟨_, _, rfl, _⟩; rfl
  | .data _ _, _, _, _, _, _, _, _, _, _, _, h => by
    rw [rawInterp_data] at h; rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩; rfl
  | .mu body, _, _, _, _, _, _, _, _, _, hnm, h => by
    simp only [nonMethFieldTy] at hnm
    exact nonMethFieldTy_not_methVal body hnm (rawInterp_mu_unfold_iff.mp h).2
  | .refine _ _ _ u, _, _, _, _, _, _, _, _, _, hnm, h => by
    simp only [nonMethFieldTy] at hnm
    rw [rawInterp_refine] at h
    exact nonMethFieldTy_not_methVal u hnm h.1
  | .union a b, _, _, _, _, _, _, _, _, _, hnm, h => by
    simp only [nonMethFieldTy, Bool.and_eq_true] at hnm
    rw [rawInterp_union] at h
    rcases h with ha | hb
    · exact nonMethFieldTy_not_methVal a hnm.1 ha
    · exact nonMethFieldTy_not_methVal b hnm.2 hb

private theorem interpSlice_isDynVal_left {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {t : Ty} {w : World k} {v1 v2 : DynExpr}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (h : interpSlice Δ R k ρT ρK ρR γ1 [] t w v1 v2) :
    isDynVal v1 = true := by
  have hsh := rawInterp_shape t (fun i wk u1 u2 hu => by
    by_cases hi : i < ρT.length
    · have hget : (ρT.map SemTypeFam.rel).getD i botRawFam = (ρT[i]'hi).rel := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rw [hget] at hu
      have htop := hT (ρT[i]'hi) (List.getElem_mem hi) k (Nat.le_refl k) wk u1 u2 hu
      dsimp only [topSlice, topFam] at htop
      rw [rawInterp.eq_def] at htop
      exact htop.1
    · have hget : (ρT.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
        have hnone : (ρT.map SemTypeFam.rel)[i]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [List.getD, hnone]
      rw [hget] at hu
      exact False.elim hu) h
  exact hsh.isDynVal_left

private theorem lookupField_of_distinct :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      distinctStrings (fs.map Prod.fst) = true →
      (k, t) ∈ fs →
      lookupField fs k = some t
  | [], _, _, _, hm => by cases hm
  | (k0, t0) :: rest, k, t, hdist, hm => by
    simp only [List.map_cons, distinctStrings, List.contains_eq_mem, Bool.and_eq_true,
      Bool.not_eq_true'] at hdist
    rcases List.mem_cons.mp hm with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [lookupField]
    · have hne : (k0 == k) = false := by
        by_cases hk : (k0 == k) = true
        · have heqK : k0 = k := LawfulBEq.eq_of_beq hk
          subst heqK
          have hmemK : k0 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k0, t), hmem, rfl⟩
          rw [decide_eq_true hmemK] at hdist
          cases hdist.1
        · exact Bool.eq_false_iff.mpr hk
      simp only [lookupField, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupField_of_distinct hdist.2 hmem

private theorem lookupKeyFieldSyntax_of_lit_pairwiseApart (ρK : List PString) {ΓK : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)} {nm : PString} {t : Ty},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      (∀ p ∈ es, ∀ i, p.1 ≠ .kvar i) →
      (ColKey.lit nm, t) ∈ es →
      lookupKeyFieldSyntax ρK es nm = some t
  | [], _, _, _, _, hm => by cases hm
  | (ck0, t0) :: rest, nm, t, hap, hnokv, hm => by
    cases ck0 with
    | kvar idx => exact False.elim (hnokv (.kvar idx, t0) List.mem_cons_self idx rfl)
    | lit nm0 =>
      simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hap
      rcases List.mem_cons.mp hm with heq | hmem
      · rcases Prod.mk.inj heq with ⟨hck, rfl⟩
        rcases ColKey.lit.inj hck with rfl
        simp [lookupKeyFieldSyntax, evalColKey]
      · have hne : (nm0 == nm) = false := by
          have hmemK : ColKey.lit nm ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(.lit nm, t), hmem, rfl⟩
          have hka := hap.1 (.lit nm) hmemK
          dsimp only [KeyApart, bne] at hka
          cases hbeq : nm0 == nm
          · rfl
          · rw [hbeq] at hka; cases hka
        simp only [lookupKeyFieldSyntax, evalColKey, hne, Bool.false_eq_true, ↓reduceIte]
        exact lookupKeyFieldSyntax_of_lit_pairwiseApart ρK hap.2
          (fun p hp => hnokv p (List.mem_cons_of_mem _ hp)) hmem

private theorem PureRed.congr_app_args_step {Δ : Adts} {D : DynDefs}
    {fn : DynExpr} (hfn : isDynVal fn = true) :
    ∀ (pre : List DynExpr),
      isDynValList pre = true →
      ∀ {canArgs rtArgs : List DynExpr} (sfx : List DynExpr) (a : Nat),
        isDynValList rtArgs = true →
        List.Forall₂ (fun c r => c = r ∨ ∃ idx, c = .gvar idx ∧ D[idx]? = some r) canArgs rtArgs →
        PureRed Δ D a (.app fn (pre ++ canArgs ++ sfx)) a (.app fn (pre ++ rtArgs ++ sfx))
  | _, _, [], [], _, a, _, .nil => .refl a _
  | pre, hpre, c :: cs, r :: rs, sfx, a, hrt, .cons hcr hrest => by
    simp only [isDynValList, Bool.and_eq_true] at hrt
    have hpre' : isDynValList (pre ++ [r]) = true := by
      clear hcr hrest
      induction pre with
      | nil => simp [isDynValList, hrt.1]
      | cons p ps ih =>
        simp only [isDynValList, Bool.and_eq_true] at hpre
        simp [isDynValList, hpre.1, ih hpre.2]
    have htail := @PureRed.congr_app_args_step Δ D fn hfn (pre ++ [r]) hpre' cs rs sfx a hrt.2 hrest
    simp only [List.append_assoc, List.cons_append] at htail ⊢
    rcases hcr with rfl | ⟨idx, rfl, hd⟩
    · exact htail
    · refine PureRed.head rfl (fun σ => ?_) htail
      have harg : dynStepArgList Δ D σ a (pre ++ (.gvar idx :: (cs ++ sfx))) =
          .stepped σ a pre r (cs ++ sfx) := by
        clear htail hrest hpre'
        induction pre with
        | nil => simp [dynStepArgList, isDynVal, dynStepFn, hd]
        | cons p ps ih =>
          simp only [isDynValList, Bool.and_eq_true] at hpre
          simp [dynStepArgList, hpre.1, ih hpre.2]
      simp [dynStepFn, hfn, harg]

private theorem resolveRefine_vs_fullValPred
    {Δ : Adts} {D_rt canonDefs : DynDefs}
    (hB : PureDefsBridge Δ D_rt.length D_rt canonDefs (maxDynStoreFreePred canonDefs))
    (hDefsVal : ∀ (i : Nat) d1, D_rt[i]? = some d1 → isDynVal d1 = true)
    {env : List VcBinderEntry} {γ1 : List DynExpr}
    (hPureSlot : ∀ (idx : Nat) ent u1, env[idx]? = some ent → γ1[idx]? = some u1 → isPureVcBinder ent = true →
      isDynVal u1 = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d u1 = true) ∧ noDynCodeRefs u1 = true) :
    let L := D_rt.length
    let dMax := maxDynStoreFreePred canonDefs
    ∀ (valArgs : List ValIndex) {rtArgs canArgs : List DynExpr},
      (∀ defIdx,
        ValPredArg.globalDef defIdx ∈
          valArgs.map (fun
            | .local idx => .localBvar idx
            | .global defIdx false => .globalDef defIdx
            | _ => .unresolvable) →
        AnyDynStoreFreeDef canonDefs defIdx) →
      resolveRefineValArgs D_rt γ1 [] valArgs = some rtArgs →
      resolveFullValPredArgs env γ1
        (valArgs.map (fun
          | .local idx => .localBvar idx
          | .global defIdx false => .globalDef defIdx
          | _ => .unresolvable)) = some canArgs →
      isDynValList rtArgs = true ∧
      dynExprListStoreFreeParam true (defPureBelow L dMax) rtArgs = true ∧
      dynExprListStoreFreeParam true dMax canArgs = true ∧
      dynGvarsBelowList L canArgs = true ∧
      List.Forall₂ (fun c r => c = r ∨ ∃ idx, c = .gvar idx ∧ D_rt[idx]? = some r) canArgs rtArgs := by
  intro L dMax valArgs
  induction valArgs with
  | nil =>
    intro rtArgs canArgs _ hrt hcan
    rcases Option.some.inj hrt with rfl
    rcases Option.some.inj hcan with rfl
    exact ⟨rfl, rfl, rfl, rfl, .nil⟩
  | cons va rest ih =>
    intro rtArgs canArgs hGlob hrt hcan
    cases va with
    | param _ _ => simp [resolveFullValPredArgs] at hcan
    | unres => simp [resolveFullValPredArgs] at hcan
    | global _ isRef =>
      cases isRef with
      | true => simp [resolveFullValPredArgs] at hcan
      | false =>
        rename_i defIdx
        dsimp only [resolveRefineValArgs, resolveRefineValIndex] at hrt
        dsimp only [List.map, resolveFullValPredArgs] at hcan
        cases hd1 : D_rt[defIdx]? with
        | none => rw [hd1] at hrt; cases hrt
        | some d1 =>
          rw [hd1] at hrt
          cases hrtTl : resolveRefineValArgs D_rt γ1 [] rest with
          | none => rw [hrtTl] at hrt; cases hrt
          | some rtTail =>
            rw [hrtTl] at hrt
            rcases Option.some.inj hrt with rfl
            cases hcanTl : resolveFullValPredArgs env γ1 _ with
            | none => rw [hcanTl] at hcan; cases hcan
            | some canTail =>
              rw [hcanTl] at hcan
              rcases Option.some.inj hcan with rfl
              obtain ⟨hValTl, hSfRtTl, hSfCanTl, hGvCanTl, hRelTl⟩ :=
                ih (fun d hm => hGlob d (List.mem_cons_of_mem _ hm)) hrtTl hcanTl
              have hlt : defIdx < L := (List.getElem?_eq_some_iff.mp hd1).1
              have hDefMax : dMax defIdx = true :=
                (maxDynStoreFreePred_iff canonDefs defIdx).mpr (hGlob defIdx List.mem_cons_self)
              have hDefBelow : defPureBelow L dMax defIdx = true := by
                simp [defPureBelow, hlt, hDefMax]
              obtain ⟨body1, hd1', hSfD1⟩ := hB.defsRtPure defIdx hDefBelow
              rw [hd1] at hd1'; rcases Option.some.inj hd1' with rfl
              exact ⟨by simp [isDynValList, hDefsVal defIdx d1 hd1, hValTl],
                by simp [dynExprListStoreFreeParam,
                    dynExprStoreFreeGiven_implies_param true (defPureBelow L dMax) hSfD1, hSfRtTl],
                by simp [dynExprListStoreFreeParam, dynExprStoreFreeParam, hDefMax, hSfCanTl],
                by simp [dynGvarsBelowList, dynGvarsBelow, hlt, hGvCanTl],
                .cons (Or.inr ⟨defIdx, rfl, hd1⟩) hRelTl⟩
    | «local» idx =>
      dsimp only [resolveRefineValArgs, resolveRefineValIndex] at hrt
      dsimp only [List.map, resolveFullValPredArgs] at hcan
      cases hb : env[idx]? with
      | none => rw [hb] at hcan; cases hcan
      | some ent =>
        cases hv : γ1[idx]? with
        | none => rw [hv] at hrt; cases hrt
        | some u =>
          rw [hv] at hrt
          rw [hb, hv] at hcan
          cases hrtTl : resolveRefineValArgs D_rt γ1 [] rest with
          | none => rw [hrtTl] at hrt; cases hrt
          | some rtTail =>
            rw [hrtTl] at hrt
            rcases Option.some.inj hrt with rfl
            by_cases hnp : (!isPureVcBinder ent) = true
            · simp [hnp] at hcan
            · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hcan
              have hpure : isPureVcBinder ent = true := by
                revert hnp; cases isPureVcBinder ent <;> simp
              cases hcanTl : resolveFullValPredArgs env γ1 _ with
              | none => rw [hcanTl] at hcan; cases hcan
              | some canTail =>
                rw [hcanTl] at hcan
                rcases Option.some.inj hcan with rfl
                obtain ⟨hValTl, hSfRtTl, hSfCanTl, hGvCanTl, hRelTl⟩ :=
                  ih (fun d hm => hGlob d (List.mem_cons_of_mem _ hm)) hrtTl hcanTl
                obtain ⟨huVal, huSf, huNr⟩ := hPureSlot idx ent u hb hv hpure
                exact ⟨by simp [isDynValList, huVal, hValTl],
                  by simp [dynExprListStoreFreeParam, huSf (defPureBelow L dMax), hSfRtTl],
                  by simp [dynExprListStoreFreeParam, huSf dMax, hSfCanTl],
                  by simp [dynGvarsBelowList, noDynCodeRefs_implies_dynGvarsBelow L u huNr, hGvCanTl],
                  .cons (Or.inl rfl) hRelTl⟩

private theorem sizeOf_mem_fields_lt {k : PString} {t : Ty} :
    ∀ {fs : List (PString × Ty)}, (k, t) ∈ fs → sizeOf t < sizeOf fs
  | [], h => nomatch h
  | (_, _) :: rest, h => by
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; omega
    · have ih := sizeOf_mem_fields_lt htl; simp; omega

private theorem sizeOf_lt_record_of_mem {fs : List (PString × Ty)} {k : PString} {t : Ty}
    (h : (k, t) ∈ fs) : sizeOf t < sizeOf (Ty.record fs) := by
  have h0 := sizeOf_mem_fields_lt h; simp; omega

private theorem sizeOf_mem_keyFields_lt {k : ColKey} {t : Ty} :
    ∀ {es : List (ColKey × Ty)}, (k, t) ∈ es → sizeOf t < sizeOf es
  | [], h => nomatch h
  | (_, _) :: rest, h => by
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; omega
    · have ih := sizeOf_mem_keyFields_lt htl; simp; omega

private theorem sizeOf_lt_openRec_of_mem {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    {k : ColKey} {t : Ty} (h : (k, t) ∈ es) : sizeOf t < sizeOf (Ty.openRec (.mk es tl ord)) := by
  have h0 := sizeOf_mem_keyFields_lt h; simp; omega

private theorem dynExprListStoreFreeParam_append_true {allow : Bool} {d : Nat → Bool}
    {xs ys : List DynExpr}
    (hx : dynExprListStoreFreeParam allow d xs = true)
    (hy : dynExprListStoreFreeParam allow d ys = true) :
    dynExprListStoreFreeParam allow d (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hx
    simp [dynExprListStoreFreeParam, hx.1, ih hx.2]

theorem interpSlice_to_fullValPredHolds
    {Δ : Adts} {R : Refines} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hB : PureDefsBridge Δ (wBase w).defs1.length (wBase w).defs1 canonDefs (maxDynStoreFreePred canonDefs))
    (hDefsVal : ∀ (i : Nat) d1, (wBase w).defs1[i]? = some d1 → isDynVal d1 = true)
    {env : List VcBinderEntry}
    (hPureSlot : ∀ (idx : Nat) ent u1, env[idx]? = some ent → γ1[idx]? = some u1 → isPureVcBinder ent = true →
      isDynVal u1 = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d u1 = true) ∧ noDynCodeRefs u1 = true) :
    ∀ {ΓK ΓR : List (List ColKey)} (t : Ty) {v1 v2 : DynExpr},
      SepTy ΓK ΓR t = true →
      WfSemTy Δ [] t = true →
      interpSlice Δ R k ρT ρK ρR γ1 [] t w v1 v2 →
      FullValPredHolds Δ canonDefs env γ1 (valPredOfCoreTy Δ R t) v1
  | _, _, .num, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_num] at h; rcases h with ⟨n, rfl, _⟩; exact .mk n
  | _, _, .str, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_str] at h; rcases h with ⟨s, rfl, _⟩; exact .mk s
  | _, _, .singStr _, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_singStr] at h; rcases h with ⟨rfl, _⟩; exact .mk _
  | _, _, .bool, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_bool] at h; rcases h with ⟨b, rfl, _⟩; exact .mk b
  | _, _, .nothing, _, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_nothing] at h; rcases h with ⟨rfl, _⟩; exact .mk
  | _, _, .top, _, _, _, _, h
  | _, _, .bot, _, _, _, _, h
  | _, _, .tvar _, _, _, _, _, h
  | _, _, .arrow _ _, _, _, _, _, h
  | _, _, .meth _ _, _, _, _, _, h
  | _, _, .forall_ _, _, _, _, _, h
  | _, _, .forallKey _ _, _, _, _, _, h
  | _, _, .forallRow _ _, _, _, _, _, h
  | _, _, .mu _, _, _, _, _, h
  | _, _, .tuple _, _, _, _, _, h
  | _, _, .table _, _, _, _, _, h
  | _, _, .row _, _, _, _, _, h
  | _, _, .ref _, _, _, _, _, h
  | _, _, .rawArray _, _, _, _, _, h
  | _, _, .union _ _, _, _, _, _, h =>
    interpSlice_isDynVal_left hT h
  | ΓK, ΓR, .data adtId args, v1, v2, hsep, hsem, h => by
    have hv1 := interpSlice_isDynVal_left hT h
    cases args with
    | nil => exact hv1
    | cons p rest =>
      rcases hpeq : p with ⟨vr, elemTy⟩
      rw [hpeq] at hsep hsem h
      cases rest with
      | cons _ _ => exact hv1
      | nil =>
        dsimp only [valPredOfCoreTy, valPredOfCoreTyVarArgs]
        by_cases hll : isListLikeAdt Δ adtId = true
        · simp only [hll, ↓reduceIte, FullValPredHolds]
          have hcov := isListLikeAdt_variance_cov_or_inv hwfΔ hsem hll
          have hsepE : SepTy ΓK ΓR elemTy = true := by
            simp only [SepTy, SepTyVars, Bool.and_eq_true] at hsep; exact hsep.1
          have hsemE : WfSemTy Δ [] elemTy = true := by
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesVars,
              wfMuClosed, wfMuClosedVars, wfRecDistinct, wfRecDistinctVars,
              wfArrowParams, wfArrowParamsVars, wfMuValClosed, wfMuValClosedVars,
              Bool.and_eq_true] at hsem
            simp [WfSemTy, WfSemPreTy, WfExtraTy, hsem]
          dsimp only [interpSlice, interpFam] at h
          rw [rawInterp_data] at h
          obtain ⟨pairs, hpairs, hall⟩ :=
            h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
              ⟨hll, hcov⟩
          have hwf_lt : sizeOf elemTy < sizeOf (Ty.data adtId [(vr, elemTy)]) := by simp; omega
          exact extractDynListPairs_to_valList hpairs (fun pr hpr =>
            interpSlice_to_fullValPredHolds hwfΔ hT hB hDefsVal hPureSlot elemTy hsepE hsemE (hall pr hpr))
        · simp only [hll, Bool.false_eq_true, ↓reduceIte, FullValPredHolds]; exact hv1
  | ΓK, ΓR, .record fs, v1, v2, hsep, hsem, h => by
    have hv1 := interpSlice_isDynVal_left hT h
    have hdist : distinctStrings (fs.map Prod.fst) = true := by
      simp only [WfSemTy, WfSemPreTy, wfRecDistinct, Bool.and_eq_true] at hsem
      exact hsem.1.1.2.1
    have hsemFs : WfSemFields Δ [] fs = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
        wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsem
      simp [WfSemFields, WfSemPreFields, WfExtraFields, hsem]
    have hsepFs : SepTyFields ΓK ΓR fs = true := hsep
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_record] at h
    rcases h with ⟨hsh, id1, _, vfs1, _, rfl, _, _, _, _, hlkAll⟩
    have hvfs1 : isDynValFields vfs1 = true := by
      have hv := hsh.isDynVal_left; simp [isDynVal] at hv; exact hv
    have hdfAll : ∀ (nm : PString) (fp : ValPredSpec),
        (nm, fp) ∈ valPredOfCoreTyDirectFields Δ R fs →
        HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1) := by
      have hmemDf : ∀ (sub : List (PString × Ty)),
          SepTyFields ΓK ΓR sub = true →
          WfSemFields Δ [] sub = true →
          (∀ p ∈ sub, p ∈ fs) →
          ∀ nm fp, (nm, fp) ∈ valPredOfCoreTyDirectFields Δ R sub →
            HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1) := by
        intro sub
        induction sub with
        | nil => intro _ _ _ _ _ hm; cases hm
        | cons kv rest ih =>
          rcases kv with ⟨k0, ft0⟩
          intro hsSub hsemSub hsub nm fp hm
          simp only [SepTyFields, Bool.and_eq_true] at hsSub
          rw [wfSemFields_cons] at hsemSub
          simp only [Bool.and_eq_true] at hsemSub
          dsimp only [valPredOfCoreTyDirectFields] at hm
          by_cases hnm0 : nonMethFieldTy ft0 = true
          · simp only [hnm0, ↓reduceIte] at hm
            rcases List.mem_cons.mp hm with heq | htl
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hlk := lookupField_of_distinct hdist (hsub (nm, ft0) List.mem_cons_self)
              obtain ⟨fv1, fv2, hfv1, _, hrelFv⟩ := hlkAll nm ft0 hlk
              have hwf_lt : sizeOf ft0 < sizeOf (Ty.record fs) :=
                sizeOf_lt_record_of_mem (hsub (nm, ft0) List.mem_cons_self)
              exact ⟨hv1, id1, vfs1, fv1, rfl, hvfs1, hfv1,
                nonMethFieldTy_not_methVal ft0 hnm0 hrelFv,
                interpSlice_to_fullValPredHolds hwfΔ hT hB hDefsVal hPureSlot ft0 hsSub.1 hsemSub.1 hrelFv⟩
            · exact ih hsSub.2 hsemSub.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) nm fp htl
          · simp only [hnm0, Bool.false_eq_true, ↓reduceIte] at hm
            exact ih hsSub.2 hsemSub.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) nm fp hm
      exact hmemDf fs hsepFs hsemFs (fun _ hp => hp)
    have hRecFields : ∀ (dfs : List (PString × ValPredSpec)),
        (∀ nm fp, (nm, fp) ∈ dfs →
          HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1)) →
        FullValPredRecordFieldsHold Δ canonDefs env γ1 dfs (.record (some id1) vfs1) := by
      intro dfs
      induction dfs with
      | nil => intro _; trivial
      | cons p1 r1 ih =>
        rcases p1 with ⟨nm1, fp1⟩
        cases r1 with
        | nil => intro hall; exact hall nm1 fp1 List.mem_cons_self
        | cons p2 r2 =>
          intro hall
          exact ⟨hall nm1 fp1 List.mem_cons_self,
            ih (fun nm fp hm => hall nm fp (List.mem_cons_of_mem _ hm))⟩
    have hSpec : ∀ (spec : ValPredSpec),
        (spec = .anyVal ∨ (∃ seeds, spec = .recordSeedOnly seeds) ∨
         spec = .record (valPredOfCoreTyDirectFields Δ R fs)) →
        FullValPredHolds Δ canonDefs env γ1 spec (.record (some id1) vfs1) := by
      intro spec hcases
      rcases hcases with rfl | ⟨_, rfl⟩ | rfl
      · exact hv1
      · exact hv1
      · cases hdfList : valPredOfCoreTyDirectFields Δ R fs with
        | nil => exact hv1
        | cons f0 fs0 =>
          exact ⟨hv1, hRecFields (f0 :: fs0) (fun nm fp hm => hdfAll nm fp (hdfList ▸ hm))⟩
    apply hSpec
    dsimp only [valPredOfCoreTy]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · split
        · split
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
        · exact Or.inr (Or.inr rfl)
  | ΓK, ΓR, .openRec (.mk es tl ord), v1, v2, hsep, hsem, h => by
    have hv1 := interpSlice_isDynVal_left hT h
    cases tl with
    | slush _ | rvar _ => exact hv1
    | closed =>
      dsimp only [valPredOfCoreTy, valPredOfCoreOpenRecSchema]
      split
      · exact hv1
      · rename_i hbad
        have hnokv : ∀ p ∈ es, ∀ i, p.1 ≠ .kvar i := by
          intro p hp i hpk
          apply hbad
          apply Bool.or_eq_true_iff.mpr; right
          rw [List.any_eq_true]
          refine ⟨p, hp, ?_⟩
          rcases p with ⟨ck, _⟩; dsimp only at hpk; subst hpk; rfl
        have hpair : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
          simp only [SepTy, SepSchema, Bool.and_eq_true] at hsep; exact hsep.1.1.1.1
        have hsepEs : SepKeyFields ΓK ΓR es = true := by
          simp only [SepTy, SepSchema, Bool.and_eq_true] at hsep; exact hsep.1.1.2
        have hsemEs : WfSemKeyFields Δ [] es = true := by
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema,
            wfMuClosed, wfMuClosedSchema, wfRecDistinct, wfRecDistinctSchema,
            wfArrowParams, wfArrowParamsSchema, wfMuValClosed, wfMuValClosedSchema,
            Bool.and_eq_true] at hsem
          simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, hsem]
        dsimp only [interpSlice, interpFam] at h
        rw [rawInterp_openRec_iff] at h
        rcases h with ⟨hsh, id1, _, vfs1, _, rfl, _, _, _, _, hdata, _⟩
        have hvfs1 : isDynValFields vfs1 = true := by
          have hv := hsh.isDynVal_left; simp [isDynVal] at hv; exact hv
        have hdfAll : ∀ (nm : PString) (fp : ValPredSpec),
            (nm, fp) ∈ valPredOfCoreTyDirectLitKeyFields Δ R es →
            HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1) := by
          have hmemDf : ∀ (sub : List (ColKey × Ty)),
              SepKeyFields ΓK ΓR sub = true →
              WfSemKeyFields Δ [] sub = true →
              (∀ p ∈ sub, p ∈ es) →
              ∀ nm fp, (nm, fp) ∈ valPredOfCoreTyDirectLitKeyFields Δ R sub →
                HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1) := by
            intro sub
            induction sub with
            | nil => intro _ _ _ _ _ hm; cases hm
            | cons kv rest ih =>
              rcases kv with ⟨ck0, ft0⟩
              intro hsSub hsemSub hsub nm fp hm
              simp only [SepKeyFields, Bool.and_eq_true] at hsSub
              rw [wfSemKeyFields_cons] at hsemSub
              simp only [Bool.and_eq_true] at hsemSub
              cases ck0 with
              | kvar _ =>
                dsimp only [valPredOfCoreTyDirectLitKeyFields] at hm
                exact ih hsSub.2 hsemSub.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) nm fp hm
              | lit nm0 =>
                dsimp only [valPredOfCoreTyDirectLitKeyFields] at hm
                by_cases hnm0 : nonMethFieldTy ft0 = true
                · simp only [hnm0, ↓reduceIte] at hm
                  rcases List.mem_cons.mp hm with heq | htl
                  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    have hlk := lookupKeyFieldSyntax_of_lit_pairwiseApart ρK hpair hnokv
                      (hsub (.lit nm, ft0) List.mem_cons_self)
                    have hfa : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] es .closed k w nm =
                        some (rawInterp Δ R k (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 [] ft0 w) := by
                      simp [openRecFieldAt, hlk]
                    obtain ⟨fv1, fv2, hfv1, _, hdisj⟩ := hdata nm _ hfa
                    rcases hdisj with ⟨_, _, hrelFv⟩ | ⟨ar, b1, b2, _, _, hcm⟩
                    · have hwf_lt : sizeOf ft0 < sizeOf (Ty.openRec (.mk es .closed ord)) :=
                        sizeOf_lt_openRec_of_mem (hsub (.lit nm, ft0) List.mem_cons_self)
                      exact ⟨hv1, id1, vfs1, fv1, rfl, hvfs1, hfv1,
                        nonMethFieldTy_not_methVal ft0 hnm0 hrelFv,
                        interpSlice_to_fullValPredHolds hwfΔ hT hB hDefsVal hPureSlot ft0 hsSub.1 hsemSub.1 hrelFv⟩
                    · simp only [openRecCanBeMeth, hlk] at hcm
                      rcases hcm with ⟨w0, ar0, d1, d2, _, hlam0⟩
                      exact False.elim (nonMethFieldTy_not_lam0 ft0 hnm0 hlam0)
                  · exact ih hsSub.2 hsemSub.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) nm fp htl
                · simp only [hnm0, Bool.false_eq_true, ↓reduceIte] at hm
                  exact ih hsSub.2 hsemSub.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) nm fp hm
          exact hmemDf es hsepEs hsemEs (fun _ hp => hp)
        have hRecFields : ∀ (dfs : List (PString × ValPredSpec)),
            (∀ nm fp, (nm, fp) ∈ dfs →
              HasDirectField nm (FullValPredHolds Δ canonDefs env γ1 fp) (.record (some id1) vfs1)) →
            FullValPredRecordFieldsHold Δ canonDefs env γ1 dfs (.record (some id1) vfs1) := by
          intro dfs
          induction dfs with
          | nil => intro _; trivial
          | cons p1 r1 ih =>
            rcases p1 with ⟨nm1, fp1⟩
            cases r1 with
            | nil => intro hall; exact hall nm1 fp1 List.mem_cons_self
            | cons p2 r2 =>
              intro hall
              exact ⟨hall nm1 fp1 List.mem_cons_self,
                ih (fun nm fp hm => hall nm fp (List.mem_cons_of_mem _ hm))⟩
        cases hdfList : valPredOfCoreTyDirectLitKeyFields Δ R es with
        | nil =>
          dsimp only [List.isEmpty]
          cases valPredOfCoreTyAllKeyFieldSeeds Δ R es <;> exact hv1
        | cons f0 fs0 =>
          dsimp only [List.isEmpty, FullValPredHolds]
          exact ⟨hv1, hRecFields (f0 :: fs0) (fun nm fp hm => hdfAll nm fp (hdfList ▸ hm))⟩
  | ΓK, ΓR, .refine rId args valArgs u, v1, v2, hsep, hsem, h => by
    have hsepU : SepTy ΓK ΓR u = true := by
      simp only [SepTy, Bool.and_eq_true] at hsep; exact hsep.2
    have hsemU : WfSemTy Δ [] u = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
        wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsem
      simp [WfSemTy, WfSemPreTy, WfExtraTy, hsem]
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_refine] at h
    rcases h with ⟨hU, href⟩
    have hwf_lt : sizeOf u < sizeOf (Ty.refine rId args valArgs u) := by simp; omega
    have hBase := interpSlice_to_fullValPredHolds hwfΔ hT hB hDefsVal hPureSlot u hsepU hsemU hU
    dsimp only [valPredOfCoreTy, FullValPredHolds]
    cases hR : R[rId]? with
    | none => dsimp only [Option.bind]; exact hBase
    | some rd =>
      dsimp only [Option.bind]
      cases hPred : rd.predDefIdx with
      | none => exact hBase
      | some predDefIdx =>
        dsimp only
        by_cases hnp : (!isPureValPredSpec (valPredOfCoreTy Δ R u)) = true
        · simp only [hnp, ↓reduceIte]; exact hBase
        · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
          have hpureBase : isPureValPredSpec (valPredOfCoreTy Δ R u) = true := by
            revert hnp; cases isPureValPredSpec (valPredOfCoreTy Δ R u) <;> simp
          refine ⟨hBase, fun hPredPure hGlobPure => ?_⟩
          cases hResCan : resolveFullValPredArgs env γ1 _ with
          | none => trivial
          | some canArgs =>
            dsimp only
            unfold RefineSide1Holds at href
            cases hResRt : resolveRefineValArgs (wBase w).defs1 γ1 [] valArgs with
            | none => rw [hResRt] at href; exact False.elim href
            | some rtArgs =>
              simp only [hResRt, hR, hPred] at href
              rcases href with ⟨D0, hD0Pre, σ0, σ1, a0, a1, hstar⟩
              let L := (wBase w).defs1.length
              let dMax := maxDynStoreFreePred canonDefs
              obtain ⟨hRtVal, hRtSf, hCanSf, hCanGv, hArgsRel⟩ :=
                resolveRefine_vs_fullValPred hB hDefsVal hPureSlot valArgs hGlobPure hResRt hResCan
              obtain ⟨_, hv1Sf, hv1Nr, _⟩ := FullValPredHolds_pure_wf _ hpureBase hBase
              have hFnInD0 : ∃ fnVal, D0[predDefIdx]? = some fnVal := by
                cases hstar with
                | head _ hst _ =>
                  simp only [dynStepFn, isDynVal] at hst
                  cases hfn0 : D0[predDefIdx]? with
                  | none => simp [hfn0] at hst
                  | some fnVal => exact ⟨fnVal, rfl⟩
              obtain ⟨fnVal, hFn0⟩ := hFnInD0
              have hFn1 : (wBase w).defs1[predDefIdx]? = some fnVal := by
                rcases hD0Pre with ⟨_, hEq⟩
                rw [← hEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hFn0).1]
                exact hFn0
              have hPredLt : predDefIdx < L := (List.getElem?_eq_some_iff.mp hFn1).1
              have hPredMax : dMax predDefIdx = true :=
                (maxDynStoreFreePred_iff canonDefs predDefIdx).mpr hPredPure
              have hAppRtSf : rtDynStoreFree (defPureBelow L dMax)
                  (.app (.gvar predDefIdx) (rtArgs ++ [v1])) = true := by
                have hArgsV1 : dynExprListStoreFreeParam true (defPureBelow L dMax) (rtArgs ++ [v1]) = true :=
                  dynExprListStoreFreeParam_append_true hRtSf
                    (by simp [dynExprListStoreFreeParam, hv1Sf (defPureBelow L dMax)])
                simp [rtDynStoreFree, dynExprStoreFreeParam, defPureBelow, hPredLt, hPredMax, hArgsV1]
              obtain ⟨_, hRedRt⟩ :=
                dynStepFnStar_prefix_to_pureRed_of_rtDynStoreFree hD0Pre hB.defsRtPure hAppRtSf hstar
              have hTailRt : PureRed Δ (wBase w).defs1 a0 (.app fnVal (rtArgs ++ [v1])) a1 (.lit (.bool true)) := by
                cases hRedRt with
                | head _ hst hrest =>
                  have hs0 := hst []
                  simp [dynStepFn, isDynVal, hFn1] at hs0
                  rcases hs0 with ⟨rfl, rfl⟩
                  exact hrest
              have hFnVal : isDynVal fnVal = true := hDefsVal predDefIdx fnVal hFn1
              have hStepArgs : PureRed Δ (wBase w).defs1 a0
                  (.app fnVal (canArgs ++ [v1])) a0 (.app fnVal (rtArgs ++ [v1])) := by
                simpa using PureRed.congr_app_args_step hFnVal [] rfl [v1] a0 hRtVal hArgsRel
              have hFullRt : PureRed Δ (wBase w).defs1 a0
                  (.app (.gvar predDefIdx) (canArgs ++ [v1])) a1 (.lit (.bool true)) :=
                (PureRed.congr_app_fn (PureRed.gvar_step hFn1)).trans (hStepArgs.trans hTailRt)
              have hAppCanSf : rtDynStoreFree dMax (.app (.gvar predDefIdx) (canArgs ++ [v1])) = true := by
                have hCanV1 : dynExprListStoreFreeParam true dMax (canArgs ++ [v1]) = true :=
                  dynExprListStoreFreeParam_append_true hCanSf
                    (by simp [dynExprListStoreFreeParam, hv1Sf dMax])
                simp [rtDynStoreFree, dynExprStoreFreeParam, hPredMax, hCanV1]
              have hAppCanGv : dynGvarsBelow L (.app (.gvar predDefIdx) (canArgs ++ [v1])) = true := by
                have hv1Gv := noDynCodeRefs_implies_dynGvarsBelow L v1 hv1Nr
                have hCanGvV1 : dynGvarsBelowList L (canArgs ++ [v1]) = true := by
                  rw [dynGvarsBelowList_iff_forall] at hCanGv ⊢
                  intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact hCanGv x h1
                  · simp only [List.mem_singleton] at h2; subst h2; exact hv1Gv
                simp [dynGvarsBelow, hPredLt, hCanGvV1]
              intro a2
              obtain ⟨a2', v_can, hRedCan, hsim⟩ :=
                pureDefs_fwd_pureRed hB hFullRt hAppCanSf hAppCanGv a2
              rw [hsim.lit_eq_right] at hRedCan
              exact ⟨a2', hRedCan⟩
termination_by _ _ t _ _ _ _ _ => sizeOf t
decreasing_by
  all_goals
    simp_wf
    try subst_vars
    try simp at hwf_lt
    try simp
    try omega

def VcBinderTypesMatch (Δ : Adts) (R : Refines) (Γ : List Ty) (env : List VcBinderEntry) : Prop :=
  env.length = Γ.length ∧
  ∀ (i : Nat) (ent : VcBinderEntry) (t : Ty),
    env[i]? = some ent →
    Γ[i]? = some t →
    wfRecDistinct t = true →
    wfMuValClosed t = true →
    ent.isPolyOrRef = true ∨
    ent.predSpec = .anyVal ∨
    valPredModTyEq ent.predSpec (valPredOfCoreTy Δ R t) = true

private theorem VcBinderTypesMatch.empty (Δ : Adts) (R : Refines) :
    VcBinderTypesMatch Δ R [] [] :=
  ⟨rfl, fun _ _ _ h _ _ _ => by simp at h⟩

private theorem VcBinderTypesMatch.shiftAll {Δ : Adts} {R : Refines} {Γ : List Ty} {env : List VcBinderEntry}
    (dt dk dr : Nat) (h : VcBinderTypesMatch Δ R Γ env) :
    VcBinderTypesMatch Δ R (Γ.map (StaticPyret.shiftAll dt dk dr)) env := by
  refine ⟨by simp [h.1], fun i ent t' hent ht' hrec' hmu' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
  have hrec : wfRecDistinct t = true := by
    unfold StaticPyret.shiftAll at hrec'; rwa [wfRecDistinct_renameAll_eq] at hrec'
  have hmu : wfMuValClosed t = true := by
    unfold StaticPyret.shiftAll at hmu'; rwa [wfMuValClosed_renameAll_eq] at hmu'
  rcases h.2 i ent t hent ht hrec hmu with hipr | hany | hmod
  · exact Or.inl hipr
  · exact Or.inr (Or.inl hany)
  · exact Or.inr (Or.inr (valPredModTyEq_trans hmod (valPredModTyEq_symm (valPredOfCoreTy_shiftAll Δ R dt dk dr t))))

private theorem VcBinderTypesMatch.shiftTyBinder {Δ : Adts} {R : Refines} {Γ : List Ty} {env : List VcBinderEntry}
    (dt : Nat) (h : VcBinderTypesMatch Δ R Γ env) :
    VcBinderTypesMatch Δ R Γ (env.map (shiftTyBinderEntry dt)) := by
  refine ⟨by simp [h.1], fun i ent' t hent' ht hrec hmu => ?_⟩
  obtain ⟨ent, hent, rfl⟩ := List.getElem?_map_some_inv hent'
  have hiprEq : (shiftTyBinderEntry dt ent).isPolyOrRef = ent.isPolyOrRef := by
    unfold shiftTyBinderEntry; split <;> rfl
  rcases h.2 i ent t hent ht hrec hmu with hipr | hany | hmod
  · exact Or.inl (hiprEq.trans hipr)
  · refine Or.inr (Or.inl ?_)
    unfold shiftTyBinderEntry; split
    · exact hany
    · dsimp only; rw [hany]; rfl
  · refine Or.inr (Or.inr ?_)
    unfold shiftTyBinderEntry; split
    · exact hmod
    · exact valPredModTyEq_trans (valPredModTyEq_shiftTy dt ent.predSpec) hmod

private theorem VcBinderTypesMatch.prependShift {Δ : Adts} {R : Refines}
    {tys : List Ty} {ents : List VcBinderEntry} {Γ : List Ty} {env : List VcBinderEntry}
    (hlen : ents.length = tys.length)
    (hpre : ∀ (i : Nat) (ent : VcBinderEntry) (t : Ty),
      ents[i]? = some ent → tys[i]? = some t →
      ent.isPolyOrRef = true ∨ ent.predSpec = .anyVal ∨
      valPredModTyEq ent.predSpec (valPredOfCoreTy Δ R t) = true)
    (h : VcBinderTypesMatch Δ R Γ env) :
    VcBinderTypesMatch Δ R (tys ++ Γ.map (shiftValTy tys.length))
      (ents ++ env.map (shiftBinderEntry Δ tys.length)) := by
  refine ⟨by simp [hlen, h.1], fun i ent' t' hent' ht' hrec' hmu' => ?_⟩
  by_cases hlt : i < tys.length
  · rw [List.getElem?_append_left (hlen ▸ hlt)] at hent'
    rw [List.getElem?_append_left hlt] at ht'
    exact hpre i ent' t' hent' ht'
  · have hge : tys.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right (hlen ▸ hge), hlen] at hent'
    rw [List.getElem?_append_right hge] at ht'
    obtain ⟨ent, hent, rfl⟩ := List.getElem?_map_some_inv hent'
    obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv ht'
    have hrec : wfRecDistinct t = true := by
      unfold shiftValTy at hrec'; split at hrec'
      · exact hrec'
      · rwa [wfRecDistinct_mapValIdx_eq] at hrec'
    have hmu : wfMuValClosed t = true := by
      unfold shiftValTy at hmu'; split at hmu'
      · exact hmu'
      · rwa [wfMuValClosed_mapValIdx_eq] at hmu'
    rcases h.2 (i - tys.length) ent t hent ht hrec hmu with hipr | hany | hmod
    · refine Or.inl ?_
      unfold shiftBinderEntry; split <;> exact hipr
    · refine Or.inr (Or.inl ?_)
      unfold shiftBinderEntry; split
      · exact hany
      · dsimp only; rw [hany]; rfl
    · refine Or.inr (Or.inr ?_)
      by_cases hm0 : tys.length == 0
      · have hm : tys.length = 0 := LawfulBEq.eq_of_beq hm0
        rw [hm]; simp [shiftBinderEntry, shiftValTy, hmod]
      · simp only [shiftBinderEntry, hm0, Bool.false_eq_true, ↓reduceIte]
        exact valPredModTyEq_trans
          (valPredModTyEq_rename (· + tys.length) hmod)
          (valPredModTyEq_symm (valPredOfCoreTy_shiftValTy Δ R tys.length t hrec hmu))

inductive VcFactsDeriv (Δ : Adts) (L_def : Nat) :
    List LocalFact → List VcBinderEntry → List VcPathFact → Prop where
  | empty :
      VcFactsDeriv Δ L_def [] [] []
  | shiftTy (dt : Nat) {facts env pfs} :
      VcFactsDeriv Δ L_def facts env pfs →
      VcFactsDeriv Δ L_def (facts.map (shiftTyLocalFact dt))
        (env.map (shiftTyBinderEntry dt)) (pfs.map (shiftTyPathFact dt))
  | weakenFacts {facts1 facts2 env pfs} :
      (∀ f ∈ facts1, f ∈ facts2) →
      VcFactsDeriv Δ L_def facts1 env pfs →
      VcFactsDeriv Δ L_def facts2 env pfs
  | addIf (pol : Bool) (c : Expr) {facts env pfs} :
      dynGvarsBelow L_def (eraseExpr c) = true →
      VcFactsDeriv Δ L_def facts env pfs →
      VcFactsDeriv Δ L_def (facts ++ [.ifCond pol c]) env (pfs ++ [.ifCond pol c])
  | pushPlain (ents : List VcBinderEntry) {facts env pfs} :
      (∀ e ∈ ents, e.letRhs? = none) →
      VcFactsDeriv Δ L_def facts env pfs →
      VcFactsDeriv Δ L_def (facts.map (shiftLocalFact Δ ents.length))
        (ents ++ env.map (shiftBinderEntry Δ ents.length))
        (pfs.map (shiftPathFact Δ ents.length))
  | pushLet (val : Expr) (ent : VcBinderEntry) {facts env pfs} :
      dynGvarsBelow L_def (eraseExpr val) = true →
      (ent.letRhs? = none ∨ (ent.isPolyOrRef = false ∧ ent.letRhs? = some (vcShiftExpr Δ 1 val))) →
      VcFactsDeriv Δ L_def facts env pfs →
      VcFactsDeriv Δ L_def
        (.letBound 0 (vcShiftExpr Δ 1 val) :: facts.map (shiftLocalFact Δ 1))
        (ent :: env.map (shiftBinderEntry Δ 1))
        (pfs.map (shiftPathFact Δ 1))
  | pushCases (adtId varIdx : Nat) (tyArgs : List Ty) (scrut : Expr)
      (ents : List VcBinderEntry) {facts env pfs} :
      dynGvarsBelow L_def (eraseExpr scrut) = true →
      (∀ e ∈ ents, e.letRhs? = none) →
      VcFactsDeriv Δ L_def facts env pfs →
      VcFactsDeriv Δ L_def
        (facts.map (shiftLocalFact Δ ents.length) ++
          [.casesMatch (vcShiftExpr Δ ents.length scrut) adtId varIdx (List.range ents.length)])
        (ents ++ env.map (shiftBinderEntry Δ ents.length))
        (pfs.map (shiftPathFact Δ ents.length) ++
          [.casesMatch (vcShiftExpr Δ ents.length scrut) adtId varIdx tyArgs (List.range ents.length)])

private theorem forall2_refl_scrubSim : ∀ (vs : List DynExpr), List.Forall₂ ScrubSim vs vs
  | [] => .nil
  | v :: vs => .cons (ScrubSim.refl v) (forall2_refl_scrubSim vs)

private theorem forall2_append_scrubSim {a1 a2 b1 b2 : List DynExpr}
    (ha : List.Forall₂ ScrubSim a1 a2) (hb : List.Forall₂ ScrubSim b1 b2) :
    List.Forall₂ ScrubSim (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

private theorem forall2_scrubSim_symm {xs ys : List DynExpr}
    (h : List.Forall₂ ScrubSim xs ys) : List.Forall₂ ScrubSim ys xs := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih => exact .cons hh.symm ih

private theorem dynStepFnStar_val_eq {Δ : Adts} {D : DynDefs}
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e1 e2 : DynExpr}
    (hv : isDynVal e1 = true) (h : DynStepFnStar Δ D σ0 a0 e1 σ1 a1 e2) :
    e1 = e2 := by
  cases h with
  | refl => rfl
  | head hnv _ _ => rw [hv] at hnv; cases hnv

private theorem filterEnvPureRhsAux_shiftTy
    (Δ : Adts) (defPure : Nat → Bool) (dt : Nat) (allEnv : List VcBinderEntry) :
    ∀ (es : List VcBinderEntry),
      filterEnvPureRhsAux Δ (allEnv.map (shiftTyBinderEntry dt)) defPure (es.map (shiftTyBinderEntry dt)) =
        (filterEnvPureRhsAux Δ allEnv defPure es).map (shiftTyBinderEntry dt)
  | [] => rfl
  | ent :: rest => by
    dsimp only [List.map, filterEnvPureRhsAux]
    have ih := filterEnvPureRhsAux_shiftTy Δ defPure dt allEnv rest
    by_cases hdt : dt == 0
    · have h0 : dt = 0 := LawfulBEq.eq_of_beq hdt
      subst h0
      have hid : shiftTyBinderEntry 0 = id := funext fun x => by simp [shiftTyBinderEntry]
      simp [hid] at ih ⊢
    · simp only [shiftTyBinderEntry, hdt, Bool.false_eq_true, ↓reduceIte]
      cases hr : ent.letRhs? with
      | none =>
        simp only [Option.map, hr, ih]
      | some rhs =>
        dsimp only [Option.map]
        by_cases hipr : ent.isPolyOrRef = true
        · simp [hipr, ih]
        · simp only [hipr, Bool.false_eq_true, ↓reduceIte]
          rw [isExprPureInVcEnv_vcShiftTyExpr]
          cases isExprPureInVcEnv Δ allEnv defPure 0 rhs <;>
            simp [ih]

private theorem filterEnvPureRhs_shiftTy
    (Δ : Adts) (defPure : Nat → Bool) (dt : Nat) (env : List VcBinderEntry) :
    filterEnvPureRhs Δ defPure (env.map (shiftTyBinderEntry dt)) =
      (filterEnvPureRhs Δ defPure env).map (shiftTyBinderEntry dt) :=
  filterEnvPureRhsAux_shiftTy Δ defPure dt env env

private theorem filterEnvPureRhsAux_prependPlain
    (Δ : Adts) (defPure : Nat → Bool) (ents : List VcBinderEntry)
    (hplain : ∀ e ∈ ents, e.letRhs? = none) (allEnv : List VcBinderEntry) :
    ∀ (sub : List VcBinderEntry),
      (∀ e ∈ sub, e.letRhs? = none) →
      filterEnvPureRhsAux Δ (ents ++ allEnv.map (shiftBinderEntry Δ ents.length)) defPure sub = sub
  | [], _ => rfl
  | e :: rest, hsub => by
    dsimp only [filterEnvPureRhsAux]
    rw [hsub e List.mem_cons_self]
    exact congrArg (e :: ·) (filterEnvPureRhsAux_prependPlain Δ defPure ents hplain allEnv rest
      (fun x hx => hsub x (List.mem_cons_of_mem _ hx)))

private theorem filterEnvPureRhsAux_shiftTail
    (Δ : Adts) (defPure : Nat → Bool) (ents : List VcBinderEntry) (allEnv : List VcBinderEntry) :
    ∀ (es : List VcBinderEntry),
      filterEnvPureRhsAux Δ (ents ++ allEnv.map (shiftBinderEntry Δ ents.length)) defPure
        (es.map (shiftBinderEntry Δ ents.length)) =
      (filterEnvPureRhsAux Δ allEnv defPure es).map (shiftBinderEntry Δ ents.length)
  | [] => rfl
  | ent :: rest => by
    dsimp only [List.map, filterEnvPureRhsAux]
    have ih := filterEnvPureRhsAux_shiftTail Δ defPure ents allEnv rest
    by_cases hm0 : ents.length == 0
    · have hm : ents.length = 0 := LawfulBEq.eq_of_beq hm0
      have he : ents = [] := List.eq_nil_of_length_eq_zero hm
      subst he
      have hid : shiftBinderEntry Δ 0 = id := funext fun x => by simp [shiftBinderEntry]
      simp [hid] at ih ⊢
    · simp only [shiftBinderEntry, hm0, Bool.false_eq_true, ↓reduceIte]
      cases hr : ent.letRhs? with
      | none =>
        simp only [Option.map, hr, ih]
      | some rhs =>
        dsimp only [Option.map]
        by_cases hipr : ent.isPolyOrRef = true
        · simp [hipr, ih]
        · simp only [hipr, Bool.false_eq_true, ↓reduceIte]
          rw [isExprPureInVcEnv_vcShiftExpr Δ defPure ents allEnv rhs]
          cases isExprPureInVcEnv Δ allEnv defPure 0 rhs <;>
            simp [ih]

private theorem filterEnvPureRhsAux_append
    (Δ : Adts) (allEnv : List VcBinderEntry) (defPure : Nat → Bool) :
    ∀ (xs ys : List VcBinderEntry),
      filterEnvPureRhsAux Δ allEnv defPure (xs ++ ys) =
        filterEnvPureRhsAux Δ allEnv defPure xs ++ filterEnvPureRhsAux Δ allEnv defPure ys
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (filterEnvPureRhsAux_append Δ allEnv defPure xs ys)

private theorem filterPurePathFacts_shiftTy
    (Δ : Adts) (defPure : Nat → Bool) (dt : Nat) (env : List VcBinderEntry) :
    ∀ (pfs : List VcPathFact),
      filterPurePathFacts Δ (env.map (shiftTyBinderEntry dt)) defPure (pfs.map (shiftTyPathFact dt)) =
        (filterPurePathFacts Δ env defPure pfs).map (shiftTyPathFact dt)
  | [] => rfl
  | pf :: rest => by
    have ih := filterPurePathFacts_shiftTy Δ defPure dt env rest
    unfold filterPurePathFacts at ih ⊢
    dsimp only [List.map, List.filter]
    have hsf : isPathFactStoreFree Δ (env.map (shiftTyBinderEntry dt)) defPure (shiftTyPathFact dt pf) =
        isPathFactStoreFree Δ env defPure pf := by
      cases pf <;> simp [shiftTyPathFact, isPathFactStoreFree, isExprPureInVcEnv_vcShiftTyExpr]
    rw [hsf]
    cases isPathFactStoreFree Δ env defPure pf <;> simp [ih]

private theorem filterPurePathFacts_shiftVal
    (Δ : Adts) (defPure : Nat → Bool) (ents : List VcBinderEntry) (env : List VcBinderEntry) :
    ∀ (pfs : List VcPathFact),
      filterPurePathFacts Δ (ents ++ env.map (shiftBinderEntry Δ ents.length)) defPure
        (pfs.map (shiftPathFact Δ ents.length)) =
      (filterPurePathFacts Δ env defPure pfs).map (shiftPathFact Δ ents.length)
  | [] => rfl
  | pf :: rest => by
    have ih := filterPurePathFacts_shiftVal Δ defPure ents env rest
    unfold filterPurePathFacts at ih ⊢
    dsimp only [List.map, List.filter]
    have hsf : isPathFactStoreFree Δ (ents ++ env.map (shiftBinderEntry Δ ents.length)) defPure
        (shiftPathFact Δ ents.length pf) =
        isPathFactStoreFree Δ env defPure pf := by
      cases pf <;> simp [shiftPathFact, isPathFactStoreFree, isExprPureInVcEnv_vcShiftExpr]
    rw [hsf]
    cases isPathFactStoreFree Δ env defPure pf <;> simp [ih]

private theorem FullPathFactAt_shiftTy (Δ : Adts) (canonDefs : DynDefs) (vs : List DynExpr)
    (dt : Nat) (pf : VcPathFact) (aid : Nat) :
    FullPathFactAt Δ canonDefs vs (shiftTyPathFact dt pf) aid ↔
      FullPathFactAt Δ canonDefs vs pf aid := by
  cases pf with
  | ifCond pol c =>
    cases pol <;> simp [shiftTyPathFact, FullPathFactAt, eraseExpr_vcShiftTyExpr]
  | casesMatch s adtId vi ts fIdxs =>
    simp [shiftTyPathFact, FullPathFactAt, eraseExpr_vcShiftTyExpr]

private theorem FullPathFactAt_shiftVal (Δ : Adts) (canonDefs : DynDefs)
    (vs_pre vs : List DynExpr) (pf : VcPathFact) (aid : Nat) :
    FullPathFactAt Δ canonDefs (vs_pre ++ vs) (shiftPathFact Δ vs_pre.length pf) aid ↔
      FullPathFactAt Δ canonDefs vs pf aid := by
  cases pf with
  | ifCond pol c =>
    cases pol <;> simp [shiftPathFact, FullPathFactAt, dynSubstList_vcShiftExpr]
  | casesMatch s adtId vi ts fIdxs =>
    dsimp only [shiftPathFact, FullPathFactAt]
    rw [dynSubstList_vcShiftExpr]
    have hfEq : (fIdxs.map (· + vs_pre.length)).map
        (fun idx => if h : idx < (vs_pre ++ vs).length then (vs_pre ++ vs)[idx] else .lit .nothing) =
        fIdxs.map (fun idx => if h : idx < vs.length then vs[idx] else .lit .nothing) := by
      induction fIdxs with
      | nil => rfl
      | cons i rest ih =>
        dsimp only [List.map]
        by_cases hlt : i < vs.length
        · have hlt2 : i + vs_pre.length < (vs_pre ++ vs).length := by simp; omega
          simp only [hlt, hlt2, ↓reduceDIte]
          rw [List.getElem_append_right (Nat.le_add_left _ _)]
          simp only [Nat.add_sub_cancel, ih]
        · have hnl2 : ¬ (i + vs_pre.length < (vs_pre ++ vs).length) := by simp; omega
          simp only [hlt, hnl2, ↓reduceDIte, ih]
    rw [hfEq, eraseExpr_vcShiftExpr]
    cases hs : eraseExpr s <;> dsimp only [dynRename] <;> try exact Iff.rfl
    rename_i bIdx
    by_cases hb : bIdx < vs.length
    · have hb2 : bIdx + vs_pre.length < vs_pre.length + vs.length := by omega
      simp [hb, hb2]
    · have hnb2 : ¬ (bIdx + vs_pre.length < vs_pre.length + vs.length) := by omega
      simp [hb, hnb2]

private theorem scrubVcEnvVals_elem_wf_len
    {L : Nat} (dMax : Nat → Bool) :
    ∀ {env : List VcBinderEntry} {γ1 : List DynExpr},
      γ1.length = env.length →
      (∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
        isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true) →
      ∀ w ∈ scrubVcEnvVals env γ1, rtDynStoreFree dMax w = true ∧ dynGvarsBelow L w = true
  | [], [], _, _, _, hw => by cases hw
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | ent :: bRest, v :: vRest, hlen, hps, w, hw => by
    dsimp only [scrubVcEnvVals] at hw
    rcases List.mem_cons.mp hw with rfl | htl
    · by_cases hp : isPureVcBinder ent = true
      · simp only [hp, ↓reduceIte]
        obtain ⟨_, hsf, hnr⟩ := hps 0 ent v rfl rfl hp
        exact ⟨hsf dMax, noDynCodeRefs_implies_dynGvarsBelow L v hnr⟩
      · simp [hp, rtDynStoreFree, dynExprStoreFreeParam, dynGvarsBelow]
    · exact scrubVcEnvVals_elem_wf_len dMax (Nat.succ.inj hlen)
        (fun idx b u hb hu hp => hps (idx + 1) b u hb hu hp) w htl

private theorem pureInEnv_subst_wf_len
    {Δ : Adts} {canonDefs : DynDefs} {defPure : Nat → Bool}
    (hDefMax : ∀ j, defPure j = true → maxDynStoreFreePred canonDefs j = true)
    {L : Nat} {env : List VcBinderEntry} {γ1 : List DynExpr}
    (hlen : γ1.length = env.length)
    (hPureSlot : ∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
      isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true)
    {e : Expr}
    (hPure : isExprPureInVcEnv Δ env defPure 0 e = true)
    (hGv : dynGvarsBelow L (eraseExpr e) = true) :
    rtDynStoreFree (maxDynStoreFreePred canonDefs) (dynSubstList Δ γ1 (eraseExpr e)) = true ∧
    dynGvarsBelow L (dynSubstList Δ γ1 (eraseExpr e)) = true := by
  let dMax := maxDynStoreFreePred canonDefs
  rw [dynSubstList_eq_scrub_of_pure γ1 hPure]
  have hMem := scrubVcEnvVals_elem_wf_len (L := L) dMax hlen hPureSlot
  unfold isExprPureInVcEnv isDynExprPureInVcEnv at hPure
  simp only [Bool.and_eq_true] at hPure
  have heSf : rtDynStoreFree dMax (eraseExpr e) = true :=
    dynExprStoreFreeParam_mono true hDefMax (eraseExpr e)
      (dynExprStoreFreeGiven_implies_param true defPure hPure.1)
  have hListSf : dynExprListStoreFreeParam true dMax (scrubVcEnvVals env γ1) = true := by
    rw [dynExprListStoreFreeParam_iff_forall]; exact fun w hw => (hMem w hw).1
  have hListGv : dynGvarsBelowList L (scrubVcEnvVals env γ1) = true := by
    rw [dynGvarsBelowList_iff_forall]; exact fun w hw => (hMem w hw).2
  exact ⟨dynExprStoreFreeParam_dynSubstList true dMax Δ hListSf heSf,
    dynGvarsBelow_dynSubstList Δ hListGv hGv⟩

private theorem unshift_localFactsHold {Δ : Adts} {defs1 : DynDefs}
    {γ_pre γ1 : List DynExpr} {facts : List LocalFact}
    (h : ∀ f ∈ facts.map (shiftLocalFact Δ γ_pre.length), LocalFactHolds Δ defs1 (γ_pre ++ γ1) f) :
    LocalFactsHold Δ defs1 γ1 facts := by
  intro f hf
  have h0 := h (shiftLocalFact Δ γ_pre.length f) (List.mem_map_of_mem hf)
  cases f with
  | letBound i rhs =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rcases h0 with ⟨v1, hg, hv, D0, hd, hs⟩
    rw [dynSubstList_vcShiftExpr] at hs
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel] at hg
    exact ⟨v1, hg, hv, D0, hd, hs⟩
  | ifCond pol cond =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rwa [dynSubstList_vcShiftExpr] at h0
  | casesMatch scrut adtId varIdx fbs =>
    dsimp only [shiftLocalFact, LocalFactHolds] at h0 ⊢
    rcases h0 with ⟨ao, fvs, hlen, hidx, D0, hd, hs⟩
    rw [dynSubstList_vcShiftExpr] at hs
    simp only [List.length_map] at hlen
    refine ⟨ao, fvs, hlen, fun j hj => ?_, D0, hd, hs⟩
    obtain ⟨idx', hfb', hγ'⟩ := hidx j (by simp [hj])
    simp only [List.getElem?_map] at hfb'
    cases hfbs : fbs[j]? with
    | none => rw [hfbs] at hfb'; cases hfb'
    | some idx0 =>
      rw [hfbs] at hfb'
      rcases Option.some.inj hfb' with rfl
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel] at hγ'
      exact ⟨idx0, rfl, hγ'⟩

private theorem unshiftTy_localFactsHold {Δ : Adts} {defs1 : DynDefs}
    {γ1 : List DynExpr} {dt : Nat} {facts : List LocalFact}
    (h : LocalFactsHold Δ defs1 γ1 (facts.map (shiftTyLocalFact dt))) :
    LocalFactsHold Δ defs1 γ1 facts := by
  intro f hf
  have h0 := h (shiftTyLocalFact dt f) (List.mem_map_of_mem hf)
  cases f with
  | letBound i rhs =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr] at h0
  | ifCond pol cond =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr] at h0
  | casesMatch scrut adtId varIdx fbs =>
    dsimp only [shiftTyLocalFact, LocalFactHolds] at h0 ⊢
    rwa [eraseExpr_vcShiftTyExpr] at h0

theorem vcFactsDeriv_to_canonEnv
    {Δ : Adts} {D_rt canonDefs : DynDefs} {defPure : Nat → Bool} {L_def : Nat}
    (hLe : L_def ≤ D_rt.length)
    (hDefMax : ∀ j, defPure j = true → maxDynStoreFreePred canonDefs j = true)
    (hB : PureDefsBridge Δ D_rt.length D_rt canonDefs (maxDynStoreFreePred canonDefs))
    {facts : List LocalFact} {env : List VcBinderEntry} {pfs : List VcPathFact}
    (hDeriv : VcFactsDeriv Δ L_def facts env pfs) :
    ∀ {γ1 : List DynExpr},
      γ1.length = env.length →
      (∀ v ∈ γ1, isDynVal v = true) →
      (∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
        isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true) →
      LocalFactsHold Δ D_rt γ1 facts →
      ∃ γ_can : List DynExpr,
        List.Forall₂ ScrubSim γ1 γ_can ∧
        (∀ (idx : Nat) (ent' : VcBinderEntry) (rhs : Expr) (v_can : DynExpr),
          (filterEnvPureRhs Δ defPure env)[idx]? = some ent' →
          ent'.isPolyOrRef = false →
          ent'.letRhs? = some rhs →
          γ_can[idx]? = some v_can →
          EvalPureEq Δ canonDefs (dynSubstList Δ γ_can (eraseExpr rhs)) v_can) ∧
        FullPathFactsHold Δ canonDefs γ_can (filterPurePathFacts Δ env defPure pfs) := by
  induction hDeriv with
  | empty =>
    intro γ1 hlen _ _ _
    have hnil : γ1 = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨[], .nil, fun _ _ _ _ hb => by simp [filterEnvPureRhs, filterEnvPureRhsAux] at hb, trivial⟩
  | @weakenFacts facts1 facts2 env pfs hsub _ ih =>
    intro γ1 hlen hvals hps hfacts
    exact ih hlen hvals hps (fun f hf => hfacts f (hsub f hf))
  | @shiftTy dt facts env pfs _ ih =>
    intro γ1 hlen hvals hps hfacts
    simp only [List.length_map] at hlen
    have hps0 : ∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
        isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
      intro idx ent v hb hv hp
      exact hps idx (shiftTyBinderEntry dt ent) v (by simp [List.getElem?_map, hb]) hv (by simpa using hp)
    obtain ⟨γ_can, hsim, hlet, hpfs⟩ := ih hlen hvals hps0 (unshiftTy_localFactsHold hfacts)
    refine ⟨γ_can, hsim, ?_, ?_⟩
    · intro idx ent' rhs' v_can hget hipr' hrhs' hvcan
      rw [filterEnvPureRhs_shiftTy] at hget
      obtain ⟨ent0, hent0, rfl⟩ := List.getElem?_map_some_inv hget
      by_cases hdt : dt == 0
      · have h0 : dt = 0 := LawfulBEq.eq_of_beq hdt
        subst h0
        have hid : shiftTyBinderEntry 0 ent0 = ent0 := by simp [shiftTyBinderEntry]
        rw [hid] at hipr' hrhs'
        exact hlet idx ent0 rhs' v_can hent0 hipr' hrhs' hvcan
      · simp only [shiftTyBinderEntry, hdt, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hipr' hrhs'
        rcases hrhs' with ⟨rhs0, hr0, rfl⟩
        rw [eraseExpr_vcShiftTyExpr]
        exact hlet idx ent0 rhs0 v_can hent0 hipr' hr0 hvcan
    · rw [filterPurePathFacts_shiftTy]
      rw [FullPathFactsHold_iff_forall_mem] at hpfs ⊢
      intro pf' hpf'
      rcases List.mem_map.mp hpf' with ⟨pf, hpf, rfl⟩
      obtain ⟨aid, haid⟩ := hpfs pf hpf
      exact ⟨aid, (FullPathFactAt_shiftTy Δ canonDefs γ_can dt pf aid).mpr haid⟩
  | @addIf pol c facts env pfs hcGv _ ih =>
    intro γ1 hlen hvals hps hfacts
    obtain ⟨γ_can, hsim, hlet, hpfs⟩ :=
      ih hlen hvals hps (fun f hf => hfacts f (List.mem_append_left _ hf))
    refine ⟨γ_can, hsim, hlet, ?_⟩
    rw [FullPathFactsHold_iff_forall_mem] at hpfs ⊢
    intro pf hpf
    unfold filterPurePathFacts at hpf
    rw [List.filter_append] at hpf
    rcases List.mem_append.mp hpf with h1 | h2
    · exact hpfs pf h1
    · dsimp only [List.filter] at h2
      by_cases hsf : isPathFactStoreFree Δ env defPure (.ifCond pol c) = true
      · simp only [hsf, List.mem_singleton] at h2
        subst h2
        have hcPure : isExprPureInVcEnv Δ env defPure 0 c = true := hsf
        have hcGvL : dynGvarsBelow D_rt.length (eraseExpr c) = true := dynGvarsBelow_mono hLe _ hcGv
        obtain ⟨hSubSf, hSubGv⟩ := pureInEnv_subst_wf_len hDefMax hlen hps hcPure hcGvL
        have hIfFact := hfacts (.ifCond pol c) (List.mem_append_right _ List.mem_cons_self)
        rcases hIfFact with ⟨D0, hD0Pre, σ0, σ1, a0, a1, hstar⟩
        have hSubBelow := rtDynStoreFree_defPureBelow hSubSf hSubGv
        obtain ⟨_, hRedRt⟩ := dynStepFnStar_prefix_to_pureRed_of_rtDynStoreFree hD0Pre hB.defsRtPure hSubBelow hstar
        have hSimSub := ScrubSim.dynSubstList_congr Δ hsim (ScrubSim.refl (eraseExpr c))
        cases pol with
        | true =>
          have hTrue1 : EvalPureTrue Δ canonDefs (dynSubstList Δ γ1 (eraseExpr c)) := by
            intro a2
            obtain ⟨a2', vc, hrc, hsc⟩ := pureDefs_fwd_pureRed hB hRedRt hSubSf hSubGv a2
            rw [hsc.lit_eq_right] at hrc
            exact ⟨a2', hrc⟩
          exact ⟨0, hTrue1.scrubSim (maxDynStoreFreePred_on canonDefs) hSubSf hSimSub⟩
        | false =>
          have hFalse1 : EvalPureFalse Δ canonDefs (dynSubstList Δ γ1 (eraseExpr c)) := by
            intro a2
            obtain ⟨a2', vc, hrc, hsc⟩ := pureDefs_fwd_pureRed hB hRedRt hSubSf hSubGv a2
            rw [hsc.lit_eq_right] at hrc
            exact ⟨a2', hrc⟩
          exact ⟨0, hFalse1.scrubSim (maxDynStoreFreePred_on canonDefs) hSubSf hSimSub⟩
      · simp [hsf] at h2
  | @pushPlain ents facts env pfs hplain _ ih =>
    intro γ1' hlen' hvals' hps' hfacts'
    have hSplitEx : ∃ γ1_pre γ1 : List DynExpr,
        γ1' = γ1_pre ++ γ1 ∧ γ1_pre.length = ents.length ∧ γ1.length = env.length :=
      ⟨γ1'.take ents.length, γ1'.drop ents.length, (List.take_append_drop _ _).symm,
        by simp at hlen' ⊢; omega, by simp at hlen' ⊢; omega⟩
    obtain ⟨γ1_pre, γ1, rfl, hpreLen, hlen⟩ := hSplitEx
    have hvals : ∀ v ∈ γ1, isDynVal v = true :=
      fun v hv => hvals' v (List.mem_append_right _ hv)
    have hps : ∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
        isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
      intro idx ent v hb hv hp
      have hb' : (ents ++ env.map (shiftBinderEntry Δ ents.length))[ents.length + idx]? =
          some (shiftBinderEntry Δ ents.length ent) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ idx), Nat.add_sub_cancel_left,
            List.getElem?_map, hb]; rfl
      have hv' : (γ1_pre ++ γ1)[ents.length + idx]? = some v := by
        rw [List.getElem?_append_right (by rw [hpreLen]; exact Nat.le_add_right _ idx),
            hpreLen, Nat.add_sub_cancel_left, hv]
      exact hps' (ents.length + idx) (shiftBinderEntry Δ ents.length ent) v hb' hv' (by simpa using hp)
    have hfacts : LocalFactsHold Δ D_rt γ1 facts :=
      unshift_localFactsHold (by rw [hpreLen]; exact fun f hf => hfacts' f hf)
    obtain ⟨γ_can, hsim, hlet, hpfs⟩ := ih hlen hvals hps hfacts
    refine ⟨γ1_pre ++ γ_can, forall2_append_scrubSim (forall2_refl_scrubSim γ1_pre) hsim, ?_, ?_⟩
    · intro idx ent' rhs' v_can hget hipr' hrhs' hvcan
      unfold filterEnvPureRhs at hget
      rw [filterEnvPureRhsAux_append, filterEnvPureRhsAux_prependPlain Δ defPure ents hplain env ents hplain,
          filterEnvPureRhsAux_shiftTail] at hget
      by_cases hlt : idx < ents.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [hplain ent' (List.mem_of_getElem? hget)] at hrhs'
        cases hrhs'
      · have hge : ents.length ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hget
        rw [List.getElem?_append_right (by rw [hpreLen]; exact hge), hpreLen] at hvcan
        obtain ⟨ent0, hent0, rfl⟩ := List.getElem?_map_some_inv hget
        have hent0' : (filterEnvPureRhs Δ defPure env)[idx - ents.length]? = some ent0 := hent0
        by_cases hm0 : (ents.length == 0) = true
        · have h0 : ents.length = 0 := LawfulBEq.eq_of_beq hm0
          have he0 : γ1_pre = [] := List.eq_nil_of_length_eq_zero (hpreLen.trans h0)
          subst he0
          have hid : shiftBinderEntry Δ 0 ent0 = ent0 := by simp [shiftBinderEntry]
          rw [h0, hid] at hipr' hrhs'
          rw [h0, Nat.sub_zero] at hent0' hvcan
          exact hlet idx ent0 rhs' v_can hent0' hipr' hrhs' hvcan
        · have hm0f : (ents.length == 0) = false := Bool.eq_false_iff.mpr hm0
          unfold shiftBinderEntry at hipr' hrhs'
          rw [hm0f] at hipr' hrhs'
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hipr' hrhs'
          rcases hrhs' with ⟨rhs0, hr0, rfl⟩
          rw [← hpreLen, dynSubstList_vcShiftExpr]
          exact hlet (idx - ents.length) ent0 rhs0 v_can hent0' hipr' hr0 hvcan
    · rw [filterPurePathFacts_shiftVal]
      rw [FullPathFactsHold_iff_forall_mem] at hpfs ⊢
      intro pf' hpf'
      rcases List.mem_map.mp hpf' with ⟨pf, hpf, rfl⟩
      obtain ⟨aid, haid⟩ := hpfs pf hpf
      rw [← hpreLen]
      exact ⟨aid, (FullPathFactAt_shiftVal Δ canonDefs γ1_pre γ_can pf aid).mpr haid⟩
  | @pushLet val ent facts env pfs hValGv hentSpec _ ih =>
    intro γ1' hlen' hvals' hps' hfacts'
    cases γ1' with
    | nil => cases hlen'
    | cons v1 γ1 =>
      have hlen : γ1.length = env.length := by simp at hlen'; exact hlen'
      have hvals : ∀ v ∈ γ1, isDynVal v = true :=
        fun v hv => hvals' v (List.mem_cons_of_mem _ hv)
      have hv1Val : isDynVal v1 = true := hvals' v1 List.mem_cons_self
      have hps : ∀ (idx : Nat) b v, env[idx]? = some b → γ1[idx]? = some v → isPureVcBinder b = true →
          isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
        intro idx b v hb hv hp
        exact hps' (idx + 1) (shiftBinderEntry Δ 1 b) v
          (by simp [List.getElem?_cons_succ, List.getElem?_map, hb])
          (by simp [List.getElem?_cons_succ, hv])
          (by simpa using hp)
      have hfacts : LocalFactsHold Δ D_rt γ1 facts :=
        unshift_localFactsHold (γ_pre := [v1])
          (fun f hf => hfacts' f (List.mem_cons_of_mem _ hf))
      obtain ⟨γ_can, hsim, hlet, hpfs⟩ := ih hlen hvals hps hfacts
      have hTailLet : ∀ (v_hd : DynExpr) (idx : Nat) (ent' : VcBinderEntry) (rhs' : Expr) (v_c : DynExpr),
          (filterEnvPureRhsAux Δ (ent :: env.map (shiftBinderEntry Δ 1)) defPure
            (env.map (shiftBinderEntry Δ 1)))[idx]? = some ent' →
          ent'.isPolyOrRef = false →
          ent'.letRhs? = some rhs' →
          γ_can[idx]? = some v_c →
          EvalPureEq Δ canonDefs (dynSubstList Δ (v_hd :: γ_can) (eraseExpr rhs')) v_c := by
        intro v_hd idx ent' rhs' v_c hget hipr' hrhs' hvc
        have hst := filterEnvPureRhsAux_shiftTail Δ defPure [ent] env env
        simp only [List.length, Nat.zero_add, List.singleton_append] at hst
        rw [hst] at hget
        obtain ⟨ent0, hent0, rfl⟩ := List.getElem?_map_some_inv hget
        simp only [shiftBinderEntry, (by decide : (1 == 0) = false), Bool.false_eq_true, ↓reduceIte,
          Option.map_eq_some_iff] at hipr' hrhs'
        rcases hrhs' with ⟨rhs0, hr0, rfl⟩
        have hsubEq := dynSubstList_vcShiftExpr Δ [v_hd] γ_can rhs0
        simp only [List.length, Nat.zero_add, List.singleton_append] at hsubEq
        rw [hsubEq]
        exact hlet idx ent0 rhs0 v_c hent0 hipr' hr0 hvc
      have hTailPfs : ∀ (v_hd : DynExpr),
          FullPathFactsHold Δ canonDefs (v_hd :: γ_can)
            (filterPurePathFacts Δ (ent :: env.map (shiftBinderEntry Δ 1)) defPure
              (pfs.map (shiftPathFact Δ 1))) := by
        intro v_hd
        have hfp := filterPurePathFacts_shiftVal Δ defPure [ent] env pfs
        simp only [List.length, Nat.zero_add, List.singleton_append] at hfp
        rw [hfp]
        rw [FullPathFactsHold_iff_forall_mem] at hpfs ⊢
        intro pf' hpf'
        rcases List.mem_map.mp hpf' with ⟨pf, hpf, rfl⟩
        obtain ⟨aid, haid⟩ := hpfs pf hpf
        exact ⟨aid, (FullPathFactAt_shiftVal Δ canonDefs [v_hd] γ_can pf aid).mpr haid⟩
      rcases hentSpec with hnone | ⟨hnpEnt, hsome⟩
      · refine ⟨v1 :: γ_can, .cons (ScrubSim.refl v1) hsim, ?_, hTailPfs v1⟩
        intro idx ent' rhs' v_c hget hipr' hrhs' hvc
        unfold filterEnvPureRhs at hget
        dsimp only [filterEnvPureRhsAux] at hget
        rw [hnone] at hget
        dsimp only at hget
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget; rw [hnone] at hrhs'; cases hrhs'
        | succ j =>
          exact hTailLet v1 j ent' rhs' v_c hget hipr' hrhs' hvc
      · have hPureEq := isExprPureInVcEnv_vcShiftExpr Δ defPure [ent] env val
        simp only [List.length, Nat.zero_add, List.singleton_append] at hPureEq
        by_cases hvPure : isExprPureInVcEnv Δ env defPure 0 val = true
        · have hValGvL : dynGvarsBelow D_rt.length (eraseExpr val) = true :=
            dynGvarsBelow_mono hLe _ hValGv
          obtain ⟨hSubSf, hSubGv⟩ := pureInEnv_subst_wf_len hDefMax hlen hps hvPure hValGvL
          have hLet0 := hfacts' (.letBound 0 (vcShiftExpr Δ 1 val)) List.mem_cons_self
          dsimp only [LocalFactHolds] at hLet0
          rcases hLet0 with ⟨v1', hv1', _, D0, hD0Pre, σ0, σ1, a0, a1, hstar⟩
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv1'
          subst hv1'
          have hSubEq0 := dynSubstList_vcShiftExpr Δ [v1] γ1 val
          simp only [List.length, Nat.zero_add, List.singleton_append] at hSubEq0
          rw [hSubEq0] at hstar
          have hSubBelow := rtDynStoreFree_defPureBelow hSubSf hSubGv
          obtain ⟨_, hRedRt⟩ :=
            dynStepFnStar_prefix_to_pureRed_of_rtDynStoreFree hD0Pre hB.defsRtPure hSubBelow hstar
          obtain ⟨a_tmp, v_tmp, hRedTmp, hSimTmp⟩ :=
            pureDefs_fwd_pureRed hB hRedRt hSubSf hSubGv 0
          have hSimSub := ScrubSim.dynSubstList_congr Δ hsim (ScrubSim.refl (eraseExpr val))
          obtain ⟨a_can, v_can, hRedCan, hSimCan⟩ :=
            hRedTmp.scrubSim (maxDynStoreFreePred_on canonDefs) hSubSf hSimSub 0
          have hv1CanSim : ScrubSim v1 v_can := hSimTmp.trans hSimCan
          have hvCanVal : isDynVal v_can = true := by
            rw [← hv1CanSim.isDynVal_eq]; exact hv1Val
          refine ⟨v_can :: γ_can, .cons hv1CanSim hsim, ?_, hTailPfs v_can⟩
          intro idx ent' rhs' v_c hget hipr' hrhs' hvc
          unfold filterEnvPureRhs at hget
          dsimp only [filterEnvPureRhsAux] at hget
          simp only [hsome, hnpEnt, Bool.false_eq_true, ↓reduceIte, hPureEq, hvPure] at hget
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget hvc
            subst hget; subst hvc
            dsimp only at hrhs'
            rcases Option.some.inj hrhs' with rfl
            have hSubCan := dynSubstList_vcShiftExpr Δ [v_can] γ_can val
            simp only [List.length, Nat.zero_add, List.singleton_append] at hSubCan
            rw [hSubCan]
            exact ⟨hvCanVal, 0, a_can, hRedCan⟩
          | succ j =>
            exact hTailLet v_can j ent' rhs' v_c hget hipr' hrhs' hvc
        · have hvImp : isExprPureInVcEnv Δ env defPure 0 val = false := Bool.eq_false_iff.mpr hvPure
          refine ⟨v1 :: γ_can, .cons (ScrubSim.refl v1) hsim, ?_, hTailPfs v1⟩
          intro idx ent' rhs' v_c hget hipr' hrhs' hvc
          unfold filterEnvPureRhs at hget
          dsimp only [filterEnvPureRhsAux] at hget
          simp only [hsome, hnpEnt, Bool.false_eq_true, ↓reduceIte, hPureEq, hvImp] at hget
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget; cases hrhs'
          | succ j =>
            exact hTailLet v1 j ent' rhs' v_c hget hipr' hrhs' hvc
  | @pushCases adtId varIdx tyArgs scrut ents facts env pfs hScrutGv hplain _ ih =>
    intro γ1' hlen' hvals' hps' hfacts'
    have hSplitEx : ∃ γ1_pre γ1 : List DynExpr,
        γ1' = γ1_pre ++ γ1 ∧ γ1_pre.length = ents.length ∧ γ1.length = env.length :=
      ⟨γ1'.take ents.length, γ1'.drop ents.length, (List.take_append_drop _ _).symm,
        by simp at hlen' ⊢; omega, by simp at hlen' ⊢; omega⟩
    obtain ⟨γ1_pre, γ1, rfl, hpreLen, hlen⟩ := hSplitEx
    have hvals : ∀ v ∈ γ1, isDynVal v = true :=
      fun v hv => hvals' v (List.mem_append_right _ hv)
    have hpreVals : isDynValList γ1_pre = true := by
      have hpv : ∀ v ∈ γ1_pre, isDynVal v = true :=
        fun v hv => hvals' v (List.mem_append_left _ hv)
      clear hfacts' hps' hvals' hvals hpreLen hlen'
      revert hpv
      induction γ1_pre with
      | nil => intro _; rfl
      | cons v vs ihv =>
        intro hpv
        simp [isDynValList, hpv v List.mem_cons_self,
          ihv (fun u hu => hpv u (List.mem_cons_of_mem _ hu))]
    have hps : ∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
        isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
      intro idx ent v hb hv hp
      have hb' : (ents ++ env.map (shiftBinderEntry Δ ents.length))[ents.length + idx]? =
          some (shiftBinderEntry Δ ents.length ent) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ idx), Nat.add_sub_cancel_left,
            List.getElem?_map, hb]; rfl
      have hv' : (γ1_pre ++ γ1)[ents.length + idx]? = some v := by
        rw [List.getElem?_append_right (by rw [hpreLen]; exact Nat.le_add_right _ idx),
            hpreLen, Nat.add_sub_cancel_left, hv]
      exact hps' (ents.length + idx) (shiftBinderEntry Δ ents.length ent) v hb' hv' (by simpa using hp)
    have hfacts : LocalFactsHold Δ D_rt γ1 facts :=
      unshift_localFactsHold (by
        rw [hpreLen]
        exact fun f hf => hfacts' f (List.mem_append_left _ hf))
    obtain ⟨γ_can, hsim, hlet, hpfs⟩ := ih hlen hvals hps hfacts
    have hcanLen : γ_can.length = env.length := hsim.length_eq.symm.trans hlen
    have hTailLet : ∀ (γ_can_pre : List DynExpr),
        γ_can_pre.length = ents.length →
        ∀ (idx : Nat) (ent' : VcBinderEntry) (rhs' : Expr) (v_c : DynExpr),
          (filterEnvPureRhs Δ defPure (ents ++ env.map (shiftBinderEntry Δ ents.length)))[idx]? = some ent' →
          ent'.isPolyOrRef = false →
          ent'.letRhs? = some rhs' →
          (γ_can_pre ++ γ_can)[idx]? = some v_c →
          EvalPureEq Δ canonDefs (dynSubstList Δ (γ_can_pre ++ γ_can) (eraseExpr rhs')) v_c := by
      intro γ_can_pre hcpre idx ent' rhs' v_c hget hipr' hrhs' hvc
      unfold filterEnvPureRhs at hget
      rw [filterEnvPureRhsAux_append, filterEnvPureRhsAux_prependPlain Δ defPure ents hplain env ents hplain,
          filterEnvPureRhsAux_shiftTail] at hget
      by_cases hlt : idx < ents.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [hplain ent' (List.mem_of_getElem? hget)] at hrhs'; cases hrhs'
      · have hge : ents.length ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hget
        rw [List.getElem?_append_right (hcpre ▸ hge), hcpre] at hvc
        obtain ⟨ent0, hent0, rfl⟩ := List.getElem?_map_some_inv hget
        have hent0' : (filterEnvPureRhs Δ defPure env)[idx - ents.length]? = some ent0 := hent0
        by_cases hm0 : (ents.length == 0) = true
        · have h0 : ents.length = 0 := LawfulBEq.eq_of_beq hm0
          have he0 : γ_can_pre = [] := List.eq_nil_of_length_eq_zero (hcpre.trans h0)
          subst he0
          have hid : shiftBinderEntry Δ 0 ent0 = ent0 := by simp [shiftBinderEntry]
          rw [h0, hid] at hipr' hrhs'
          rw [h0, Nat.sub_zero] at hent0' hvc
          exact hlet idx ent0 rhs' v_c hent0' hipr' hrhs' hvc
        · have hm0f : (ents.length == 0) = false := Bool.eq_false_iff.mpr hm0
          unfold shiftBinderEntry at hipr' hrhs'
          rw [hm0f] at hipr' hrhs'
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hipr' hrhs'
          rcases hrhs' with ⟨rhs0, hr0, rfl⟩
          rw [← hcpre, dynSubstList_vcShiftExpr]
          exact hlet (idx - ents.length) ent0 rhs0 v_c hent0' hipr' hr0 hvc
    have hTailPfs : ∀ (γ_can_pre : List DynExpr) (pf' : VcPathFact),
        γ_can_pre.length = ents.length →
        pf' ∈ filterPurePathFacts Δ (ents ++ env.map (shiftBinderEntry Δ ents.length)) defPure
          (pfs.map (shiftPathFact Δ ents.length)) →
        ∃ aid, FullPathFactAt Δ canonDefs (γ_can_pre ++ γ_can) pf' aid := by
      intro γ_can_pre pf' hcpre hpf'
      rw [filterPurePathFacts_shiftVal] at hpf'
      rcases List.mem_map.mp hpf' with ⟨pf, hpf, rfl⟩
      rw [FullPathFactsHold_iff_forall_mem] at hpfs
      obtain ⟨aid, haid⟩ := hpfs pf hpf
      rw [← hcpre]
      exact ⟨aid, (FullPathFactAt_shiftVal Δ canonDefs γ_can_pre γ_can pf aid).mpr haid⟩
    have hPureScrutEq := isExprPureInVcEnv_vcShiftExpr Δ defPure ents env scrut
    by_cases hsPure : isExprPureInVcEnv Δ env defPure 0 scrut = true
    · have hCases0 := hfacts' (.casesMatch (vcShiftExpr Δ ents.length scrut) adtId varIdx (List.range ents.length))
        (List.mem_append_right _ List.mem_cons_self)
      dsimp only [LocalFactHolds] at hCases0
      rcases hCases0 with ⟨allocOpt, fieldVals, hfvLen, hfvIdx, D0, hD0Pre, σ0, σ1, a0, a1, hstar⟩
      simp only [List.length_range] at hfvLen
      have hfvEq : fieldVals = γ1_pre := by
        apply List.ext_getElem (hfvLen.trans hpreLen.symm)
        intro j hj1 hj2
        have hjM : j < ents.length := hpreLen ▸ hj2
        obtain ⟨idx, hrg, hγj⟩ := hfvIdx j (by simpa using hjM)
        rw [List.getElem?_range hjM] at hrg
        rcases Option.some.inj hrg with rfl
        rw [List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2,
            List.getElem?_eq_getElem hj1, Option.some.injEq] at hγj
        exact hγj.symm
      subst fieldVals
      have hSubRtEq := dynSubstList_vcShiftExpr Δ γ1_pre γ1 scrut
      rw [hpreLen] at hSubRtEq
      rw [hSubRtEq] at hstar
      have hRangeLookup : ∀ (γ_pre : List DynExpr), γ_pre.length = ents.length →
          (List.range ents.length).map (fun idx =>
            if h : idx < (γ_pre ++ γ_can).length then (γ_pre ++ γ_can)[idx] else .lit .nothing) = γ_pre := by
        intro γ_pre hcpre
        apply List.ext_getElem (by simp [hcpre])
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        have hltApp : j < (γ_pre ++ γ_can).length := by simp [hcpre]; omega
        simp only [hltApp, ↓reduceDIte]
        exact List.getElem_append_left hj2
      by_cases hbvarCase : ∃ bIdx, eraseExpr scrut = .bvar bIdx ∧ bIdx < γ1.length
      · obtain ⟨bIdx, hsBvar, hbLt⟩ := hbvarCase
        have hγ1b : dynSubstList Δ γ1 (eraseExpr scrut) = γ1[bIdx]'hbLt := by
          rw [hsBvar]; simp [dynSubstList, dynSubst, dynSubstEnv, hbLt]
        rw [hγ1b] at hstar
        have hvB1 : isDynVal (γ1[bIdx]'hbLt) = true := hvals _ (List.getElem_mem hbLt)
        have hEqCtor : (γ1[bIdx]'hbLt) = .adtCtor adtId varIdx allocOpt γ1_pre :=
          dynStepFnStar_val_eq hvB1 hstar
        have haoSome : ∃ aid_rt, allocOpt = some aid_rt := by
          rw [hEqCtor] at hvB1
          cases allocOpt with
          | none => cases hvB1
          | some aid_rt => exact ⟨aid_rt, rfl⟩
        obtain ⟨aid_rt, rfl⟩ := haoSome
        have hbCanLt : bIdx < γ_can.length := by rw [hcanLen, ← hlen]; exact hbLt
        have hSimElem : ScrubSim (γ1[bIdx]'hbLt) (γ_can[bIdx]'hbCanLt) := by
          have hget1 : γ1[bIdx]? = some (γ1[bIdx]'hbLt) := List.getElem?_eq_getElem hbLt
          clear hTailLet hTailPfs hstar hEqCtor
          suffices ∀ {xs ys : List DynExpr} {k : Nat} {x y : DynExpr},
              List.Forall₂ ScrubSim xs ys → xs[k]? = some x → ys[k]? = some y → ScrubSim x y from
            this hsim hget1 (List.getElem?_eq_getElem hbCanLt)
          intro xs ys k x y hf hx hy
          induction hf generalizing k with
          | nil => simp at hx
          | cons hh _ ihf =>
            cases k with
            | zero =>
              rcases Option.some.inj hx with rfl
              rcases Option.some.inj hy with rfl
              exact hh
            | succ k' => exact ihf hx hy
        rw [hEqCtor] at hSimElem
        obtain ⟨optCan, γ_can_pre, hEqCan, hOptSome, hPreSim⟩ :=
          ScrubSim.purePrimRel.adtCtor_inv hSimElem.symm
        dsimp only [id] at hEqCan
        cases optCan with
        | none => cases hOptSome
        | some aid_can =>
          have hPreSimSymm := forall2_scrubSim_symm hPreSim
          have hcpre : γ_can_pre.length = ents.length := hPreSimSymm.length_eq.symm.trans hpreLen
          refine ⟨γ_can_pre ++ γ_can, forall2_append_scrubSim hPreSimSymm hsim,
            hTailLet γ_can_pre hcpre, ?_⟩
          rw [FullPathFactsHold_iff_forall_mem]
          intro pf' hpf'
          unfold filterPurePathFacts at hpf'
          rw [List.filter_append] at hpf'
          rcases List.mem_append.mp hpf' with h1 | h2
          · exact hTailPfs γ_can_pre pf' hcpre h1
          · dsimp only [List.filter, isPathFactStoreFree] at h2
            rw [hPureScrutEq, hsPure] at h2
            simp only [List.mem_singleton] at h2
            subst h2
            refine ⟨aid_can, ?_⟩
            dsimp only [FullPathFactAt]
            have hSubCan := dynSubstList_vcShiftExpr Δ γ_can_pre γ_can scrut
            rw [hcpre] at hSubCan
            rw [hSubCan, hRangeLookup γ_can_pre hcpre, eraseExpr_vcShiftExpr, hsBvar]
            have hγcanB : dynSubstList Δ γ_can (.bvar bIdx) = .adtCtor adtId varIdx (some aid_can) γ_can_pre := by
              have hb0 : dynSubstList Δ γ_can (.bvar bIdx) = γ_can[bIdx]'hbCanLt := by
                simp [dynSubstList, dynSubst, dynSubstEnv, hbCanLt]
              exact hb0.trans hEqCan
            dsimp only [dynRename]
            split
            · exact hγcanB
            · rename_i hneg
              exfalso; apply hneg; simp [hcpre]; omega
      · have hScrutGvL : dynGvarsBelow D_rt.length (eraseExpr scrut) = true :=
          dynGvarsBelow_mono hLe _ hScrutGv
        obtain ⟨hSubSf, hSubGv⟩ := pureInEnv_subst_wf_len hDefMax hlen hps hsPure hScrutGvL
        have hSubBelow := rtDynStoreFree_defPureBelow hSubSf hSubGv
        obtain ⟨_, hRedRt0⟩ :=
          dynStepFnStar_prefix_to_pureRed_of_rtDynStoreFree hD0Pre hB.defsRtPure hSubBelow hstar
        have hRedRtSome : ∃ a1' aid_rt,
            PureRed Δ D_rt a0 (dynSubstList Δ γ1 (eraseExpr scrut)) a1'
              (.adtCtor adtId varIdx (some aid_rt) γ1_pre) := by
          cases allocOpt with
          | some aid_rt => exact ⟨a1, aid_rt, hRedRt0⟩
          | none =>
            refine ⟨a1 + 1, a1, hRedRt0.trans (PureRed.single rfl fun σ => ?_)⟩
            have hAllVals := dynStepArgList_allVals_of_isDynValList Δ D_rt σ a1 hpreVals
            simp [dynStepFn, hAllVals]
        obtain ⟨a1', aid_rt, hRedRt⟩ := hRedRtSome
        obtain ⟨_, v_tmp, hRedTmp, hSimTmp⟩ :=
          pureDefs_fwd_pureRed hB hRedRt hSubSf hSubGv 0
        have hSimSub := ScrubSim.dynSubstList_congr Δ hsim (ScrubSim.refl (eraseExpr scrut))
        obtain ⟨a_can, v_ctor_can, hRedCan, hSimCan⟩ :=
          hRedTmp.scrubSim (maxDynStoreFreePred_on canonDefs) hSubSf hSimSub 0
        have hCtorSim : ScrubSim (.adtCtor adtId varIdx (some aid_rt) γ1_pre) v_ctor_can :=
          hSimTmp.trans hSimCan
        obtain ⟨optCan, γ_can_pre, hEqCan, hOptSome, hPreSim⟩ :=
          ScrubSim.purePrimRel.adtCtor_inv hCtorSim.symm
        dsimp only [id] at hEqCan
        subst hEqCan
        cases optCan with
        | none => cases hOptSome
        | some aid_can =>
          have hPreSimSymm := forall2_scrubSim_symm hPreSim
          have hcpre : γ_can_pre.length = ents.length := hPreSimSymm.length_eq.symm.trans hpreLen
          refine ⟨γ_can_pre ++ γ_can, forall2_append_scrubSim hPreSimSymm hsim,
            hTailLet γ_can_pre hcpre, ?_⟩
          rw [FullPathFactsHold_iff_forall_mem]
          intro pf' hpf'
          unfold filterPurePathFacts at hpf'
          rw [List.filter_append] at hpf'
          rcases List.mem_append.mp hpf' with h1 | h2
          · exact hTailPfs γ_can_pre pf' hcpre h1
          · dsimp only [List.filter, isPathFactStoreFree] at h2
            rw [hPureScrutEq, hsPure] at h2
            simp only [List.mem_singleton] at h2
            subst h2
            refine ⟨aid_can, ?_⟩
            dsimp only [FullPathFactAt]
            have hSubCan := dynSubstList_vcShiftExpr Δ γ_can_pre γ_can scrut
            rw [hcpre] at hSubCan
            rw [hSubCan, hRangeLookup γ_can_pre hcpre, eraseExpr_vcShiftExpr]
            have hEx : ∃ a0_c a1_c, PureRed Δ canonDefs a0_c
                (dynSubstList Δ γ_can (eraseExpr scrut)) a1_c
                (.adtCtor adtId varIdx (some aid_can) γ_can_pre) := ⟨0, a_can, hRedCan⟩
            cases hs : eraseExpr scrut <;> dsimp only [dynRename] <;> try (rw [← hs]; exact hEx)
            rename_i b0
            split
            · rename_i hltJ
              exfalso
              apply hbvarCase
              refine ⟨b0, hs, ?_⟩
              simp [hcpre, hcanLen] at hltJ; omega
            · rw [← hs]; exact hEx
    · have hsImp : isExprPureInVcEnv Δ env defPure 0 scrut = false := Bool.eq_false_iff.mpr hsPure
      refine ⟨γ1_pre ++ γ_can, forall2_append_scrubSim (forall2_refl_scrubSim γ1_pre) hsim,
        hTailLet γ1_pre hpreLen, ?_⟩
      rw [FullPathFactsHold_iff_forall_mem]
      intro pf' hpf'
      unfold filterPurePathFacts at hpf'
      rw [List.filter_append] at hpf'
      rcases List.mem_append.mp hpf' with h1 | h2
      · exact hTailPfs γ1_pre pf' hpreLen h1
      · dsimp only [List.filter, isPathFactStoreFree] at h2
        rw [hPureScrutEq, hsImp] at h2
        simp at h2

theorem vcGen_castSite_semanticCastSafe
    {Δ : Adts} {R : Refines} {D D_vc : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {facts : List LocalFact}
    {env : List VcBinderEntry} {pathFacts : List VcPathFact}
    {unfolded : Ty} {valExpr condExpr : Expr}
    {raw : RawVc}
    (hDPre : D.map (·.ty) <+: D_vc.map (·.ty))
    (hTypesMatch : VcBinderTypesMatch Δ R Γ env)
    (hFactsDeriv : VcFactsDeriv Δ D.length facts env pathFacts)
    (hValGv : dynGvarsBelow D.length (eraseExpr valExpr) = true)
    (hCondGv : dynGvarsBelow D.length (eraseExpr condExpr) = true)
    (hRawEnv : raw.rawEnv = env)
    (hRawPfs : raw.rawPathFacts = pathFacts)
    (hRawValExpr : raw.valExpr = valExpr)
    (hRawCondExpr : raw.condOnBvar0Expr = condExpr)
    (hRawValSf : raw.isValStoreFree = isExprPureInVcEnv Δ env (storeFreeDefPred D_vc) 0 valExpr)
    (hRawPredSf : raw.isPredicateStoreFree =
      (isExprPureInVcEnv Δ env (storeFreeDefPred D_vc) 1 condExpr &&
        (raw.isValStoreFree || isPureValPredSpec raw.rawActualPred)))
    (hRawActual : raw.rawActualPred =
      valPredOfCoreTy Δ R
        (if isExprPureInVcEnv Δ env (storeFreeDefPred D_vc) 0 valExpr then unfolded
         else
           match synthExpr Δ R D_vc tvars ΓK ΓR Γ (peeledVal valExpr) with
           | .ok t => t
           | .error _ => unfolded))
    (hPredPure : raw.isPredicateStoreFree = true)
    (hDenote : (optimizeVc Δ Δ.toArray D_vc.toArray (storeFreeDefPred D_vc) raw).Denote) :
    SemanticCastSafe Δ R D (eraseDefs D_vc) tvars ΓK ΓR Γ facts unfolded valExpr condExpr := by
  let canonDefs := eraseDefs D_vc
  let defPure := storeFreeDefPred D_vc
  let dMax := maxDynStoreFreePred canonDefs
  have hDefPureOn : DynDefsStoreFreeOn canonDefs defPure := storeFreeDefPred_sound D_vc
  have hDefMax : ∀ j, defPure j = true → dMax j = true :=
    fun j hj => (maxDynStoreFreePred_iff canonDefs j).mpr ⟨defPure, hDefPureOn, hj⟩
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq Δ Δ.toArray D_vc.toArray defPure raw
  have hOptPredPure : (optimizeVc Δ Δ.toArray D_vc.toArray defPure raw).isPredicateStoreFree = true := by
    rw [hOptFields]; exact hPredPure
  have hFiltDenote : RawVc.FilteredDenote Δ canonDefs defPure raw :=
    optimizeVc_filtered_sound
      (@List.toList_toArray _ Δ).symm
      (@List.toList_toArray _ D_vc).symm
      hDefPureOn
      (by rw [hRawEnv, hRawValExpr]; exact hRawValSf)
      (by rw [hRawEnv, hRawCondExpr]; exact hRawPredSf)
      hOptPredPure
      hDenote
  intro hwfΔ hsepΓ hsemΓ hsepUnf hsemUnf k ρT ρK ρR γ1 γ2 w _ _ hT _ hG hWDefs hL hF
  have hDLe : D.length ≤ (wBase w).defs1.length := by
    by_cases hd0 : D.length = 0
    · omega
    · have hltD : D.length - 1 < D.length := by omega
      obtain ⟨v1, _, hd1, _⟩ := hG.1 (D.length - 1) (D[D.length - 1]'hltD) (List.getElem?_eq_getElem hltD)
      have hlt1 : D.length - 1 < (wBase w).defs1.length := (List.getElem?_eq_some_iff.mp hd1).1
      omega
  have hCanEq : (wBase w).canonDefs = canonDefs := hG.2.1
  have hB : PureDefsBridge Δ (wBase w).defs1.length (wBase w).defs1 canonDefs dMax := by
    have hb0 := hWDefs.2.2.2.2
    rwa [hCanEq] at hb0
  have hγ1Len : γ1.length = env.length := hL.1.trans hTypesMatch.1.symm
  have hγ1Vals : ∀ v ∈ γ1, isDynVal v = true := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hiΓ : i < Γ.length := hL.1 ▸ hi
    obtain ⟨v1, _, h1, _, hv1, _⟩ := hL.2.2 i (Γ[i]'hiΓ) (List.getElem?_eq_getElem hiΓ)
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h1
    subst h1; exact hv1
  have hPureSlot1 : ∀ (idx : Nat) ent v, env[idx]? = some ent → γ1[idx]? = some v → isPureVcBinder ent = true →
      isDynVal v = true ∧ (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
    intro idx ent v hb hv hp
    have hiEnv : idx < env.length := (List.getElem?_eq_some_iff.mp hb).1
    have hiΓ : idx < Γ.length := hTypesMatch.1 ▸ hiEnv
    obtain ⟨v1, v2, hv1, _, _, _, hint⟩ := hL.2.2 idx (Γ[idx]'hiΓ) (List.getElem?_eq_getElem hiΓ)
    rw [hv] at hv1; rcases Option.some.inj hv1 with rfl
    unfold isPureVcBinder at hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hsemt := wfSemTy_of_getElem hsemΓ (List.getElem?_eq_getElem hiΓ)
    have hrect : wfRecDistinct (Γ[idx]'hiΓ) = true := by
      unfold WfSemTy WfSemPreTy at hsemt
      simp only [Bool.and_eq_true] at hsemt
      exact hsemt.1.1.2
    have hmut : wfMuValClosed (Γ[idx]'hiΓ) = true := by
      unfold WfSemTy at hsemt
      simp only [Bool.and_eq_true] at hsemt
      exact hsemt.2
    rcases hTypesMatch.2 idx ent (Γ[idx]'hiΓ) hb (List.getElem?_eq_getElem hiΓ) hrect hmut with hipr | hany | hmod
    · rw [hipr] at hp; cases hp.1
    · rw [hany] at hp; cases hp.2
    · have hpCore : isPureValPredSpec (valPredOfCoreTy Δ R (Γ[idx]'hiΓ)) = true := by
        rw [← isPureValPredSpec_of_modTyEq hmod]; exact hp.2
      exact pureBase_wf hwfΔ (Γ[idx]'hiΓ) hpCore hsemt hint
  obtain ⟨γ_can, hSimEnv, hLetCan, hPfsCan⟩ :=
    vcFactsDeriv_to_canonEnv hDLe hDefMax hB hFactsDeriv hγ1Len hγ1Vals hPureSlot1 hF
  have hγcanLen : γ_can.length = env.length := hSimEnv.length_eq.symm.trans hγ1Len
  have hFiltBinders : FullBindersHold Δ canonDefs
      (filterEnvPureRhs Δ defPure env) γ_can (filterEnvPureRhs Δ defPure env) γ_can := by
    rw [FullBindersHold_iff_forall_getElem? Δ canonDefs _ _
        ((filterEnvPureRhs_length Δ defPure env).trans hγcanLen.symm)]
    intro idx ent' v_can hgetF hvCan
    have hiF : idx < (filterEnvPureRhs Δ defPure env).length :=
      (List.getElem?_eq_some_iff.mp hgetF).1
    have hiEnv : idx < env.length := (filterEnvPureRhs_length Δ defPure env) ▸ hiF
    have hiΓ : idx < Γ.length := hTypesMatch.1 ▸ hiEnv
    have hentF_props : ∃ ent, env[idx]? = some ent ∧
        ent'.isPolyOrRef = ent.isPolyOrRef ∧ ent'.predSpec = ent.predSpec := by
      unfold filterEnvPureRhs at hgetF
      clear hLetCan hPfsCan hFiltDenote
      suffices ∀ (es : List VcBinderEntry) (k0 : Nat) (e' : VcBinderEntry),
          (filterEnvPureRhsAux Δ env defPure es)[k0]? = some e' →
          ∃ e0, es[k0]? = some e0 ∧ e'.isPolyOrRef = e0.isPolyOrRef ∧ e'.predSpec = e0.predSpec from
        this env idx ent' hgetF
      intro es
      induction es with
      | nil => intro _ _ h; simp [filterEnvPureRhsAux] at h
      | cons e0 rest ihes =>
        intro k0 e' h
        cases k0 with
        | zero =>
          dsimp only [filterEnvPureRhsAux, List.getElem?_cons_zero] at h
          rcases Option.some.inj h with rfl
          refine ⟨e0, rfl, ?_, ?_⟩
          · cases e0.letRhs?
            · rfl
            · dsimp only; split <;> rfl
          · cases e0.letRhs?
            · rfl
            · dsimp only; split <;> rfl
        | succ k' => exact ihes k' e' h
    obtain ⟨ent, hent, hiprEq, hpredEq⟩ := hentF_props
    obtain ⟨v1, v2, hv1, _, hv1Val, _, hint⟩ := hL.2.2 idx (Γ[idx]'hiΓ) (List.getElem?_eq_getElem hiΓ)
    have hvSim : ScrubSim v1 v_can := by
      clear hLetCan hPfsCan hFiltDenote
      suffices ∀ {xs ys : List DynExpr} {k0 : Nat} {x y : DynExpr},
          List.Forall₂ ScrubSim xs ys → xs[k0]? = some x → ys[k0]? = some y → ScrubSim x y from
        this hSimEnv hv1 hvCan
      intro xs ys k0 x y hf hx hy
      induction hf generalizing k0 with
      | nil => simp at hx
      | cons hh _ ihf =>
        cases k0 with
        | zero =>
          rcases Option.some.inj hx with rfl; rcases Option.some.inj hy with rfl; exact hh
        | succ k' => exact ihf hx hy
    unfold FullBinderAt
    by_cases hipr' : ent'.isPolyOrRef = true
    · simp only [hipr', ↓reduceIte]
      rw [← hvSim.isDynVal_eq]; exact hv1Val
    · simp only [hipr', Bool.false_eq_true, ↓reduceIte]
      have hipr : ent.isPolyOrRef = false := Bool.eq_false_iff.mpr (fun h => hipr' (hiprEq.trans h))
      have hPred1 : FullValPredHolds Δ canonDefs env γ1 ent.predSpec v1 := by
        have hsemt := wfSemTy_of_getElem hsemΓ (List.getElem?_eq_getElem hiΓ)
        have hrect : wfRecDistinct (Γ[idx]'hiΓ) = true := by
          unfold WfSemTy WfSemPreTy at hsemt
          simp only [Bool.and_eq_true] at hsemt
          exact hsemt.1.1.2
        have hmut : wfMuValClosed (Γ[idx]'hiΓ) = true := by
          unfold WfSemTy at hsemt
          simp only [Bool.and_eq_true] at hsemt
          exact hsemt.2
        rcases hTypesMatch.2 idx ent (Γ[idx]'hiΓ) hent (List.getElem?_eq_getElem hiΓ) hrect hmut with h1 | hany | hmod
        · rw [hipr] at h1; cases h1
        · rw [hany]; exact hv1Val
        · have hsepT : SepTy ΓK ΓR (Γ[idx]'hiΓ) = true := by
            clear hLetCan hPfsCan hFiltDenote
            suffices ∀ {ts : List Ty} {ty : Ty}, SepTyList ΓK ΓR ts = true → ty ∈ ts → SepTy ΓK ΓR ty = true from
              this hsepΓ (List.getElem_mem hiΓ)
            intro ts ty hs hm
            induction ts with
            | nil => cases hm
            | cons t0 rest iht =>
              simp only [SepTyList, Bool.and_eq_true] at hs
              rcases List.mem_cons.mp hm with rfl | htl
              · exact hs.1
              · exact iht hs.2 htl
          have hCore1 := interpSlice_to_fullValPredHolds hwfΔ hT hB hWDefs.2.1 hPureSlot1
            (Γ[idx]'hiΓ) hsepT hsemt hint
          exact FullValPredHolds_of_modTyEq (valPredModTyEq_symm hmod) hCore1
      have hPredCanRaw : FullValPredHolds Δ canonDefs env γ_can ent'.predSpec v_can := by
        rw [hpredEq]
        exact FullValPredHolds_scrubSim hSimEnv
          (fun j b u hb hu hp => (hPureSlot1 j b u hb hu hp).2.1)
          ent.predSpec hvSim hPred1
      have hPredCan : FullValPredHolds Δ canonDefs (filterEnvPureRhs Δ defPure env) γ_can ent'.predSpec v_can :=
        (FullValPredHolds_filterEnvPureRhs Δ canonDefs defPure env γ_can ent'.predSpec v_can).mpr hPredCanRaw
      cases hr : ent'.letRhs? with
      | none => exact hPredCan
      | some rhs =>
        exact ⟨hPredCan, hLetCan idx ent' rhs v_can hgetF (Bool.eq_false_iff.mpr hipr') hr hvCan⟩
  have hCondPure : isExprPureInVcEnv Δ env defPure 1 condExpr = true := by
    rw [hRawPredSf] at hPredPure
    simp only [Bool.and_eq_true] at hPredPure
    exact hPredPure.1
  have hGoalAtCan := hFiltDenote γ_can (by rw [hRawEnv]; exact hγcanLen)
    (by rw [hRawEnv]; exact hFiltBinders)
    (by rw [hRawEnv, hRawPfs]; exact hPfsCan)
  rw [hRawValExpr, hRawCondExpr] at hGoalAtCan
  let L := (wBase w).defs1.length
  have hValGvL : dynGvarsBelow L (eraseExpr valExpr) = true := dynGvarsBelow_mono hDLe _ hValGv
  have hCondGvL : dynGvarsBelow L (eraseExpr condExpr) = true := dynGvarsBelow_mono hDLe _ hCondGv
  have hScrubMem := scrubVcEnvVals_elem_wf_len (L := L) dMax hγ1Len hPureSlot1
  have hScrubSf : dynExprListStoreFreeParam true dMax (scrubVcEnvVals env γ1) = true := by
    rw [dynExprListStoreFreeParam_iff_forall]; exact fun u hu => (hScrubMem u hu).1
  have hScrubGv : dynGvarsBelowList L (scrubVcEnvVals env γ1) = true := by
    rw [dynGvarsBelowList_iff_forall]; exact fun u hu => (hScrubMem u hu).2
  cases hValCase : raw.isValStoreFree with
  | true =>
    left
    rw [hValCase] at hGoalAtCan
    simp only [↓reduceIte] at hGoalAtCan
    have hValPure : isExprPureInVcEnv Δ env defPure 0 valExpr = true := by
      rw [← hRawValSf]; exact hValCase
    have hLetSf1 : rtDynStoreFree dMax
        (dynSubstList Δ γ1 (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) = true := by
      rw [dynSubstList_let_eq_scrub_of_pure γ1 hValPure hCondPure]
      unfold isExprPureInVcEnv isDynExprPureInVcEnv at hValPure hCondPure
      simp only [Bool.and_eq_true] at hValPure hCondPure
      have hvSf := dynExprStoreFreeParam_mono true hDefMax _
        (dynExprStoreFreeGiven_implies_param true defPure hValPure.1)
      have hcSf := dynExprStoreFreeParam_mono true hDefMax _
        (dynExprStoreFreeGiven_implies_param true defPure hCondPure.1)
      exact dynExprStoreFreeParam_dynSubstList true dMax Δ hScrubSf
        (by simp [dynExprStoreFreeParam, hvSf, hcSf])
    have hLetGv1 : dynGvarsBelow L
        (dynSubstList Δ γ1 (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) = true := by
      rw [dynSubstList_let_eq_scrub_of_pure γ1 hValPure hCondPure]
      exact dynGvarsBelow_dynSubstList Δ hScrubGv (by simp [dynGvarsBelow, hValGvL, hCondGvL])
    have hSimLet : ScrubSim
        (dynSubstList Δ γ_can (.let_ (eraseExpr valExpr) (eraseExpr condExpr)))
        (dynSubstList Δ γ1 (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) :=
      ScrubSim.dynSubstList_congr Δ (forall2_scrubSim_symm hSimEnv) (ScrubSim.refl _)
    have hLetSfCan : rtDynStoreFree dMax
        (dynSubstList Δ γ_can (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) = true := by
      rw [hSimLet.rtDynStoreFree_eq]; exact hLetSf1
    have hEvalCan1 : EvalPureTrue Δ canonDefs
        (dynSubstList Δ γ1 (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) :=
      hGoalAtCan.scrubSim (maxDynStoreFreePred_on canonDefs) hLetSfCan hSimLet
    have hEvalRt1 : EvalPureTrue Δ (wBase w).defs1
        (dynSubstList Δ γ1 (.let_ (eraseExpr valExpr) (eraseExpr condExpr))) :=
      (pureDefs_evalPureTrue_iff hB hLetSf1 hLetGv1).mpr hEvalCan1
    have hLetBelow := rtDynStoreFree_defPureBelow hLetSf1 hLetGv1
    dsimp only [dynSubstList, dynSubst] at hLetBelow hEvalRt1
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hLetBelow
    exact ⟨defPureBelow L dMax, hB.defsRtPure, hLetBelow.1, hLetBelow.2, hEvalRt1⟩
  | false =>
    right
    rw [hValCase] at hGoalAtCan
    simp only [Bool.false_eq_true, ↓reduceIte] at hGoalAtCan
    have hValImp : isExprPureInVcEnv Δ env defPure 0 valExpr = false := by
      rw [← hRawValSf]; exact hValCase
    have hPureActual : isPureValPredSpec raw.rawActualPred = true := by
      rw [hRawPredSf, hValCase] at hPredPure
      simp only [Bool.false_or, Bool.and_eq_true] at hPredPure
      exact hPredPure.2
    intro j hj w' σ1' _ a1' v1 v2 hkeep _ _ _ _ hintUnf hPeel
    have hDefsEq : (wBase w').defs1 = (wBase w).defs1 := by
      simpa only [wBase_truncLe] using hkeep.2.1
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F :=
      fun F hFmem m hm => hT F hFmem m (Nat.le_trans hm hj)
    have hB' : PureDefsBridge Δ (wBase w').defs1.length (wBase w').defs1 canonDefs dMax := by
      rwa [hDefsEq]
    have hDefsVal' : ∀ (i : Nat) d1, (wBase w').defs1[i]? = some d1 → isDynVal d1 = true := by
      rw [hDefsEq]; exact hWDefs.2.1
    have hActual1 : FullValPredHolds Δ canonDefs raw.rawEnv γ1 raw.rawActualPred v1 := by
      rw [hRawEnv, hRawActual, hValImp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hSynPeel : synthExpr Δ R D_vc tvars ΓK ΓR Γ (peeledVal valExpr) with
      | ok t_peel =>
        obtain ⟨hsepP, hsemP, hintP⟩ := hPeel D_vc t_peel hDPre hSynPeel
        exact interpSlice_to_fullValPredHolds hwfΔ hTj hB' hDefsVal' hPureSlot1 t_peel hsepP hsemP hintP
      | error _ =>
        exact interpSlice_to_fullValPredHolds hwfΔ hTj hB' hDefsVal' hPureSlot1 unfolded hsepUnf hsemUnf hintUnf
    have hActualCan : FullValPredHolds Δ canonDefs raw.rawEnv γ_can raw.rawActualPred v1 := by
      rw [hRawEnv] at hActual1 ⊢
      exact FullValPredHolds_scrubSim hSimEnv
        (fun idx b u hb hu hp => (hPureSlot1 idx b u hb hu hp).2.1)
        raw.rawActualPred (ScrubSim.refl v1) hActual1
    have hEvalCondCan := hGoalAtCan v1 hActualCan
    obtain ⟨_, hv1Sf, hv1Nr, _⟩ := FullValPredHolds_pure_wf _ hPureActual hActual1
    have hCondSf1 : rtDynStoreFree dMax
        (dynSubstList Δ (v1 :: γ1) (eraseExpr condExpr)) = true := by
      rw [dynSubstList_cons_eq_scrub_of_pure v1 γ1 hCondPure]
      unfold isExprPureInVcEnv isDynExprPureInVcEnv at hCondPure
      simp only [Bool.and_eq_true] at hCondPure
      have hcSf := dynExprStoreFreeParam_mono true hDefMax _
        (dynExprStoreFreeGiven_implies_param true defPure hCondPure.1)
      have hConsSf : dynExprListStoreFreeParam true dMax (v1 :: scrubVcEnvVals env γ1) = true := by
        simp [dynExprListStoreFreeParam, hv1Sf dMax, hScrubSf]
      exact dynExprStoreFreeParam_dynSubstList true dMax Δ hConsSf hcSf
    have hCondGv1 : dynGvarsBelow L
        (dynSubstList Δ (v1 :: γ1) (eraseExpr condExpr)) = true := by
      rw [dynSubstList_cons_eq_scrub_of_pure v1 γ1 hCondPure]
      have hConsGv : dynGvarsBelowList L (v1 :: scrubVcEnvVals env γ1) = true := by
        simp [dynGvarsBelowList, noDynCodeRefs_implies_dynGvarsBelow L v1 hv1Nr, hScrubGv]
      exact dynGvarsBelow_dynSubstList Δ hConsGv hCondGvL
    have hSimCond : ScrubSim
        (dynSubstList Δ (v1 :: γ_can) (eraseExpr condExpr))
        (dynSubstList Δ (v1 :: γ1) (eraseExpr condExpr)) :=
      ScrubSim.dynSubstList_congr Δ (.cons (ScrubSim.refl v1) (forall2_scrubSim_symm hSimEnv)) (ScrubSim.refl _)
    have hCondSfCan : rtDynStoreFree dMax
        (dynSubstList Δ (v1 :: γ_can) (eraseExpr condExpr)) = true := by
      rw [hSimCond.rtDynStoreFree_eq]; exact hCondSf1
    have hEvalCond1 : EvalPureTrue Δ canonDefs
        (dynSubstList Δ (v1 :: γ1) (eraseExpr condExpr)) :=
      hEvalCondCan.scrubSim (maxDynStoreFreePred_on canonDefs) hCondSfCan hSimCond
    have hEvalCondRt : EvalPureTrue Δ (wBase w').defs1
        (dynSubstList Δ (v1 :: γ1) (eraseExpr condExpr)) := by
      rw [hDefsEq]
      exact (pureDefs_evalPureTrue_iff hB hCondSf1 hCondGv1).mpr hEvalCond1
    exact hEvalCondRt.toEvalReadOnlyTrue σ1' a1'

private def upgradeCastMatch : Expr → (Nat → Expr → Expr) → Expr :=
  fun e goChild =>
    match e with
    | .unverifiedCast ty lbl val cond => .verifiedCast ty lbl (goChild 0 val) cond
    | _ => e

private theorem mem_stepAstPaths_iff (stepIdx : Nat) (paths : List AstPath) (tl : AstPath) :
    tl ∈ stepAstPaths stepIdx paths ↔ (stepIdx :: tl) ∈ paths := by
  unfold stepAstPaths
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hfm⟩
    cases p with
    | nil => cases hfm
    | cons h t =>
      by_cases heq : h == stepIdx
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hfm
        subst hfm
        rw [LawfulBEq.eq_of_beq heq] at hp
        exact hp
      · simp [heq] at hfm
  · intro hp
    exact ⟨stepIdx :: tl, hp, by simp⟩

private theorem mem_stepAstPaths2_iff (s0 s1 : Nat) (paths : List AstPath) (tl : AstPath) :
    tl ∈ stepAstPaths2 s0 s1 paths ↔ (s0 :: s1 :: tl) ∈ paths := by
  unfold stepAstPaths2
  rw [mem_stepAstPaths_iff, mem_stepAstPaths_iff]

private theorem hasEmptyPath_iff (paths : List AstPath) :
    hasEmptyPath paths = true ↔ [] ∈ paths := by
  unfold hasEmptyPath
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hemp⟩
    cases p with
    | nil => exact hp
    | cons _ _ => cases hemp
  · intro h
    exact ⟨[], h, rfl⟩

private theorem maxAstPathLen_mem {paths : List AstPath} {p : AstPath} (hp : p ∈ paths) :
    p.length ≤ maxAstPathLen paths := by
  induction paths with
  | nil => cases hp
  | cons q qs ih =>
    dsimp only [maxAstPathLen]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem maxAstPathLen_lt_step (stepIdx : Nat) {paths : List AstPath} {fuel : Nat}
    (hne : ∃ tl, tl ∈ stepAstPaths stepIdx paths)
    (h : maxAstPathLen paths < fuel + 1) :
    maxAstPathLen (stepAstPaths stepIdx paths) < fuel := by
  obtain ⟨tl0, htl0⟩ := hne
  have hm0 := (mem_stepAstPaths_iff stepIdx paths tl0).mp htl0
  have hl0 := maxAstPathLen_mem hm0
  have hpos : 0 < fuel := by simp only [List.length_cons] at hl0; omega
  have hall : ∀ (ps : List AstPath), (∀ q ∈ ps, q.length < fuel) → maxAstPathLen ps < fuel := by
    intro ps hq
    induction ps with
    | nil => dsimp only [maxAstPathLen]; exact hpos
    | cons q qs ih =>
      dsimp only [maxAstPathLen]
      exact Nat.max_lt.mpr ⟨hq q List.mem_cons_self, ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))⟩
  refine hall _ (fun tl htl => ?_)
  have hm := (mem_stepAstPaths_iff stepIdx paths tl).mp htl
  have hl := maxAstPathLen_mem hm
  simp only [List.length_cons] at hl
  omega

private theorem transformExprAtPathsFuel_empty (onMatch : Expr → (Nat → Expr → Expr) → Expr) :
    ∀ (fuel : Nat) (e : Expr), transformExprAtPathsFuel onMatch fuel [] e = e
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem collectRawVcsInExprFuel_decomp
    (Δ : Adts) (R : Refines) (D_vc : Defs) (defPure : Nat → Bool) :
    ∀ (fuel : Nat) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
      (env : List VcBinderEntry) (pathFacts : List VcPathFact)
      (e : Expr) (st : Nat × List RawVc) (curAbsPath : AstPath),
      ∃ sfx : List RawVc,
        (collectRawVcsInExprFuel fuel Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts e st curAbsPath).2 =
          sfx ++ st.2 ∧
        ∀ raw ∈ sfx, ∃ rel, raw.castPath = curAbsPath ++ rel
  | 0, _, _, _, _, _, _, _, _, _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | fuel + 1, tvars, ΓK, ΓR, Γ, env, pathFacts, e, st, curAbsPath => by
    unfold collectRawVcsInExprFuel
    by_cases hnc : (!exprHasRefineCast e) = true
    · simp only [hnc, ↓reduceIte]
      exact ⟨[], rfl, fun _ h => nomatch h⟩
    · simp only [hnc, Bool.false_eq_true, ↓reduceIte]
      have hChild : ∀ (idx : Nat) (tD : Nat) (gK gR : List (List ColKey)) (gV : List Ty)
          (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr) (cur : Nat × List RawVc)
          (sfxPre : List RawVc),
          cur.2 = sfxPre ++ st.2 →
          (∀ r ∈ sfxPre, ∃ rel, r.castPath = curAbsPath ++ rel) →
          ∃ sfxOut,
            (collectRawVcsInExprFuel fuel Δ R D_vc defPure tD gK gR gV ev pfs ce cur (curAbsPath ++ [idx])).2 =
              sfxOut ++ st.2 ∧
            ∀ r ∈ sfxOut, ∃ rel, r.castPath = curAbsPath ++ rel := by
        intro idx tD gK gR gV ev pfs ce cur sfxPre hcur hpre
        obtain ⟨sfx1, heq1, hrel1⟩ :=
          collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuel tD gK gR gV ev pfs ce cur (curAbsPath ++ [idx])
        refine ⟨sfx1 ++ sfxPre, by rw [heq1, hcur, List.append_assoc], fun r hr => ?_⟩
        rcases List.mem_append.mp hr with h1 | h2
        · obtain ⟨rel1, hr1⟩ := hrel1 r h1
          exact ⟨idx :: rel1, by rw [hr1, List.append_assoc]; rfl⟩
        · exact hpre r h2
      have hFold : ∀ {α : Type} (xs : List α) (f : (Nat × List RawVc) → α → (Nat × List RawVc))
          (cur : Nat × List RawVc) (sfxPre : List RawVc),
          cur.2 = sfxPre ++ st.2 →
          (∀ r ∈ sfxPre, ∃ rel, r.castPath = curAbsPath ++ rel) →
          (∀ (c : Nat × List RawVc) (x : α) (sp : List RawVc),
            x ∈ xs →
            c.2 = sp ++ st.2 →
            (∀ r ∈ sp, ∃ rel, r.castPath = curAbsPath ++ rel) →
            ∃ so, (f c x).2 = so ++ st.2 ∧ ∀ r ∈ so, ∃ rel, r.castPath = curAbsPath ++ rel) →
          ∃ sfxAll, (xs.foldl f cur).2 = sfxAll ++ st.2 ∧
            ∀ r ∈ sfxAll, ∃ rel, r.castPath = curAbsPath ++ rel := by
        intro α xs
        induction xs with
        | nil => intro _ _ sfxPre hc hp _; exact ⟨sfxPre, hc, hp⟩
        | cons x rest ih =>
          intro f cur sfxPre hc hp hstep
          obtain ⟨so1, h1, hp1⟩ := hstep cur x sfxPre List.mem_cons_self hc hp
          exact ih f (f cur x) so1 h1 hp1 (fun c y sp hy => hstep c y sp (List.mem_cons_of_mem _ hy))
      cases e with
      | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
        exact ⟨[], rfl, fun _ h => nomatch h⟩
      | lam _ body =>
        exact hChild 0 _ _ _ _ _ _ body st [] rfl (fun _ h => nomatch h)
      | methVal _ fnBody =>
        exact hChild 0 _ _ _ _ _ _ fnBody st [] rfl (fun _ h => nomatch h)
      | tyLam body =>
        exact hChild 0 _ _ _ _ _ _ body st [] rfl (fun _ h => nomatch h)
      | keyLam _ body =>
        exact hChild 0 _ _ _ _ _ _ body st [] rfl (fun _ h => nomatch h)
      | rowLam _ body =>
        exact hChild 0 _ _ _ _ _ _ body st [] rfl (fun _ h => nomatch h)
      | verifiedCast _ _ valExpr _ =>
        exact hChild 0 _ _ _ _ _ _ valExpr st [] rfl (fun _ h => nomatch h)
      | let_ _ val body =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ val st [] rfl (fun _ h => nomatch h)
        exact hChild 1 _ _ _ _ _ _ body _ s1 h1 hp1
      | if_ c t eb =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ c st [] rfl (fun _ h => nomatch h)
        obtain ⟨s2, h2, hp2⟩ := hChild 1 _ _ _ _ _ _ t _ s1 h1 hp1
        exact hChild 2 _ _ _ _ _ _ eb _ s2 h2 hp2
      | unverifiedCast castTy _ valExpr condExpr =>
        cases castTy with
        | refine rId _ _ unfolded =>
          dsimp only
          cases (R[rId]?).bind (·.predDefIdx) with
          | some _ =>
            dsimp only
            refine hChild 0 _ _ _ _ _ _ valExpr _ [_] rfl ?_
            intro r hr
            simp only [List.mem_singleton] at hr
            subst hr
            exact ⟨[], (List.append_nil curAbsPath).symm⟩
          | none =>
            dsimp only
            obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ valExpr st [] rfl (fun _ h => nomatch h)
            exact hChild 1 _ _ _ _ _ _ condExpr _ s1 h1 hp1
        | _ =>
          obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ valExpr st [] rfl (fun _ h => nomatch h)
          exact hChild 1 _ _ _ _ _ _ condExpr _ s1 h1 hp1
      | cases_ adtId tyArgs _ scrut branches elseBr =>
        cases elseBr with
        | none =>
          obtain ⟨s0, h0, hp0⟩ := hChild 0 tvars ΓK ΓR Γ env pathFacts scrut st [] rfl (fun _ h => nomatch h)
          exact hFold (enumList branches) _ _ s0 h0 hp0
            (fun c p sp _ hc hsp => hChild (p.1 + 1) _ _ _ _ _ _ p.2.2 c sp hc hsp)
        | some eb =>
          let stepBr := fun (stCur : Nat × List RawVc) ((bi, (varIdx, brBody)) : Nat × Nat × Expr) =>
            let vdecl? := Δ[adtId]?.bind (fun d => d.variants[varIdx]?)
            let inst := match vdecl? with | some vd => instantiateVariantFields vd tyArgs | none => []
            let m := inst.length
            let hasMutField := match vdecl? with
              | some vd => vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
              | none => false
            let shiftedInst := inst.map (shiftValTy m)
            let Γ_br := shiftedInst ++ Γ.map (shiftValTy m)
            let env' := env.map (shiftBinderEntry Δ m)
            let pfsShift := pathFacts.map (shiftPathFact Δ m)
            let pfs' : List VcPathFact :=
              if hasMutField then pfsShift
              else pfsShift ++ [VcPathFact.casesMatch (vcShiftExpr Δ m scrut) adtId varIdx tyArgs (List.range m)]
            let fieldEntries : List VcBinderEntry :=
              shiftedInst.map (fun ft =>
                let ipr := hasMutField || isPolyOrRefCoreTy ft
                { isUserBinder := true
                  rawName := none
                  isPolyOrRef := ipr
                  predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R ft
                  letRhs? := none })
            collectRawVcsInExprFuel fuel Δ R D_vc defPure tvars ΓK ΓR Γ_br (fieldEntries ++ env') pfs'
              brBody stCur (curAbsPath ++ [bi + 1])
          obtain ⟨s0, h0, hp0⟩ := hChild 0 tvars ΓK ΓR Γ env pathFacts scrut st [] rfl (fun _ h => nomatch h)
          obtain ⟨sB, hB, hpB⟩ := hFold (enumList branches) stepBr _ s0 h0 hp0
            (fun c p sp _ hc hsp => hChild (p.1 + 1) _ _ _ _ _ _ p.2.2 c sp hc hsp)
          exact hChild (branches.length + 1) _ _ _ _ _ _ eb _ sB hB hpB
      | letrec sigs bodies body =>
        let k := sigs.length
        let Γ_rec := (sigRecTys sigs).map (shiftValTy k) ++ Γ.map (shiftValTy k)
        let recEntries : List VcBinderEntry := sigs.map (fun (pbs, _, _) =>
          { isUserBinder := true, rawName := none, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
        let stepBody := fun (stCur : Nat × List RawVc) ((bi, bExpr) : Nat × Expr) =>
          let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
          let (nt, _, _) := countPolyBinders pbs
          let (tvars_b, ΓK_b, ΓR_b, Γ_rec_b) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
          let m := ps.length
          let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
          let Γ_body := instPs ++ Γ_rec_b.map (shiftValTy m)
          let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
          let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
          let paramEntries : List VcBinderEntry :=
            instPs.map (fun pt =>
              let ipr := isPolyOrRefCoreTy pt
              { isUserBinder := true
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
                letRhs? := none })
          collectRawVcsInExprFuel fuel Δ R D_vc defPure tvars_b ΓK_b ΓR_b Γ_body
            (paramEntries ++ recEntries ++ envShift) pfsShift bExpr stCur (curAbsPath ++ [bi])
        obtain ⟨sB, hB, hpB⟩ := hFold (enumList bodies) stepBody st [] rfl (fun _ h => nomatch h)
          (fun c p sp _ hc hsp => hChild p.1 _ _ _ _ _ _ p.2 c sp hc hsp)
        exact hChild bodies.length _ _ _ _ _ _ body _ sB hB hpB
      | recLam _ bodies _ _ =>
        exact hFold (enumList bodies) _ st [] rfl (fun _ h => nomatch h)
          (fun c p sp _ hc hsp => hChild p.1 _ _ _ _ _ _ p.2 c sp hc hsp)
      | tyApp x _ | keyApp x _ | rowApp x _ | fold _ x | unfold x
      | tupleGet x _ | instFields x _ | getField x _ | getFieldDirect x _
      | rowColCount x | tableEmpty1 x _ | tableEmptyFromRow x | tableLen x | tableColCount x | tableEmpty x
      | allocRef _ x | deref x | rawArrayLen x | isAdt _ x | isVariant _ _ x | sub x _ | raise x =>
        exact hChild 0 _ _ _ _ _ _ x st [] rfl (fun _ h => nomatch h)
      | rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
      | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
      | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
      | asTag _ a b | seq a b | tryCatch a b =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ a st [] rfl (fun _ h => nomatch h)
        exact hChild 1 _ _ _ _ _ _ b _ s1 h1 hp1
      | tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c | rawArraySet a b c =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ a st [] rfl (fun _ h => nomatch h)
        obtain ⟨s2, h2, hp2⟩ := hChild 1 _ _ _ _ _ _ b _ s1 h1 hp1
        exact hChild 2 _ _ _ _ _ _ c _ s2 h2 hp2
      | tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
        exact hFold (enumList es) _ st [] rfl (fun _ h => nomatch h)
          (fun c p sp _ hc hsp => hChild p.1 _ _ _ _ _ _ p.2 c sp hc hsp)
      | record _ fs | rowLit _ fs =>
        exact hFold (enumList fs) _ st [] rfl (fun _ h => nomatch h)
          (fun c p sp _ hc hsp => hChild p.1 _ _ _ _ _ _ p.2.2 c sp hc hsp)
      | recExtend base updates =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ base st [] rfl (fun _ h => nomatch h)
        exact hFold (enumList updates) _ _ s1 h1 hp1
          (fun c p sp _ hc hsp => hChild (p.1 + 1) _ _ _ _ _ _ p.2.2 c sp hc hsp)
      | tableRow tbl args | tableSelect tbl args | app tbl args =>
        obtain ⟨s1, h1, hp1⟩ := hChild 0 _ _ _ _ _ _ tbl st [] rfl (fun _ h => nomatch h)
        exact hFold (enumList args) _ _ s1 h1 hp1
          (fun c p sp _ hc hsp => hChild (p.1 + 1) _ _ _ _ _ _ p.2 c sp hc hsp)
      | tableLit _ _ _ rows =>
        exact hFold (enumList rows) _ st [] rfl (fun _ h => nomatch h)
          (fun cR pR spR _ hcR hspR =>
            hFold (enumList pR.2) _ cR spR hcR hspR (fun cC pC spC _ hcC hspC => by
              obtain ⟨s1, heq1, hrel1⟩ :=
                collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuel tvars ΓK ΓR Γ env pathFacts
                  pC.2 cC (curAbsPath ++ [pR.1, pC.1])
              refine ⟨s1 ++ spC, by rw [heq1, hcC, List.append_assoc], fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h1 | h2
              · obtain ⟨rel1, hr1⟩ := hrel1 r h1
                exact ⟨pR.1 :: pC.1 :: rel1, by rw [hr1, List.append_assoc]; rfl⟩
              · exact hspC r h2))

private def ApprovedInSfx
    (Δ : Adts) (D_vc : Defs)
    (curAbsPath : AstPath) (sfx : List RawVc) (paths : List AstPath) : Prop :=
  ∀ rel ∈ paths, ∃ raw ∈ sfx,
    raw.castPath = curAbsPath ++ rel ∧
    raw.isPredicateStoreFree = true ∧
    (optimizeVc Δ Δ.toArray D_vc.toArray (storeFreeDefPred D_vc) raw).Denote

private theorem maxAstPathLen_lt_step2 (s0 s1 : Nat) {paths : List AstPath} {fuel : Nat}
    (hne : ∃ tl, tl ∈ stepAstPaths2 s0 s1 paths)
    (h : maxAstPathLen paths < fuel + 1) :
    maxAstPathLen (stepAstPaths2 s0 s1 paths) < fuel := by
  obtain ⟨tl0, htl0⟩ := hne
  have hm0 := (mem_stepAstPaths2_iff s0 s1 paths tl0).mp htl0
  have hl0 := maxAstPathLen_mem hm0
  have hpos : 0 < fuel := by simp only [List.length_cons] at hl0; omega
  have hall : ∀ (ps : List AstPath), (∀ q ∈ ps, q.length < fuel) → maxAstPathLen ps < fuel := by
    intro ps hq
    induction ps with
    | nil => dsimp only [maxAstPathLen]; exact hpos
    | cons q qs ih =>
      dsimp only [maxAstPathLen]
      exact Nat.max_lt.mpr ⟨hq q List.mem_cons_self, ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))⟩
  refine hall _ (fun tl htl => ?_)
  have hm := (mem_stepAstPaths2_iff s0 s1 paths tl).mp htl
  have hl := maxAstPathLen_mem hm
  simp only [List.length_cons] at hl
  omega

private def enumListFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | k, x :: xs => (k, x) :: enumListFrom (k + 1) xs

private theorem enumListFrom_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (enumListFrom k xs).length = xs.length
  | _, [] => rfl
  | k, _ :: xs => congrArg (· + 1) (enumListFrom_length (k + 1) xs)

private theorem enumListFrom_getElem {α : Type} :
    ∀ (k : Nat) (xs : List α) (i : Nat) (hi : i < (enumListFrom k xs).length),
      (enumListFrom k xs)[i]'hi = (k + i, xs[i]'((enumListFrom_length k xs) ▸ hi))
  | _, [], _, hi => nomatch hi
  | k, x :: xs, 0, _ => by simp [enumListFrom]
  | k, y :: xs, i + 1, hi => by
    have h1 : (enumListFrom k (y :: xs))[i + 1]'hi =
        (enumListFrom (k + 1) xs)[i]'(Nat.lt_of_succ_lt_succ hi) := rfl
    rw [h1, enumListFrom_getElem (k + 1) xs i (Nat.lt_of_succ_lt_succ hi)]
    exact Prod.ext (by omega) rfl

private theorem enumList_eq_enumListFrom {α : Type} (xs : List α) :
    enumList xs = enumListFrom 0 xs := by
  unfold enumList
  apply List.ext_getElem
  · simp [enumListFrom_length]
  · intro i hi1 hi2
    have hlt : i < xs.length := (enumListFrom_length 0 xs) ▸ hi2
    rw [enumListFrom_getElem 0 xs i hi2, Nat.zero_add]
    simp [List.getElem_zip]

private theorem enumListFrom_fst_ge {α : Type} :
    ∀ {k : Nat} {xs : List α} {p : Nat × α}, p ∈ enumListFrom k xs → k ≤ p.1
  | _, [], _, h => nomatch h
  | k, _ :: xs, _, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_refl k
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (enumListFrom_fst_ge htl))

private theorem enumListFrom_nodup_fst {α : Type} :
    ∀ (k : Nat) (xs : List α), ((enumListFrom k xs).map Prod.fst).Nodup
  | _, [] => List.Pairwise.nil
  | k, _ :: xs => by
    dsimp only [enumListFrom, List.map]
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, enumListFrom_nodup_fst (k + 1) xs⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, heq⟩
    have hge := enumListFrom_fst_ge hp
    omega

private theorem mem_enumListFrom_iff {α : Type} :
    ∀ {k : Nat} {xs : List α} {i : Nat} {x : α},
      (i, x) ∈ enumListFrom k xs ↔ k ≤ i ∧ xs[i - k]? = some x
  | _, [], _, _ => by simp [enumListFrom]
  | k, y :: ys, i, x => by
    dsimp only [enumListFrom]
    rw [List.mem_cons]
    constructor
    · rintro (heq | htl)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp
      · obtain ⟨hge, hget⟩ := mem_enumListFrom_iff.mp htl
        have hpos : i - k = (i - (k + 1)) + 1 := by omega
        exact ⟨by omega, by rw [hpos, List.getElem?_cons_succ]; exact hget⟩
    · rintro ⟨hge, hget⟩
      by_cases heqK : i = k
      · subst heqK
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl (Prod.ext rfl hget.symm)
      · have hgt : k + 1 ≤ i := by omega
        have hpos : i - k = (i - (k + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ] at hget
        exact Or.inr (mem_enumListFrom_iff.mpr ⟨hgt, hget⟩)

private theorem foldl_disjoint_idx {α : Type}
    {Δ : Adts} {R : Refines} {D_vc : Defs} {defPure : Nat → Bool}
    (fuel : Nat) (curAbsPath : AstPath)
    (idxFn : Nat → Nat)
    (hInj : ∀ i1 i2, idxFn i1 = idxFn i2 → i1 = i2)
    (childArgs : Nat → α → Nat × List (List ColKey) × List (List ColKey) × List Ty ×
      List VcBinderEntry × List VcPathFact × Expr) :
    ∀ (items : List (Nat × α)) (st0 : Nat × List RawVc),
      (items.map Prod.fst).Nodup →
      ∃ sfxAll,
        (items.foldl (fun cur (i, x) =>
          let a := childArgs i x
          collectRawVcsInExprFuel fuel Δ R D_vc defPure a.1 a.2.1 a.2.2.1 a.2.2.2.1
            a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 cur (curAbsPath ++ [idxFn i])) st0).2 =
          sfxAll ++ st0.2 ∧
        (∀ raw ∈ sfxAll, ∃ p ∈ items, ∃ rel', raw.castPath = curAbsPath ++ (idxFn p.1 :: rel')) ∧
        ∀ (i : Nat) (x : α), (i, x) ∈ items →
          ∃ st_i sfx_i,
            (let a := childArgs i x
             collectRawVcsInExprFuel fuel Δ R D_vc defPure a.1 a.2.1 a.2.2.1 a.2.2.2.1
               a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 st_i (curAbsPath ++ [idxFn i])).2 =
              sfx_i ++ st_i.2 ∧
            ∀ raw ∈ sfxAll, ∀ rel', raw.castPath = curAbsPath ++ (idxFn i :: rel') → raw ∈ sfx_i
  | [], st0, _ =>
    ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | (i0, x0) :: rest, st0, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hnotIn, hnodupRest⟩
    let a0 := childArgs i0 x0
    let st1 := collectRawVcsInExprFuel fuel Δ R D_vc defPure a0.1 a0.2.1 a0.2.2.1 a0.2.2.2.1
      a0.2.2.2.2.1 a0.2.2.2.2.2.1 a0.2.2.2.2.2.2 st0 (curAbsPath ++ [idxFn i0])
    obtain ⟨sfx0, h0, hrel0⟩ :=
      collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuel a0.1 a0.2.1 a0.2.2.1 a0.2.2.2.1
        a0.2.2.2.2.1 a0.2.2.2.2.2.1 a0.2.2.2.2.2.2 st0 (curAbsPath ++ [idxFn i0])
    obtain ⟨sfxRest, hRest, htagRest, hitemRest⟩ :=
      foldl_disjoint_idx fuel curAbsPath idxFn hInj childArgs rest st1 hnodupRest
    refine ⟨sfxRest ++ sfx0, by dsimp only [List.foldl]; rw [hRest, h0, List.append_assoc], ?_, ?_⟩
    · intro raw hraw
      rcases List.mem_append.mp hraw with hr1 | hr0
      · obtain ⟨p, hp, rel', hcp⟩ := htagRest raw hr1
        exact ⟨p, List.mem_cons_of_mem _ hp, rel', hcp⟩
      · obtain ⟨rel', hcp⟩ := hrel0 raw hr0
        exact ⟨(i0, x0), List.mem_cons_self, rel', by rw [hcp, List.append_assoc]; rfl⟩
    · intro i x hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨st0, sfx0, h0, fun raw hraw rel' hcp => ?_⟩
        rcases List.mem_append.mp hraw with hr1 | hr0
        · obtain ⟨p, hp, rel2, hcp2⟩ := htagRest raw hr1
          have heqRel : idxFn i :: rel' = idxFn p.1 :: rel2 :=
            List.append_cancel_left (hcp.symm.trans hcp2)
          have hiEq : i = p.1 := hInj i p.1 (List.cons.inj heqRel).1
          exact False.elim (hnotIn (List.mem_map.mpr ⟨p, hp, hiEq.symm⟩))
        · exact hr0
      · obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitemRest i x htl
        refine ⟨st_i, sfx_i, hi0, fun raw hraw rel' hcp => ?_⟩
        rcases List.mem_append.mp hraw with hr1 | hr0
        · exact hmem_i raw hr1 rel' hcp
        · obtain ⟨rel0, hcp0⟩ := hrel0 raw hr0
          rw [List.append_assoc] at hcp0
          have heqRel : idxFn i :: rel' = idxFn i0 :: rel0 :=
            List.append_cancel_left (hcp.symm.trans hcp0)
          have hiEq : i = i0 := hInj i i0 (List.cons.inj heqRel).1
          exact False.elim (hnotIn (List.mem_map.mpr ⟨(i, x), htl, hiEq⟩))

private theorem vcRenameTy_comm_vcRename (Δ : Adts) :
    ∀ (e : Expr) (ρT ρ : Nat → Nat),
      vcRenameTyExpr ρT (vcRenameExpr Δ ρ e) = vcRenameExpr Δ ρ (vcRenameTyExpr ρT e)
  | .bvar _, _, _ | .gvar _, _, _ | .lit _, _, _ | .refVal _, _, _ | .arrVal _, _, _
  | .allocUninit _, _, _ => rfl
  | .lam ps body, ρT, ρ => by
    have hlen : (renameTyList ρT ps).length = ps.length := by
      clear body; induction ps with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
    simp [vcRenameExpr, vcRenameTyExpr, hlen, vcRenameTy_comm_vcRename Δ body ρT (vcLiftRen ps.length ρ)]
  | .recLam sig bs idx pas, ρT, ρ => by
    have hlen : (vcRenameTySig ρT sig).length = sig.length := by
      clear bs; induction sig with | nil => rfl | cons s r ih => rcases s with ⟨_, _, _⟩; exact congrArg (· + 1) ih
    simp [vcRenameExpr, vcRenameTyExpr, hlen,
      vcRenameTyBodies_comm_vcRenameBodies Δ sig sig.length bs ρT ρ]
  | .letrec sig bs body, ρT, ρ => by
    have hlen : (vcRenameTySig ρT sig).length = sig.length := by
      clear bs body; induction sig with | nil => rfl | cons s r ih => rcases s with ⟨_, _, _⟩; exact congrArg (· + 1) ih
    simp [vcRenameExpr, vcRenameTyExpr, hlen,
      vcRenameTyBodies_comm_vcRenameBodies Δ sig sig.length bs ρT ρ,
      vcRenameTy_comm_vcRename Δ body ρT (vcLiftRen sig.length ρ)]
  | .methVal st fnBody, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ fnBody ρT (vcLiftRen 1 ρ)]
  | .tyLam body, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ body (liftTyRen 1 ρT) ρ]
  | .keyLam _ body, ρT, ρ | .rowLam _ body, ρT, ρ | .unfold body, ρT, ρ
  | .tupleGet body _, ρT, ρ | .instFields body _, ρT, ρ | .getField body _, ρT, ρ
  | .getFieldDirect body _, ρT, ρ | .rowColCount body, ρT, ρ | .tableEmptyFromRow body, ρT, ρ
  | .tableLen body, ρT, ρ | .tableColCount body, ρT, ρ | .tableEmpty body, ρT, ρ
  | .deref body, ρT, ρ | .rawArrayLen body, ρT, ρ | .isAdt _ body, ρT, ρ
  | .isVariant _ _ body, ρT, ρ | .raise body, ρT, ρ | .keyApp body _, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ body ρT ρ]
  | .tyApp e _, ρT, ρ | .rowApp e _, ρT, ρ | .fold _ e, ρT, ρ
  | .tableEmpty1 e _, ρT, ρ | .allocRef _ e, ρT, ρ | .sub e _, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ e ρT ρ]
  | .tuple _ es, ρT, ρ | .rawArrayLit _ es, ρT, ρ | .adtCtor _ _ _ _ es, ρT, ρ
  | .primApp _ es, ρT, ρ | .eqStep _ _ _ es, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTyExprs_comm_vcRenameExprs Δ es ρT ρ]
  | .record _ fs, ρT, ρ | .rowLit _ fs, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTyFields_comm_vcRenameFields Δ fs ρT ρ]
  | .recExtend base updates, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ base ρT ρ,
      vcRenameTyFields_comm_vcRenameFields Δ updates ρT ρ]
  | .rowLit1 a b, ρT, ρ | .rowGet a b, ρT, ρ | .rowHas a b, ρT, ρ | .rowColNameN a b, ρT, ρ
  | .tableColNameN a b, ρT, ρ | .tableRowN a b, ρT, ρ | .tableAddRow a b, ρT, ρ
  | .tableStack a b, ρT, ρ | .tableHConcat a b, ρT, ρ | .tableDrop a b, ρT, ρ
  | .setRef a b, ρT, ρ | .rawArrayOf _ a b, ρT, ρ | .rawArrayGet a b, ρT, ρ
  | .asTag _ a b, ρT, ρ | .seq a b, ρT, ρ | .tryCatch a b, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ a ρT ρ,
      vcRenameTy_comm_vcRename Δ b ρT ρ]
  | .let_ _ a b, ρT, ρ | .unverifiedCast _ _ a b, ρT, ρ | .verifiedCast _ _ a b, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ a ρT ρ,
      vcRenameTy_comm_vcRename Δ b ρT (vcLiftRen 1 ρ)]
  | .tableCell a b c, ρT, ρ | .tableCellIndex a b c, ρT, ρ | .tableReplaceCol a b c, ρT, ρ
  | .tableRename a b c, ρT, ρ | .rawArraySet a b c, ρT, ρ | .if_ a b c, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ a ρT ρ,
      vcRenameTy_comm_vcRename Δ b ρT ρ, vcRenameTy_comm_vcRename Δ c ρT ρ]
  | .tableRow a es, ρT, ρ | .tableSelect a es, ρT, ρ | .app a es, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ a ρT ρ,
      vcRenameTyExprs_comm_vcRenameExprs Δ es ρT ρ]
  | .tableLit _ _ _ rows, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTyRows_comm_vcRenameRows Δ rows ρT ρ]
  | .cases_ adtId _ _ scrut brs elseBr, ρT, ρ => by
    simp [vcRenameExpr, vcRenameTyExpr, vcRenameTy_comm_vcRename Δ scrut ρT ρ,
      vcRenameTyBranches_comm_vcRenameBranches Δ adtId brs ρT ρ,
      vcRenameTyOpt_comm_vcRenameOpt Δ elseBr ρT ρ]
where
  vcRenameTyExprs_comm_vcRenameExprs (Δ : Adts) :
      ∀ (es : List Expr) (ρT ρ : Nat → Nat),
        vcRenameTyExprs ρT (vcRenameExprs Δ ρ es) = vcRenameExprs Δ ρ (vcRenameTyExprs ρT es)
    | [], _, _ => rfl
    | e :: es, ρT, ρ => by
      simp [vcRenameExprs, vcRenameTyExprs, vcRenameTy_comm_vcRename Δ e ρT ρ,
        vcRenameTyExprs_comm_vcRenameExprs Δ es ρT ρ]
  vcRenameTyFields_comm_vcRenameFields (Δ : Adts) :
      ∀ (fs : List (PString × Expr)) (ρT ρ : Nat → Nat),
        vcRenameTyFields ρT (vcRenameFields Δ ρ fs) = vcRenameFields Δ ρ (vcRenameTyFields ρT fs)
    | [], _, _ => rfl
    | (_, e) :: fs, ρT, ρ => by
      simp [vcRenameFields, vcRenameTyFields, vcRenameTy_comm_vcRename Δ e ρT ρ,
        vcRenameTyFields_comm_vcRenameFields Δ fs ρT ρ]
  vcRenameTyRows_comm_vcRenameRows (Δ : Adts) :
      ∀ (rs : List (List Expr)) (ρT ρ : Nat → Nat),
        vcRenameTyRows ρT (vcRenameRows Δ ρ rs) = vcRenameRows Δ ρ (vcRenameTyRows ρT rs)
    | [], _, _ => rfl
    | r :: rs, ρT, ρ => by
      simp [vcRenameRows, vcRenameTyRows, vcRenameTyExprs_comm_vcRenameExprs Δ r ρT ρ,
        vcRenameTyRows_comm_vcRenameRows Δ rs ρT ρ]
  vcRenameTyBranches_comm_vcRenameBranches (Δ : Adts) (adtId : Nat) :
      ∀ (bs : List (Nat × Expr)) (ρT ρ : Nat → Nat),
        vcRenameTyBranches ρT (vcRenameBranches Δ adtId ρ bs) =
          vcRenameBranches Δ adtId ρ (vcRenameTyBranches ρT bs)
    | [], _, _ => rfl
    | (vi, b) :: bs, ρT, ρ => by
      simp [vcRenameBranches, vcRenameTyBranches,
        vcRenameTy_comm_vcRename Δ b ρT (vcLiftRen (vcBranchArity Δ adtId vi) ρ),
        vcRenameTyBranches_comm_vcRenameBranches Δ adtId bs ρT ρ]
  vcRenameTyOpt_comm_vcRenameOpt (Δ : Adts) :
      ∀ (o : Option Expr) (ρT ρ : Nat → Nat),
        vcRenameTyOpt ρT (vcRenameOpt Δ ρ o) = vcRenameOpt Δ ρ (vcRenameTyOpt ρT o)
    | none, _, _ => rfl
    | some e, ρT, ρ => by
      simp [vcRenameOpt, vcRenameTyOpt, vcRenameTy_comm_vcRename Δ e ρT ρ]
  vcRenameTyBodies_comm_vcRenameBodies (Δ : Adts) :
      ∀ (sig : List RecSig) (nRec : Nat) (bs : List Expr) (ρT ρ : Nat → Nat),
        vcRenameTyBodies sig ρT (vcRenameBodies Δ sig nRec ρ bs) =
          vcRenameBodies Δ (vcRenameTySig ρT sig) nRec ρ (vcRenameTyBodies sig ρT bs)
    | _, _, [], _, _ => rfl
    | [], nRec, b :: bs, ρT, ρ => by
      simp [vcRenameTySig, vcRenameBodies, vcRenameTyBodies,
        vcRenameTy_comm_vcRename Δ b ρT (vcLiftRen nRec ρ),
        vcRenameTyBodies_comm_vcRenameBodies Δ [] nRec bs ρT ρ]
    | (pbs, ps, _) :: ss, nRec, b :: bs, ρT, ρ => by
      have hlen : (renameTyList (vcLiftTyRenBinders ρT pbs) ps).length = ps.length := by
        clear bs ss b; induction ps with | nil => rfl | cons _ r ih => exact congrArg (· + 1) ih
      simp [vcRenameTySig, vcRenameBodies, vcRenameTyBodies, hlen,
        vcRenameTy_comm_vcRename Δ b (vcLiftTyRenBinders ρT pbs) (vcLiftRen (ps.length + nRec) ρ),
        vcRenameTyBodies_comm_vcRenameBodies Δ ss nRec bs ρT ρ]

private theorem vcShiftTyExpr_comm_vcShiftExpr (Δ : Adts) (dt delta : Nat) (e : Expr) :
    vcShiftTyExpr dt (vcShiftExpr Δ delta e) = vcShiftExpr Δ delta (vcShiftTyExpr dt e) := by
  unfold vcShiftTyExpr vcShiftExpr
  by_cases hdt : dt == 0 <;> by_cases hd : delta == 0
  · simp [hdt, hd]
  · simp [hdt, hd]
  · simp [hdt, hd]
  · simp [hdt, hd, vcRenameTy_comm_vcRename]

private theorem shiftTyValPredSpec_comm_rename :
    ∀ (dt : Nat) (ρ : Nat → Nat) (p : ValPredSpec),
      shiftTyValPredSpec dt (renameValPredSpec ρ p) = renameValPredSpec ρ (shiftTyValPredSpec dt p)
  | _, _, .anyVal | _, _, .num | _, _, .str | _, _, .bool | _, _, .nothing => rfl
  | dt, ρ, .list a t ep => by
    simp [shiftTyValPredSpec, renameValPredSpec, shiftTyValPredSpec_comm_rename dt ρ ep]
  | dt, ρ, .adtOther a t ps => by
    simp [shiftTyValPredSpec, renameValPredSpec, shiftTyValPredSpecList_comm_rename dt ρ ps]
  | dt, ρ, .record fs => by
    simp [shiftTyValPredSpec, renameValPredSpec, shiftTyValPredSpecFields_comm_rename dt ρ fs]
  | dt, ρ, .recordSeedOnly ps => by
    simp [shiftTyValPredSpec, renameValPredSpec, shiftTyValPredSpecList_comm_rename dt ρ ps]
  | dt, ρ, .refine b pr ts vas => by
    simp [shiftTyValPredSpec, renameValPredSpec, shiftTyValPredSpec_comm_rename dt ρ b]
where
  shiftTyValPredSpecList_comm_rename :
      ∀ (dt : Nat) (ρ : Nat → Nat) (ps : List ValPredSpec),
        shiftTyValPredSpecList dt (renameValPredSpecList ρ ps) =
          renameValPredSpecList ρ (shiftTyValPredSpecList dt ps)
    | _, _, [] => rfl
    | dt, ρ, p :: ps => by
      simp [shiftTyValPredSpecList, renameValPredSpecList,
        shiftTyValPredSpec_comm_rename dt ρ p, shiftTyValPredSpecList_comm_rename dt ρ ps]
  shiftTyValPredSpecFields_comm_rename :
      ∀ (dt : Nat) (ρ : Nat → Nat) (fs : List (PString × ValPredSpec)),
        shiftTyValPredSpecFields dt (renameValPredSpecFields ρ fs) =
          renameValPredSpecFields ρ (shiftTyValPredSpecFields dt fs)
    | _, _, [] => rfl
    | dt, ρ, (_, p) :: fs => by
      simp [shiftTyValPredSpecFields, renameValPredSpecFields,
        shiftTyValPredSpec_comm_rename dt ρ p, shiftTyValPredSpecFields_comm_rename dt ρ fs]

private theorem shiftTyBinderEntry_comm (Δ : Adts) (dt delta : Nat) (ent : VcBinderEntry) :
    shiftTyBinderEntry dt (shiftBinderEntry Δ delta ent) =
      shiftBinderEntry Δ delta (shiftTyBinderEntry dt ent) := by
  unfold shiftTyBinderEntry shiftBinderEntry
  by_cases hdt : dt == 0 <;> by_cases hd : delta == 0
  · simp [hdt, hd]
  · simp [hdt, hd]
  · simp [hdt, hd]
  · simp only [hdt, hd, Bool.false_eq_true, ↓reduceIte, shiftTyValPredSpec_comm_rename]
    cases ent.letRhs? <;> simp [vcShiftTyExpr_comm_vcShiftExpr]

private theorem shiftTyPathFact_comm (Δ : Adts) (dt delta : Nat) (pf : VcPathFact) :
    shiftTyPathFact dt (shiftPathFact Δ delta pf) =
      shiftPathFact Δ delta (shiftTyPathFact dt pf) := by
  cases pf <;> simp [shiftTyPathFact, shiftPathFact, vcShiftTyExpr_comm_vcShiftExpr]

private theorem shiftTyLocalFact_comm (Δ : Adts) (dt delta : Nat) (f : LocalFact) :
    shiftTyLocalFact dt (shiftLocalFact Δ delta f) =
      shiftLocalFact Δ delta (shiftTyLocalFact dt f) := by
  cases f <;> simp [shiftTyLocalFact, shiftLocalFact, vcShiftTyExpr_comm_vcShiftExpr]

private theorem shiftAll_add (dt1 dk1 dr1 dt2 dk2 dr2 : Nat) (t : Ty) :
    shiftAll dt2 dk2 dr2 (shiftAll dt1 dk1 dr1 t) =
      shiftAll (dt1 + dt2) (dk1 + dk2) (dr1 + dr2) t := by
  unfold shiftAll
  rw [renameAll_comp]
  exact renameAll_ext
    (fun _ => Nat.add_assoc _ _ _)
    (fun _ => Nat.add_assoc _ _ _)
    (fun _ => Nat.add_assoc _ _ _)
    t

mutual
private theorem mapValIdxInTy_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (t : Ty) (d : Nat),
      mapValIdxInTy f2 d (mapValIdxInTy f1 d t) =
        mapValIdxInTy (fun d' vi => f2 d' (f1 d' vi)) d t
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _
  | .top, _ | .bot, _ | .tvar _, _ | .mu _, _ => rfl
  | .arrow ps r, d => by
    simp [mapValIdxInTy, mapValIdxInTyList_comp f1 f2 ps (d + 1), mapValIdxInTy_comp f1 f2 r (d + 1)]
  | .meth s fn, d | .union s fn, d => by
    simp [mapValIdxInTy, mapValIdxInTy_comp f1 f2 s d, mapValIdxInTy_comp f1 f2 fn d]
  | .forall_ b, d | .forallKey _ b, d | .forallRow _ b, d | .ref b, d | .rawArray b, d => by
    simp [mapValIdxInTy, mapValIdxInTy_comp f1 f2 b d]
  | .tuple ts, d => by
    simp [mapValIdxInTy, mapValIdxInTyList_comp f1 f2 ts d]
  | .record fs, d => by
    have hfst : ∀ g dd (xs : List (PString × Ty)), (mapValIdxInFields g dd xs).map Prod.fst = xs.map Prod.fst := by
      intro g dd xs; induction xs with | nil => rfl | cons kv r ih => rcases kv with ⟨_, _⟩; exact congrArg (_ :: ·) ih
    by_cases hdist : distinctStrings (fs.map Prod.fst) = true
    · simp only [mapValIdxInTy, hdist, ↓reduceIte, hfst, mapValIdxInFields_comp f1 f2 fs d]
    · have hdf : distinctStrings (fs.map Prod.fst) = false := Bool.eq_false_iff.mpr hdist
      simp only [mapValIdxInTy, hdf, Bool.false_eq_true, ↓reduceIte]
  | .openRec (.mk es tl ord), d => by
    have hsl : ∀ g dd (r : RowTail), isSlushTail (mapValIdxInRowTail g dd r) = isSlushTail r := by
      intro g dd r; cases r <;> rfl
    by_cases hok : (!ord && !isSlushTail tl) = true
    · dsimp only [mapValIdxInTy, mapValIdxInSchema, Schema.ordered, Schema.tail]
      simp only [hok, ↓reduceIte]
      dsimp only [mapValIdxInTy, mapValIdxInSchema, Schema.ordered, Schema.tail]
      simp only [hsl, hok, ↓reduceIte,
        mapValIdxInKeyFields_comp f1 f2 es d, mapValIdxInRowTail_comp f1 f2 tl d]
    · have hokf : (!ord && !isSlushTail tl) = false := Bool.eq_false_iff.mpr hok
      dsimp only [mapValIdxInTy, mapValIdxInSchema, Schema.ordered, Schema.tail]
      simp only [hokf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mapValIdxInTy, Schema.ordered, Schema.tail]
      simp only [hokf, Bool.false_eq_true, ↓reduceIte]
  | .table s, d | .row s, d => by
    simp [mapValIdxInTy, mapValIdxInSchema_comp f1 f2 s d]
  | .data _ args, d => by
    simp [mapValIdxInTy, mapValIdxInVarList_comp f1 f2 args d]
  | .refine _ args vas u, d => by
    simp [mapValIdxInTy, List.map_map, Function.comp_def,
      mapValIdxInVarList_comp f1 f2 args d, mapValIdxInTy_comp f1 f2 u d]

private theorem mapValIdxInRowTail_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (tl : RowTail) (d : Nat),
      mapValIdxInRowTail f2 d (mapValIdxInRowTail f1 d tl) =
        mapValIdxInRowTail (fun d' vi => f2 d' (f1 d' vi)) d tl
  | .closed, _ | .rvar _, _ => rfl
  | .slush t, d => by simp [mapValIdxInRowTail, mapValIdxInTy_comp f1 f2 t d]

private theorem mapValIdxInSchema_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (s : Schema) (d : Nat),
      mapValIdxInSchema f2 d (mapValIdxInSchema f1 d s) =
        mapValIdxInSchema (fun d' vi => f2 d' (f1 d' vi)) d s
  | .mk es tl _, d => by
    simp [mapValIdxInSchema, mapValIdxInKeyFields_comp f1 f2 es d, mapValIdxInRowTail_comp f1 f2 tl d]

private theorem mapValIdxInKeyFields_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (es : List (ColKey × Ty)) (d : Nat),
      mapValIdxInKeyFields f2 d (mapValIdxInKeyFields f1 d es) =
        mapValIdxInKeyFields (fun d' vi => f2 d' (f1 d' vi)) d es
  | [], _ => rfl
  | (_, t) :: rest, d => by
    simp [mapValIdxInKeyFields, mapValIdxInTy_comp f1 f2 t d, mapValIdxInKeyFields_comp f1 f2 rest d]

private theorem mapValIdxInTyList_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (ts : List Ty) (d : Nat),
      mapValIdxInTyList f2 d (mapValIdxInTyList f1 d ts) =
        mapValIdxInTyList (fun d' vi => f2 d' (f1 d' vi)) d ts
  | [], _ => rfl
  | t :: ts, d => by
    simp [mapValIdxInTyList, mapValIdxInTy_comp f1 f2 t d, mapValIdxInTyList_comp f1 f2 ts d]

private theorem mapValIdxInFields_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (fs : List (PString × Ty)) (d : Nat),
      mapValIdxInFields f2 d (mapValIdxInFields f1 d fs) =
        mapValIdxInFields (fun d' vi => f2 d' (f1 d' vi)) d fs
  | [], _ => rfl
  | (_, t) :: fs, d => by
    simp [mapValIdxInFields, mapValIdxInTy_comp f1 f2 t d, mapValIdxInFields_comp f1 f2 fs d]

private theorem mapValIdxInVarList_comp (f1 f2 : Nat → ValIndex → ValIndex) :
    ∀ (vs : List (Variance × Ty)) (d : Nat),
      mapValIdxInVarList f2 d (mapValIdxInVarList f1 d vs) =
        mapValIdxInVarList (fun d' vi => f2 d' (f1 d' vi)) d vs
  | [], _ => rfl
  | (_, t) :: vs, d => by
    simp [mapValIdxInVarList, mapValIdxInTy_comp f1 f2 t d, mapValIdxInVarList_comp f1 f2 vs d]
end

private theorem shiftValTy_add (m k : Nat) (t : Ty) :
    shiftValTy m (shiftValTy k t) = shiftValTy (m + k) t := by
  unfold shiftValTy
  by_cases hm : m == 0
  · have hm0 : m = 0 := LawfulBEq.eq_of_beq hm
    subst hm0; simp
  · by_cases hk : k == 0
    · have hk0 : k = 0 := LawfulBEq.eq_of_beq hk
      subst hk0; simp
    · have hmk : ((m + k) == 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h0 := LawfulBEq.eq_of_beq h
        exact hm (beq_iff_eq.mpr (by omega))
      simp only [hm, hk, hmk, Bool.false_eq_true, ↓reduceIte]
      rw [mapValIdxInTy_comp]
      have hfn : (fun (_ : Nat) (vi : ValIndex) => shiftValIdx m (shiftValIdx k vi)) =
          (fun _ => shiftValIdx (m + k)) := by
        funext _ vi; cases vi <;> simp [shiftValIdx, Nat.add_assoc, Nat.add_comm m k]
      rw [hfn]

mutual
private theorem renameAll_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (t : Ty) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAll ρT ρK ρR (mapValIdxInTy f d t) =
        mapValIdxInTy f d (renameAll ρT ρK ρR t)
  | .num, _, _, _, _ | .str, _, _, _, _ | .singStr _, _, _, _, _ | .bool, _, _, _, _
  | .nothing, _, _, _, _ | .top, _, _, _, _ | .bot, _, _, _, _ | .tvar _, _, _, _, _
  | .mu _, _, _, _, _ => rfl
  | .arrow ps r, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAllList_comm_mapValIdx f ps ρT ρK ρR (d + 1),
      renameAll_comm_mapValIdx f r ρT ρK ρR (d + 1)]
  | .meth s fn, ρT, ρK, ρR, d | .union s fn, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAll_comm_mapValIdx f s ρT ρK ρR d,
      renameAll_comm_mapValIdx f fn ρT ρK ρR d]
  | .forall_ b, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAll_comm_mapValIdx f b (liftTyRen 1 ρT) ρK ρR d]
  | .forallKey _ b, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAll_comm_mapValIdx f b ρT (liftTyRen 1 ρK) ρR d]
  | .forallRow _ b, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAll_comm_mapValIdx f b ρT ρK (liftTyRen 1 ρR) d]
  | .ref b, ρT, ρK, ρR, d | .rawArray b, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAll_comm_mapValIdx f b ρT ρK ρR d]
  | .tuple ts, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAllList_comm_mapValIdx f ts ρT ρK ρR d]
  | .record fs, ρT, ρK, ρR, d => by
    have hfst : (renameAllFields ρT ρK ρR fs).map Prod.fst = fs.map Prod.fst := by
      induction fs with | nil => rfl | cons kv r ih => rcases kv with ⟨_, _⟩; exact congrArg (_ :: ·) ih
    dsimp only [mapValIdxInTy, renameAll]
    rw [hfst]
    split
    · simp [renameAll, renameAllFields_comm_mapValIdx f fs ρT ρK ρR d]
    · rfl
  | .openRec (.mk es tl ord), ρT, ρK, ρR, d => by
    have hsl : isSlushTail (renameAllRowTail ρT ρK ρR tl) = isSlushTail tl := by cases tl <;> rfl
    by_cases hok : (!ord && !isSlushTail tl) = true
    · dsimp only [mapValIdxInTy, mapValIdxInSchema, renameAll, renameAllSchema, Schema.ordered, Schema.tail]
      simp only [hsl, hok, ↓reduceIte]
      dsimp only [renameAll, renameAllSchema]
      simp only [renameAllKeyFields_comm_mapValIdx f es ρT ρK ρR d,
        renameAllRowTail_comm_mapValIdx f tl ρT ρK ρR d]
    · have hokf : (!ord && !isSlushTail tl) = false := Bool.eq_false_iff.mpr hok
      dsimp only [mapValIdxInTy, mapValIdxInSchema, renameAll, renameAllSchema, Schema.ordered, Schema.tail]
      simp only [hsl, hokf, Bool.false_eq_true, ↓reduceIte]
      rfl
  | .table s, ρT, ρK, ρR, d | .row s, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAllSchema_comm_mapValIdx f s ρT ρK ρR d]
  | .data _ args, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAllVars_comm_mapValIdx f args ρT ρK ρR d]
  | .refine _ args _ u, ρT, ρK, ρR, d => by
    simp [mapValIdxInTy, renameAll, renameAllVars_comm_mapValIdx f args ρT ρK ρR d,
      renameAll_comm_mapValIdx f u ρT ρK ρR d]

private theorem renameAllRowTail_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (tl : RowTail) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllRowTail ρT ρK ρR (mapValIdxInRowTail f d tl) =
        mapValIdxInRowTail f d (renameAllRowTail ρT ρK ρR tl)
  | .closed, _, _, _, _ | .rvar _, _, _, _, _ => rfl
  | .slush t, ρT, ρK, ρR, d => by
    simp [mapValIdxInRowTail, renameAllRowTail, renameAll_comm_mapValIdx f t ρT ρK ρR d]

private theorem renameAllSchema_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (s : Schema) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllSchema ρT ρK ρR (mapValIdxInSchema f d s) =
        mapValIdxInSchema f d (renameAllSchema ρT ρK ρR s)
  | .mk es tl _, ρT, ρK, ρR, d => by
    simp [mapValIdxInSchema, renameAllSchema, renameAllKeyFields_comm_mapValIdx f es ρT ρK ρR d,
      renameAllRowTail_comm_mapValIdx f tl ρT ρK ρR d]

private theorem renameAllKeyFields_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (es : List (ColKey × Ty)) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllKeyFields ρT ρK ρR (mapValIdxInKeyFields f d es) =
        mapValIdxInKeyFields f d (renameAllKeyFields ρT ρK ρR es)
  | [], _, _, _, _ => rfl
  | (_, t) :: rest, ρT, ρK, ρR, d => by
    simp [mapValIdxInKeyFields, renameAllKeyFields, renameAll_comm_mapValIdx f t ρT ρK ρR d,
      renameAllKeyFields_comm_mapValIdx f rest ρT ρK ρR d]

private theorem renameAllList_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (ts : List Ty) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllList ρT ρK ρR (mapValIdxInTyList f d ts) =
        mapValIdxInTyList f d (renameAllList ρT ρK ρR ts)
  | [], _, _, _, _ => rfl
  | t :: ts, ρT, ρK, ρR, d => by
    simp [mapValIdxInTyList, renameAllList, renameAll_comm_mapValIdx f t ρT ρK ρR d,
      renameAllList_comm_mapValIdx f ts ρT ρK ρR d]

private theorem renameAllFields_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (fs : List (PString × Ty)) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllFields ρT ρK ρR (mapValIdxInFields f d fs) =
        mapValIdxInFields f d (renameAllFields ρT ρK ρR fs)
  | [], _, _, _, _ => rfl
  | (_, t) :: fs, ρT, ρK, ρR, d => by
    simp [mapValIdxInFields, renameAllFields, renameAll_comm_mapValIdx f t ρT ρK ρR d,
      renameAllFields_comm_mapValIdx f fs ρT ρK ρR d]

private theorem renameAllVars_comm_mapValIdx (f : Nat → ValIndex → ValIndex) :
    ∀ (vs : List (Variance × Ty)) (ρT ρK ρR : Nat → Nat) (d : Nat),
      renameAllVarList ρT ρK ρR (mapValIdxInVarList f d vs) =
        mapValIdxInVarList f d (renameAllVarList ρT ρK ρR vs)
  | [], _, _, _, _ => rfl
  | (_, t) :: vs, ρT, ρK, ρR, d => by
    simp [mapValIdxInVarList, renameAllVarList, renameAll_comm_mapValIdx f t ρT ρK ρR d,
      renameAllVars_comm_mapValIdx f vs ρT ρK ρR d]
end

private theorem shiftAll_comm_shiftValTy (dt dk dr k : Nat) (t : Ty) :
    shiftAll dt dk dr (shiftValTy k t) = shiftValTy k (shiftAll dt dk dr t) := by
  unfold shiftValTy shiftAll
  by_cases hk : k == 0
  · simp [hk]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact renameAll_comm_mapValIdx (fun _ => shiftValIdx k) t _ _ _ 0

private theorem enterPolyBinders_shiftAll_eq :
    ∀ (pbs : List PolyBinder) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty),
      ∃ dk dr,
        (enterPolyBinders tvars ΓK ΓR Γ pbs).2.2.2 =
          Γ.map (shiftAll (countPolyBinders pbs).1 dk dr)
  | [], _, _, _, Γ => by
    refine ⟨0, 0, ?_⟩
    have hid : shiftAll 0 0 0 = id := funext shiftAll_zero
    simp [enterPolyBinders, countPolyBinders, hid]
  | .ty :: bs, tvars, ΓK, ΓR, Γ => by
    obtain ⟨dk, dr, ih⟩ := enterPolyBinders_shiftAll_eq bs (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0))
    refine ⟨dk, dr, ?_⟩
    dsimp only [enterPolyBinders]
    rw [ih, List.map_map]
    rcases hcp : countPolyBinders bs with ⟨nt, nk, nr⟩
    dsimp only [countPolyBinders]
    rw [hcp]
    dsimp only
    congr 1
    funext t
    dsimp only [Function.comp_apply]
    rw [shiftAll_add 1 0 0 nt dk dr t, Nat.zero_add, Nat.zero_add, Nat.add_comm 1 nt]
  | .key av :: bs, tvars, ΓK, ΓR, Γ => by
    obtain ⟨dk, dr, ih⟩ := enterPolyBinders_shiftAll_eq bs tvars
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) (Γ.map (shiftAll 0 1 0))
    refine ⟨1 + dk, dr, ?_⟩
    dsimp only [enterPolyBinders]
    rw [ih, List.map_map]
    rcases hcp : countPolyBinders bs with ⟨nt, nk, nr⟩
    dsimp only [countPolyBinders]
    rw [hcp]
    dsimp only
    congr 1
    funext t
    dsimp only [Function.comp_apply]
    rw [shiftAll_add 0 1 0 nt dk dr t, Nat.zero_add, Nat.zero_add]
  | .row av :: bs, tvars, ΓK, ΓR, Γ => by
    obtain ⟨dk, dr, ih⟩ := enterPolyBinders_shiftAll_eq bs tvars ΓK (av :: ΓR) (Γ.map (shiftAll 0 0 1))
    refine ⟨dk, 1 + dr, ?_⟩
    dsimp only [enterPolyBinders]
    rw [ih, List.map_map]
    rcases hcp : countPolyBinders bs with ⟨nt, nk, nr⟩
    dsimp only [countPolyBinders]
    rw [hcp]
    dsimp only
    congr 1
    funext t
    dsimp only [Function.comp_apply]
    rw [shiftAll_add 0 0 1 nt dk dr t, Nat.zero_add, Nat.zero_add]

private theorem approved_no_empty_of_cons_tags {Δ : Adts} {D_vc : Defs}
    {curAbsPath : AstPath} {sfx : List RawVc} {paths : List AstPath}
    (htags : ∀ raw ∈ sfx, ∃ idx rel', raw.castPath = curAbsPath ++ (idx :: rel'))
    (happ : ApprovedInSfx Δ D_vc curAbsPath sfx paths) :
    hasEmptyPath paths = false := by
  by_cases hemp : hasEmptyPath paths = true
  · obtain ⟨raw, hraw, hcp, _⟩ := happ [] ((hasEmptyPath_iff paths).mp hemp)
    obtain ⟨idx, rel', hcp2⟩ := htags raw hraw
    have heq : ([] : AstPath) = idx :: rel' :=
      List.append_cancel_left (as := curAbsPath) (hcp.symm.trans hcp2)
    cases heq
  · exact Bool.eq_false_iff.mpr hemp

private theorem approved_step_single {Δ : Adts} {D_vc : Defs}
    {curAbsPath : AstPath} {sfx0 : List RawVc} {paths : List AstPath} (idx : Nat)
    (happ : ApprovedInSfx Δ D_vc curAbsPath sfx0 paths) :
    ApprovedInSfx Δ D_vc (curAbsPath ++ [idx]) sfx0 (stepAstPaths idx paths) := by
  intro rel' hrel'
  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (idx :: rel') ((mem_stepAstPaths_iff idx paths rel').mp hrel')
  exact ⟨raw, hraw, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩

private theorem exprListAstDepth_mem {e : Expr} :
    ∀ {es : List Expr}, e ∈ es → exprAstDepth e ≤ exprListAstDepth es
  | [], h => nomatch h
  | x :: xs, h => by
    dsimp only [exprListAstDepth]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (exprListAstDepth_mem htl) (Nat.le_max_right _ _)

private theorem exprFieldsAstDepth_mem {k : PString} {e : Expr} :
    ∀ {fs : List (PString × Expr)}, (k, e) ∈ fs → exprAstDepth e ≤ exprFieldsAstDepth fs
  | [], h => nomatch h
  | (_, _) :: xs, h => by
    dsimp only [exprFieldsAstDepth]
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Nat.le_max_left _ _
    · exact Nat.le_trans (exprFieldsAstDepth_mem htl) (Nat.le_max_right _ _)

private theorem exprRowsAstDepth_mem {r : List Expr} {e : Expr} :
    ∀ {rs : List (List Expr)}, r ∈ rs → e ∈ r → exprAstDepth e ≤ exprRowsAstDepth rs
  | [], hr, _ => nomatch hr
  | r0 :: rs, hr, he => by
    dsimp only [exprRowsAstDepth]
    rcases List.mem_cons.mp hr with rfl | htl
    · exact Nat.le_trans (exprListAstDepth_mem he) (Nat.le_max_left _ _)
    · exact Nat.le_trans (exprRowsAstDepth_mem htl he) (Nat.le_max_right _ _)

private theorem exprBranchesAstDepth_mem {vi : Nat} {e : Expr} :
    ∀ {bs : List (Nat × Expr)}, (vi, e) ∈ bs → exprAstDepth e ≤ exprBranchesAstDepth bs
  | [], h => nomatch h
  | (_, _) :: xs, h => by
    dsimp only [exprBranchesAstDepth]
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Nat.le_max_left _ _
    · exact Nat.le_trans (exprBranchesAstDepth_mem htl) (Nat.le_max_right _ _)

private theorem checkInputAllocsList_getElem? {Δ : Adts} :
    ∀ {es : List Expr} {i : Nat} {e : Expr},
      checkInputAllocsListWith false Δ es = true → es[i]? = some e →
      checkInputAllocsWith false Δ e = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ha, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at ha
    rcases Option.some.inj h with rfl; exact ha.1
  | _ :: _, _ + 1, _, ha, h => by
    simp only [checkInputAllocsListWith, Bool.and_eq_true] at ha
    exact checkInputAllocsList_getElem? ha.2 h

private theorem checkInputAllocsFields_getElem? {Δ : Adts} :
    ∀ {fs : List (PString × Expr)} {i : Nat} {k : PString} {e : Expr},
      checkInputAllocsFieldsWith false Δ fs = true → fs[i]? = some (k, e) →
      checkInputAllocsWith false Δ e = true
  | [], _, _, _, _, h => by simp at h
  | (_, _) :: _, 0, _, _, ha, h => by
    simp only [checkInputAllocsFieldsWith, Bool.and_eq_true] at ha
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ha.1
  | (_, _) :: _, _ + 1, _, _, ha, h => by
    simp only [checkInputAllocsFieldsWith, Bool.and_eq_true] at ha
    exact checkInputAllocsFields_getElem? ha.2 h

private theorem checkInputAllocsRows_getElem? {Δ : Adts} :
    ∀ {rs : List (List Expr)} {r : Nat} {row : List Expr},
      checkInputAllocsRowsWith false Δ rs = true → rs[r]? = some row →
      checkInputAllocsListWith false Δ row = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ha, h => by
    simp only [checkInputAllocsRowsWith, Bool.and_eq_true] at ha
    rcases Option.some.inj h with rfl; exact ha.1
  | _ :: _, _ + 1, _, ha, h => by
    simp only [checkInputAllocsRowsWith, Bool.and_eq_true] at ha
    exact checkInputAllocsRows_getElem? ha.2 h

private theorem checkInputAllocsBranches_getElem? {Δ : Adts} :
    ∀ {bs : List (Nat × Expr)} {i : Nat} {vi : Nat} {e : Expr},
      checkInputAllocsBranchesWith false Δ bs = true → bs[i]? = some (vi, e) →
      checkInputAllocsWith false Δ e = true
  | [], _, _, _, _, h => by simp at h
  | (_, _) :: _, 0, _, _, ha, h => by
    simp only [checkInputAllocsBranchesWith, Bool.and_eq_true] at ha
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ha.1
  | (_, _) :: _, _ + 1, _, _, ha, h => by
    simp only [checkInputAllocsBranchesWith, Bool.and_eq_true] at ha
    exact checkInputAllocsBranches_getElem? ha.2 h

private theorem synthTupleList_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {e : Expr},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts → es[i]? = some e →
      ∃ t, synthExprTR Δ R D tvars ΓK ΓR Γ 0 e = .ok t
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, 0, _, hs, h => by
    unfold synthTupleList at hs
    obtain ⟨t, ht, _⟩ := bind_ok_vc hs
    rcases Option.some.inj h with rfl; exact ⟨t, ht⟩
  | _ :: _, _, _ + 1, _, hs, h => by
    unfold synthTupleList at hs
    obtain ⟨_, _, hr⟩ := bind_ok_vc hs
    obtain ⟨ts', hts, _⟩ := bind_ok_vc hr
    exact synthTupleList_getElem? hts h

private theorem synthFieldList_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)} {i : Nat} {k : PString} {e : Expr},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts → fs[i]? = some (k, e) →
      ∃ t, synthExprTR Δ R D tvars ΓK ΓR Γ 0 e = .ok t
  | [], _, _, _, _, _, h => by simp at h
  | (_, _) :: _, _, 0, _, _, hs, h => by
    unfold synthFieldList at hs
    obtain ⟨t, ht, _⟩ := bind_ok_vc hs
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; exact ⟨t, ht⟩
  | (_, _) :: _, _, _ + 1, _, _, hs, h => by
    unfold synthFieldList at hs
    obtain ⟨_, _, hr⟩ := bind_ok_vc hs
    obtain ⟨fts', hfts, _⟩ := bind_ok_vc hr
    exact synthFieldList_getElem? hfts h

private theorem checkArgList_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {e : Expr},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () → es[i]? = some e →
      ∃ t, synthExprTR Δ R D tvars ΓK ΓR Γ 0 e = .ok t
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, hs, _ => by cases hs
  | _ :: _, _ :: _, 0, _, hs, h => by
    unfold checkArgList at hs
    obtain ⟨t, ht, _⟩ := bind_ok_vc hs
    rcases Option.some.inj h with rfl; exact ⟨t, ht⟩
  | _ :: _, _ :: _, _ + 1, _, hs, h => by
    unfold checkArgList at hs
    obtain ⟨_, _, hr⟩ := bind_ok_vc hs
    split at hr
    · exact checkArgList_getElem? hr h
    · cases hr

private theorem checkTableRows_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {rs : List (List Expr)} {ts : List Ty} {r : Nat} {row : List Expr},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs ts = .ok () → rs[r]? = some row →
      checkArgList Δ R D tvars ΓK ΓR Γ row ts = .ok ()
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, 0, _, hs, h => by
    unfold checkTableRows at hs
    obtain ⟨_, hrow, _⟩ := bind_ok_vc hs
    rcases Option.some.inj h with rfl; exact hrow
  | _ :: _, _, _ + 1, _, hs, h => by
    unfold checkTableRows at hs
    obtain ⟨_, _, hr⟩ := bind_ok_vc hs
    exact checkTableRows_getElem? hr h

private theorem checkCasesBranches_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} :
    ∀ {brs : List (Nat × Expr)} {i : Nat} {vIdx : Nat} {body : Expr},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok () →
      brs[i]? = some (vIdx, body) →
      ∃ vdecl bTy,
        adt.variants[vIdx]? = some vdecl ∧
        let inst := instantiateVariantFields vdecl tyArgs
        let m := inst.length
        synthExprTR Δ R D tvars ΓK ΓR (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m)) 0 body = .ok bTy
  | [], _, _, _, _, h => by simp at h
  | (vi0, _) :: _, 0, _, _, hs, h => by
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    unfold checkCasesBranches at hs
    cases hv : adt.variants[vi0]? with
    | none => rw [hv] at hs; cases hs
    | some vd =>
      rw [hv] at hs; dsimp only at hs
      obtain ⟨bTy, hb, _⟩ := bind_ok_vc hs
      exact ⟨vd, bTy, rfl, hb⟩
  | (vi0, _) :: _, _ + 1, _, _, hs, h => by
    unfold checkCasesBranches at hs
    cases hv : adt.variants[vi0]? with
    | none => rw [hv] at hs; cases hs
    | some _ =>
      rw [hv] at hs; dsimp only at hs
      obtain ⟨_, _, hr⟩ := bind_ok_vc hs
      split at hr
      · exact checkCasesBranches_getElem? hr h
      · cases hr

private theorem checkRecBodies_getElem? {Δ : Adts} {R : Refines} {D : Defs}
    {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} :
    ∀ {ss : List RecSig} {bs : List Expr} {i : Nat} {pbs : List PolyBinder}
      {ps : List Ty} {rt : Ty} {b : Expr},
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok () →
      ss[i]? = some (pbs, ps, rt) →
      bs[i]? = some b →
      ∃ bTy,
        let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
        let m := ps.length
        let ps_inner := (ps.map (shiftValTy k)).map (openArrowTy m 0)
        synthExprTR Δ R D ep.1 ep.2.1 ep.2.2.1 (ps_inner ++ ep.2.2.2.map (shiftValTy m)) 0 b = .ok bTy
  | [], _, _, _, _, _, _, _, hs, _ => by simp at hs
  | _ :: _, [], _, _, _, _, _, _, _, hb => by simp at hb
  | (_, _, _) :: _, _ :: _, 0, _, _, _, _, hchk, hs, hb => by
    rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    rcases Option.some.inj hb with rfl
    unfold checkRecBodies at hchk
    obtain ⟨bTy, hsyn, _⟩ := bind_ok_vc hchk
    exact ⟨bTy, hsyn⟩
  | (_, _, _) :: _, _ :: _, _ + 1, _, _, _, _, hchk, hs, hb => by
    unfold checkRecBodies at hchk
    obtain ⟨_, _, hr⟩ := bind_ok_vc hchk
    split at hr
    · exact checkRecBodies_getElem? hr hs hb
    · cases hr

private theorem verifiedUpgradeList_of_enumFrom
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    (go : Nat → Expr → Expr) :
    ∀ (k : Nat) (es : List Expr),
      (∀ i x, (i, x) ∈ enumListFrom k es →
        VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts x (go i x)) →
      VerifiedUpgradeList Δ R D canonDefs tvars ΓK ΓR Γ facts
        es ((enumListFrom k es).map (fun (i, x) => go i x))
  | _, [], _ => .nil
  | k, e :: es, hall =>
    .cons (hall k e List.mem_cons_self)
      (verifiedUpgradeList_of_enumFrom go (k + 1) es (fun i x hm => hall i x (List.mem_cons_of_mem _ hm)))

private theorem verifiedUpgradeFields_of_enumFrom
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    (go : Nat → Expr → Expr) :
    ∀ (k : Nat) (fs : List (PString × Expr)),
      (∀ i nm x, (i, (nm, x)) ∈ enumListFrom k fs →
        VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts x (go i x)) →
      VerifiedUpgradeFields Δ R D canonDefs tvars ΓK ΓR Γ facts
        fs ((enumListFrom k fs).map (fun (i, (nm, x)) => (nm, go i x)))
  | _, [], _ => .nil
  | k, (nm, e) :: fs, hall =>
    .cons (hall k nm e List.mem_cons_self)
      (verifiedUpgradeFields_of_enumFrom go (k + 1) fs
        (fun i n x hm => hall i n x (List.mem_cons_of_mem _ hm)))

private theorem verifiedUpgradeRows_of_enumFrom
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    (go2 : Nat → Nat → Expr → Expr) :
    ∀ (kr : Nat) (rows : List (List Expr)),
      (∀ r row c cell, (r, row) ∈ enumListFrom kr rows → (c, cell) ∈ enumListFrom 0 row →
        VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts cell (go2 r c cell)) →
      VerifiedUpgradeRows Δ R D canonDefs tvars ΓK ΓR Γ facts
        rows ((enumListFrom kr rows).map (fun (r, row) =>
          (enumList row).map (fun (c, cell) => go2 r c cell)))
  | _, [], _ => .nil
  | kr, row :: rows, hall => by
    dsimp only [enumListFrom, List.map]
    rw [enumList_eq_enumListFrom row]
    exact .cons
      (verifiedUpgradeList_of_enumFrom (go2 kr) 0 row
        (fun c cell hc => hall kr row c cell List.mem_cons_self hc))
      (verifiedUpgradeRows_of_enumFrom go2 (kr + 1) rows
        (fun r rw c cl hr hc => hall r rw c cl (List.mem_cons_of_mem _ hr) hc))

private theorem verifiedUpgradeBranches_of_enumFrom
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {adtId : Nat} {tyArgs : List Ty} {scrut1 : Expr}
    (go : Nat → Expr → Expr) :
    ∀ (k : Nat) (brs : List (Nat × Expr)),
      (∀ i vi b, (i, (vi, b)) ∈ enumListFrom k brs →
        let inst := match Δ[adtId]?.bind (fun d => d.variants[vi]?) with
          | some vd => instantiateVariantFields vd tyArgs
          | none => []
        let m := inst.length
        VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR
          (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
          (facts.map (shiftLocalFact Δ m) ++
            [.casesMatch (vcShiftExpr Δ m scrut1) adtId vi (List.range m)])
          b (go (i + 1) b)) →
      VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1
        brs ((enumListFrom k brs).map (fun (i, (vi, b)) => (vi, go (i + 1) b)))
  | _, [], _ => .nil
  | k, (vi, b) :: brs, hall =>
    .cons (hall k vi b List.mem_cons_self)
      (verifiedUpgradeBranches_of_enumFrom go (k + 1) brs
        (fun i v x hm => hall i v x (List.mem_cons_of_mem _ hm)))

private theorem verifiedUpgradeBodies_of_enumFrom
    {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {k_rec tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {facts : List LocalFact}
    (go : Nat → Expr → Expr) :
    ∀ (idx0 : Nat) (ss : List RecSig) (bs : List Expr),
      ss.length = bs.length →
      (∀ i pbs ps rt b,
        ss[i - idx0]? = some (pbs, ps, rt) →
        (i, b) ∈ enumListFrom idx0 bs →
        let nt := (countPolyBinders pbs).1
        let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
        let m := ps.length
        let ps_inner := (ps.map (shiftValTy k_rec)).map (openArrowTy m 0)
        VerifiedUpgrade Δ R D canonDefs ep.1 ep.2.1 ep.2.2.1
          (ps_inner ++ ep.2.2.2.map (shiftValTy m))
          (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k_rec) f)))
          b (go i b)) →
      VerifiedUpgradeBodies Δ R D canonDefs k_rec tvars ΓK ΓR Γ_rec facts
        ss bs ((enumListFrom idx0 bs).map (fun (i, x) => go i x))
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, hlen, _ => by cases hlen
  | _, _ :: _, [], hlen, _ => by cases hlen
  | idx0, (pbs, ps, rt) :: ss, b :: bs, hlen, hall =>
    .cons (hall idx0 pbs ps rt b (by simp) List.mem_cons_self)
      (verifiedUpgradeBodies_of_enumFrom go (idx0 + 1) ss bs (Nat.succ.inj hlen)
        (fun i pb0 ps0 rt0 b0 hs hm => by
          obtain ⟨hge, _⟩ := mem_enumListFrom_iff.mp hm
          have hsub : i - idx0 = (i - (idx0 + 1)) + 1 := by omega
          exact hall i pb0 ps0 rt0 b0 (by rw [hsub, List.getElem?_cons_succ]; exact hs)
            (List.mem_cons_of_mem _ hm)))

private theorem nat_max_eq_ite (a b : Nat) : Nat.max a b = if a ≤ b then b else a :=
  Nat.max_def

private theorem transformExprAtPathsFuel_verifiedUpgrade
    {Δ : Adts} {R : Refines} {D D_vc : Defs}
    (hDPre : D.map (·.ty) <+: D_vc.map (·.ty)) :
    ∀ (e : Expr)
      {fuelC fuelT : Nat}
      {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {facts : List LocalFact}
      {env : List VcBinderEntry} {pathFacts : List VcPathFact}
      {st : Nat × List RawVc} {curAbsPath : AstPath}
      {sfx : List RawVc} {paths : List AstPath} {letExit : Nat} {T : Ty},
      exprAstDepth e < fuelC →
      (paths.isEmpty = false → maxAstPathLen paths < fuelT) →
      checkInputAllocsWith false Δ e = true →
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      VcBinderTypesMatch Δ R Γ env →
      VcFactsDeriv Δ D.length facts env pathFacts →
      (collectRawVcsInExprFuel fuelC Δ R D_vc (storeFreeDefPred D_vc)
        tvars ΓK ΓR Γ env pathFacts e st curAbsPath).2 = sfx ++ st.2 →
      ApprovedInSfx Δ D_vc curAbsPath sfx paths →
      VerifiedUpgrade Δ R D (eraseDefs D_vc) tvars ΓK ΓR Γ facts
        e (transformExprAtPathsFuel upgradeCastMatch fuelT paths e) := by
  intro e
  let defPure := storeFreeDefPred D_vc
  let canonDefs := eraseDefs D_vc
  have hMain : ∀ (n : Nat) (e : Expr),
      exprAstDepth e ≤ n →
      ∀ {fuelC fuelT : Nat}
        {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
        {facts : List LocalFact}
        {env : List VcBinderEntry} {pathFacts : List VcPathFact}
        {st : Nat × List RawVc} {curAbsPath : AstPath}
        {sfx : List RawVc} {paths : List AstPath} {letExit : Nat} {T : Ty},
        exprAstDepth e < fuelC →
        (paths.isEmpty = false → maxAstPathLen paths < fuelT) →
        checkInputAllocsWith false Δ e = true →
        synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
        VcBinderTypesMatch Δ R Γ env →
        VcFactsDeriv Δ D.length facts env pathFacts →
        (collectRawVcsInExprFuel fuelC Δ R D_vc defPure
          tvars ΓK ΓR Γ env pathFacts e st curAbsPath).2 = sfx ++ st.2 →
        ApprovedInSfx Δ D_vc curAbsPath sfx paths →
        VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts
          e (transformExprAtPathsFuel upgradeCastMatch fuelT paths e) := by
    intro n
    induction n with
    | zero =>
      intro e hle
      have hpos : 1 ≤ exprAstDepth e := by cases e <;> simp [exprAstDepth] <;> omega
      omega
    | succ n ih =>
      intro e hleN fuelC fuelT tvars ΓK ΓR Γ facts env pathFacts st curAbsPath sfx paths letExit T
        hfuelC hfuelT halloc hsyn htm hfd hcol happ
      by_cases hpEmpty : paths.isEmpty = true
      · have hpNil : paths = [] := List.isEmpty_iff.mp hpEmpty
        subst hpNil
        rw [transformExprAtPathsFuel_empty]
        exact VerifiedUpgrade.refl halloc (wfRecArities_of_synthExprTR hsyn)
      · have hpNe : paths.isEmpty = false := Bool.eq_false_iff.mpr hpEmpty
        have hltT : maxAstPathLen paths < fuelT := hfuelT hpNe
        cases fuelT with
        | zero => omega
        | succ fuelT' =>
          cases fuelC with
          | zero => omega
          | succ fuelC' =>
            unfold collectRawVcsInExprFuel at hcol
            by_cases hnc : (!exprHasRefineCast e) = true
            · simp only [hnc, ↓reduceIte] at hcol
              have hsfxNil : sfx = [] := List.append_cancel_right (hcol.symm.trans (List.nil_append st.2).symm)
              subst hsfxNil
              cases paths with
              | nil => simp at hpNe
              | cons p0 _ =>
                obtain ⟨_, hmem, _⟩ := happ p0 List.mem_cons_self
                cases hmem
            · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hcol
              have hStepChild : ∀ (idx : Nat) (ce : Expr)
                  {tD : Nat} {gK gR : List (List ColKey)} {gV : List Ty}
                  {fsC : List LocalFact} {ev : List VcBinderEntry} {pfs : List VcPathFact}
                  {stC : Nat × List RawVc} {sfxC : List RawVc} {leC : Nat} {TC : Ty},
                  exprAstDepth ce < exprAstDepth e →
                  checkInputAllocsWith false Δ ce = true →
                  synthExprTR Δ R D tD gK gR gV leC ce = .ok TC →
                  VcBinderTypesMatch Δ R gV ev →
                  VcFactsDeriv Δ D.length fsC ev pfs →
                  (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tD gK gR gV ev pfs ce stC
                    (curAbsPath ++ [idx])).2 = sfxC ++ stC.2 →
                  ApprovedInSfx Δ D_vc (curAbsPath ++ [idx]) sfxC (stepAstPaths idx paths) →
                  VerifiedUpgrade Δ R D canonDefs tD gK gR gV fsC ce
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths idx paths) ce) := by
                intro idx ce tD gK gR gV fsC ev pfs stC sfxC leC TC hceLt haC hsC htmC hfdC hcolC happC
                refine ih ce (by omega) (by omega) (fun hneSub => ?_) haC hsC htmC hfdC hcolC happC
                cases hsp : stepAstPaths idx paths with
                | nil => rw [hsp] at hneSub; simp at hneSub
                | cons tl0 _ =>
                  rw [← hsp]
                  exact maxAstPathLen_lt_step idx ⟨tl0, by rw [hsp]; exact List.mem_cons_self⟩ hltT
              have hUnary : ∀ (ce : Expr)
                  {tD : Nat} {gK gR : List (List ColKey)} {gV : List Ty}
                  {fsC : List LocalFact} {ev : List VcBinderEntry} {pfs : List VcPathFact}
                  {leC : Nat} {TC : Ty},
                  exprAstDepth ce < exprAstDepth e →
                  checkInputAllocsWith false Δ ce = true →
                  synthExprTR Δ R D tD gK gR gV leC ce = .ok TC →
                  VcBinderTypesMatch Δ R gV ev →
                  VcFactsDeriv Δ D.length fsC ev pfs →
                  (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tD gK gR gV ev pfs ce st
                    (curAbsPath ++ [0])).2 = sfx ++ st.2 →
                  hasEmptyPath paths = false ∧
                  VerifiedUpgrade Δ R D canonDefs tD gK gR gV fsC ce
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 0 paths) ce) := by
                intro ce tD gK gR gV fsC ev pfs leC TC hceLt haC hsC htmC hfdC hcolC
                obtain ⟨sfx0, h0, hrel0⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tD gK gR gV ev pfs ce st (curAbsPath ++ [0])
                have hsfxEq : sfx = sfx0 := List.append_cancel_right (hcolC.symm.trans h0)
                subst hsfxEq
                have hnoEmp : hasEmptyPath paths = false :=
                  approved_no_empty_of_cons_tags
                    (fun raw hraw => by
                      obtain ⟨rel', hcp⟩ := hrel0 raw hraw
                      exact ⟨0, rel', by rw [hcp, List.append_assoc]; rfl⟩)
                    happ
                exact ⟨hnoEmp, hStepChild 0 ce hceLt haC hsC htmC hfdC h0 (approved_step_single 0 happ)⟩
              have hBinary : ∀ (a b : Expr)
                  {gV1 : List Ty} {fs1 : List LocalFact} {ev1 : List VcBinderEntry} {pfs1 : List VcPathFact}
                  {leA leB : Nat} {TA TB : Ty},
                  exprAstDepth a < exprAstDepth e →
                  exprAstDepth b < exprAstDepth e →
                  checkInputAllocsWith false Δ a = true →
                  checkInputAllocsWith false Δ b = true →
                  synthExprTR Δ R D tvars ΓK ΓR Γ leA a = .ok TA →
                  synthExprTR Δ R D tvars ΓK ΓR gV1 leB b = .ok TB →
                  VcBinderTypesMatch Δ R gV1 ev1 →
                  VcFactsDeriv Δ D.length fs1 ev1 pfs1 →
                  (let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                   (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR gV1 ev1 pfs1 b st1 (curAbsPath ++ [1])).2 =
                     sfx ++ st.2) →
                  hasEmptyPath paths = false ∧
                  VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 0 paths) a) ∧
                  VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR gV1 fs1 b
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 1 paths) b) := by
                intro a b gV1 fs1 ev1 pfs1 leA leB TA TB haLt hbLt haA haB hsA hsB htm1 hfd1 hcol2
                dsimp only at hcol2
                let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                obtain ⟨sfx0, h0, hrel0⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                obtain ⟨sfx1, h1, hrel1⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR gV1 ev1 pfs1 b st1 (curAbsPath ++ [1])
                have hComb : (sfx1 ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                  rw [List.append_assoc, ← h0, ← h1]; exact hcol2
                have hsfxEq : sfx = sfx1 ++ sfx0 := (List.append_cancel_right hComb).symm
                subst hsfxEq
                have hnoEmp : hasEmptyPath paths = false :=
                  approved_no_empty_of_cons_tags
                    (fun raw hraw => by
                      rcases List.mem_append.mp hraw with hr1 | hr0
                      · obtain ⟨rel1, hcp1⟩ := hrel1 raw hr1
                        exact ⟨1, rel1, by rw [hcp1, List.append_assoc]; rfl⟩
                      · obtain ⟨rel0, hcp0⟩ := hrel0 raw hr0
                        exact ⟨0, rel0, by rw [hcp0, List.append_assoc]; rfl⟩)
                    happ
                have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                  intro rel' hrel'
                  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                  rcases List.mem_append.mp hraw with hr1 | hr0
                  · obtain ⟨rel1, hcp1⟩ := hrel1 raw hr1
                    rw [List.append_assoc] at hcp1
                    have heq := List.append_cancel_left (hcp.symm.trans hcp1)
                    cases heq
                  · exact ⟨raw, hr0, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                have happ1 : ApprovedInSfx Δ D_vc (curAbsPath ++ [1]) sfx1 (stepAstPaths 1 paths) := by
                  intro rel' hrel'
                  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (1 :: rel') ((mem_stepAstPaths_iff 1 paths rel').mp hrel')
                  rcases List.mem_append.mp hraw with hr1 | hr0
                  · exact ⟨raw, hr1, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                  · obtain ⟨rel0, hcp0⟩ := hrel0 raw hr0
                    rw [List.append_assoc] at hcp0
                    have heq := List.append_cancel_left (hcp.symm.trans hcp0)
                    cases heq
                exact ⟨hnoEmp,
                  hStepChild 0 a haLt haA hsA htm hfd h0 happ0,
                  hStepChild 1 b hbLt haB hsB htm1 hfd1 h1 happ1⟩
              have hTernary : ∀ (a b c : Expr)
                  {fs1 fs2 : List LocalFact} {pfs1 pfs2 : List VcPathFact}
                  {TA TB TC : Ty},
                  exprAstDepth a < exprAstDepth e →
                  exprAstDepth b < exprAstDepth e →
                  exprAstDepth c < exprAstDepth e →
                  checkInputAllocsWith false Δ a = true →
                  checkInputAllocsWith false Δ b = true →
                  checkInputAllocsWith false Δ c = true →
                  synthExprTR Δ R D tvars ΓK ΓR Γ 0 a = .ok TA →
                  synthExprTR Δ R D tvars ΓK ΓR Γ 0 b = .ok TB →
                  synthExprTR Δ R D tvars ΓK ΓR Γ 0 c = .ok TC →
                  VcFactsDeriv Δ D.length fs1 env pfs1 →
                  VcFactsDeriv Δ D.length fs2 env pfs2 →
                  (let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                   let st2 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pfs1 b st1 (curAbsPath ++ [1])
                   (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pfs2 c st2 (curAbsPath ++ [2])).2 =
                     sfx ++ st.2) →
                  hasEmptyPath paths = false ∧
                  VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts a
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 0 paths) a) ∧
                  VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ fs1 b
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 1 paths) b) ∧
                  VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ fs2 c
                    (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 2 paths) c) := by
                intro a b c fs1 fs2 pfs1 pfs2 TA TB TC haLt hbLt hcLt haA haB haC hsA hsB hsC hfd1 hfd2 hcol3
                dsimp only at hcol3
                let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                let st2 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pfs1 b st1 (curAbsPath ++ [1])
                obtain ⟨sfx0, h0, hrel0⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts a st (curAbsPath ++ [0])
                obtain ⟨sfx1, h1, hrel1⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pfs1 b st1 (curAbsPath ++ [1])
                obtain ⟨sfx2, h2, hrel2⟩ :=
                  collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pfs2 c st2 (curAbsPath ++ [2])
                have hComb : (sfx2 ++ sfx1 ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                  simp only [List.append_assoc]; rw [← h0, ← h1, ← h2]; exact hcol3
                have hsfxEq : sfx = sfx2 ++ sfx1 ++ sfx0 := (List.append_cancel_right hComb).symm
                subst hsfxEq
                have hnoEmp : hasEmptyPath paths = false :=
                  approved_no_empty_of_cons_tags
                    (fun raw hraw => by
                      rcases List.mem_append.mp hraw with hr21 | hr0
                      · rcases List.mem_append.mp hr21 with hr2 | hr1
                        · obtain ⟨r2, hc2⟩ := hrel2 raw hr2
                          exact ⟨2, r2, by rw [hc2, List.append_assoc]; rfl⟩
                        · obtain ⟨r1, hc1⟩ := hrel1 raw hr1
                          exact ⟨1, r1, by rw [hc1, List.append_assoc]; rfl⟩
                      · obtain ⟨r0, hc0⟩ := hrel0 raw hr0
                        exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩)
                    happ
                have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                  intro rel' hrel'
                  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                  rcases List.mem_append.mp hraw with hr21 | hr0
                  · rcases List.mem_append.mp hr21 with hr2 | hr1
                    · obtain ⟨r2, hc2⟩ := hrel2 raw hr2; rw [List.append_assoc] at hc2
                      cases List.append_cancel_left (hcp.symm.trans hc2)
                    · obtain ⟨r1, hc1⟩ := hrel1 raw hr1; rw [List.append_assoc] at hc1
                      cases List.append_cancel_left (hcp.symm.trans hc1)
                  · exact ⟨raw, hr0, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                have happ1 : ApprovedInSfx Δ D_vc (curAbsPath ++ [1]) sfx1 (stepAstPaths 1 paths) := by
                  intro rel' hrel'
                  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (1 :: rel') ((mem_stepAstPaths_iff 1 paths rel').mp hrel')
                  rcases List.mem_append.mp hraw with hr21 | hr0
                  · rcases List.mem_append.mp hr21 with hr2 | hr1
                    · obtain ⟨r2, hc2⟩ := hrel2 raw hr2; rw [List.append_assoc] at hc2
                      cases List.append_cancel_left (hcp.symm.trans hc2)
                    · exact ⟨raw, hr1, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                  · obtain ⟨r0, hc0⟩ := hrel0 raw hr0; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hcp.symm.trans hc0)
                have happ2 : ApprovedInSfx Δ D_vc (curAbsPath ++ [2]) sfx2 (stepAstPaths 2 paths) := by
                  intro rel' hrel'
                  obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ (2 :: rel') ((mem_stepAstPaths_iff 2 paths rel').mp hrel')
                  rcases List.mem_append.mp hraw with hr21 | hr0
                  · rcases List.mem_append.mp hr21 with hr2 | hr1
                    · exact ⟨raw, hr2, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                    · obtain ⟨r1, hc1⟩ := hrel1 raw hr1; rw [List.append_assoc] at hc1
                      cases List.append_cancel_left (hcp.symm.trans hc1)
                  · obtain ⟨r0, hc0⟩ := hrel0 raw hr0; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hcp.symm.trans hc0)
                exact ⟨hnoEmp,
                  hStepChild 0 a haLt haA hsA htm hfd h0 happ0,
                  hStepChild 1 b hbLt haB hsB htm hfd1 h1 happ1,
                  hStepChild 2 c hcLt haC hsC htm hfd2 h2 happ2⟩
              cases e with
              | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
                cases hnc rfl
              | verifiedCast _ _ _ _ =>
                simp [checkInputAllocsWith] at halloc
              | lam ps body =>
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
                  let m := ps.length
                  let openPs := ps.map (openArrowTy m 0)
                  let paramEntries : List VcBinderEntry := openPs.map (fun pt =>
                    let ipr := isPolyOrRefCoreTy pt
                    { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                      predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none })
                  have htm' : VcBinderTypesMatch Δ R (openPs ++ Γ.map (shiftValTy m))
                      (paramEntries ++ env.map (shiftBinderEntry Δ m)) := by
                    have hlenP : paramEntries.length = openPs.length := by simp [paramEntries]
                    have hlenO : openPs.length = m := by simp [openPs, m]
                    rw [← hlenO]
                    refine htm.prependShift hlenP (fun i ent t hent ht => ?_)
                    simp only [paramEntries, List.getElem?_map] at hent
                    rw [ht] at hent
                    rcases Option.some.inj hent with rfl
                    by_cases hipr : isPolyOrRefCoreTy t = true
                    · exact Or.inl hipr
                    · simp [hipr, valPredModTyEq_refl]
                  have hfd' : VcFactsDeriv Δ D.length (facts.map (shiftLocalFact Δ m))
                      (paramEntries ++ env.map (shiftBinderEntry Δ m))
                      (pathFacts.map (shiftPathFact Δ m)) := by
                    have hlenP : paramEntries.length = m := by simp [paramEntries, openPs, m]
                    rw [← hlenP]
                    exact .pushPlain paramEntries (fun ent hm => by
                      rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; rfl) hfd
                  obtain ⟨hnoEmp, hub⟩ := hUnary body (by simp [exprAstDepth]) halloc hb htm' hfd' hcol
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                  exact .lam hub
                · cases h0
              | methVal selfTy fnBody =>
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
                  let pt := shiftValTy 1 selfTy
                  let ipr := isPolyOrRefCoreTy pt
                  let selfEnt : VcBinderEntry :=
                    { isUserBinder := true, rawName := some (PString.ofString "self"),
                      isPolyOrRef := ipr,
                      predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none }
                  have htm' : VcBinderTypesMatch Δ R (pt :: Γ.map (shiftValTy 1))
                      (selfEnt :: env.map (shiftBinderEntry Δ 1)) :=
                    htm.prependShift (tys := [pt]) (ents := [selfEnt]) rfl (fun i ent t hent ht => by
                      cases i <;> simp at hent ht
                      rcases hent with rfl; rcases ht with rfl
                      by_cases hipr : isPolyOrRefCoreTy pt = true
                      · exact Or.inl hipr
                      · simp [selfEnt, ipr, hipr, valPredModTyEq_refl])
                  have hfd' : VcFactsDeriv Δ D.length (facts.map (shiftLocalFact Δ 1))
                      (selfEnt :: env.map (shiftBinderEntry Δ 1)) (pathFacts.map (shiftPathFact Δ 1)) :=
                    .pushPlain [selfEnt] (fun _ hm => by simp at hm; subst hm; rfl) hfd
                  obtain ⟨hnoEmp, hub⟩ := hUnary fnBody (by simp [exprAstDepth]) halloc hb htm' hfd' hcol
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                  exact .methVal hub
                · cases h0
              | tyLam body =>
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
                  obtain ⟨hnoEmp, hub⟩ := hUnary body (by simp [exprAstDepth]) halloc hb
                    ((htm.shiftAll 1 0 0).shiftTyBinder 1) (.shiftTy 1 hfd) hcol
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                  exact .tyLam hub
                · cases h0
              | keyLam avoid body =>
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
                  obtain ⟨hnoEmp, hub⟩ := hUnary body (by simp [exprAstDepth]) halloc hb
                    (htm.shiftAll 0 1 0) hfd hcol
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                  exact .keyLam hub
                · cases h0
              | rowLam avoid body =>
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hb, _⟩ := bind_ok_vc h0
                  obtain ⟨hnoEmp, hub⟩ := hUnary body (by simp [exprAstDepth]) halloc hb
                    (htm.shiftAll 0 0 1) hfd hcol
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                  exact .rowLam hub
                · cases h0
              | tyApp x argTy =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tyApp hu
                · cases h0
              | keyApp x k =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .keyApp hu
                · cases h0
              | rowApp x sch =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowApp hu
                · cases h0
              | fold muTy x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                cases muTy <;> try (cases h0; done)
                dsimp only at h0
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .fold hu
                · cases h0
              | unfold x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .unfold hu
              | tupleGet x i =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tupleGet hu
              | instFields x is_ =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .instFields hu
                · cases h0
              | getField x k =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .getField hu
              | getFieldDirect x k =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .getFieldDirect hu
              | rowColCount x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowColCount hu
              | tableEmpty1 x t =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableEmpty1 hu
                · cases h0
              | tableEmptyFromRow x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableEmptyFromRow hu
              | tableLen x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableLen hu
              | tableColCount x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableColCount hu
              | tableEmpty x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableEmpty hu
              | allocRef t x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .allocRef hu
                · cases h0
              | deref x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .deref hu
              | rawArrayLen x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rawArrayLen hu
              | isAdt a x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .isAdt hu
                · cases h0
              | isVariant adtId v x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                cases hadt : Δ[adtId]? with
                | none => rw [hadt] at h0; cases h0
                | some _ =>
                  rw [hadt] at h0; dsimp only at h0
                  split at h0
                  · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                    obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                    unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .isVariant hu
                  · cases h0
              | sub x t =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                  obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .sub hu
                · cases h0
              | raise x =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, hx, _⟩ := bind_ok_vc h0
                obtain ⟨hne, hu⟩ := hUnary x (by simp [exprAstDepth]) halloc hx htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .raise hu
              | let_ ty val body =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn
                split at hsyn
                · cases hv : synthExprTR Δ R D tvars ΓK ΓR Γ 0 val with
                  | error _ => rw [hv] at hsyn; cases hsyn
                  | ok _ =>
                    rw [hv] at hsyn; dsimp only at hsyn
                    split at hsyn
                    · let pt := shiftValTy 1 ty
                      let ipr := isPolyOrRefCoreTy pt
                      let headEnt : VcBinderEntry :=
                        { isUserBinder := false, rawName := none, isPolyOrRef := ipr,
                          predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt,
                          letRhs? := if ipr then none else some (vcShiftExpr Δ 1 val) }
                      have htm1 : VcBinderTypesMatch Δ R (pt :: Γ.map (shiftValTy 1))
                          (headEnt :: env.map (shiftBinderEntry Δ 1)) :=
                        htm.prependShift (tys := [pt]) (ents := [headEnt]) rfl (fun i ent t hent ht => by
                          cases i <;> simp at hent ht
                          rcases hent with rfl; rcases ht with rfl
                          by_cases hipr : isPolyOrRefCoreTy pt = true
                          · exact Or.inl hipr
                          · simp [headEnt, ipr, hipr, valPredModTyEq_refl])
                      have hfd1 : VcFactsDeriv Δ D.length
                          (.letBound 0 (vcShiftExpr Δ 1 val) :: facts.map (shiftLocalFact Δ 1))
                          (headEnt :: env.map (shiftBinderEntry Δ 1))
                          (pathFacts.map (shiftPathFact Δ 1)) := by
                        refine .pushLet val headEnt (synthExprTR_gvarsBelow hv) ?_ hfd
                        by_cases hipr : isPolyOrRefCoreTy pt = true
                        · exact Or.inl (by simp [headEnt, ipr, hipr])
                        · exact Or.inr ⟨by simp [headEnt, ipr, hipr], by simp [headEnt, ipr, hipr]⟩
                      obtain ⟨hne, huA, huB⟩ := hBinary val body
                        (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                        halloc.1 halloc.2 hv hsyn htm1 hfd1 hcol
                      unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .let_ huA huB
                    · cases hsyn
                · cases hsyn
              | seq a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn
                cases ha : synthExprTR Δ R D tvars ΓK ΓR Γ 0 a with
                | error _ => rw [ha] at hsyn; cases hsyn
                | ok _ =>
                  rw [ha] at hsyn
                  obtain ⟨hne, huA, huB⟩ := hBinary a b
                    (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    halloc.1 halloc.2 ha hsyn htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .seq huA huB
              | rowLit1 a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowLit1 huA huB
              | rowGet a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowGet huA huB
              | rowHas a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowHas huA huB
              | rowColNameN a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rowColNameN huA huB
              | tableColNameN a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableColNameN huA huB
              | tableRowN a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableRowN huA huB
              | tableAddRow a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableAddRow huA huB
              | tableStack a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableStack huA huB
              | tableHConcat a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableHConcat huA huB
              | tableDrop a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableDrop huA huB
              | setRef a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .setRef huA huB
              | rawArrayOf t a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                  obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    halloc.1 halloc.2 ha hb htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rawArrayOf huA huB
                · cases h0
              | rawArrayGet a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rawArrayGet huA huB
              | asTag g a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                  obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    halloc.1 halloc.2 ha hb htm hfd hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .asTag huA huB
                · cases h0
              | tryCatch a b =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr⟩ := bind_ok_vc h0; obtain ⟨_, hb, _⟩ := bind_ok_vc hr
                obtain ⟨hne, huA, huB⟩ := hBinary a b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1 halloc.2 ha hb htm hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tryCatch huA huB
              | if_ a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0
                split at hr1
                · obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                  obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                  have haGv := synthExprTR_gvarsBelow ha
                  obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                    (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    halloc.1.1 halloc.1.2 halloc.2 ha hb hc
                    (.addIf true a haGv hfd) (.addIf false a haGv hfd) hcol
                  unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .if_ huA huB huC
                · cases hr1
              | tableCell a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0; obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                  (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1.1 halloc.1.2 halloc.2 ha hb hc hfd hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableCell huA huB huC
              | tableCellIndex a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0; obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                  (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1.1 halloc.1.2 halloc.2 ha hb hc hfd hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableCellIndex huA huB huC
              | tableReplaceCol a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0; obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                  (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1.1 halloc.1.2 halloc.2 ha hb hc hfd hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableReplaceCol huA huB huC
              | tableRename a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0; obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                  (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1.1 halloc.1.2 halloc.2 ha hb hc hfd hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .tableRename huA huB huC
              | rawArraySet a b c =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨_, ha, hr1⟩ := bind_ok_vc h0; obtain ⟨_, hb, hr2⟩ := bind_ok_vc hr1
                obtain ⟨_, hc, _⟩ := bind_ok_vc hr2
                obtain ⟨hne, huA, huB, huC⟩ := hTernary a b c
                  (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                  halloc.1.1 halloc.1.2 halloc.2 ha hb hc hfd hfd hcol
                unfold transformExprAtPathsFuel; simp [hpNe, hne]; exact .rawArraySet huA huB huC
              | unverifiedCast castTy lbl valExpr condExpr =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn
                obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                cases castTy <;> try (cases h0; done)
                rename_i rId rArgs rValArgs unfolded
                dsimp only at h0
                split at h0
                · cases hR : R[rId]? with
                  | none => rw [hR] at h0; cases h0
                  | some rd =>
                    rw [hR] at h0; dsimp only at h0
                    split at h0
                    · rename_i hchkCond
                      obtain ⟨_, hvalSyn, hr1⟩ := bind_ok_vc h0
                      split at hr1
                      · obtain ⟨_, hcondSyn, _⟩ := bind_ok_vc hr1
                        dsimp only at hcol
                        rw [hR] at hcol; dsimp only [Option.bind] at hcol
                        cases hPred : rd.predDefIdx with
                        | some predIdx =>
                          rw [hPred] at hcol; dsimp only at hcol
                          let isValPure := isExprPureInVcEnv Δ env defPure 0 valExpr
                          let actualTy :=
                            if isValPure then unfolded
                            else
                              match synthExpr Δ R D_vc tvars ΓK ΓR Γ (peeledVal valExpr) with
                              | .ok t => t
                              | .error _ => unfolded
                          let actualPred := valPredOfCoreTy Δ R actualTy
                          let isPredPure :=
                            isExprPureInVcEnv Δ env defPure 1 condExpr &&
                            (isValPure || isPureValPredSpec actualPred)
                          let rawItem : RawVc := {
                            siteId := st.1
                            castPath := curAbsPath
                            isPredicateStoreFree := isPredPure
                            isValStoreFree := isValPure
                            tyVarCount := tvars
                            rawEnv := env
                            rawPathFacts := pathFacts
                            baseTy := unfolded
                            valExpr
                            condOnBvar0Expr := condExpr
                            rawActualPred := actualPred
                          }
                          obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                            collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts
                              valExpr (st.1 + 1, rawItem :: st.2) (curAbsPath ++ [0])
                          have hComb : (sfx0 ++ [rawItem]) ++ st.2 = sfx ++ st.2 := by
                            rw [List.append_assoc, List.singleton_append, ← h0_dec]; exact hcol
                          have hsfxEq : sfx = sfx0 ++ [rawItem] := (List.append_cancel_right hComb).symm
                          subst hsfxEq
                          have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                            intro rel' hrel'
                            obtain ⟨raw, hraw, hcp, hsf, hden⟩ :=
                              happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                            rcases List.mem_append.mp hraw with hr0 | hsing
                            · exact ⟨raw, hr0, by rw [hcp, List.append_assoc]; rfl, hsf, hden⟩
                            · simp only [List.mem_singleton] at hsing
                              subst hsing
                              have heq : (0 :: rel') = [] :=
                                List.append_cancel_left (hcp.symm.trans (List.append_nil curAbsPath).symm)
                              cases heq
                          have huVal := hStepChild 0 valExpr (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                            halloc.1 hvalSyn htm hfd h0_dec happ0
                          by_cases hemp : hasEmptyPath paths = true
                          · obtain ⟨raw, hraw, hcp, hsf, hden⟩ := happ [] ((hasEmptyPath_iff paths).mp hemp)
                            have hrawEq : raw = rawItem := by
                              rcases List.mem_append.mp hraw with hr0 | hsing
                              · obtain ⟨rel0, hcp0⟩ := hrel0 raw hr0
                                rw [List.append_assoc] at hcp0
                                rw [List.append_nil] at hcp
                                have heq : ([] : AstPath) = 0 :: rel0 :=
                                  List.append_cancel_left (as := curAbsPath)
                                    ((List.append_nil curAbsPath).trans (hcp.symm.trans hcp0))
                                cases heq
                              · simp only [List.mem_singleton] at hsing; exact hsing
                            subst hrawEq
                            unfold transformExprAtPathsFuel
                            simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hemp, upgradeCastMatch]
                            exact .elideCast
                              (optimizeVc Δ Δ.toArray D_vc.toArray defPure rawItem).Denote
                              hden
                              (fun hd => vcGen_castSite_semanticCastSafe hDPre htm hfd
                                (synthExprTR_gvarsBelow hvalSyn) (synthExprTR_gvarsBelow hcondSyn)
                                rfl rfl rfl rfl rfl rfl rfl hsf hd)
                              huVal
                          · have hnoEmp : hasEmptyPath paths = false := Bool.eq_false_iff.mpr hemp
                            have hsp1 : stepAstPaths 1 paths = [] := by
                              apply List.eq_nil_iff_forall_not_mem.mpr
                              intro rel' hrel'
                              obtain ⟨raw, hraw, hcp, _⟩ :=
                                happ (1 :: rel') ((mem_stepAstPaths_iff 1 paths rel').mp hrel')
                              rcases List.mem_append.mp hraw with hr0 | hsing
                              · obtain ⟨rel0, hcp0⟩ := hrel0 raw hr0
                                rw [List.append_assoc] at hcp0
                                cases List.append_cancel_left (hcp.symm.trans hcp0)
                              · simp only [List.mem_singleton] at hsing; subst hsing
                                cases List.append_cancel_left (hcp.symm.trans (List.append_nil curAbsPath).symm)
                            unfold transformExprAtPathsFuel
                            simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                            rw [hsp1, transformExprAtPathsFuel_empty]
                            exact .unverifiedCast huVal
                        | none =>
                          rw [hPred] at hcol; dsimp only at hcol
                          unfold checkRefineCastCond at hchkCond
                          rw [hPred] at hchkCond; dsimp only at hchkCond
                          have hcondTrue : condExpr = .lit (.bool true) := by
                            cases condExpr <;> try (cases hchkCond; done)
                            rename_i lit0
                            cases lit0 <;> try (cases hchkCond; done)
                            rename_i b0
                            cases b0
                            · cases hchkCond
                            · rfl
                          subst hcondTrue
                          have hcol1 : ∀ gV ev pfs,
                              (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR gV ev pfs
                                (.lit (.bool true))
                                (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts valExpr st (curAbsPath ++ [0]))
                                (curAbsPath ++ [1])) =
                              collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts valExpr st (curAbsPath ++ [0]) := by
                            intro _ _ _; cases fuelC' <;> rfl
                          rw [hcol1] at hcol
                          obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                            collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts valExpr st (curAbsPath ++ [0])
                          have hsfxEq : sfx = sfx0 := List.append_cancel_right (hcol.symm.trans h0_dec)
                          subst hsfxEq
                          have hnoEmp : hasEmptyPath paths = false :=
                            approved_no_empty_of_cons_tags
                              (fun raw hraw => by
                                obtain ⟨rel0, hcp0⟩ := hrel0 raw hraw
                                exact ⟨0, rel0, by rw [hcp0, List.append_assoc]; rfl⟩)
                              happ
                          have hsp1 : stepAstPaths 1 paths = [] := by
                            apply List.eq_nil_iff_forall_not_mem.mpr
                            intro rel' hrel'
                            obtain ⟨raw, hraw, hcp, _⟩ :=
                              happ (1 :: rel') ((mem_stepAstPaths_iff 1 paths rel').mp hrel')
                            obtain ⟨rel0, hcp0⟩ := hrel0 raw hraw
                            rw [List.append_assoc] at hcp0
                            cases List.append_cancel_left (hcp.symm.trans hcp0)
                          have huVal := hStepChild 0 valExpr (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                            halloc.1 hvalSyn htm hfd h0_dec (approved_step_single 0 happ)
                          unfold transformExprAtPathsFuel
                          simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hnoEmp]
                          rw [hsp1, transformExprAtPathsFuel_empty]
                          exact .unverifiedCast huVal
                      · cases hr1
                    · cases h0
                · cases h0
              | tuple al es =>
                cases al with
                | some _ => simp [checkInputAllocsWith] at halloc
                | none =>
                  unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                  obtain ⟨_, hes, _⟩ := bind_ok_vc h0
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 es) st (enumListFrom_nodup_fst 0 es)
                  have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .tuple (verifiedUpgradeList_of_enumFrom
                    (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                    0 es fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := synthTupleList_getElem? hes hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  refine hStepChild i x (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hget)))
                    (checkInputAllocsList_getElem? halloc hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                  exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
              | rawArrayLit t es =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hes, _⟩ := bind_ok_vc h0
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 es) st (enumListFrom_nodup_fst 0 es)
                  have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .rawArrayLit (verifiedUpgradeList_of_enumFrom
                    (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                    0 es fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := checkArgList_getElem? hes hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  refine hStepChild i x (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hget)))
                    (checkInputAllocsList_getElem? halloc hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                  exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                · cases h0
              | adtCtor adtId varIdx ts al es =>
                have haEs : checkInputAllocsListWith false Δ es = true := by
                  cases al with
                  | none => exact halloc
                  | some _ =>
                    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                    have hemp : es = [] := List.isEmpty_iff.mp halloc.1.2
                    subst hemp; rfl
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                cases hadt : Δ[adtId]? with
                | none => rw [hadt] at h0; cases h0
                | some adt =>
                  rw [hadt] at h0; dsimp only at h0
                  cases hvar : adt.variants[varIdx]? with
                  | none => rw [hvar] at h0; cases h0
                  | some _ =>
                    rw [hvar] at h0; dsimp only at h0
                    split at h0
                    · split at h0
                      · obtain ⟨_, hes, _⟩ := bind_ok_vc h0
                        dsimp only at hcol
                        rw [enumList_eq_enumListFrom] at hcol
                        obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                          foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                            (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                            (enumListFrom 0 es) st (enumListFrom_nodup_fst 0 es)
                        have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                        subst hsfxEq
                        have hne := approved_no_empty_of_cons_tags
                          (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                        unfold transformExprAtPathsFuel
                        simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                        refine .adtCtor (verifiedUpgradeList_of_enumFrom
                          (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                          0 es fun i x hm => ?_)
                        obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                        simp only [Nat.sub_zero] at hget
                        obtain ⟨_, hsynX⟩ := checkArgList_getElem? hes hget
                        obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                        refine hStepChild i x (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hget)))
                          (checkInputAllocsList_getElem? haEs hget) hsynX htm hfd hi0 ?_
                        intro rel' hrel'
                        obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                        exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                      · cases h0
                    · cases h0
              | primApp p es =>
                have hPrimElem : ∀ (i : Nat) x, es[i]? = some x → ∃ t, synthExprTR Δ R D tvars ΓK ΓR Γ 0 x = .ok t := by
                  unfold synthExprTR at hsyn
                  obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                  cases heq2 : isStructEq2Prim p with
                  | some _ =>
                    rw [heq2] at h0; dsimp only at h0
                    cases es with
                    | nil => cases h0
                    | cons e1 r1 =>
                      cases r1 with
                      | nil => cases h0
                      | cons e2 r2 =>
                        cases r2 with
                        | cons _ _ => cases h0
                        | nil =>
                          dsimp only at h0
                          obtain ⟨t1, h1, hr1⟩ := bind_ok_vc h0
                          obtain ⟨t2, h2, _⟩ := bind_ok_vc hr1
                          intro i x hget
                          cases i with
                          | zero => rcases Option.some.inj hget with rfl; exact ⟨t1, h1⟩
                          | succ i1 =>
                            cases i1 with
                            | zero => rcases Option.some.inj hget with rfl; exact ⟨t2, h2⟩
                            | succ _ => simp at hget
                  | none =>
                    rw [heq2] at h0; dsimp only at h0
                    cases heq3 : isStructWithin3Prim p with
                    | some _ =>
                      rw [heq3] at h0; dsimp only at h0
                      cases es with
                      | nil => cases h0
                      | cons e0 r0 =>
                        cases r0 with
                        | nil => cases h0
                        | cons e1 r1 =>
                          cases r1 with
                          | nil => cases h0
                          | cons e2 r2 =>
                            cases r2 with
                            | cons _ _ => cases h0
                            | nil =>
                              dsimp only at h0
                              obtain ⟨t0, h1, hr1⟩ := bind_ok_vc h0
                              obtain ⟨t1, h2, hr2⟩ := bind_ok_vc hr1
                              obtain ⟨t2, h3, _⟩ := bind_ok_vc hr2
                              intro i x hget
                              cases i with
                              | zero => rcases Option.some.inj hget with rfl; exact ⟨t0, h1⟩
                              | succ i1 =>
                                cases i1 with
                                | zero => rcases Option.some.inj hget with rfl; exact ⟨t1, h2⟩
                                | succ i2 =>
                                  cases i2 with
                                  | zero => rcases Option.some.inj hget with rfl; exact ⟨t2, h3⟩
                                  | succ _ => simp at hget
                    | none =>
                      rw [heq3] at h0; dsimp only at h0
                      obtain ⟨_, hes, _⟩ := bind_ok_vc h0
                      exact fun _ _ hget => checkArgList_getElem? hes hget
                dsimp only at hcol
                rw [enumList_eq_enumListFrom] at hcol
                obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                  foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                    (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                    (enumListFrom 0 es) st (enumListFrom_nodup_fst 0 es)
                have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                subst hsfxEq
                have hne := approved_no_empty_of_cons_tags
                  (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                unfold transformExprAtPathsFuel
                simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                refine .primApp (verifiedUpgradeList_of_enumFrom
                  (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                  0 es fun i x hm => ?_)
                obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                simp only [Nat.sub_zero] at hget
                obtain ⟨_, hsynX⟩ := hPrimElem i x hget
                obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                refine hStepChild i x (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hget)))
                  (checkInputAllocsList_getElem? halloc hget) hsynX htm hfd hi0 ?_
                intro rel' hrel'
                obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
              | eqStep s r m es =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hes, _⟩ := bind_ok_vc h0
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 es) st (enumListFrom_nodup_fst 0 es)
                  have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .eqStep (verifiedUpgradeList_of_enumFrom
                    (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                    0 es fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := checkArgList_getElem? hes hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  refine hStepChild i x (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hget)))
                    (checkInputAllocsList_getElem? halloc hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                  exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                · cases h0
              | record al fs =>
                cases al with
                | some _ => simp [checkInputAllocsWith] at halloc
                | none =>
                  unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                  split at h0
                  · obtain ⟨_, hfs, _⟩ := bind_ok_vc h0
                    dsimp only at hcol
                    rw [enumList_eq_enumListFrom] at hcol
                    obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                      foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                        (fun _ (kv : PString × Expr) => (tvars, ΓK, ΓR, Γ, env, pathFacts, kv.2))
                        (enumListFrom 0 fs) st (enumListFrom_nodup_fst 0 fs)
                    have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                    subst hsfxEq
                    have hne := approved_no_empty_of_cons_tags
                      (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                    unfold transformExprAtPathsFuel
                    simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                    refine .record (verifiedUpgradeFields_of_enumFrom
                      (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                      0 fs fun i nm x hm => ?_)
                    obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                    simp only [Nat.sub_zero] at hget
                    obtain ⟨_, hsynX⟩ := synthFieldList_getElem? hfs hget
                    obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i (nm, x) hm
                    refine hStepChild i x (Nat.lt_succ_of_le (exprFieldsAstDepth_mem (List.mem_of_getElem? hget)))
                      (checkInputAllocsFields_getElem? halloc hget) hsynX htm hfd hi0 ?_
                    intro rel' hrel'
                    obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                    exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · cases h0
              | rowLit al fs =>
                cases al with
                | some _ => simp [checkInputAllocsWith] at halloc
                | none =>
                  unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                  split at h0
                  · obtain ⟨_, hfs, _⟩ := bind_ok_vc h0
                    dsimp only at hcol
                    rw [enumList_eq_enumListFrom] at hcol
                    obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                      foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                        (fun _ (kv : PString × Expr) => (tvars, ΓK, ΓR, Γ, env, pathFacts, kv.2))
                        (enumListFrom 0 fs) st (enumListFrom_nodup_fst 0 fs)
                    have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                    subst hsfxEq
                    have hne := approved_no_empty_of_cons_tags
                      (fun raw hr => by obtain ⟨p, _, rel', hc⟩ := htags raw hr; exact ⟨p.1, rel', hc⟩) happ
                    unfold transformExprAtPathsFuel
                    simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                    refine .rowLit (verifiedUpgradeFields_of_enumFrom
                      (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                      0 fs fun i nm x hm => ?_)
                    obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                    simp only [Nat.sub_zero] at hget
                    obtain ⟨_, hsynX⟩ := synthFieldList_getElem? hfs hget
                    obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i (nm, x) hm
                    refine hStepChild i x (Nat.lt_succ_of_le (exprFieldsAstDepth_mem (List.mem_of_getElem? hget)))
                      (checkInputAllocsFields_getElem? halloc hget) hsynX htm hfd hi0 ?_
                    intro rel' hrel'
                    obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                    exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · cases h0
              | recExtend base updates =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, hbase, hr⟩ := bind_ok_vc h0
                  obtain ⟨_, hupd, _⟩ := bind_ok_vc hr
                  let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts base st (curAbsPath ++ [0])
                  obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                    collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts base st (curAbsPath ++ [0])
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxU, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath (· + 1) (fun _ _ h => Nat.succ.inj h)
                      (fun _ (kv : PString × Expr) => (tvars, ΓK, ΓR, Γ, env, pathFacts, kv.2))
                      (enumListFrom 0 updates) st1 (enumListFrom_nodup_fst 0 updates)
                  have hComb : (sfxU ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                    rw [List.append_assoc, ← h0_dec, ← hAll]; exact hcol
                  have hsfxEq : sfx = sfxU ++ sfx0 := (List.append_cancel_right hComb).symm
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr => by
                      rcases List.mem_append.mp hr with hu | h0r
                      · obtain ⟨p, _, rel', hc⟩ := htags raw hu; exact ⟨p.1 + 1, rel', hc⟩
                      · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                  have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                    intro rel' hrel'
                    obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                    rcases List.mem_append.mp hr with hu | h0r
                    · obtain ⟨p, _, r1, hc1⟩ := htags raw hu
                      cases List.append_cancel_left (hc.symm.trans hc1)
                    · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .recExtend
                    (hStepChild 0 base (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) halloc.1 hbase htm hfd h0_dec happ0)
                    (verifiedUpgradeFields_of_enumFrom (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths (i + 1) paths) x) 0 updates fun i nm x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := synthFieldList_getElem? hupd hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i (nm, x) hm
                  have hxLe := exprFieldsAstDepth_mem (List.mem_of_getElem? hget)
                  refine hStepChild (i + 1) x (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    (checkInputAllocsFields_getElem? halloc.2 hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                  rcases List.mem_append.mp hr with hu | h0r
                  · exact ⟨raw, hmem_i raw hu rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hc.symm.trans hc0)
                · cases h0
              | tableRow tbl args =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨tblTy0, htbl, hr⟩ := bind_ok_vc h0
                cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hr <;> try (cases hr; done)
                rename_i s0
                cases s0 with
                | mk es0 tl0 ord0 =>
                  cases tl0 <;> cases ord0 <;> try (cases hr; done)
                  dsimp only at hr
                  obtain ⟨_, hargs, _⟩ := bind_ok_vc hr
                  let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts tbl st (curAbsPath ++ [0])
                  obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                    collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts tbl st (curAbsPath ++ [0])
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxU, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath (· + 1) (fun _ _ h => Nat.succ.inj h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 args) st1 (enumListFrom_nodup_fst 0 args)
                  have hComb : (sfxU ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                    rw [List.append_assoc, ← h0_dec, ← hAll]; exact hcol
                  have hsfxEq : sfx = sfxU ++ sfx0 := (List.append_cancel_right hComb).symm
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr2 => by
                      rcases List.mem_append.mp hr2 with hu | h0r
                      · obtain ⟨p, _, rel', hc⟩ := htags raw hu; exact ⟨p.1 + 1, rel', hc⟩
                      · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                  have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                    intro rel' hrel'
                    obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                    rcases List.mem_append.mp hr2 with hu | h0r
                    · obtain ⟨p, _, r1, hc1⟩ := htags raw hu
                      cases List.append_cancel_left (hc.symm.trans hc1)
                    · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .tableRow
                    (hStepChild 0 tbl (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) halloc.1 htbl htm hfd h0_dec happ0)
                    (verifiedUpgradeList_of_enumFrom (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths (i + 1) paths) x) 0 args fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := checkArgList_getElem? hargs hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  have hxLe := exprListAstDepth_mem (List.mem_of_getElem? hget)
                  refine hStepChild (i + 1) x (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    (checkInputAllocsList_getElem? halloc.2 hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                  rcases List.mem_append.mp hr2 with hu | h0r
                  · exact ⟨raw, hmem_i raw hu rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hc.symm.trans hc0)
              | tableSelect tbl cols =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · obtain ⟨_, htbl, hr⟩ := bind_ok_vc h0
                  obtain ⟨_, hcols, _⟩ := bind_ok_vc hr
                  let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts tbl st (curAbsPath ++ [0])
                  obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                    collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts tbl st (curAbsPath ++ [0])
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxU, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath (· + 1) (fun _ _ h => Nat.succ.inj h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 cols) st1 (enumListFrom_nodup_fst 0 cols)
                  have hComb : (sfxU ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                    rw [List.append_assoc, ← h0_dec, ← hAll]; exact hcol
                  have hsfxEq : sfx = sfxU ++ sfx0 := (List.append_cancel_right hComb).symm
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr2 => by
                      rcases List.mem_append.mp hr2 with hu | h0r
                      · obtain ⟨p, _, rel', hc⟩ := htags raw hu; exact ⟨p.1 + 1, rel', hc⟩
                      · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                  have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                    intro rel' hrel'
                    obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                    rcases List.mem_append.mp hr2 with hu | h0r
                    · obtain ⟨p, _, r1, hc1⟩ := htags raw hu
                      cases List.append_cancel_left (hc.symm.trans hc1)
                    · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .tableSelect
                    (hStepChild 0 tbl (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) halloc.1 htbl htm hfd h0_dec happ0)
                    (verifiedUpgradeList_of_enumFrom (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths (i + 1) paths) x) 0 cols fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := synthTupleList_getElem? hcols hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  have hxLe := exprListAstDepth_mem (List.mem_of_getElem? hget)
                  refine hStepChild (i + 1) x (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    (checkInputAllocsList_getElem? halloc.2 hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                  rcases List.mem_append.mp hr2 with hu | h0r
                  · exact ⟨raw, hmem_i raw hu rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hc.symm.trans hc0)
                · cases h0
              | app fn args =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                obtain ⟨fnTy0, hfn, hr⟩ := bind_ok_vc h0
                cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hr <;> try (cases hr; done)
                dsimp only at hr
                split at hr
                · obtain ⟨_, hargs, _⟩ := bind_ok_vc hr
                  let st1 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts fn st (curAbsPath ++ [0])
                  obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                    collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts fn st (curAbsPath ++ [0])
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom] at hcol
                  obtain ⟨sfxU, hAll, htags, hitem⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath (· + 1) (fun _ _ h => Nat.succ.inj h)
                      (fun _ x => (tvars, ΓK, ΓR, Γ, env, pathFacts, x))
                      (enumListFrom 0 args) st1 (enumListFrom_nodup_fst 0 args)
                  have hComb : (sfxU ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                    rw [List.append_assoc, ← h0_dec, ← hAll]; exact hcol
                  have hsfxEq : sfx = sfxU ++ sfx0 := (List.append_cancel_right hComb).symm
                  subst hsfxEq
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr2 => by
                      rcases List.mem_append.mp hr2 with hu | h0r
                      · obtain ⟨p, _, rel', hc⟩ := htags raw hu; exact ⟨p.1 + 1, rel', hc⟩
                      · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                  have happ0 : ApprovedInSfx Δ D_vc (curAbsPath ++ [0]) sfx0 (stepAstPaths 0 paths) := by
                    intro rel' hrel'
                    obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                    rcases List.mem_append.mp hr2 with hu | h0r
                    · obtain ⟨p, _, r1, hc1⟩ := htags raw hu
                      cases List.append_cancel_left (hc.symm.trans hc1)
                    · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .app
                    (hStepChild 0 fn (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) halloc.1 hfn htm hfd h0_dec happ0)
                    (verifiedUpgradeList_of_enumFrom (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths (i + 1) paths) x) 0 args fun i x hm => ?_)
                  obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hget
                  obtain ⟨_, hsynX⟩ := checkArgList_getElem? hargs hget
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i x hm
                  have hxLe := exprListAstDepth_mem (List.mem_of_getElem? hget)
                  refine hStepChild (i + 1) x (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    (checkInputAllocsList_getElem? halloc.2 hget) hsynX htm hfd hi0 ?_
                  intro rel' hrel'
                  obtain ⟨raw, hr2, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                  rcases List.mem_append.mp hr2 with hu | h0r
                  · exact ⟨raw, hmem_i raw hu rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                    cases List.append_cancel_left (hc.symm.trans hc0)
                · cases hr
              | tableLit al cs ts rows =>
                cases al with
                | some _ => simp [checkInputAllocsWith] at halloc
                | none =>
                  unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                  split at h0
                  · obtain ⟨_, hrowsSyn, _⟩ := bind_ok_vc h0
                    have hRowFold : ∀ (rItems : List (Nat × List Expr)) (stR0 : Nat × List RawVc),
                        (rItems.map Prod.fst).Nodup →
                        ∃ sfxR,
                          (rItems.foldl (fun stR (r, row) =>
                            (enumList row).foldl (fun stC (c, cell) =>
                              collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts
                                cell stC (curAbsPath ++ [r, c])) stR) stR0).2 = sfxR ++ stR0.2 ∧
                          (∀ raw ∈ sfxR, ∃ pr ∈ rItems, ∃ c rel', raw.castPath = curAbsPath ++ (pr.1 :: c :: rel')) ∧
                          ∀ r row c cell, (r, row) ∈ rItems → (c, cell) ∈ enumListFrom 0 row →
                            ∃ st_rc sfx_rc,
                              (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts
                                cell st_rc (curAbsPath ++ [r, c])).2 = sfx_rc ++ st_rc.2 ∧
                              ∀ raw ∈ sfxR, ∀ rel', raw.castPath = curAbsPath ++ (r :: c :: rel') → raw ∈ sfx_rc := by
                      intro rItems
                      induction rItems with
                      | nil => intro _ _; exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
                      | cons pr rRest ihr =>
                        rcases pr with ⟨r0, row0⟩
                        intro stR0 hnd
                        rcases List.nodup_cons.mp hnd with ⟨hnotR, hndRest⟩
                        obtain ⟨sfxRow0, hRow0, htags0, hitem0⟩ :=
                          foldl_disjoint_idx fuelC' (curAbsPath ++ [r0]) id (fun _ _ h => h)
                            (fun _ cell => (tvars, ΓK, ΓR, Γ, env, pathFacts, cell))
                            (enumListFrom 0 row0) stR0 (enumListFrom_nodup_fst 0 row0)
                        let stR1 := (enumList row0).foldl (fun stC (c, cell) =>
                          collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts
                            cell stC (curAbsPath ++ [r0, c])) stR0
                        have hRow0' : stR1.2 = sfxRow0 ++ stR0.2 := by
                          dsimp only [stR1]; rw [enumList_eq_enumListFrom row0]
                          simpa only [List.append_assoc, List.singleton_append, id] using hRow0
                        obtain ⟨sfxRest, hRest, htagsRest, hitemRest⟩ := ihr stR1 hndRest
                        refine ⟨sfxRest ++ sfxRow0, by dsimp only [List.foldl]; rw [hRest, hRow0', List.append_assoc], ?_, ?_⟩
                        · intro raw hraw
                          rcases List.mem_append.mp hraw with hr1 | hr0
                          · obtain ⟨pr1, hpr1, c1, rel', hc1⟩ := htagsRest raw hr1
                            exact ⟨pr1, List.mem_cons_of_mem _ hpr1, c1, rel', hc1⟩
                          · obtain ⟨pc, _, rel', hc0⟩ := htags0 raw hr0
                            exact ⟨(r0, row0), List.mem_cons_self, pc.1, rel', by rw [hc0, List.append_assoc]; rfl⟩
                        · intro r row c cell hmr hmc
                          rcases List.mem_cons.mp hmr with heq | htl
                          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                            obtain ⟨st_c, sfx_c, hc0, hmc0⟩ := hitem0 c cell hmc
                            refine ⟨st_c, sfx_c, by simpa only [List.append_assoc, List.singleton_append, id] using hc0, fun raw hraw rel' hcp => ?_⟩
                            rcases List.mem_append.mp hraw with hr1 | hr0
                            · obtain ⟨pr1, hpr1, _, _, hc1⟩ := htagsRest raw hr1
                              have heqR := (List.cons.inj (List.append_cancel_left (hcp.symm.trans hc1))).1
                              exact False.elim (hnotR (List.mem_map.mpr ⟨pr1, hpr1, heqR.symm⟩))
                            · exact hmc0 raw hr0 rel' (by rw [List.append_assoc]; exact hcp)
                          · obtain ⟨st_rc, sfx_rc, hrc0, hmrc0⟩ := hitemRest r row c cell htl hmc
                            refine ⟨st_rc, sfx_rc, hrc0, fun raw hraw rel' hcp => ?_⟩
                            rcases List.mem_append.mp hraw with hr1 | hr0
                            · exact hmrc0 raw hr1 rel' hcp
                            · obtain ⟨pc, _, rel0, hc0⟩ := htags0 raw hr0
                              rw [List.append_assoc] at hc0
                              have heqR := (List.cons.inj (List.append_cancel_left (hcp.symm.trans hc0))).1
                              exact False.elim (hnotR (List.mem_map.mpr ⟨(r, row), htl, heqR⟩))
                    dsimp only at hcol
                    rw [enumList_eq_enumListFrom rows] at hcol
                    obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                      hRowFold (enumListFrom 0 rows) st (enumListFrom_nodup_fst 0 rows)
                    have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                    subst hsfxEq
                    have hne := approved_no_empty_of_cons_tags
                      (fun raw hr => by obtain ⟨pr, _, c, rel', hc⟩ := htags raw hr; exact ⟨pr.1, c :: rel', hc⟩) happ
                    unfold transformExprAtPathsFuel
                    simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne]
                    rw [enumList_eq_enumListFrom rows]
                    refine .tableLit (verifiedUpgradeRows_of_enumFrom
                      (fun r c cell => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths2 r c paths) cell)
                      0 rows fun r row c cell hmr hmc => ?_)
                    obtain ⟨_, hgetR⟩ := mem_enumListFrom_iff.mp hmr
                    obtain ⟨_, hgetC⟩ := mem_enumListFrom_iff.mp hmc
                    simp only [Nat.sub_zero] at hgetR hgetC
                    have hrowSyn := checkTableRows_getElem? hrowsSyn hgetR
                    obtain ⟨_, hcellSyn⟩ := checkArgList_getElem? hrowSyn hgetC
                    have haRow := checkInputAllocsRows_getElem? halloc hgetR
                    have haCell := checkInputAllocsList_getElem? haRow hgetC
                    obtain ⟨st_rc, sfx_rc, hrc0, hmrc⟩ := hitem r row c cell hmr hmc
                    have hcellLe := exprRowsAstDepth_mem (List.mem_of_getElem? hgetR) (List.mem_of_getElem? hgetC)
                    refine ih cell (by simp [exprAstDepth] at hleN; omega) (by simp [exprAstDepth] at hfuelC; omega)
                      (fun hneSub => ?_) haCell hcellSyn htm hfd hrc0 ?_
                    · cases hsp2 : stepAstPaths2 r c paths with
                      | nil => rw [hsp2] at hneSub; simp at hneSub
                      | cons tl0 _ =>
                        rw [← hsp2]
                        exact maxAstPathLen_lt_step2 r c ⟨tl0, by rw [hsp2]; exact List.mem_cons_self⟩ hltT
                    · intro rel' hrel'
                      obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (r :: c :: rel') ((mem_stepAstPaths2_iff r c paths rel').mp hrel')
                      exact ⟨raw, hmrc raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                  · cases h0
              | cases_ adtId tyArgs retTy scrut branches elseBr =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                cases hadt : Δ[adtId]? with
                | none => rw [hadt] at h0; cases h0
                | some adt =>
                  rw [hadt] at h0; dsimp only at h0
                  split at h0
                  · split at h0
                    · obtain ⟨_, hscrut, hr1⟩ := bind_ok_vc h0
                      split at hr1
                      · obtain ⟨_, hbrsSyn, hr2⟩ := bind_ok_vc hr1
                        obtain ⟨_, helseSyn, _⟩ := bind_ok_vc hr2
                        have hScrutGv := synthExprTR_gvarsBelow hscrut
                        let st0 := collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR Γ env pathFacts scrut st (curAbsPath ++ [0])
                        obtain ⟨sfx0, h0_dec, hrel0⟩ :=
                          collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts scrut st (curAbsPath ++ [0])
                        let brChildArgs := fun (_ : Nat) (vb : Nat × Expr) =>
                          let varIdx := vb.1
                          let brBody := vb.2
                          let vdecl? := Δ[adtId]?.bind (fun d => d.variants[varIdx]?)
                          let inst := match vdecl? with | some vd => instantiateVariantFields vd tyArgs | none => []
                          let m := inst.length
                          let hasMutField := match vdecl? with
                            | some vd => vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
                            | none => false
                          let shiftedInst := inst.map (shiftValTy m)
                          let Γ_br := shiftedInst ++ Γ.map (shiftValTy m)
                          let env' := env.map (shiftBinderEntry Δ m)
                          let pfsShift := pathFacts.map (shiftPathFact Δ m)
                          let pfs' : List VcPathFact :=
                            if hasMutField then pfsShift
                            else pfsShift ++ [VcPathFact.casesMatch (vcShiftExpr Δ m scrut) adtId varIdx tyArgs (List.range m)]
                          let fieldEntries : List VcBinderEntry :=
                            shiftedInst.map (fun ft =>
                              let ipr := hasMutField || isPolyOrRefCoreTy ft
                              { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R ft, letRhs? := none })
                          (tvars, ΓK, ΓR, Γ_br, fieldEntries ++ env', pfs', brBody)
                        dsimp only at hcol
                        rw [enumList_eq_enumListFrom branches] at hcol
                        obtain ⟨sfxB, hB_all, htagsB, hitemB⟩ :=
                          foldl_disjoint_idx fuelC' curAbsPath (· + 1) (fun _ _ h => Nat.succ.inj h)
                            brChildArgs (enumListFrom 0 branches) st0 (enumListFrom_nodup_fst 0 branches)
                        let stBrs := (enumListFrom 0 branches).foldl (fun cur (i, x) =>
                          let a := brChildArgs i x
                          collectRawVcsInExprFuel fuelC' Δ R D_vc defPure a.1 a.2.1 a.2.2.1 a.2.2.2.1
                            a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 cur (curAbsPath ++ [i + 1])) st0
                        have hBrTagLt : ∀ p ∈ enumListFrom 0 branches, p.1 + 1 < branches.length + 1 := by
                          intro p hp
                          obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hp
                          simp only [Nat.sub_zero] at hget
                          have hlt := (List.getElem?_eq_some_iff.mp hget).1
                          omega
                        have hBrsUpg :
                            (∀ rel' ∈ stepAstPaths 0 paths, ∃ raw ∈ sfx0,
                              raw.castPath = (curAbsPath ++ [0]) ++ rel' ∧ raw.isPredicateStoreFree = true ∧
                              (optimizeVc Δ Δ.toArray D_vc.toArray defPure raw).Denote) →
                            (∀ i vi b, (i, (vi, b)) ∈ enumListFrom 0 branches →
                              ∀ rel' ∈ stepAstPaths (i + 1) paths, ∃ raw ∈ sfxB,
                                raw.castPath = curAbsPath ++ ((i + 1) :: rel') ∧ raw.isPredicateStoreFree = true ∧
                                (optimizeVc Δ Δ.toArray D_vc.toArray defPure raw).Denote) →
                            VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts scrut
                              (transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths 0 paths) scrut) ∧
                            VerifiedUpgradeBranches Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut
                              branches ((enumListFrom 0 branches).map (fun (i, (vi, b)) =>
                                (vi, transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths (i + 1) paths) b))) := by
                          intro happ0 happB
                          refine ⟨hStepChild 0 scrut (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split)) halloc.1.1 hscrut htm hfd h0_dec happ0,
                            verifiedUpgradeBranches_of_enumFrom
                              (fun j x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths j paths) x)
                              0 branches fun i vi b hm => ?_⟩
                          obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hm
                          simp only [Nat.sub_zero] at hget
                          obtain ⟨vd, _, hvd, hsynBr⟩ := checkCasesBranches_getElem? hbrsSyn hget
                          obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitemB i (vi, b) hm
                          have hvdeclEq : Δ[adtId]?.bind (fun d => d.variants[vi]?) = some vd := by
                            simp [hadt, hvd]
                          let inst := instantiateVariantFields vd tyArgs
                          let m := inst.length
                          let hasMutField := vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
                          let shiftedInst := inst.map (shiftValTy m)
                          let fieldEntries : List VcBinderEntry := shiftedInst.map (fun ft =>
                            let ipr := hasMutField || isPolyOrRefCoreTy ft
                            { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                              predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R ft, letRhs? := none })
                          have htmBr : VcBinderTypesMatch Δ R (shiftedInst ++ Γ.map (shiftValTy m))
                              (fieldEntries ++ env.map (shiftBinderEntry Δ m)) := by
                            have hlenF : fieldEntries.length = shiftedInst.length := by simp [fieldEntries]
                            have hlenS : shiftedInst.length = m := by simp [shiftedInst, m]
                            rw [← hlenS]
                            refine htm.prependShift hlenF (fun j ent ft hent hft => ?_)
                            simp only [fieldEntries, List.getElem?_map] at hent
                            rw [hft] at hent
                            rcases Option.some.inj hent with rfl
                            by_cases hipr : (hasMutField || isPolyOrRefCoreTy ft) = true
                            · exact Or.inl hipr
                            · simp [hipr, valPredModTyEq_refl]
                          have hplainF : ∀ ent ∈ fieldEntries, ent.letRhs? = none := by
                            intro ent hent; rcases List.mem_map.mp hent with ⟨_, _, rfl⟩; rfl
                          have hfdBr : VcFactsDeriv Δ D.length
                              (facts.map (shiftLocalFact Δ m) ++
                                [.casesMatch (vcShiftExpr Δ m scrut) adtId vi (List.range m)])
                              (fieldEntries ++ env.map (shiftBinderEntry Δ m))
                              (if hasMutField then pathFacts.map (shiftPathFact Δ m)
                               else pathFacts.map (shiftPathFact Δ m) ++
                                 [.casesMatch (vcShiftExpr Δ m scrut) adtId vi tyArgs (List.range m)]) := by
                            have hlenF : fieldEntries.length = m := by simp [fieldEntries, shiftedInst, m]
                            by_cases hmut : hasMutField = true
                            · simp only [hmut, ↓reduceIte]
                              refine .weakenFacts (fun f hf => List.mem_append_left _ hf) ?_
                              rw [← hlenF]
                              exact .pushPlain fieldEntries hplainF hfd
                            · simp only [hmut, Bool.false_eq_true, ↓reduceIte]
                              rw [← hlenF]
                              exact .pushCases adtId vi tyArgs scrut fieldEntries hScrutGv hplainF hfd
                          have hbrLe := exprBranchesAstDepth_mem (List.mem_of_getElem? hget)
                          have hi0' : (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure tvars ΓK ΓR
                              (shiftedInst ++ Γ.map (shiftValTy m))
                              (fieldEntries ++ env.map (shiftBinderEntry Δ m))
                              (if hasMutField then pathFacts.map (shiftPathFact Δ m)
                               else pathFacts.map (shiftPathFact Δ m) ++
                                 [.casesMatch (vcShiftExpr Δ m scrut) adtId vi tyArgs (List.range m)])
                              b st_i (curAbsPath ++ [i + 1])).2 = sfx_i ++ st_i.2 := by
                            dsimp only [brChildArgs] at hi0
                            rw [hvdeclEq] at hi0
                            exact hi0
                          have huB := hStepChild (i + 1) b (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                            (checkInputAllocsBranches_getElem? halloc.1.2 hget) hsynBr htmBr hfdBr hi0'
                            (fun rel' hrel' => by
                              obtain ⟨raw, hrB, hc, hsf, hd⟩ := happB i vi b hm rel' hrel'
                              exact ⟨raw, hmem_i raw hrB rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩)
                          simpa [hvdeclEq] using huB
                        cases elseBr with
                        | none =>
                          dsimp only at hcol
                          have hComb : (sfxB ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                            rw [List.append_assoc, ← h0_dec, ← hB_all]; exact hcol
                          have hsfxEq : sfx = sfxB ++ sfx0 := (List.append_cancel_right hComb).symm
                          subst hsfxEq
                          have hne := approved_no_empty_of_cons_tags
                            (fun raw hr => by
                              rcases List.mem_append.mp hr with hb | h0r
                              · obtain ⟨p, _, r1, hc1⟩ := htagsB raw hb; exact ⟨p.1 + 1, r1, hc1⟩
                              · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                          obtain ⟨huS, huBrs⟩ := hBrsUpg
                            (fun rel' hrel' => by
                              obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                              rcases List.mem_append.mp hr with hb | h0r
                              · obtain ⟨p, _, r1, hc1⟩ := htagsB raw hb
                                cases List.append_cancel_left (hc.symm.trans hc1)
                              · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩)
                            (fun i _ _ _ rel' hrel' => by
                              obtain ⟨raw, hr, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                              rcases List.mem_append.mp hr with hb | h0r
                              · exact ⟨raw, hb, hc, hsf, hd⟩
                              · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                                cases List.append_cancel_left (hc.symm.trans hc0))
                          unfold transformExprAtPathsFuel
                          simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                          exact .cases_ huS huBrs .none
                        | some eb =>
                          dsimp only at hcol
                          obtain ⟨sfxE, hE_dec, hrelE⟩ :=
                            collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ env pathFacts
                              eb stBrs (curAbsPath ++ [branches.length + 1])
                          have hComb : (sfxE ++ sfxB ++ sfx0) ++ st.2 = sfx ++ st.2 := by
                            simp only [List.append_assoc]; rw [← h0_dec, ← hB_all, ← hE_dec]; exact hcol
                          have hsfxEq : sfx = sfxE ++ sfxB ++ sfx0 := (List.append_cancel_right hComb).symm
                          subst hsfxEq
                          have hne := approved_no_empty_of_cons_tags
                            (fun raw hr => by
                              rcases List.mem_append.mp hr with hEB | h0r
                              · rcases List.mem_append.mp hEB with he | hb
                                · obtain ⟨re, hce⟩ := hrelE raw he
                                  exact ⟨branches.length + 1, re, by rw [hce, List.append_assoc]; rfl⟩
                                · obtain ⟨p, _, r1, hc1⟩ := htagsB raw hb; exact ⟨p.1 + 1, r1, hc1⟩
                              · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; exact ⟨0, r0, by rw [hc0, List.append_assoc]; rfl⟩) happ
                          obtain ⟨huS, huBrs⟩ := hBrsUpg
                            (fun rel' hrel' => by
                              obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (0 :: rel') ((mem_stepAstPaths_iff 0 paths rel').mp hrel')
                              rcases List.mem_append.mp hr with hEB | h0r
                              · rcases List.mem_append.mp hEB with he | hb
                                · obtain ⟨re, hce⟩ := hrelE raw he; rw [List.append_assoc] at hce
                                  cases List.append_cancel_left (hc.symm.trans hce)
                                · obtain ⟨p, _, r1, hc1⟩ := htagsB raw hb
                                  cases List.append_cancel_left (hc.symm.trans hc1)
                              · exact ⟨raw, h0r, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩)
                            (fun i vi b hm rel' hrel' => by
                              have hltI := hBrTagLt (i, (vi, b)) hm
                              obtain ⟨raw, hr, hc, hsf, hd⟩ := happ ((i + 1) :: rel') ((mem_stepAstPaths_iff (i + 1) paths rel').mp hrel')
                              rcases List.mem_append.mp hr with hEB | h0r
                              · rcases List.mem_append.mp hEB with he | hb
                                · obtain ⟨re, hce⟩ := hrelE raw he; rw [List.append_assoc] at hce
                                  have heq := (List.cons.inj (List.append_cancel_left (hc.symm.trans hce))).1
                                  omega
                                · exact ⟨raw, hb, hc, hsf, hd⟩
                              · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                                cases List.append_cancel_left (hc.symm.trans hc0))
                          unfold checkCasesElse at helseSyn
                          obtain ⟨_, hebSyn, _⟩ := bind_ok_vc helseSyn
                          have huElse := hStepChild (branches.length + 1) eb
                            (by simp only [exprAstDepth, exprOptAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                            halloc.2 hebSyn htm hfd hE_dec
                            (fun rel' hrel' => by
                              obtain ⟨raw, hr, hc, hsf, hd⟩ :=
                                happ ((branches.length + 1) :: rel')
                                  ((mem_stepAstPaths_iff (branches.length + 1) paths rel').mp hrel')
                              rcases List.mem_append.mp hr with hEB | h0r
                              · rcases List.mem_append.mp hEB with he | hb
                                · exact ⟨raw, he, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                                · obtain ⟨p, hp, r1, hc1⟩ := htagsB raw hb
                                  have hltP := hBrTagLt p hp
                                  have heq := (List.cons.inj (List.append_cancel_left (hc.symm.trans hc1))).1
                                  omega
                              · obtain ⟨r0, hc0⟩ := hrel0 raw h0r; rw [List.append_assoc] at hc0
                                cases List.append_cancel_left (hc.symm.trans hc0))
                          unfold transformExprAtPathsFuel
                          simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                          exact .cases_ huS huBrs (.some huElse)
                      · cases hr1
                    · cases h0
                  · cases h0
              | recLam sigs bodies idx pas =>
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · rename_i hsigCond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hsigCond
                  have hsigLen : sigs.length = bodies.length := hsigCond.1.1.1
                  cases hsIdx : sigs[idx]? with
                  | none => rw [hsIdx] at h0; cases h0
                  | some trip =>
                    rcases trip with ⟨pbsI, psI, rtI⟩
                    rw [hsIdx] at h0; dsimp only at h0
                    cases hap : applyPolyArgs Δ tvars ΓK ΓR pas (wrapPolyBinders pbsI (.arrow psI rtI)) with
                    | none => rw [hap] at h0; cases h0
                    | some _ =>
                      rw [hap] at h0; dsimp only at h0
                      obtain ⟨_, hrecSyn, _⟩ := bind_ok_vc h0
                      let k := sigs.length
                      let Γ_rec := (sigRecTys sigs).map (shiftValTy k) ++ Γ.map (shiftValTy k)
                      let recEntries : List VcBinderEntry := sigs.map (fun (pbs, _, _) =>
                        { isUserBinder := true, rawName := none, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
                      let recChildArgs := fun (bi : Nat) (bExpr : Expr) =>
                        let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
                        let (nt, _, _) := countPolyBinders pbs
                        let (tvars_b, ΓK_b, ΓR_b, Γ_rec_b) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                        let m := ps.length
                        let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
                        let Γ_body := instPs ++ Γ_rec_b.map (shiftValTy m)
                        let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
                        let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
                        let paramEntries : List VcBinderEntry := instPs.map (fun pt =>
                          let ipr := isPolyOrRefCoreTy pt
                          { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                            predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none })
                        (tvars_b, ΓK_b, ΓR_b, Γ_body, paramEntries ++ recEntries ++ envShift, pfsShift, bExpr)
                      dsimp only at hcol
                      rw [enumList_eq_enumListFrom bodies] at hcol
                      obtain ⟨sfxAll, hAll, htags, hitem⟩ :=
                        foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                          recChildArgs (enumListFrom 0 bodies) st (enumListFrom_nodup_fst 0 bodies)
                      have hsfxEq : sfx = sfxAll := List.append_cancel_right (hcol.symm.trans hAll)
                      subst hsfxEq
                      have hne := approved_no_empty_of_cons_tags
                        (fun raw hr => by obtain ⟨p, _, r1, hc1⟩ := htags raw hr; exact ⟨p.1, r1, hc1⟩) happ
                      unfold transformExprAtPathsFuel
                      simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                      refine .recLam (verifiedUpgradeBodies_of_enumFrom
                        (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                        0 sigs bodies hsigLen fun i pbs ps rt b hs hm => ?_)
                      obtain ⟨_, hgetB⟩ := mem_enumListFrom_iff.mp hm
                      simp only [Nat.sub_zero] at hs hgetB
                      obtain ⟨_, hsynB⟩ := checkRecBodies_getElem? hrecSyn hs hgetB
                      obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitem i b hm
                      let nt := (countPolyBinders pbs).1
                      let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                      let m := ps.length
                      let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
                      let paramEntries : List VcBinderEntry := instPs.map (fun pt =>
                        let ipr := isPolyOrRefCoreTy pt
                        { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                          predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none })
                      obtain ⟨dk, dr, hepEq⟩ := enterPolyBinders_shiftAll_eq pbs tvars ΓK ΓR Γ_rec
                      have hΓbodyEq : instPs ++ ep.2.2.2.map (shiftValTy m) =
                          (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)) ++
                          ((Γ.map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m) := by
                        dsimp only [ep, Γ_rec] at hepEq ⊢
                        rw [hepEq, List.map_append, List.map_append, List.append_assoc]
                      have hShiftValAdd : ∀ (t : Ty),
                          shiftValTy m (shiftAll nt dk dr (shiftValTy k t)) =
                            shiftValTy (m + k) (shiftAll nt dk dr t) := by
                        intro t
                        rw [shiftAll_comm_shiftValTy, shiftValTy_add]
                      have hΓtailEq : ((Γ.map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m) =
                          (Γ.map (shiftAll nt dk dr)).map (shiftValTy (m + k)) := by
                        simp only [List.map_map]
                        congr 1; funext t; exact hShiftValAdd t
                      have htmBody : VcBinderTypesMatch Δ R (instPs ++ ep.2.2.2.map (shiftValTy m))
                          (paramEntries ++ recEntries ++
                            env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))) := by
                        rw [hΓbodyEq, hΓtailEq]
                        have hlenPre : (paramEntries ++ recEntries).length =
                            (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)).length := by
                          simp [paramEntries, recEntries, instPs, sigRecTys, m, k]
                        have hlenMK : (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)).length = m + k := by
                          simp [instPs, sigRecTys, m, k]
                        have hEnvComm : env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)) =
                            (env.map (shiftTyBinderEntry nt)).map (shiftBinderEntry Δ (m + k)) := by
                          rw [List.map_map]; congr 1; funext ent; exact shiftTyBinderEntry_comm Δ nt (m + k) ent
                        rw [hEnvComm, ← hlenMK]
                        refine ((htm.shiftAll nt dk dr).shiftTyBinder nt).prependShift hlenPre
                          (fun j ent ft hent hft => ?_)
                        by_cases hj : j < paramEntries.length
                        · rw [List.getElem?_append_left hj] at hent
                          have hjI : j < instPs.length := by simpa [paramEntries] using hj
                          rw [List.getElem?_append_left hjI] at hft
                          simp only [paramEntries, List.getElem?_map] at hent
                          rw [hft] at hent
                          rcases Option.some.inj hent with rfl
                          by_cases hipr : isPolyOrRefCoreTy ft = true
                          · exact Or.inl hipr
                          · simp [hipr, valPredModTyEq_refl]
                        · have hge : paramEntries.length ≤ j := Nat.le_of_not_lt hj
                          rw [List.getElem?_append_right hge] at hent
                          simp only [recEntries, List.getElem?_map] at hent
                          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hent
                          exact Or.inr (Or.inl rfl)
                      have hfdBody : VcFactsDeriv Δ D.length
                          (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k) f)))
                          (paramEntries ++ recEntries ++
                            env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)))
                          (pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))) := by
                        have hlenPR : (paramEntries ++ recEntries).length = m + k := by
                          simp [paramEntries, recEntries, instPs, m, k]
                        have hFComm : facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k) f)) =
                            (facts.map (shiftTyLocalFact nt)).map (shiftLocalFact Δ (m + k)) := by
                          rw [List.map_map]; congr 1; funext f; exact shiftTyLocalFact_comm Δ nt (m + k) f
                        have hEComm : env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)) =
                            (env.map (shiftTyBinderEntry nt)).map (shiftBinderEntry Δ (m + k)) := by
                          rw [List.map_map]; congr 1; funext ent; exact shiftTyBinderEntry_comm Δ nt (m + k) ent
                        have hPComm : pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf)) =
                            (pathFacts.map (shiftTyPathFact nt)).map (shiftPathFact Δ (m + k)) := by
                          rw [List.map_map]; congr 1; funext pf; exact shiftTyPathFact_comm Δ nt (m + k) pf
                        rw [hFComm, hEComm, hPComm, ← hlenPR]
                        refine .pushPlain (paramEntries ++ recEntries) (fun ent hent => ?_) (.shiftTy nt hfd)
                        rcases List.mem_append.mp hent with hp | hr
                        · rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
                        · rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
                      have hi0' : (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure ep.1 ep.2.1 ep.2.2.1
                          (instPs ++ ep.2.2.2.map (shiftValTy m))
                          (paramEntries ++ recEntries ++
                            env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)))
                          (pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf)))
                          b st_i (curAbsPath ++ [i])).2 = sfx_i ++ st_i.2 := by
                        simpa [recChildArgs, hs, ep, nt, m, instPs, paramEntries, Function.comp_def] using hi0
                      exact hStepChild i b
                        (Nat.lt_succ_of_le (exprListAstDepth_mem (List.mem_of_getElem? hgetB)))
                        (checkInputAllocsList_getElem? halloc hgetB) hsynB htmBody hfdBody hi0'
                        (fun rel' hrel' => by
                          obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                          exact ⟨raw, hmem_i raw hr rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩)
                · cases h0
              | letrec sigs bodies body =>
                simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
                unfold synthExprTR at hsyn; obtain ⟨_, h0⟩ := applyLetExitExcept_ok_vc hsyn
                split at h0
                · rename_i hsigCond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hsigCond
                  have hsigLen : sigs.length = bodies.length := hsigCond.1.1
                  obtain ⟨_, hrecSyn, hr1⟩ := bind_ok_vc h0
                  obtain ⟨_, hbodySyn, _⟩ := bind_ok_vc hr1
                  let k := sigs.length
                  let Γ_rec := (sigRecTys sigs).map (shiftValTy k) ++ Γ.map (shiftValTy k)
                  let recEntries : List VcBinderEntry := sigs.map (fun (pbs, _, _) =>
                    { isUserBinder := true, rawName := none, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
                  let recChildArgs := fun (bi : Nat) (bExpr : Expr) =>
                    let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
                    let (nt, _, _) := countPolyBinders pbs
                    let (tvars_b, ΓK_b, ΓR_b, Γ_rec_b) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                    let m := ps.length
                    let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
                    let Γ_body := instPs ++ Γ_rec_b.map (shiftValTy m)
                    let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
                    let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
                    let paramEntries : List VcBinderEntry := instPs.map (fun pt =>
                      let ipr := isPolyOrRefCoreTy pt
                      { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                        predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none })
                    (tvars_b, ΓK_b, ΓR_b, Γ_body, paramEntries ++ recEntries ++ envShift, pfsShift, bExpr)
                  dsimp only at hcol
                  rw [enumList_eq_enumListFrom bodies] at hcol
                  obtain ⟨sfxB, hB_all, htagsB, hitemB⟩ :=
                    foldl_disjoint_idx fuelC' curAbsPath id (fun _ _ h => h)
                      recChildArgs (enumListFrom 0 bodies) st (enumListFrom_nodup_fst 0 bodies)
                  let stBodies := (enumListFrom 0 bodies).foldl (fun cur (i, x) =>
                    let a := recChildArgs i x
                    collectRawVcsInExprFuel fuelC' Δ R D_vc defPure a.1 a.2.1 a.2.2.1 a.2.2.2.1
                      a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 cur (curAbsPath ++ [i])) st
                  obtain ⟨sfxM, hM_dec, hrelM⟩ :=
                    collectRawVcsInExprFuel_decomp Δ R D_vc defPure fuelC' tvars ΓK ΓR Γ_rec
                      (recEntries ++ env.map (shiftBinderEntry Δ k))
                      (pathFacts.map (shiftPathFact Δ k))
                      body stBodies (curAbsPath ++ [bodies.length])
                  have hComb : (sfxM ++ sfxB) ++ st.2 = sfx ++ st.2 := by
                    dsimp only [id] at hB_all
                    dsimp only [stBodies] at hM_dec
                    rw [List.append_assoc, ← hB_all, ← hM_dec]; exact hcol
                  have hsfxEq : sfx = sfxM ++ sfxB := (List.append_cancel_right hComb).symm
                  subst hsfxEq
                  have hBodTagLt : ∀ p ∈ enumListFrom 0 bodies, p.1 < bodies.length := by
                    intro p hp
                    obtain ⟨_, hget⟩ := mem_enumListFrom_iff.mp hp
                    simp only [Nat.sub_zero] at hget
                    exact (List.getElem?_eq_some_iff.mp hget).1
                  have hne := approved_no_empty_of_cons_tags
                    (fun raw hr => by
                      rcases List.mem_append.mp hr with hm | hb
                      · obtain ⟨rm, hcm⟩ := hrelM raw hm
                        exact ⟨bodies.length, rm, by rw [hcm, List.append_assoc]; rfl⟩
                      · obtain ⟨p, _, r1, hc1⟩ := htagsB raw hb; exact ⟨p.1, r1, hc1⟩) happ
                  have htmRec : VcBinderTypesMatch Δ R Γ_rec (recEntries ++ env.map (shiftBinderEntry Δ k)) := by
                    have hlenR : recEntries.length = ((sigRecTys sigs).map (shiftValTy k)).length := by
                      simp [recEntries, sigRecTys]
                    have hlenS : ((sigRecTys sigs).map (shiftValTy k)).length = k := by
                      simp [sigRecTys, k]
                    have hres := htm.prependShift hlenR (fun j ent _ hent _ => by
                      simp only [recEntries, List.getElem?_map] at hent
                      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hent
                      exact Or.inr (Or.inl rfl))
                    dsimp only [Γ_rec]
                    simpa only [hlenS] using hres
                  have hfdRec : VcFactsDeriv Δ D.length (facts.map (shiftLocalFact Δ k))
                      (recEntries ++ env.map (shiftBinderEntry Δ k))
                      (pathFacts.map (shiftPathFact Δ k)) := by
                    have hlenR : recEntries.length = k := by simp [recEntries, k]
                    rw [← hlenR]
                    exact .pushPlain recEntries (fun ent hent => by
                      rcases List.mem_map.mp hent with ⟨_, _, rfl⟩; rfl) hfd
                  have huMain := hStepChild bodies.length body
                    (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    halloc.2 hbodySyn htmRec hfdRec hM_dec
                    (fun rel' hrel' => by
                      obtain ⟨raw, hr, hc, hsf, hd⟩ :=
                        happ (bodies.length :: rel') ((mem_stepAstPaths_iff bodies.length paths rel').mp hrel')
                      rcases List.mem_append.mp hr with hm | hb
                      · exact ⟨raw, hm, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩
                      · obtain ⟨p, hp, r1, hc1⟩ := htagsB raw hb
                        dsimp only [id] at hc1
                        have hltP := hBodTagLt p hp
                        have heq := (List.cons.inj (List.append_cancel_left (hc.symm.trans hc1))).1
                        omega)
                  unfold transformExprAtPathsFuel
                  simp only [hpNe, Bool.false_eq_true, ↓reduceIte, hne, enumList_eq_enumListFrom]
                  refine .letrec
                    (verifiedUpgradeBodies_of_enumFrom
                      (fun i x => transformExprAtPathsFuel upgradeCastMatch fuelT' (stepAstPaths i paths) x)
                      0 sigs bodies hsigLen fun i pbs ps rt b hs hm => ?_)
                    huMain
                  obtain ⟨_, hgetB⟩ := mem_enumListFrom_iff.mp hm
                  simp only [Nat.sub_zero] at hs hgetB
                  obtain ⟨_, hsynB⟩ := checkRecBodies_getElem? hrecSyn hs hgetB
                  obtain ⟨st_i, sfx_i, hi0, hmem_i⟩ := hitemB i b hm
                  let nt := (countPolyBinders pbs).1
                  let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                  let m := ps.length
                  let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
                  let paramEntries : List VcBinderEntry := instPs.map (fun pt =>
                    let ipr := isPolyOrRefCoreTy pt
                    { isUserBinder := true, rawName := none, isPolyOrRef := ipr,
                      predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt, letRhs? := none })
                  obtain ⟨dk, dr, hepEq⟩ := enterPolyBinders_shiftAll_eq pbs tvars ΓK ΓR Γ_rec
                  have hΓbodyEq : instPs ++ ep.2.2.2.map (shiftValTy m) =
                      (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)) ++
                      ((Γ.map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m) := by
                    dsimp only [ep, Γ_rec] at hepEq ⊢
                    rw [hepEq, List.map_append, List.map_append, List.append_assoc]
                  have hShiftValAdd : ∀ (t : Ty),
                      shiftValTy m (shiftAll nt dk dr (shiftValTy k t)) =
                        shiftValTy (m + k) (shiftAll nt dk dr t) := by
                    intro t
                    rw [shiftAll_comm_shiftValTy, shiftValTy_add]
                  have hΓtailEq : ((Γ.map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m) =
                      (Γ.map (shiftAll nt dk dr)).map (shiftValTy (m + k)) := by
                    simp only [List.map_map]
                    congr 1; funext t; exact hShiftValAdd t
                  have htmBody : VcBinderTypesMatch Δ R (instPs ++ ep.2.2.2.map (shiftValTy m))
                      (paramEntries ++ recEntries ++
                        env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))) := by
                    rw [hΓbodyEq, hΓtailEq]
                    have hlenPre : (paramEntries ++ recEntries).length =
                        (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)).length := by
                      simp [paramEntries, recEntries, instPs, sigRecTys, m, k]
                    have hlenMK : (instPs ++ (((sigRecTys sigs).map (shiftValTy k)).map (shiftAll nt dk dr)).map (shiftValTy m)).length = m + k := by
                      simp [instPs, sigRecTys, m, k]
                    have hEnvComm : env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)) =
                        (env.map (shiftTyBinderEntry nt)).map (shiftBinderEntry Δ (m + k)) := by
                      rw [List.map_map]; congr 1; funext ent; exact shiftTyBinderEntry_comm Δ nt (m + k) ent
                    rw [hEnvComm, ← hlenMK]
                    refine ((htm.shiftAll nt dk dr).shiftTyBinder nt).prependShift hlenPre
                      (fun j ent ft hent hft => ?_)
                    by_cases hj : j < paramEntries.length
                    · rw [List.getElem?_append_left hj] at hent
                      have hjI : j < instPs.length := by simpa [paramEntries] using hj
                      rw [List.getElem?_append_left hjI] at hft
                      simp only [paramEntries, List.getElem?_map] at hent
                      rw [hft] at hent
                      rcases Option.some.inj hent with rfl
                      by_cases hipr : isPolyOrRefCoreTy ft = true
                      · exact Or.inl hipr
                      · simp [hipr, valPredModTyEq_refl]
                    · have hge : paramEntries.length ≤ j := Nat.le_of_not_lt hj
                      rw [List.getElem?_append_right hge] at hent
                      simp only [recEntries, List.getElem?_map] at hent
                      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hent
                      exact Or.inr (Or.inl rfl)
                  have hfdBody : VcFactsDeriv Δ D.length
                      (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k) f)))
                      (paramEntries ++ recEntries ++
                        env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)))
                      (pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))) := by
                    have hlenPR : (paramEntries ++ recEntries).length = m + k := by
                      simp [paramEntries, recEntries, instPs, m, k]
                    have hFComm : facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k) f)) =
                        (facts.map (shiftTyLocalFact nt)).map (shiftLocalFact Δ (m + k)) := by
                      rw [List.map_map]; congr 1; funext f; exact shiftTyLocalFact_comm Δ nt (m + k) f
                    have hEComm : env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)) =
                        (env.map (shiftTyBinderEntry nt)).map (shiftBinderEntry Δ (m + k)) := by
                      rw [List.map_map]; congr 1; funext ent; exact shiftTyBinderEntry_comm Δ nt (m + k) ent
                    have hPComm : pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf)) =
                        (pathFacts.map (shiftTyPathFact nt)).map (shiftPathFact Δ (m + k)) := by
                      rw [List.map_map]; congr 1; funext pf; exact shiftTyPathFact_comm Δ nt (m + k) pf
                    rw [hFComm, hEComm, hPComm, ← hlenPR]
                    refine .pushPlain (paramEntries ++ recEntries) (fun ent hent => ?_) (.shiftTy nt hfd)
                    rcases List.mem_append.mp hent with hp | hr
                    · rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
                    · rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
                  have hi0' : (collectRawVcsInExprFuel fuelC' Δ R D_vc defPure ep.1 ep.2.1 ep.2.2.1
                      (instPs ++ ep.2.2.2.map (shiftValTy m))
                      (paramEntries ++ recEntries ++
                        env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent)))
                      (pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf)))
                      b st_i (curAbsPath ++ [i])).2 = sfx_i ++ st_i.2 := by
                    simpa [recChildArgs, hs, ep, nt, m, instPs, paramEntries, Function.comp_def] using hi0
                  have hbLe := exprListAstDepth_mem (List.mem_of_getElem? hgetB)
                  have hltI : i < bodies.length := hBodTagLt (i, b) hm
                  exact hStepChild i b
                    (by simp only [exprAstDepth, nat_max_eq_ite]; repeat (first | omega | split))
                    (checkInputAllocsList_getElem? halloc.1 hgetB) hsynB htmBody hfdBody hi0'
                    (fun rel' hrel' => by
                      obtain ⟨raw, hr, hc, hsf, hd⟩ := happ (i :: rel') ((mem_stepAstPaths_iff i paths rel').mp hrel')
                      rcases List.mem_append.mp hr with hmM | hbB
                      · obtain ⟨rm, hcm⟩ := hrelM raw hmM; rw [List.append_assoc] at hcm
                        have heq := (List.cons.inj (List.append_cancel_left (hc.symm.trans hcm))).1
                        omega
                      · exact ⟨raw, hmem_i raw hbB rel' hc, by rw [hc, List.append_assoc]; rfl, hsf, hd⟩)
                · cases h0
  intro fuelC fuelT tvars ΓK ΓR Γ facts env pathFacts st curAbsPath sfx paths letExit T
    hfuelC hfuelT halloc hsyn htm hfd hcol happ
  exact hMain (exprAstDepth e) e (Nat.le_refl _) hfuelC hfuelT halloc hsyn htm hfd hcol happ

private theorem transformExprAtPaths_root_verifiedUpgrade
    {Δ : Adts} {R : Refines} {D D_vc : Defs}
    (hDPre : D.map (·.ty) <+: D_vc.map (·.ty))
    {e : Expr} {st : Nat × List RawVc} {curAbsPath : AstPath}
    {sfx : List RawVc} {paths : List AstPath} {T : Ty}
    (halloc : checkInputAllocsWith false Δ e = true)
    (hsyn : synthExpr Δ R D 0 [] [] [] e = .ok T)
    (hcol : (collectRawVcsInExpr Δ R D_vc (storeFreeDefPred D_vc) e st curAbsPath).2 = sfx ++ st.2)
    (happ : ApprovedInSfx Δ D_vc curAbsPath sfx paths) :
    VerifiedUpgrade Δ R D (eraseDefs D_vc) 0 [] [] [] []
      e (transformExprAtPaths upgradeCastMatch paths e) := by
  unfold collectRawVcsInExpr at hcol
  unfold transformExprAtPaths
  by_cases hnc : (!exprHasRefineCast e) = true
  · simp only [hnc, ↓reduceIte] at hcol
    have hsfxNil : sfx = [] := List.append_cancel_right (hcol.symm.trans (List.nil_append st.2).symm)
    subst hsfxNil
    have hpNil : paths = [] := by
      cases paths with
      | nil => rfl
      | cons p0 _ => obtain ⟨_, hm, _⟩ := happ p0 List.mem_cons_self; cases hm
    subst hpNil
    rw [transformExprAtPathsFuel_empty]
    exact VerifiedUpgrade.refl halloc (wfRecArities_of_synthExprTR hsyn)
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hcol
    exact transformExprAtPathsFuel_verifiedUpgrade hDPre e
      (Nat.lt_succ_self _)
      (fun _ => Nat.lt_succ_self _)
      halloc hsyn (.empty Δ R) .empty hcol happ

private theorem collectRawVcsInExpr_decomp
    (Δ : Adts) (R : Refines) (D_vc : Defs) (defPure : Nat → Bool)
    (e : Expr) (st : Nat × List RawVc) (curAbsPath : AstPath) :
    ∃ sfx,
      (collectRawVcsInExpr Δ R D_vc defPure e st curAbsPath).2 = sfx ++ st.2 ∧
      ∀ raw ∈ sfx, ∃ rel, raw.castPath = curAbsPath ++ rel := by
  unfold collectRawVcsInExpr
  by_cases hnc : (!exprHasRefineCast e) = true
  · simp only [hnc, ↓reduceIte]; exact ⟨[], rfl, fun _ h => nomatch h⟩
  · simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    exact collectRawVcsInExprFuel_decomp Δ R D_vc defPure (exprAstDepth e + 1) 0 [] [] [] [] [] e st curAbsPath

private theorem collectRawVcsInTopDecl_decomp
    (Δ : Adts) (R : Refines) (D_vc : Defs) (defPure : Nat → Bool)
    (st : Nat × List RawVc) (dIdx : Nat) (decl : TopDecl) :
    ∃ sfx,
      (collectRawVcsInTopDecl Δ R D_vc defPure st dIdx decl).2 = sfx ++ st.2 ∧
      ∀ raw ∈ sfx,
        (∃ fIdx rel, raw.castPath = 0 :: dIdx :: fIdx :: rel) ∨
        (∃ rel, raw.castPath = 1 :: dIdx :: rel) := by
  unfold collectRawVcsInTopDecl
  cases decl with
  | valDecl _ init =>
    obtain ⟨sfx, h, hrel⟩ := collectRawVcsInExpr_decomp Δ R D_vc defPure init st [1, dIdx]
    exact ⟨sfx, h, fun r hr => by obtain ⟨rel, hc⟩ := hrel r hr; exact Or.inr ⟨rel, hc⟩⟩
  | funGroup fds =>
    dsimp only
    rw [enumList_eq_enumListFrom fds]
    suffices ∀ (items : List (Nat × DefEntry)) (st0 : Nat × List RawVc),
        ∃ sfx,
          (items.foldl (fun cur (fIdx, fd) =>
            collectRawVcsInExpr Δ R D_vc defPure fd.body cur [0, dIdx, fIdx]) st0).2 = sfx ++ st0.2 ∧
          ∀ raw ∈ sfx,
            (∃ fIdx rel, raw.castPath = 0 :: dIdx :: fIdx :: rel) ∨
            (∃ rel, raw.castPath = 1 :: dIdx :: rel) from
      this (enumListFrom 0 fds) st
    intro items
    induction items with
    | nil => intro _; exact ⟨[], rfl, fun _ h => nomatch h⟩
    | cons p rest ih =>
      rcases p with ⟨fIdx, fd⟩
      intro st0
      obtain ⟨s0, h0, hr0⟩ := collectRawVcsInExpr_decomp Δ R D_vc defPure fd.body st0 [0, dIdx, fIdx]
      obtain ⟨sR, hR, hrR⟩ := ih (collectRawVcsInExpr Δ R D_vc defPure fd.body st0 [0, dIdx, fIdx])
      refine ⟨sR ++ s0, by dsimp only [List.foldl]; rw [hR, h0, List.append_assoc], fun r hr => ?_⟩
      rcases List.mem_append.mp hr with h1 | h2
      · exact hrR r h1
      · obtain ⟨rel, hc⟩ := hr0 r h2
        exact Or.inl ⟨fIdx, rel, hc⟩

private theorem collectDagEnv_eq_dagAll (mods : List ModuleUnit) (leaf : ModuleUnit) :
    (collectDagEnv mods leaf).1 = dagAllAdts mods leaf ∧
    (collectDagEnv mods leaf).2.1 = dagAllRefines mods leaf := by
  have hStep : ∀ (u : ModuleUnit) (a : Adts) (r : Refines) (d : Defs),
      (appendModuleEnv u a r d).1 = a ++ u.adts ∧
      (appendModuleEnv u a r d).2.1 = r ++ u.refines :=
    fun _ _ _ _ => ⟨rfl, rfl⟩
  have hFold : ∀ (ms : List ModuleUnit) (a : Adts) (r : Refines) (d : Defs),
      (ms.foldl (fun (a0, r0, d0) u => appendModuleEnv u a0 r0 d0) (a, r, d)).1 =
        ms.foldl (fun acc m => acc ++ m.adts) a ∧
      (ms.foldl (fun (a0, r0, d0) u => appendModuleEnv u a0 r0 d0) (a, r, d)).2.1 =
        ms.foldl (fun acc m => acc ++ m.refines) r := by
    intro ms
    induction ms with
    | nil => intros; exact ⟨rfl, rfl⟩
    | cons m rest ih =>
      intro a r d
      exact ih (a ++ m.adts) (r ++ m.refines) _
  obtain ⟨h1, h2⟩ := hFold mods [] [] []
  unfold collectDagEnv dagAllAdts dagAllRefines
  rw [List.foldl_append, List.foldl_append]
  dsimp only [List.foldl]
  exact ⟨(hStep leaf _ _ _).1.trans (congrArg (· ++ leaf.adts) h1),
         (hStep leaf _ _ _).2.trans (congrArg (· ++ leaf.refines) h2)⟩

private theorem checkModuleListWith_defTys_eq :
    ∀ (ms : List ModuleUnit) (Δ Δ_out : Adts) (R R_out : Refines) (D_sig D_out : Defs)
      (a0 : Adts) (r0 : Refines) (d0 : Defs),
      D_sig.map (·.ty) = d0.map (·.ty) →
      checkModuleListWith false Δ R D_sig ms = .ok (Δ_out, R_out, D_out) →
      D_out.map (·.ty) =
        (ms.foldl (fun (a, r, d) u => appendModuleEnv u a r d) (a0, r0, d0)).2.2.map (·.ty)
  | [], _, _, _, _, _, _, _, _, _, hD, h => by
    cases h; exact hD
  | m :: ms, Δ, Δ_out, R, R_out, D_sig, D_out, a0, r0, d0, hD, h => by
    unfold checkModuleListWith at h
    obtain ⟨⟨Δ1, R1, D1⟩, hm, hrest⟩ := bind_ok_vc h
    have htopD1 : D1.map (·.ty) = (appendModuleEnv m a0 r0 d0).2.2.map (·.ty) := by
      unfold checkModuleInEnvWith at hm
      dsimp only at hm
      split at hm
      · split at hm
        · obtain ⟨D_top, htop, hpost⟩ := bind_ok_vc hm
          have hdEq : D1 = D_top := by
            split at hpost
            · cases hmM : m.main with
              | none => rw [hmM] at hpost; cases hpost; rfl
              | some p =>
                rcases p with ⟨_, _⟩
                rw [hmM] at hpost; dsimp only at hpost
                split at hpost
                · obtain ⟨_, _, hsub⟩ := bind_ok_vc hpost
                  split at hsub <;> cases hsub; rfl
                · cases hpost
            · cases hpost
          subst hdEq
          dsimp only [appendModuleEnv]
          clear hpost hrest
          suffices ∀ (ds : List TopDecl) (Ds : Defs) (da : Defs),
              Ds.map (·.ty) = da.map (·.ty) →
              checkTopDeclsWith false (Δ ++ m.adts) (R ++ m.refines) Ds ds = .ok D1 →
              D1.map (·.ty) =
                (ds.foldl (fun acc d => match d with
                  | .funGroup fds => acc ++ fds
                  | .valDecl ty init => acc ++ [{ ty, body := init }]) da).map (·.ty) from
            this m.decls D_sig d0 hD htop
          intro ds
          induction ds with
          | nil => intro _ _ hDs ht; cases ht; exact hDs
          | cons decl restDs ihd =>
            intro Ds da hDs ht
            cases decl with
            | funGroup fds =>
              unfold checkTopDeclsWith at ht
              obtain ⟨_, _, htl⟩ := bind_ok_vc ht
              exact ihd (Ds ++ fds) (da ++ fds) (by simp [List.map_append, hDs]) htl
            | valDecl ty init =>
              unfold checkTopDeclsWith at ht
              split at ht
              · obtain ⟨_, _, htl⟩ := bind_ok_vc ht
                split at htl
                · exact ihd (Ds ++ [{ ty := ty, body := .lit .nothing }])
                    (da ++ [{ ty := ty, body := init }])
                    (by simp [List.map_append, hDs]) htl
                · cases htl
              · cases ht
        · cases hm
      · cases hm
    exact checkModuleListWith_defTys_eq ms Δ1 Δ_out R1 R_out D1 D_out
      (appendModuleEnv m a0 r0 d0).1 (appendModuleEnv m a0 r0 d0).2.1 (appendModuleEnv m a0 r0 d0).2.2
      htopD1 hrest

theorem runVcGenAndElide_verifiedUpgradeDAG
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    (hchk : checkDAG depUnits leafUnit = .ok ())
    (hProofs : ∀ vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs,
      vc.isPredicateStoreFree = true →
      verifiedHashes.contains vc.vcHash = true →
      vc.Denote) :
    VerifiedUpgradeDAG depUnits leafUnit
      depUnits (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit := by
  let Δ_all := dagAllAdts depUnits leafUnit
  let R_all := dagAllRefines depUnits leafUnit
  let D_vc := (collectDagEnv depUnits leafUnit).2.2
  let canonDefs := dagCanonDefs depUnits leafUnit
  let defPure := storeFreeDefPred D_vc
  obtain ⟨hEnvAdts, hEnvRefs⟩ := collectDagEnv_eq_dagAll depUnits leafUnit
  have hchk0 := hchk
  unfold checkDAG checkDAGWith at hchk0
  obtain ⟨⟨Δ_end, R_end, D_end⟩, hlistAll, _⟩ := bind_ok_vc hchk0
  have hDendTys : D_end.map (·.ty) = D_vc.map (·.ty) := by
    have h0 := checkModuleListWith_defTys_eq (depUnits ++ [leafUnit]) [] Δ_end [] R_end [] D_end [] [] [] rfl hlistAll
    rw [List.foldl_append] at h0
    exact h0
  have hsplitList : ∀ (ms1 ms2 : List ModuleUnit) (a : Adts) (r : Refines) (d : Defs),
      checkModuleListWith false a r d (ms1 ++ ms2) =
        (do let (a1, r1, d1) ← checkModuleListWith false a r d ms1
            checkModuleListWith false a1 r1 d1 ms2) := by
    intro ms1
    induction ms1 with
    | nil => intros; rfl
    | cons m rest ih =>
      intro ms2 a r d
      simp only [List.cons_append, checkModuleListWith]
      cases checkModuleInEnvWith false a r d m with
      | error _ => rfl
      | ok t => exact ih ms2 t.1 t.2.1 t.2.2
  rw [hsplitList depUnits [leafUnit] [] [] []] at hlistAll
  obtain ⟨⟨Δ_mid, R_mid, D_mid⟩, hmodsChk, hleafList⟩ := bind_ok_vc hlistAll
  dsimp only [checkModuleListWith] at hleafList
  obtain ⟨⟨Δ_l, R_l, D_l⟩, hleafChk, hnil⟩ := bind_ok_vc hleafList
  cases hnil
  dsimp only at hDendTys
  have hModsRefl : VerifiedUpgradeModuleList Δ_all R_all canonDefs [] depUnits depUnits D_mid := by
    clear hleafChk hDendTys
    suffices ∀ (ms : List ModuleUnit) (a a' : Adts) (r r' : Refines) (d d' : Defs),
        checkModuleListWith false a r d ms = .ok (a', r', d') →
        VerifiedUpgradeModuleList Δ_all R_all canonDefs d ms ms d' from
      this depUnits [] Δ_mid [] R_mid [] D_mid hmodsChk
    intro ms
    induction ms with
    | nil => intro _ _ _ _ _ _ h; cases h; exact .nil
    | cons m rest ih =>
      intro a a' r r' d d' h
      unfold checkModuleListWith at h
      obtain ⟨⟨a1, r1, d1⟩, hm, hr⟩ := bind_ok_vc h
      dsimp only at hr
      exact .cons (VerifiedUpgradeModule.refl hm) (ih a1 a' r1 r' d1 d' hr)
  have hΔallEq : Δ_mid ++ leafUnit.adts = Δ_all := by
    have h2 : Δ_mid = depUnits.foldl (fun acc m => acc ++ m.adts) [] := by
      clear hleafChk hModsRefl hDendTys
      suffices ∀ (ms : List ModuleUnit) (a0 ao : Adts) (r0 ro : Refines) (d0 do_ : Defs),
          checkModuleListWith false a0 r0 d0 ms = .ok (ao, ro, do_) →
          ao = ms.foldl (fun acc m => acc ++ m.adts) a0 from
        this depUnits [] Δ_mid [] R_mid [] D_mid hmodsChk
      intro ms
      induction ms with
      | nil => intro _ _ _ _ _ _ h; cases h; rfl
      | cons m rest ih =>
        intro a0 ao r0 ro d0 do_ h
        unfold checkModuleListWith at h
        obtain ⟨⟨a1, r1, d1⟩, hm, hr⟩ := bind_ok_vc h
        dsimp only at hr
        dsimp only [List.foldl]
        rw [← (checkModuleInEnvWith_sound hm).2.2.2.1]
        exact ih a1 ao r1 ro d1 do_ hr
    rw [h2]
    unfold Δ_all dagAllAdts
    rw [List.foldl_append]; rfl
  have hRallEq : R_mid ++ leafUnit.refines = R_all := by
    have h2 : R_mid = depUnits.foldl (fun acc m => acc ++ m.refines) [] := by
      clear hleafChk hModsRefl hDendTys
      suffices ∀ (ms : List ModuleUnit) (a0 ao : Adts) (r0 ro : Refines) (d0 do_ : Defs),
          checkModuleListWith false a0 r0 d0 ms = .ok (ao, ro, do_) →
          ro = ms.foldl (fun acc m => acc ++ m.refines) r0 from
        this depUnits [] Δ_mid [] R_mid [] D_mid hmodsChk
      intro ms
      induction ms with
      | nil => intro _ _ _ _ _ _ h; cases h; rfl
      | cons m rest ih =>
        intro a0 ao r0 ro d0 do_ h
        unfold checkModuleListWith at h
        obtain ⟨⟨a1, r1, d1⟩, hm, hr⟩ := bind_ok_vc h
        have hr1 : r1 = r0 ++ m.refines := by
          unfold checkModuleInEnvWith at hm; dsimp only at hm
          split at hm
          · split at hm
            · obtain ⟨_, _, hp⟩ := bind_ok_vc hm
              split at hp
              · cases hmM : m.main with
                | none => rw [hmM] at hp; cases hp; rfl
                | some p =>
                  rcases p with ⟨_, _⟩; rw [hmM] at hp; dsimp only at hp
                  split at hp
                  · obtain ⟨_, _, hs⟩ := bind_ok_vc hp; split at hs <;> cases hs; rfl
                  · cases hp
              · cases hp
            · cases hm
          · cases hm
        dsimp only at hr
        dsimp only [List.foldl]
        rw [← hr1]
        exact ih a1 ao r1 ro d1 do_ hr
    rw [h2]
    unfold R_all dagAllRefines
    rw [List.foldl_append]; rfl
  let rawVcs := collectRawVcsInModule depUnits leafUnit
  by_cases hRawEmp : rawVcs.isEmpty = true
  · have hElided0 : (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit = leafUnit := by
      unfold runVcGenAndElide
      dsimp only [rawVcs] at hRawEmp
      simp only [hRawEmp, ↓reduceIte]
    rw [hElided0]
    exact VerifiedUpgradeDAG.refl hchk
  · let vcs := rawVcs.map (optimizeVc (collectDagEnv depUnits leafUnit).1
      (collectDagEnv depUnits leafUnit).1.toArray D_vc.toArray defPure)
    let approved := vcs.filter (fun vc => vc.isPredicateStoreFree && verifiedHashes.contains vc.vcHash)
    let approvedPaths := approved.map (·.castPath)
    by_cases hAppEmp : approvedPaths.isEmpty = true
    · have hElided1 : (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit = leafUnit := by
        unfold runVcGenAndElide
        dsimp only [rawVcs, vcs, approved, approvedPaths, D_vc, defPure] at hRawEmp hAppEmp
        rcases hce : collectDagEnv depUnits leafUnit with ⟨ca, cr, cd⟩
        simp only [hce] at hAppEmp ⊢
        simp only [hRawEmp, Bool.false_eq_true, ↓reduceIte, hAppEmp]
      rw [hElided1]
      exact VerifiedUpgradeDAG.refl hchk
    · have hVcsEq : (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs = vcs := by
        unfold runVcGenAndElide
        dsimp only [rawVcs, vcs, approved, approvedPaths, D_vc, defPure] at hRawEmp hAppEmp ⊢
        rcases hce : collectDagEnv depUnits leafUnit with ⟨ca, cr, cd⟩
        simp only [hce] at hAppEmp ⊢
        simp only [hRawEmp, Bool.false_eq_true, ↓reduceIte, hAppEmp]
      have hElidedEq : (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit =
          elideApprovedCastsInModule approvedPaths leafUnit := by
        unfold runVcGenAndElide
        dsimp only [rawVcs, vcs, approved, approvedPaths, D_vc, defPure] at hRawEmp hAppEmp ⊢
        rcases hce : collectDagEnv depUnits leafUnit with ⟨ca, cr, cd⟩
        simp only [hce] at hAppEmp ⊢
        simp only [hRawEmp, Bool.false_eq_true, ↓reduceIte, hAppEmp]
      rw [hElidedEq]
      have hApprovedRaw : ∀ p ∈ approvedPaths, ∃ raw ∈ rawVcs,
          raw.castPath = p ∧
          raw.isPredicateStoreFree = true ∧
          (optimizeVc Δ_all Δ_all.toArray D_vc.toArray defPure raw).Denote := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨vc, hvcApp, rfl⟩
        simp only [approved, List.mem_filter, Bool.and_eq_true] at hvcApp
        rcases hvcApp with ⟨hvcMem, hvcSf, hvcHash⟩
        have hDen : vc.Denote := hProofs vc (hVcsEq ▸ hvcMem) hvcSf hvcHash
        rcases List.mem_map.mp hvcMem with ⟨raw, hrawMem, hvcOpt⟩
        rw [hEnvAdts] at hvcOpt
        obtain ⟨_, _, _, hOptF⟩ := optimizeVc_eq Δ_all Δ_all.toArray D_vc.toArray defPure raw
        have hcpEq : vc.castPath = raw.castPath := by rw [← hvcOpt, hOptF]
        have hsfEq : raw.isPredicateStoreFree = true := by rw [← hvcOpt, hOptF] at hvcSf; exact hvcSf
        rw [← hvcOpt] at hDen
        exact ⟨raw, hrawMem, hcpEq.symm, hsfEq, hDen⟩
      have hRawList : ∃ stAll,
          rawVcs = stAll.2.reverse ∧
          stAll = (match leafUnit.main with
            | some (mainExpr, _) =>
              collectRawVcsInExpr Δ_all R_all D_vc defPure mainExpr
                ((enumList leafUnit.decls).foldl
                  (fun st (dIdx, decl) => collectRawVcsInTopDecl Δ_all R_all D_vc defPure st dIdx decl)
                  (0, [])) [2]
            | none =>
              (enumList leafUnit.decls).foldl
                (fun st (dIdx, decl) => collectRawVcsInTopDecl Δ_all R_all D_vc defPure st dIdx decl)
                (0, [])) := by
        refine ⟨_, ?_, rfl⟩
        dsimp only [rawVcs, D_vc, defPure]
        unfold collectRawVcsInModule
        rcases hce : collectDagEnv depUnits leafUnit with ⟨ca, cr, cd⟩
        have hca : ca = Δ_all := (congrArg Prod.fst hce).symm.trans hEnvAdts
        have hcr : cr = R_all := (congrArg (fun p => p.2.1) hce).symm.trans hEnvRefs
        subst hca; subst hcr
        rfl
      obtain ⟨stAll, hRawRev, hStAllEq⟩ := hRawList
      let stDecls := (enumList leafUnit.decls).foldl
        (fun st (dIdx, decl) => collectRawVcsInTopDecl Δ_all R_all D_vc defPure st dIdx decl)
        (0, [])
      have hDeclFold : ∀ (dItems : List (Nat × TopDecl)) (stD0 : Nat × List RawVc),
          (dItems.map Prod.fst).Nodup →
          ∃ sfxD,
            (dItems.foldl (fun st (dIdx, decl) =>
              collectRawVcsInTopDecl Δ_all R_all D_vc defPure st dIdx decl) stD0).2 = sfxD ++ stD0.2 ∧
            (∀ raw ∈ sfxD, ∃ pd ∈ dItems,
              (∃ fIdx rel, raw.castPath = 0 :: pd.1 :: fIdx :: rel) ∨
              (∃ rel, raw.castPath = 1 :: pd.1 :: rel)) ∧
            ∀ dIdx decl, (dIdx, decl) ∈ dItems →
              ∃ st_d sfx_d,
                (collectRawVcsInTopDecl Δ_all R_all D_vc defPure st_d dIdx decl).2 = sfx_d ++ st_d.2 ∧
                (∀ raw ∈ sfxD, ∀ fIdx rel, raw.castPath = 0 :: dIdx :: fIdx :: rel → raw ∈ sfx_d) ∧
                (∀ raw ∈ sfxD, ∀ rel, raw.castPath = 1 :: dIdx :: rel → raw ∈ sfx_d) := by
        intro dItems
        induction dItems with
        | nil => intro _ _; exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
        | cons pd dRest ihd =>
          rcases pd with ⟨d0, decl0⟩
          intro stD0 hnd
          rcases List.nodup_cons.mp hnd with ⟨hnotD, hndRest⟩
          obtain ⟨sfx0, h0, htag0⟩ := collectRawVcsInTopDecl_decomp Δ_all R_all D_vc defPure stD0 d0 decl0
          let stD1 := collectRawVcsInTopDecl Δ_all R_all D_vc defPure stD0 d0 decl0
          obtain ⟨sfxR, hR, htagR, hitemR⟩ := ihd stD1 hndRest
          refine ⟨sfxR ++ sfx0, by dsimp only [List.foldl]; rw [hR, h0, List.append_assoc], ?_, ?_⟩
          · intro raw hraw
            rcases List.mem_append.mp hraw with hr1 | hr0
            · obtain ⟨pd1, hpd1, hdisj⟩ := htagR raw hr1
              exact ⟨pd1, List.mem_cons_of_mem _ hpd1, hdisj⟩
            · exact ⟨(d0, decl0), List.mem_cons_self, htag0 raw hr0⟩
          · intro dIdx decl hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              refine ⟨stD0, sfx0, h0, fun raw hraw fIdx rel hcp => ?_, fun raw hraw rel hcp => ?_⟩
              · rcases List.mem_append.mp hraw with hr1 | hr0
                · obtain ⟨pd1, hpd1, ⟨_, _, hc1⟩ | ⟨_, hc1⟩⟩ := htagR raw hr1
                  · have hdEq := (List.cons.inj (List.cons.inj (hcp.symm.trans hc1)).2).1
                    exact False.elim (hnotD (List.mem_map.mpr ⟨pd1, hpd1, hdEq.symm⟩))
                  · cases hcp.symm.trans hc1
                · exact hr0
              · rcases List.mem_append.mp hraw with hr1 | hr0
                · obtain ⟨pd1, hpd1, ⟨_, _, hc1⟩ | ⟨_, hc1⟩⟩ := htagR raw hr1
                  · cases hcp.symm.trans hc1
                  · have hdEq := (List.cons.inj (List.cons.inj (hcp.symm.trans hc1)).2).1
                    exact False.elim (hnotD (List.mem_map.mpr ⟨pd1, hpd1, hdEq.symm⟩))
                · exact hr0
            · obtain ⟨st_d, sfx_d, hd0, hm0, hm1⟩ := hitemR dIdx decl htl
              refine ⟨st_d, sfx_d, hd0, fun raw hraw fIdx rel hcp => ?_, fun raw hraw rel hcp => ?_⟩
              · rcases List.mem_append.mp hraw with hr1 | hr0
                · exact hm0 raw hr1 fIdx rel hcp
                · rcases htag0 raw hr0 with ⟨_, _, hc0⟩ | ⟨_, hc0⟩
                  · have hdEq := (List.cons.inj (List.cons.inj (hcp.symm.trans hc0)).2).1
                    exact False.elim (hnotD (List.mem_map.mpr ⟨(dIdx, decl), htl, hdEq⟩))
                  · cases hcp.symm.trans hc0
              · rcases List.mem_append.mp hraw with hr1 | hr0
                · exact hm1 raw hr1 rel hcp
                · rcases htag0 raw hr0 with ⟨_, _, hc0⟩ | ⟨_, hc0⟩
                  · cases hcp.symm.trans hc0
                  · have hdEq := (List.cons.inj (List.cons.inj (hcp.symm.trans hc0)).2).1
                    exact False.elim (hnotD (List.mem_map.mpr ⟨(dIdx, decl), htl, hdEq⟩))
      obtain ⟨sfxDecls, hDeclsEq, hDeclsTags, hDeclsItem⟩ :=
        hDeclFold (enumListFrom 0 leafUnit.decls) (0, []) (enumListFrom_nodup_fst 0 leafUnit.decls)
      have hStDecls2 : stDecls.2 = sfxDecls := by
        dsimp only [stDecls]
        rw [enumList_eq_enumListFrom leafUnit.decls, hDeclsEq, List.append_nil]
      have hInDecls0 : ∀ dIdx fIdx rel, (0 :: dIdx :: fIdx :: rel) ∈ approvedPaths →
          ∃ raw ∈ sfxDecls, raw.castPath = 0 :: dIdx :: fIdx :: rel ∧
            raw.isPredicateStoreFree = true ∧
            (optimizeVc Δ_all Δ_all.toArray D_vc.toArray defPure raw).Denote := by
        intro dIdx fIdx rel hp
        obtain ⟨raw, hraw, hcp, hsf, hd⟩ := hApprovedRaw _ hp
        rw [hRawRev, List.mem_reverse, hStAllEq] at hraw
        cases hmM : leafUnit.main with
        | none =>
          rw [hmM] at hraw; dsimp only at hraw
          change raw ∈ stDecls.2 at hraw; rw [hStDecls2] at hraw
          exact ⟨raw, hraw, hcp, hsf, hd⟩
        | some pM =>
          rcases pM with ⟨mainE, _⟩
          rw [hmM] at hraw; dsimp only at hraw
          obtain ⟨sfxM, hM, hrelM⟩ := collectRawVcsInExpr_decomp Δ_all R_all D_vc defPure mainE stDecls [2]
          change raw ∈ (collectRawVcsInExpr Δ_all R_all D_vc defPure mainE stDecls [2]).2 at hraw
          rw [hM, hStDecls2] at hraw
          rcases List.mem_append.mp hraw with hrM | hrD
          · obtain ⟨rM, hcM⟩ := hrelM raw hrM
            cases hcp.symm.trans hcM
          · exact ⟨raw, hrD, hcp, hsf, hd⟩
      have hInDecls1 : ∀ dIdx rel, (1 :: dIdx :: rel) ∈ approvedPaths →
          ∃ raw ∈ sfxDecls, raw.castPath = 1 :: dIdx :: rel ∧
            raw.isPredicateStoreFree = true ∧
            (optimizeVc Δ_all Δ_all.toArray D_vc.toArray defPure raw).Denote := by
        intro dIdx rel hp
        obtain ⟨raw, hraw, hcp, hsf, hd⟩ := hApprovedRaw _ hp
        rw [hRawRev, List.mem_reverse, hStAllEq] at hraw
        cases hmM : leafUnit.main with
        | none =>
          rw [hmM] at hraw; dsimp only at hraw
          change raw ∈ stDecls.2 at hraw; rw [hStDecls2] at hraw
          exact ⟨raw, hraw, hcp, hsf, hd⟩
        | some pM =>
          rcases pM with ⟨mainE, _⟩
          rw [hmM] at hraw; dsimp only at hraw
          obtain ⟨sfxM, hM, hrelM⟩ := collectRawVcsInExpr_decomp Δ_all R_all D_vc defPure mainE stDecls [2]
          change raw ∈ (collectRawVcsInExpr Δ_all R_all D_vc defPure mainE stDecls [2]).2 at hraw
          rw [hM, hStDecls2] at hraw
          rcases List.mem_append.mp hraw with hrM | hrD
          · obtain ⟨rM, hcM⟩ := hrelM raw hrM
            cases hcp.symm.trans hcM
          · exact ⟨raw, hrD, hcp, hsf, hd⟩
      unfold checkModuleInEnvWith at hleafChk
      dsimp only at hleafChk
      split at hleafChk
      · split at hleafChk
        · obtain ⟨D_top, htopLeaf, hpostLeaf⟩ := bind_ok_vc hleafChk
          have hDlEq : D_l = D_top := by
            split at hpostLeaf
            · cases hmM : leafUnit.main with
              | none => rw [hmM] at hpostLeaf; cases hpostLeaf; rfl
              | some pM =>
                rcases pM with ⟨_, _⟩; rw [hmM] at hpostLeaf; dsimp only at hpostLeaf
                split at hpostLeaf
                · obtain ⟨_, _, hs⟩ := bind_ok_vc hpostLeaf; split at hs <;> cases hs; rfl
                · cases hpostLeaf
            · cases hpostLeaf
          subst D_l
          rw [hΔallEq, hRallEq] at htopLeaf hpostLeaf
          have hTopDeclsUpg :
              ∀ (kD : Nat) (ds : List TopDecl) (D_sig : Defs),
                (∀ dIdx decl, (dIdx, decl) ∈ enumListFrom kD ds →
                  (dIdx, decl) ∈ enumListFrom 0 leafUnit.decls) →
                checkTopDeclsWith false Δ_all R_all D_sig ds = .ok D_top →
                VerifiedUpgradeTopDecls Δ_all R_all canonDefs D_sig
                  ds
                  ((enumListFrom kD ds).map (fun (dIdx, decl) =>
                    match decl with
                    | .funGroup defs =>
                      let sub0 := stepAstPaths dIdx (stepAstPaths 0 approvedPaths)
                      if sub0.isEmpty then .funGroup defs
                      else
                        .funGroup ((enumList defs).map (fun (fIdx, fd) =>
                          let fPaths := stepAstPaths fIdx sub0
                          if fPaths.isEmpty then fd
                          else { fd with body := transformExprAtPaths upgradeCastMatch fPaths fd.body }))
                    | .valDecl ty init =>
                      let vPaths := stepAstPaths dIdx (stepAstPaths 1 approvedPaths)
                      if vPaths.isEmpty then .valDecl ty init
                      else .valDecl ty (transformExprAtPaths upgradeCastMatch vPaths init)))
                  D_top := by
            intro kD ds
            induction ds generalizing kD with
            | nil =>
              intro _ _ ht
              cases ht; exact .nil
            | cons decl restDs ihds =>
              intro D_sig hsubD ht
              have hTopPre : ∀ {Ds1 Ds2 : Defs} {rem : List TopDecl},
                  checkTopDeclsWith false Δ_all R_all Ds1 rem = .ok Ds2 →
                  Ds1.map (·.ty) <+: Ds2.map (·.ty) := by
                intro Ds1 Ds2 rem
                revert Ds1
                induction rem with
                | nil => intro _ hr; cases hr; exact List.prefix_refl _
                | cons d remRest ihr =>
                  intro Ds1 hr
                  cases d with
                  | funGroup fds =>
                    unfold checkTopDeclsWith at hr
                    obtain ⟨_, _, htl⟩ := bind_ok_vc hr
                    exact List.IsPrefix.trans ⟨fds.map (·.ty), by simp [List.map_append]⟩ (ihr htl)
                  | valDecl ty _ =>
                    unfold checkTopDeclsWith at hr
                    split at hr
                    · obtain ⟨_, _, htl⟩ := bind_ok_vc hr
                      split at htl
                      · exact List.IsPrefix.trans ⟨[ty], by simp [List.map_append]⟩ (ihr htl)
                      · cases htl
                    · cases hr
              have hmemHead : (kD, decl) ∈ enumListFrom 0 leafUnit.decls :=
                hsubD kD decl List.mem_cons_self
              obtain ⟨st_d, sfx_d, hcolD, hmD0, hmD1⟩ := hDeclsItem kD decl hmemHead
              cases decl with
              | valDecl ty init =>
                unfold checkTopDeclsWith at ht
                split at ht
                · rename_i hcVal
                  simp only [Bool.and_eq_true] at hcVal
                  obtain ⟨_, hactSyn, htl⟩ := bind_ok_vc ht
                  split at htl
                  · have hPreSig : D_sig.map (·.ty) <+: D_vc.map (·.ty) := by
                      rw [← hDendTys]
                      exact List.IsPrefix.trans ⟨[ty], by simp [List.map_append]⟩ (hTopPre htl)
                    dsimp only [enumListFrom, List.map]
                    let vPaths := stepAstPaths kD (stepAstPaths 1 approvedPaths)
                    have huInit : VerifiedUpgrade Δ_all R_all D_sig canonDefs 0 [] [] [] [] init
                        (if vPaths.isEmpty then init else transformExprAtPaths upgradeCastMatch vPaths init) := by
                      by_cases hvEmp : vPaths.isEmpty = true
                      · simp only [hvEmp, ↓reduceIte]
                        exact VerifiedUpgrade.refl hcVal.1.1.1 (wfRecArities_of_synthExprTR hactSyn)
                      · simp only [hvEmp, Bool.false_eq_true, ↓reduceIte]
                        unfold collectRawVcsInTopDecl at hcolD
                        refine transformExprAtPaths_root_verifiedUpgrade hPreSig hcVal.1.1.1 hactSyn hcolD ?_
                        intro rel hrel
                        have hp : (1 :: kD :: rel) ∈ approvedPaths :=
                          (mem_stepAstPaths_iff 1 approvedPaths (kD :: rel)).mp
                            ((mem_stepAstPaths_iff kD _ rel).mp hrel)
                        obtain ⟨raw, hrD, hc, hsf, hd⟩ := hInDecls1 kD rel hp
                        exact ⟨raw, hmD1 raw hrD rel hc, hc, hsf, hd⟩
                    have hTailUpg := ihds (kD + 1) _ (fun d dcl hm => hsubD d dcl (List.mem_cons_of_mem _ hm)) htl
                    by_cases hvEmp : vPaths.isEmpty = true
                    · have hvEmp0 : (stepAstPaths kD (stepAstPaths 1 approvedPaths)).isEmpty = true := hvEmp
                      simp only [hvEmp, ↓reduceIte] at huInit
                      simp only [hvEmp0, ↓reduceIte]
                      exact .valDecl huInit hTailUpg
                    · have hvEmpF : vPaths.isEmpty = false := Bool.eq_false_iff.mpr hvEmp
                      have hvEmp0 : (stepAstPaths kD (stepAstPaths 1 approvedPaths)).isEmpty = false := hvEmpF
                      simp only [hvEmpF, Bool.false_eq_true, ↓reduceIte] at huInit
                      simp only [hvEmp0, Bool.false_eq_true, ↓reduceIte]
                      exact .valDecl huInit hTailUpg
                  · cases htl
                · cases ht
              | funGroup defs =>
                unfold checkTopDeclsWith at ht
                obtain ⟨_, hdefsChk, htl⟩ := bind_ok_vc ht
                have hPreFg : (D_sig ++ defs).map (·.ty) <+: D_vc.map (·.ty) := by
                  rw [← hDendTys]; exact hTopPre htl
                dsimp only [enumListFrom, List.map]
                let sub0 := stepAstPaths kD (stepAstPaths 0 approvedPaths)
                have hTailUpg := ihds (kD + 1) _ (fun d dcl hm => hsubD d dcl (List.mem_cons_of_mem _ hm)) htl
                by_cases hsubEmp : sub0.isEmpty = true
                · have hsubEmp0 : (stepAstPaths kD (stepAstPaths 0 approvedPaths)).isEmpty = true := hsubEmp
                  simp only [hsubEmp0, ↓reduceIte]
                  exact .funGroup (VerifiedUpgradeDefs.refl hdefsChk) hTailUpg
                · have hsubEmp0 : (stepAstPaths kD (stepAstPaths 0 approvedPaths)).isEmpty = false :=
                    Bool.eq_false_iff.mpr hsubEmp
                  simp only [hsubEmp0, Bool.false_eq_true, ↓reduceIte]
                  refine .funGroup ?_ hTailUpg
                  unfold collectRawVcsInTopDecl at hcolD
                  dsimp only at hcolD
                  rw [enumList_eq_enumListFrom defs] at hcolD ⊢
                  have hFgFold : ∀ (fItems : List (Nat × DefEntry)) (stF0 : Nat × List RawVc),
                      (fItems.map Prod.fst).Nodup →
                      ∃ sfxF,
                        (fItems.foldl (fun cur (fIdx, fd) =>
                          collectRawVcsInExpr Δ_all R_all D_vc defPure fd.body cur [0, kD, fIdx]) stF0).2 =
                          sfxF ++ stF0.2 ∧
                        (∀ raw ∈ sfxF, ∃ pf ∈ fItems, ∃ rel, raw.castPath = 0 :: kD :: pf.1 :: rel) ∧
                        ∀ fIdx fd, (fIdx, fd) ∈ fItems →
                          ∃ st_f sfx_f,
                            (collectRawVcsInExpr Δ_all R_all D_vc defPure fd.body st_f [0, kD, fIdx]).2 =
                              sfx_f ++ st_f.2 ∧
                            ∀ raw ∈ sfxF, ∀ rel, raw.castPath = 0 :: kD :: fIdx :: rel → raw ∈ sfx_f := by
                    intro fItems
                    induction fItems with
                    | nil => intro _ _; exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
                    | cons pf fRest ihf =>
                      rcases pf with ⟨f0, fd0⟩
                      intro stF0 hnd
                      rcases List.nodup_cons.mp hnd with ⟨hnotF, hndRest⟩
                      obtain ⟨sfx0, h0, hr0⟩ :=
                        collectRawVcsInExpr_decomp Δ_all R_all D_vc defPure fd0.body stF0 [0, kD, f0]
                      let stF1 := collectRawVcsInExpr Δ_all R_all D_vc defPure fd0.body stF0 [0, kD, f0]
                      obtain ⟨sfxR, hR, htagR, hitemR⟩ := ihf stF1 hndRest
                      refine ⟨sfxR ++ sfx0, by dsimp only [List.foldl]; rw [hR, h0, List.append_assoc], ?_, ?_⟩
                      · intro raw hraw
                        rcases List.mem_append.mp hraw with hr1 | hr0'
                        · obtain ⟨pf1, hpf1, rel, hc1⟩ := htagR raw hr1
                          exact ⟨pf1, List.mem_cons_of_mem _ hpf1, rel, hc1⟩
                        · obtain ⟨rel, hc0⟩ := hr0 raw hr0'
                          exact ⟨(f0, fd0), List.mem_cons_self, rel, hc0⟩
                      · intro fIdx fd hmem
                        rcases List.mem_cons.mp hmem with heq | htlF
                        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                          refine ⟨stF0, sfx0, h0, fun raw hraw rel hcp => ?_⟩
                          rcases List.mem_append.mp hraw with hr1 | hr0'
                          · obtain ⟨pf1, hpf1, _, hc1⟩ := htagR raw hr1
                            have hfEq := (List.cons.inj (List.cons.inj (List.cons.inj (hcp.symm.trans hc1)).2).2).1
                            exact False.elim (hnotF (List.mem_map.mpr ⟨pf1, hpf1, hfEq.symm⟩))
                          · exact hr0'
                        · obtain ⟨st_f, sfx_f, hf0, hmf0⟩ := hitemR fIdx fd htlF
                          refine ⟨st_f, sfx_f, hf0, fun raw hraw rel hcp => ?_⟩
                          rcases List.mem_append.mp hraw with hr1 | hr0'
                          · exact hmf0 raw hr1 rel hcp
                          · obtain ⟨_, hc0⟩ := hr0 raw hr0'
                            have hfEq := (List.cons.inj (List.cons.inj (List.cons.inj (hcp.symm.trans hc0)).2).2).1
                            exact False.elim (hnotF (List.mem_map.mpr ⟨(fIdx, fd), htlF, hfEq⟩))
                  obtain ⟨sfxF, hF_all, _, hF_item⟩ :=
                    hFgFold (enumListFrom 0 defs) st_d (enumListFrom_nodup_fst 0 defs)
                  have hsfxDEq : sfx_d = sfxF := List.append_cancel_right (hcolD.symm.trans hF_all)
                  subst hsfxDEq
                  suffices ∀ (kF : Nat) (fds : List DefEntry),
                      (∀ fIdx fd, (fIdx, fd) ∈ enumListFrom kF fds → (fIdx, fd) ∈ enumListFrom 0 defs) →
                      checkDefListWith false Δ_all R_all (D_sig ++ defs) fds = .ok () →
                      VerifiedUpgradeDefs Δ_all R_all (D_sig ++ defs) canonDefs
                        fds
                        ((enumListFrom kF fds).map (fun (fIdx, fd) =>
                          let fPaths := stepAstPaths fIdx sub0
                          if fPaths.isEmpty then fd
                          else { fd with body := transformExprAtPaths upgradeCastMatch fPaths fd.body })) from
                    this 0 defs (fun _ _ hm => hm) hdefsChk
                  intro kF fds
                  induction fds generalizing kF with
                  | nil => intros; exact .nil
                  | cons fd restFds ihfds =>
                    intro hsubF hfdsChk
                    unfold checkDefListWith at hfdsChk
                    split at hfdsChk
                    · rename_i hcFd
                      simp only [Bool.and_eq_true] at hcFd
                      obtain ⟨_, hfdSyn, hfdRest⟩ := bind_ok_vc hfdsChk
                      split at hfdRest
                      · dsimp only [enumListFrom, List.map]
                        let fPaths := stepAstPaths kF sub0
                        have hRestUpg := ihfds (kF + 1)
                          (fun fi f0 hm => hsubF fi f0 (List.mem_cons_of_mem _ hm)) hfdRest
                        by_cases hfEmp : fPaths.isEmpty = true
                        · simp only [fPaths, hfEmp, ↓reduceIte]
                          exact .cons (VerifiedUpgrade.refl hcFd.1.1.1.2 (wfRecArities_of_synthExprTR hfdSyn)) hRestUpg
                        · simp only [fPaths, hfEmp, Bool.false_eq_true, ↓reduceIte]
                          obtain ⟨st_f, sfx_f, hcolF, hmF⟩ := hF_item kF fd (hsubF kF fd List.mem_cons_self)
                          refine .cons
                            (transformExprAtPaths_root_verifiedUpgrade hPreFg hcFd.1.1.1.2 hfdSyn hcolF ?_)
                            hRestUpg
                          intro rel hrel
                          have hp : (0 :: kD :: kF :: rel) ∈ approvedPaths :=
                            (mem_stepAstPaths_iff 0 approvedPaths _).mp
                              ((mem_stepAstPaths_iff kD _ _).mp
                                ((mem_stepAstPaths_iff kF sub0 rel).mp hrel))
                          obtain ⟨raw, hrD, hc, hsf, hd⟩ := hInDecls0 kD kF rel hp
                          exact ⟨raw, hmF raw (hmD0 raw hrD kF rel hc) rel hc, hc, hsf, hd⟩
                      · cases hfdRest
                    · cases hfdsChk
          have hMainUpg : VerifiedUpgradeMain Δ_all R_all D_top canonDefs
              leafUnit.main
              (match leafUnit.main with
               | none => none
               | some (me, mt) =>
                 let mPaths := stepAstPaths 2 approvedPaths
                 if mPaths.isEmpty then some (me, mt)
                 else some (transformExprAtPaths upgradeCastMatch mPaths me, mt)) := by
            split at hpostLeaf
            · cases hmM : leafUnit.main with
              | none => exact .none
              | some pairM =>
                rcases pairM with ⟨mainE, mainTy⟩
                rw [hmM] at hpostLeaf; dsimp only at hpostLeaf
                split at hpostLeaf
                · rename_i hmc
                  simp only [Bool.and_eq_true] at hmc
                  obtain ⟨_, hmainSyn, _⟩ := bind_ok_vc hpostLeaf
                  dsimp only
                  let mPaths := stepAstPaths 2 approvedPaths
                  by_cases hmEmp : mPaths.isEmpty = true
                  · simp only [mPaths, hmEmp, ↓reduceIte]
                    exact .some (VerifiedUpgrade.refl hmc.1.1.1 (wfRecArities_of_synthExprTR hmainSyn))
                  · simp only [mPaths, hmEmp, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨sfxM, hM, _⟩ := collectRawVcsInExpr_decomp Δ_all R_all D_vc defPure mainE stDecls [2]
                    have hDendPre : D_top.map (·.ty) <+: D_vc.map (·.ty) := by
                      rw [hDendTys]; exact List.prefix_refl _
                    refine .some (transformExprAtPaths_root_verifiedUpgrade hDendPre hmc.1.1.1 hmainSyn hM ?_)
                    intro rel hrel
                    have hp : (2 :: rel) ∈ approvedPaths :=
                      (mem_stepAstPaths_iff 2 approvedPaths rel).mp hrel
                    obtain ⟨raw, hraw, hc, hsf, hd⟩ := hApprovedRaw _ hp
                    rw [hRawRev, List.mem_reverse, hStAllEq, hmM] at hraw
                    dsimp only at hraw
                    change raw ∈ (collectRawVcsInExpr Δ_all R_all D_vc defPure mainE stDecls [2]).2 at hraw
                    rw [hM, hStDecls2] at hraw
                    rcases List.mem_append.mp hraw with hrM | hrD
                    · exact ⟨raw, hrM, hc, hsf, hd⟩
                    · obtain ⟨_, _, ⟨_, _, hcD⟩ | ⟨_, hcD⟩⟩ := hDeclsTags raw hrD <;>
                        cases hc.symm.trans hcD
                · cases hpostLeaf
            · cases hpostLeaf
          refine ⟨⟨D_mid, D_top, hModsRefl, ?_⟩⟩
          unfold elideApprovedCastsInModule upgradeApprovedCastsInModule transformModuleAtPaths
          simp only [hAppEmp, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hMainUpg⟩
          rw [enumList_eq_enumListFrom leafUnit.decls]
          exact hTopDeclsUpg 0 leafUnit.decls D_mid (fun _ _ hm => hm) htopLeaf
        · cases hleafChk
      · cases hleafChk

theorem runVcGenAndElide_sound
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    (hchk : checkDAG depUnits leafUnit = .ok ())
    (hProofs : ∀ vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs,
      vc.isPredicateStoreFree = true →
      verifiedHashes.contains vc.vcHash = true →
      vc.Denote) :
    let out := runVcGenAndElide depUnits leafUnit verifiedHashes
    checkUpgradedDAG depUnits out.elidedUnit = .ok () ∧
    (∀ fuel : Nat, evalDynDAG fuel depUnits leafUnit ≠ .stuck) ∧
    (∀ fuel : Nat, evalDynDAG fuel depUnits out.elidedUnit ≠ .stuck) ∧
    (∀ (fuel : Nat) (err : DynErr),
      evalDynDAG fuel depUnits leafUnit = .dynErr err →
      evalDynDAG fuel depUnits out.elidedUnit = .dynErr err) ∧
    (∀ (fuel : Nat) (σ1 : DynStore) (v1 : DynExpr),
      evalDynDAG fuel depUnits leafUnit = .val σ1 v1 →
      ∃ (σ2 : DynStore) (v2 : DynExpr),
        evalDynDAG fuel depUnits out.elidedUnit = .val σ2 v2 ∧
        isDynVal v1 = true ∧
        isDynVal v2 = true ∧
        (∀ isRepr : Bool,
          fmtVal (dagAllAdts depUnits leafUnit) σ1 isRepr v1 =
            fmtVal (dagAllAdts depUnits leafUnit) σ2 isRepr v2) ∧
        ∀ k : Nat,
          ∃ w : World k,
            StoreSat k w σ1 σ2 ∧
            ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
            match leafUnit.main with
            | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
            | some (_, mainTy) =>
              interpSlice (dagAllAdts depUnits leafUnit) (dagAllRefines depUnits leafUnit)
                k [] [] [] [] [] mainTy w v1 v2) ∧
    (∀ (fuel2 : Nat) (err : DynErr),
      evalDynDAG fuel2 depUnits out.elidedUnit = .dynErr err →
      ∃ fuel1 : Nat, fuel2 ≤ fuel1 ∧ evalDynDAG fuel1 depUnits leafUnit = .dynErr err) ∧
    (∀ (fuel2 : Nat) (σ2 : DynStore) (v2 : DynExpr),
      evalDynDAG fuel2 depUnits out.elidedUnit = .val σ2 v2 →
      ∃ (fuel1 : Nat) (σ1 : DynStore) (v1 : DynExpr),
        fuel2 ≤ fuel1 ∧
        evalDynDAG fuel1 depUnits leafUnit = .val σ1 v1 ∧
        isDynVal v1 = true ∧
        isDynVal v2 = true ∧
        (∀ isRepr : Bool,
          fmtVal (dagAllAdts depUnits leafUnit) σ1 isRepr v1 =
            fmtVal (dagAllAdts depUnits leafUnit) σ2 isRepr v2) ∧
        ∀ k : Nat,
          ∃ w : World k,
            StoreSat k w σ1 σ2 ∧
            ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
            match leafUnit.main with
            | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
            | some (_, mainTy) =>
              interpSlice (dagAllAdts depUnits leafUnit) (dagAllRefines depUnits leafUnit)
                k [] [] [] [] [] mainTy w v1 v2) :=
  evalDynDAG_verifiedUpgrade_equiv hchk (runVcGenAndElide_verifiedUpgradeDAG hchk hProofs)

end StaticPyretVerify
