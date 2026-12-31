import StaticPyret

namespace StaticPyretVerify

open StaticPyret

theorem vcBranchArity_eq_branchArity (Δ : Adts) (adtId varIdx : Nat) :
    vcBranchArity Δ adtId varIdx = branchArity Δ adtId varIdx := rfl

theorem vcLiftRen_eq_liftRen (k : Nat) (ρ : Nat → Nat) :
    vcLiftRen k ρ = liftRen k ρ := rfl

theorem liftRen_id (k : Nat) : liftRen k (fun i => i) = (fun i => i) := by
  funext i
  dsimp [liftRen]
  split <;> omega

theorem liftRen_comp (k : Nat) (ρ₁ ρ₂ : Nat → Nat) :
    liftRen k (fun i => ρ₂ (ρ₁ i)) = (fun i => liftRen k ρ₂ (liftRen k ρ₁ i)) := by
  funext i
  dsimp [liftRen]
  by_cases h : i < k
  · simp [h]
  · have h2 : ¬ (k + ρ₁ (i - k) < k) := by omega
    have h3 : (k + ρ₁ (i - k)) - k = ρ₁ (i - k) := by omega
    simp [h, h2, h3]

theorem liftRen_congr (k : Nat) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    ∀ i, liftRen k ρ₁ i = liftRen k ρ₂ i := by
  intro i
  dsimp [liftRen]
  split
  · rfl
  · rw [h]

mutual
theorem dynRename_id (Δ : Adts) : (e : DynExpr) → dynRename Δ (fun i => i) e = e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam arity body => by simp [dynRename, liftRen_id, dynRename_id Δ body]
  | .recLam arities bodies _ => by
    simp [dynRename, dynRenameBodies_id Δ arities arities.length bodies]
  | .letrec arities bodies body => by
    simp [dynRename, liftRen_id, dynRenameBodies_id Δ arities arities.length bodies, dynRename_id Δ body]
  | .methVal fnBody => by simp [dynRename, liftRen_id, dynRename_id Δ fnBody]
  | .tuple _ es => by simp [dynRename, dynRenameExprs_id Δ es]
  | .tupleGet e _ => by simp [dynRename, dynRename_id Δ e]
  | .record _ fs => by simp [dynRename, dynRenameFields_id Δ fs]
  | .recExtend base updates => by simp [dynRename, dynRename_id Δ base, dynRenameFields_id Δ updates]
  | .getField e _ => by simp [dynRename, dynRename_id Δ e]
  | .getFieldDirect e _ => by simp [dynRename, dynRename_id Δ e]
  | .rowLit _ fs => by simp [dynRename, dynRenameFields_id Δ fs]
  | .rowLit1 a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rowGet a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rowHas a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rowColCount a => by simp [dynRename, dynRename_id Δ a]
  | .rowColNameN a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableLit _ _ rows => by simp [dynRename, dynRenameRows_id Δ rows]
  | .tableEmpty1 a => by simp [dynRename, dynRename_id Δ a]
  | .tableEmptyFromRow a => by simp [dynRename, dynRename_id Δ a]
  | .tableLen a => by simp [dynRename, dynRename_id Δ a]
  | .tableColCount a => by simp [dynRename, dynRename_id Δ a]
  | .tableColNameN a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableRowN a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableCell a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .tableCellIndex a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .tableRow a es => by simp [dynRename, dynRename_id Δ a, dynRenameExprs_id Δ es]
  | .tableEmpty a => by simp [dynRename, dynRename_id Δ a]
  | .tableAddRow a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableStack a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableHConcat a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableReplaceCol a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .tableDrop a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tableRename a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .tableSelect a es => by simp [dynRename, dynRename_id Δ a, dynRenameExprs_id Δ es]
  | .allocRef a => by simp [dynRename, dynRename_id Δ a]
  | .deref a => by simp [dynRename, dynRename_id Δ a]
  | .setRef a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rawArrayLit es => by simp [dynRename, dynRenameExprs_id Δ es]
  | .rawArrayOf a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rawArrayGet a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .rawArraySet a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .rawArrayLen a => by simp [dynRename, dynRename_id Δ a]
  | .adtCtor _ _ _ es => by simp [dynRename, dynRenameExprs_id Δ es]
  | .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynRename_id Δ scrut, dynRenameBranches_id Δ adtId branches, dynRenameOpt_id Δ elseBr]
  | .isAdt _ a => by simp [dynRename, dynRename_id Δ a]
  | .isVariant _ _ a => by simp [dynRename, dynRename_id Δ a]
  | .asTag _ a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .app a es => by simp [dynRename, dynRename_id Δ a, dynRenameExprs_id Δ es]
  | .primApp _ es => by simp [dynRename, dynRenameExprs_id Δ es]
  | .eqStep _ _ _ es => by simp [dynRename, dynRenameExprs_id Δ es]
  | .let_ a b => by simp [dynRename, liftRen_id, dynRename_id Δ a, dynRename_id Δ b]
  | .if_ a b c => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b, dynRename_id Δ c]
  | .seq a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .tryCatch a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]
  | .raise a => by simp [dynRename, dynRename_id Δ a]
  | .refineCast _ a b => by simp [dynRename, liftRen_id, dynRename_id Δ a, dynRename_id Δ b]
  | .refineCheck _ a b => by simp [dynRename, dynRename_id Δ a, dynRename_id Δ b]

theorem dynRenameExprs_id (Δ : Adts) : (es : List DynExpr) → dynRenameExprs Δ (fun i => i) es = es
  | [] => rfl
  | e :: es => by simp [dynRenameExprs, dynRename_id Δ e, dynRenameExprs_id Δ es]

theorem dynRenameFields_id (Δ : Adts) : (fs : List (PString × DynExpr)) → dynRenameFields Δ (fun i => i) fs = fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynRenameFields, dynRename_id Δ e, dynRenameFields_id Δ fs]

theorem dynRenameRows_id (Δ : Adts) : (rs : List (List DynExpr)) → dynRenameRows Δ (fun i => i) rs = rs
  | [] => rfl
  | r :: rs => by simp [dynRenameRows, dynRenameExprs_id Δ r, dynRenameRows_id Δ rs]

theorem dynRenameBranches_id (Δ : Adts) (adtId : Nat) :
    (bs : List (Nat × DynExpr)) → dynRenameBranches Δ adtId (fun i => i) bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp [dynRenameBranches, liftRen_id, dynRename_id Δ b, dynRenameBranches_id Δ adtId bs]

theorem dynRenameOpt_id (Δ : Adts) : (opt : Option DynExpr) → dynRenameOpt Δ (fun i => i) opt = opt
  | none => rfl
  | some e => by simp [dynRenameOpt, dynRename_id Δ e]

theorem dynRenameBodies_id (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (bs : List DynExpr) →
      dynRenameBodies Δ arities nRec (fun i => i) bs = bs
  | _, _, [] => rfl
  | [], nRec, b :: bs => by
    simp [dynRenameBodies, liftRen_id, dynRename_id Δ b, dynRenameBodies_id Δ [] nRec bs]
  | _ :: ars, nRec, b :: bs => by
    simp [dynRenameBodies, liftRen_id, dynRename_id Δ b, dynRenameBodies_id Δ ars nRec bs]
end

mutual
theorem dynRename_congr (Δ : Adts) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (e : DynExpr) → dynRename Δ ρ₁ e = dynRename Δ ρ₂ e
  | .bvar i => congrArg DynExpr.bvar (h i)
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam arity body =>
    congrArg (DynExpr.lam arity) (dynRename_congr Δ (liftRen_congr arity h) body)
  | .recLam arities bodies idx =>
    congrArg (fun bs => DynExpr.recLam arities bs idx)
      (dynRenameBodies_congr Δ arities arities.length h bodies)
  | .letrec arities bodies body => by
    simp [dynRename, dynRenameBodies_congr Δ arities arities.length h bodies,
      dynRename_congr Δ (liftRen_congr arities.length h) body]
  | .methVal fnBody =>
    congrArg DynExpr.methVal (dynRename_congr Δ (liftRen_congr 1 h) fnBody)
  | .tuple al es => congrArg (DynExpr.tuple al) (dynRenameExprs_congr Δ h es)
  | .tupleGet e idx => congrArg (fun x => DynExpr.tupleGet x idx) (dynRename_congr Δ h e)
  | .record al fs => congrArg (DynExpr.record al) (dynRenameFields_congr Δ h fs)
  | .recExtend base updates => by
    simp [dynRename, dynRename_congr Δ h base, dynRenameFields_congr Δ h updates]
  | .getField e k => congrArg (fun x => DynExpr.getField x k) (dynRename_congr Δ h e)
  | .getFieldDirect e k => congrArg (fun x => DynExpr.getFieldDirect x k) (dynRename_congr Δ h e)
  | .rowLit al fs => congrArg (DynExpr.rowLit al) (dynRenameFields_congr Δ h fs)
  | .rowLit1 a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rowGet a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rowHas a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rowColCount a => congrArg DynExpr.rowColCount (dynRename_congr Δ h a)
  | .rowColNameN a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableLit al cs rows => congrArg (DynExpr.tableLit al cs) (dynRenameRows_congr Δ h rows)
  | .tableEmpty1 a => congrArg DynExpr.tableEmpty1 (dynRename_congr Δ h a)
  | .tableEmptyFromRow a => congrArg DynExpr.tableEmptyFromRow (dynRename_congr Δ h a)
  | .tableLen a => congrArg DynExpr.tableLen (dynRename_congr Δ h a)
  | .tableColCount a => congrArg DynExpr.tableColCount (dynRename_congr Δ h a)
  | .tableColNameN a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableRowN a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableCell a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .tableCellIndex a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .tableRow a es => by simp [dynRename, dynRename_congr Δ h a, dynRenameExprs_congr Δ h es]
  | .tableEmpty a => congrArg DynExpr.tableEmpty (dynRename_congr Δ h a)
  | .tableAddRow a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableStack a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableHConcat a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableReplaceCol a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .tableDrop a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tableRename a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .tableSelect a es => by simp [dynRename, dynRename_congr Δ h a, dynRenameExprs_congr Δ h es]
  | .allocRef a => congrArg DynExpr.allocRef (dynRename_congr Δ h a)
  | .deref a => congrArg DynExpr.deref (dynRename_congr Δ h a)
  | .setRef a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rawArrayLit es => congrArg DynExpr.rawArrayLit (dynRenameExprs_congr Δ h es)
  | .rawArrayOf a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rawArrayGet a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .rawArraySet a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .rawArrayLen a => congrArg DynExpr.rawArrayLen (dynRename_congr Δ h a)
  | .adtCtor aid vi al es => congrArg (DynExpr.adtCtor aid vi al) (dynRenameExprs_congr Δ h es)
  | .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynRename_congr Δ h scrut,
      dynRenameBranches_congr Δ adtId h branches, dynRenameOpt_congr Δ h elseBr]
  | .isAdt aid a => congrArg (DynExpr.isAdt aid) (dynRename_congr Δ h a)
  | .isVariant aid vi a => congrArg (DynExpr.isVariant aid vi) (dynRename_congr Δ h a)
  | .asTag tag a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .app a es => by simp [dynRename, dynRename_congr Δ h a, dynRenameExprs_congr Δ h es]
  | .primApp p es => congrArg (DynExpr.primApp p) (dynRenameExprs_congr Δ h es)
  | .eqStep s r m es => congrArg (DynExpr.eqStep s r m) (dynRenameExprs_congr Δ h es)
  | .let_ a b => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ (liftRen_congr 1 h) b]
  | .if_ a b c => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b, dynRename_congr Δ h c]
  | .seq a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .tryCatch a b => by simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]
  | .raise a => congrArg DynExpr.raise (dynRename_congr Δ h a)
  | .refineCast lbl a b => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ (liftRen_congr 1 h) b]
  | .refineCheck lbl a b => by
    simp [dynRename, dynRename_congr Δ h a, dynRename_congr Δ h b]

theorem dynRenameExprs_congr (Δ : Adts) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (es : List DynExpr) → dynRenameExprs Δ ρ₁ es = dynRenameExprs Δ ρ₂ es
  | [] => rfl
  | e :: es => by simp [dynRenameExprs, dynRename_congr Δ h e, dynRenameExprs_congr Δ h es]

theorem dynRenameFields_congr (Δ : Adts) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (fs : List (PString × DynExpr)) → dynRenameFields Δ ρ₁ fs = dynRenameFields Δ ρ₂ fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynRenameFields, dynRename_congr Δ h e, dynRenameFields_congr Δ h fs]

theorem dynRenameRows_congr (Δ : Adts) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (rs : List (List DynExpr)) → dynRenameRows Δ ρ₁ rs = dynRenameRows Δ ρ₂ rs
  | [] => rfl
  | r :: rs => by simp [dynRenameRows, dynRenameExprs_congr Δ h r, dynRenameRows_congr Δ h rs]

theorem dynRenameBranches_congr (Δ : Adts) (adtId : Nat) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (bs : List (Nat × DynExpr)) → dynRenameBranches Δ adtId ρ₁ bs = dynRenameBranches Δ adtId ρ₂ bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynRenameBranches, dynRename_congr Δ (liftRen_congr (branchArity Δ adtId vi) h) b,
      dynRenameBranches_congr Δ adtId h bs]

theorem dynRenameOpt_congr (Δ : Adts) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ i, ρ₁ i = ρ₂ i) :
    (opt : Option DynExpr) → dynRenameOpt Δ ρ₁ opt = dynRenameOpt Δ ρ₂ opt
  | none => rfl
  | some e => congrArg some (dynRename_congr Δ h e)

theorem dynRenameBodies_congr (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → {ρ₁ ρ₂ : Nat → Nat} → (∀ i, ρ₁ i = ρ₂ i) →
    (bs : List DynExpr) → dynRenameBodies Δ arities nRec ρ₁ bs = dynRenameBodies Δ arities nRec ρ₂ bs
  | _, _, _, _, _, [] => rfl
  | [], nRec, _, _, h, b :: bs => by
    simp [dynRenameBodies, dynRename_congr Δ (liftRen_congr nRec h) b,
      dynRenameBodies_congr Δ [] nRec h bs]
  | ar :: ars, nRec, _, _, h, b :: bs => by
    simp [dynRenameBodies, dynRename_congr Δ (liftRen_congr (ar + nRec) h) b,
      dynRenameBodies_congr Δ ars nRec h bs]
end

mutual
theorem dynRename_comp (Δ : Adts) :
    ∀ (ρ₁ ρ₂ : Nat → Nat) (e : DynExpr),
      dynRename Δ ρ₂ (dynRename Δ ρ₁ e) = dynRename Δ (fun i => ρ₂ (ρ₁ i)) e
  | _, _, .bvar _ | _, _, .gvar _ | _, _, .lit _
  | _, _, .refVal _ | _, _, .arrVal _ | _, _, .allocUninit => rfl
  | ρ₁, ρ₂, .lam arity body => by
    simp [dynRename, dynRename_comp Δ (liftRen arity ρ₁) (liftRen arity ρ₂) body, liftRen_comp]
  | ρ₁, ρ₂, .recLam arities bodies _ => by
    simp [dynRename, dynRenameBodies_comp Δ arities arities.length ρ₁ ρ₂ bodies]
  | ρ₁, ρ₂, .letrec arities bodies body => by
    simp [dynRename, dynRenameBodies_comp Δ arities arities.length ρ₁ ρ₂ bodies,
      dynRename_comp Δ (liftRen arities.length ρ₁) (liftRen arities.length ρ₂) body, liftRen_comp]
  | ρ₁, ρ₂, .methVal fnBody => by
    simp [dynRename, dynRename_comp Δ (liftRen 1 ρ₁) (liftRen 1 ρ₂) fnBody, liftRen_comp]
  | ρ₁, ρ₂, .tuple _ es => by simp [dynRename, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .tupleGet e _ => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ e]
  | ρ₁, ρ₂, .record _ fs => by simp [dynRename, dynRenameFields_comp Δ ρ₁ ρ₂ fs]
  | ρ₁, ρ₂, .recExtend base updates => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ base, dynRenameFields_comp Δ ρ₁ ρ₂ updates]
  | ρ₁, ρ₂, .getField e _ => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ e]
  | ρ₁, ρ₂, .getFieldDirect e _ => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ e]
  | ρ₁, ρ₂, .rowLit _ fs => by simp [dynRename, dynRenameFields_comp Δ ρ₁ ρ₂ fs]
  | ρ₁, ρ₂, .rowLit1 a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rowGet a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rowHas a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rowColCount a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .rowColNameN a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableLit _ _ rows => by simp [dynRename, dynRenameRows_comp Δ ρ₁ ρ₂ rows]
  | ρ₁, ρ₂, .tableEmpty1 a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .tableEmptyFromRow a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .tableLen a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .tableColCount a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .tableColNameN a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableRowN a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableCell a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .tableCellIndex a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .tableRow a es => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .tableEmpty a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .tableAddRow a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableStack a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableHConcat a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableReplaceCol a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .tableDrop a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tableRename a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .tableSelect a es => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .allocRef a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .deref a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .setRef a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rawArrayLit es => by simp [dynRename, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .rawArrayOf a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rawArrayGet a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .rawArraySet a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .rawArrayLen a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .adtCtor _ _ _ es => by simp [dynRename, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ scrut,
      dynRenameBranches_comp Δ adtId ρ₁ ρ₂ branches, dynRenameOpt_comp Δ ρ₁ ρ₂ elseBr]
  | ρ₁, ρ₂, .isAdt _ a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .isVariant _ _ a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .asTag _ a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .app a es => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .primApp _ es => by simp [dynRename, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .eqStep _ _ _ es => by simp [dynRename, dynRenameExprs_comp Δ ρ₁ ρ₂ es]
  | ρ₁, ρ₂, .let_ a b => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a,
      dynRename_comp Δ (liftRen 1 ρ₁) (liftRen 1 ρ₂) b, liftRen_comp]
  | ρ₁, ρ₂, .if_ a b c => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b, dynRename_comp Δ ρ₁ ρ₂ c]
  | ρ₁, ρ₂, .seq a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .tryCatch a b => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]
  | ρ₁, ρ₂, .raise a => by simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a]
  | ρ₁, ρ₂, .refineCast _ a b => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a,
      dynRename_comp Δ (liftRen 1 ρ₁) (liftRen 1 ρ₂) b, liftRen_comp]
  | ρ₁, ρ₂, .refineCheck _ a b => by
    simp [dynRename, dynRename_comp Δ ρ₁ ρ₂ a, dynRename_comp Δ ρ₁ ρ₂ b]

theorem dynRenameExprs_comp (Δ : Adts) (ρ₁ ρ₂ : Nat → Nat) :
    (es : List DynExpr) →
      dynRenameExprs Δ ρ₂ (dynRenameExprs Δ ρ₁ es) = dynRenameExprs Δ (fun i => ρ₂ (ρ₁ i)) es
  | [] => rfl
  | e :: es => by simp [dynRenameExprs, dynRename_comp Δ ρ₁ ρ₂ e, dynRenameExprs_comp Δ ρ₁ ρ₂ es]

theorem dynRenameFields_comp (Δ : Adts) (ρ₁ ρ₂ : Nat → Nat) :
    (fs : List (PString × DynExpr)) →
      dynRenameFields Δ ρ₂ (dynRenameFields Δ ρ₁ fs) = dynRenameFields Δ (fun i => ρ₂ (ρ₁ i)) fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynRenameFields, dynRename_comp Δ ρ₁ ρ₂ e, dynRenameFields_comp Δ ρ₁ ρ₂ fs]

theorem dynRenameRows_comp (Δ : Adts) (ρ₁ ρ₂ : Nat → Nat) :
    (rs : List (List DynExpr)) →
      dynRenameRows Δ ρ₂ (dynRenameRows Δ ρ₁ rs) = dynRenameRows Δ (fun i => ρ₂ (ρ₁ i)) rs
  | [] => rfl
  | r :: rs => by simp [dynRenameRows, dynRenameExprs_comp Δ ρ₁ ρ₂ r, dynRenameRows_comp Δ ρ₁ ρ₂ rs]

theorem dynRenameBranches_comp (Δ : Adts) (adtId : Nat) (ρ₁ ρ₂ : Nat → Nat) :
    (bs : List (Nat × DynExpr)) →
      dynRenameBranches Δ adtId ρ₂ (dynRenameBranches Δ adtId ρ₁ bs) =
        dynRenameBranches Δ adtId (fun i => ρ₂ (ρ₁ i)) bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynRenameBranches,
      dynRename_comp Δ (liftRen (branchArity Δ adtId vi) ρ₁) (liftRen (branchArity Δ adtId vi) ρ₂) b,
      liftRen_comp, dynRenameBranches_comp Δ adtId ρ₁ ρ₂ bs]

theorem dynRenameOpt_comp (Δ : Adts) (ρ₁ ρ₂ : Nat → Nat) :
    (opt : Option DynExpr) →
      dynRenameOpt Δ ρ₂ (dynRenameOpt Δ ρ₁ opt) = dynRenameOpt Δ (fun i => ρ₂ (ρ₁ i)) opt
  | none => rfl
  | some e => by simp [dynRenameOpt, dynRename_comp Δ ρ₁ ρ₂ e]

theorem dynRenameBodies_comp (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (ρ₁ ρ₂ : Nat → Nat) → (bs : List DynExpr) →
      dynRenameBodies Δ arities nRec ρ₂ (dynRenameBodies Δ arities nRec ρ₁ bs) =
        dynRenameBodies Δ arities nRec (fun i => ρ₂ (ρ₁ i)) bs
  | _, _, _, _, [] => rfl
  | [], nRec, ρ₁, ρ₂, b :: bs => by
    simp [dynRenameBodies, dynRename_comp Δ (liftRen nRec ρ₁) (liftRen nRec ρ₂) b, liftRen_comp,
      dynRenameBodies_comp Δ [] nRec ρ₁ ρ₂ bs]
  | ar :: ars, nRec, ρ₁, ρ₂, b :: bs => by
    simp [dynRenameBodies, dynRename_comp Δ (liftRen (ar + nRec) ρ₁) (liftRen (ar + nRec) ρ₂) b, liftRen_comp,
      dynRenameBodies_comp Δ ars nRec ρ₁ ρ₂ bs]
end

mutual
theorem isDynVal_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    (e : DynExpr) → isDynVal (dynRename Δ ρ e) = isDynVal e
  | .lit _ | .lam _ _ | .recLam _ _ _ | .methVal _ | .refVal _ | .arrVal _ => rfl
  | .tuple (some _) es => isDynValList_dynRenameExprs Δ ρ es
  | .record (some _) fs => isDynValFields_dynRenameFields Δ ρ fs
  | .rowLit (some _) fs => isDynValFields_dynRenameFields Δ ρ fs
  | .tableLit (some _) _ rows => isDynValRows_dynRenameRows Δ ρ rows
  | .adtCtor _ _ (some _) es => isDynValList_dynRenameExprs Δ ρ es
  | .tuple none _ | .record none _ | .rowLit none _ | .tableLit none _ _ | .adtCtor _ _ none _
  | .bvar _ | .gvar _ | .letrec _ _ _ | .tupleGet _ _ | .recExtend _ _ | .getField _ _
  | .getFieldDirect _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _
  | .rowColNameN _ _ | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _ | .rawArrayLit _ | .rawArrayOf _ _
  | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _ | .cases_ _ _ _ _ | .isAdt _ _
  | .isVariant _ _ _ | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _
  | .let_ _ _ | .if_ _ _ _ | .seq _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _
  | .refineCheck _ _ _ => rfl

theorem isDynValList_dynRenameExprs (Δ : Adts) (ρ : Nat → Nat) :
    (es : List DynExpr) → isDynValList (dynRenameExprs Δ ρ es) = isDynValList es
  | [] => rfl
  | e :: es => by
    simp [dynRenameExprs, isDynValList, isDynVal_dynRename Δ ρ e, isDynValList_dynRenameExprs Δ ρ es]

theorem isDynValFields_dynRenameFields (Δ : Adts) (ρ : Nat → Nat) :
    (fs : List (PString × DynExpr)) → isDynValFields (dynRenameFields Δ ρ fs) = isDynValFields fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [dynRenameFields, isDynValFields, isDynVal_dynRename Δ ρ e, isDynValFields_dynRenameFields Δ ρ fs]

theorem isDynValRows_dynRenameRows (Δ : Adts) (ρ : Nat → Nat) :
    (rs : List (List DynExpr)) → isDynValRows (dynRenameRows Δ ρ rs) = isDynValRows rs
  | [] => rfl
  | r :: rs => by
    simp [dynRenameRows, isDynValRows, isDynValList_dynRenameExprs Δ ρ r, isDynValRows_dynRenameRows Δ ρ rs]
end

theorem dynLiftN_bvar_id (Δ : Adts) (k : Nat) :
    dynLiftN Δ k DynExpr.bvar = DynExpr.bvar := by
  funext i
  dsimp [dynLiftN, dynRename]
  split
  · rfl
  · exact congrArg DynExpr.bvar (by omega)

mutual
theorem dynSubst_bvar_id (Δ : Adts) : (e : DynExpr) → dynSubst Δ DynExpr.bvar e = e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam arity body => by simp [dynSubst, dynLiftN_bvar_id, dynSubst_bvar_id Δ body]
  | .recLam arities bodies _ => by
    simp [dynSubst, dynSubstBodies_bvar_id Δ arities arities.length bodies]
  | .letrec arities bodies body => by
    simp [dynSubst, dynLiftN_bvar_id, dynSubstBodies_bvar_id Δ arities arities.length bodies,
      dynSubst_bvar_id Δ body]
  | .methVal fnBody => by simp [dynSubst, dynLiftN_bvar_id, dynSubst_bvar_id Δ fnBody]
  | .tuple _ es => by simp [dynSubst, dynSubstExprs_bvar_id Δ es]
  | .tupleGet e _ => by simp [dynSubst, dynSubst_bvar_id Δ e]
  | .record _ fs => by simp [dynSubst, dynSubstFields_bvar_id Δ fs]
  | .recExtend base updates => by simp [dynSubst, dynSubst_bvar_id Δ base, dynSubstFields_bvar_id Δ updates]
  | .getField e _ => by simp [dynSubst, dynSubst_bvar_id Δ e]
  | .getFieldDirect e _ => by simp [dynSubst, dynSubst_bvar_id Δ e]
  | .rowLit _ fs => by simp [dynSubst, dynSubstFields_bvar_id Δ fs]
  | .rowLit1 a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rowGet a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rowHas a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rowColCount a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .rowColNameN a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableLit _ _ rows => by simp [dynSubst, dynSubstRows_bvar_id Δ rows]
  | .tableEmpty1 a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .tableEmptyFromRow a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .tableLen a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .tableColCount a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .tableColNameN a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableRowN a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableCell a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .tableCellIndex a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .tableRow a es => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubstExprs_bvar_id Δ es]
  | .tableEmpty a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .tableAddRow a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableStack a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableHConcat a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableReplaceCol a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .tableDrop a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tableRename a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .tableSelect a es => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubstExprs_bvar_id Δ es]
  | .allocRef a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .deref a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .setRef a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rawArrayLit es => by simp [dynSubst, dynSubstExprs_bvar_id Δ es]
  | .rawArrayOf a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rawArrayGet a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .rawArraySet a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .rawArrayLen a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .adtCtor _ _ _ es => by simp [dynSubst, dynSubstExprs_bvar_id Δ es]
  | .cases_ adtId scrut branches elseBr => by
    simp [dynSubst, dynSubst_bvar_id Δ scrut,
      dynSubstBranches_bvar_id Δ adtId branches, dynSubstOpt_bvar_id Δ elseBr]
  | .isAdt _ a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .isVariant _ _ a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .asTag _ a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .app a es => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubstExprs_bvar_id Δ es]
  | .primApp _ es => by simp [dynSubst, dynSubstExprs_bvar_id Δ es]
  | .eqStep _ _ _ es => by simp [dynSubst, dynSubstExprs_bvar_id Δ es]
  | .let_ a b => by simp [dynSubst, dynLiftN_bvar_id, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .if_ a b c => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b, dynSubst_bvar_id Δ c]
  | .seq a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .tryCatch a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .raise a => by simp [dynSubst, dynSubst_bvar_id Δ a]
  | .refineCast _ a b => by simp [dynSubst, dynLiftN_bvar_id, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]
  | .refineCheck _ a b => by simp [dynSubst, dynSubst_bvar_id Δ a, dynSubst_bvar_id Δ b]

theorem dynSubstExprs_bvar_id (Δ : Adts) : (es : List DynExpr) → dynSubstExprs Δ DynExpr.bvar es = es
  | [] => rfl
  | e :: es => by simp [dynSubstExprs, dynSubst_bvar_id Δ e, dynSubstExprs_bvar_id Δ es]

theorem dynSubstFields_bvar_id (Δ : Adts) :
    (fs : List (PString × DynExpr)) → dynSubstFields Δ DynExpr.bvar fs = fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynSubstFields, dynSubst_bvar_id Δ e, dynSubstFields_bvar_id Δ fs]

theorem dynSubstRows_bvar_id (Δ : Adts) :
    (rs : List (List DynExpr)) → dynSubstRows Δ DynExpr.bvar rs = rs
  | [] => rfl
  | r :: rs => by simp [dynSubstRows, dynSubstExprs_bvar_id Δ r, dynSubstRows_bvar_id Δ rs]

theorem dynSubstBranches_bvar_id (Δ : Adts) (adtId : Nat) :
    (bs : List (Nat × DynExpr)) → dynSubstBranches Δ adtId DynExpr.bvar bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp [dynSubstBranches, dynLiftN_bvar_id, dynSubst_bvar_id Δ b, dynSubstBranches_bvar_id Δ adtId bs]

theorem dynSubstOpt_bvar_id (Δ : Adts) : (opt : Option DynExpr) → dynSubstOpt Δ DynExpr.bvar opt = opt
  | none => rfl
  | some e => by simp [dynSubstOpt, dynSubst_bvar_id Δ e]

theorem dynSubstBodies_bvar_id (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (bs : List DynExpr) →
      dynSubstBodies Δ arities nRec DynExpr.bvar bs = bs
  | _, _, [] => rfl
  | [], nRec, b :: bs => by
    simp [dynSubstBodies, dynLiftN_bvar_id, dynSubst_bvar_id Δ b, dynSubstBodies_bvar_id Δ [] nRec bs]
  | _ :: ars, nRec, b :: bs => by
    simp [dynSubstBodies, dynLiftN_bvar_id, dynSubst_bvar_id Δ b, dynSubstBodies_bvar_id Δ ars nRec bs]
end

theorem dynLiftN_congr (Δ : Adts) (k : Nat) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, dynLiftN Δ k σ₁ i = dynLiftN Δ k σ₂ i := by
  intro i
  dsimp [dynLiftN]
  split
  · rfl
  · rw [h]

mutual
theorem dynSubst_congr (Δ : Adts) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (e : DynExpr) → dynSubst Δ σ₁ e = dynSubst Δ σ₂ e
  | .bvar i => h i
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => rfl
  | .lam arity body =>
    congrArg (DynExpr.lam arity) (dynSubst_congr Δ (dynLiftN_congr Δ arity h) body)
  | .recLam arities bodies idx =>
    congrArg (fun bs => DynExpr.recLam arities bs idx)
      (dynSubstBodies_congr Δ arities arities.length h bodies)
  | .letrec arities bodies body => by
    simp [dynSubst, dynSubstBodies_congr Δ arities arities.length h bodies,
      dynSubst_congr Δ (dynLiftN_congr Δ arities.length h) body]
  | .methVal fnBody =>
    congrArg DynExpr.methVal (dynSubst_congr Δ (dynLiftN_congr Δ 1 h) fnBody)
  | .tuple al es => congrArg (DynExpr.tuple al) (dynSubstExprs_congr Δ h es)
  | .tupleGet e idx => congrArg (fun x => DynExpr.tupleGet x idx) (dynSubst_congr Δ h e)
  | .record al fs => congrArg (DynExpr.record al) (dynSubstFields_congr Δ h fs)
  | .recExtend base updates => by
    simp [dynSubst, dynSubst_congr Δ h base, dynSubstFields_congr Δ h updates]
  | .getField e k => congrArg (fun x => DynExpr.getField x k) (dynSubst_congr Δ h e)
  | .getFieldDirect e k => congrArg (fun x => DynExpr.getFieldDirect x k) (dynSubst_congr Δ h e)
  | .rowLit al fs => congrArg (DynExpr.rowLit al) (dynSubstFields_congr Δ h fs)
  | .rowLit1 a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rowGet a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rowHas a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rowColCount a => congrArg DynExpr.rowColCount (dynSubst_congr Δ h a)
  | .rowColNameN a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableLit al cs rows => congrArg (DynExpr.tableLit al cs) (dynSubstRows_congr Δ h rows)
  | .tableEmpty1 a => congrArg DynExpr.tableEmpty1 (dynSubst_congr Δ h a)
  | .tableEmptyFromRow a => congrArg DynExpr.tableEmptyFromRow (dynSubst_congr Δ h a)
  | .tableLen a => congrArg DynExpr.tableLen (dynSubst_congr Δ h a)
  | .tableColCount a => congrArg DynExpr.tableColCount (dynSubst_congr Δ h a)
  | .tableColNameN a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableRowN a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableCell a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .tableCellIndex a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .tableRow a es => by simp [dynSubst, dynSubst_congr Δ h a, dynSubstExprs_congr Δ h es]
  | .tableEmpty a => congrArg DynExpr.tableEmpty (dynSubst_congr Δ h a)
  | .tableAddRow a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableStack a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableHConcat a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableReplaceCol a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .tableDrop a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tableRename a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .tableSelect a es => by simp [dynSubst, dynSubst_congr Δ h a, dynSubstExprs_congr Δ h es]
  | .allocRef a => congrArg DynExpr.allocRef (dynSubst_congr Δ h a)
  | .deref a => congrArg DynExpr.deref (dynSubst_congr Δ h a)
  | .setRef a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rawArrayLit es => congrArg DynExpr.rawArrayLit (dynSubstExprs_congr Δ h es)
  | .rawArrayOf a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rawArrayGet a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .rawArraySet a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .rawArrayLen a => congrArg DynExpr.rawArrayLen (dynSubst_congr Δ h a)
  | .adtCtor aid vi al es => congrArg (DynExpr.adtCtor aid vi al) (dynSubstExprs_congr Δ h es)
  | .cases_ adtId scrut branches elseBr => by
    simp [dynSubst, dynSubst_congr Δ h scrut,
      dynSubstBranches_congr Δ adtId h branches, dynSubstOpt_congr Δ h elseBr]
  | .isAdt aid a => congrArg (DynExpr.isAdt aid) (dynSubst_congr Δ h a)
  | .isVariant aid vi a => congrArg (DynExpr.isVariant aid vi) (dynSubst_congr Δ h a)
  | .asTag tag a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .app a es => by simp [dynSubst, dynSubst_congr Δ h a, dynSubstExprs_congr Δ h es]
  | .primApp p es => congrArg (DynExpr.primApp p) (dynSubstExprs_congr Δ h es)
  | .eqStep s r m es => congrArg (DynExpr.eqStep s r m) (dynSubstExprs_congr Δ h es)
  | .let_ a b => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ (dynLiftN_congr Δ 1 h) b]
  | .if_ a b c => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b, dynSubst_congr Δ h c]
  | .seq a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .tryCatch a b => by simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]
  | .raise a => congrArg DynExpr.raise (dynSubst_congr Δ h a)
  | .refineCast lbl a b => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ (dynLiftN_congr Δ 1 h) b]
  | .refineCheck lbl a b => by
    simp [dynSubst, dynSubst_congr Δ h a, dynSubst_congr Δ h b]

theorem dynSubstExprs_congr (Δ : Adts) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (es : List DynExpr) → dynSubstExprs Δ σ₁ es = dynSubstExprs Δ σ₂ es
  | [] => rfl
  | e :: es => by simp [dynSubstExprs, dynSubst_congr Δ h e, dynSubstExprs_congr Δ h es]

theorem dynSubstFields_congr (Δ : Adts) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (fs : List (PString × DynExpr)) → dynSubstFields Δ σ₁ fs = dynSubstFields Δ σ₂ fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynSubstFields, dynSubst_congr Δ h e, dynSubstFields_congr Δ h fs]

theorem dynSubstRows_congr (Δ : Adts) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (rs : List (List DynExpr)) → dynSubstRows Δ σ₁ rs = dynSubstRows Δ σ₂ rs
  | [] => rfl
  | r :: rs => by simp [dynSubstRows, dynSubstExprs_congr Δ h r, dynSubstRows_congr Δ h rs]

theorem dynSubstBranches_congr (Δ : Adts) (adtId : Nat) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (bs : List (Nat × DynExpr)) → dynSubstBranches Δ adtId σ₁ bs = dynSubstBranches Δ adtId σ₂ bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynSubstBranches, dynSubst_congr Δ (dynLiftN_congr Δ (branchArity Δ adtId vi) h) b,
      dynSubstBranches_congr Δ adtId h bs]

theorem dynSubstOpt_congr (Δ : Adts) {σ₁ σ₂ : Nat → DynExpr} (h : ∀ i, σ₁ i = σ₂ i) :
    (opt : Option DynExpr) → dynSubstOpt Δ σ₁ opt = dynSubstOpt Δ σ₂ opt
  | none => rfl
  | some e => congrArg some (dynSubst_congr Δ h e)

theorem dynSubstBodies_congr (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → {σ₁ σ₂ : Nat → DynExpr} → (∀ i, σ₁ i = σ₂ i) →
    (bs : List DynExpr) → dynSubstBodies Δ arities nRec σ₁ bs = dynSubstBodies Δ arities nRec σ₂ bs
  | _, _, _, _, _, [] => rfl
  | [], nRec, _, _, h, b :: bs => by
    simp [dynSubstBodies, dynSubst_congr Δ (dynLiftN_congr Δ nRec h) b,
      dynSubstBodies_congr Δ [] nRec h bs]
  | ar :: ars, nRec, _, _, h, b :: bs => by
    simp [dynSubstBodies, dynSubst_congr Δ (dynLiftN_congr Δ (ar + nRec) h) b,
      dynSubstBodies_congr Δ ars nRec h bs]
end

theorem dynLiftN_dynRename (Δ : Adts) (k : Nat) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    ∀ i, dynLiftN Δ k σ (liftRen k ρ i) = dynLiftN Δ k (fun j => σ (ρ j)) i := by
  intro i
  dsimp [dynLiftN, liftRen]
  by_cases h : i < k
  · simp [h]
  · have h2 : ¬ (k + ρ (i - k) < k) := by omega
    have h3 : (k + ρ (i - k)) - k = ρ (i - k) := by omega
    simp [h, h2, h3]

mutual
theorem dynSubst_dynRename (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (σ : Nat → DynExpr) (e : DynExpr),
      dynSubst Δ σ (dynRename Δ ρ e) = dynSubst Δ (fun i => σ (ρ i)) e
  | _, _, .bvar _ | _, _, .gvar _ | _, _, .lit _
  | _, _, .refVal _ | _, _, .arrVal _ | _, _, .allocUninit => rfl
  | ρ, σ, .lam arity body => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ (liftRen arity ρ) (dynLiftN Δ arity σ) body]
    exact dynSubst_congr Δ (dynLiftN_dynRename Δ arity ρ σ) body
  | ρ, σ, .recLam arities bodies idx => by
    simp [dynRename, dynSubst, dynSubstBodies_dynRenameBodies Δ arities arities.length ρ σ bodies]
  | ρ, σ, .letrec arities bodies body => by
    simp [dynRename, dynSubst, dynSubstBodies_dynRenameBodies Δ arities arities.length ρ σ bodies,
      dynSubst_dynRename Δ (liftRen arities.length ρ) (dynLiftN Δ arities.length σ) body]
    exact dynSubst_congr Δ (dynLiftN_dynRename Δ arities.length ρ σ) body
  | ρ, σ, .methVal fnBody => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) fnBody]
    exact dynSubst_congr Δ (dynLiftN_dynRename Δ 1 ρ σ) fnBody
  | ρ, σ, .tuple _ es => by simp [dynRename, dynSubst, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .tupleGet e _ => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ e]
  | ρ, σ, .record _ fs => by simp [dynRename, dynSubst, dynSubstFields_dynRenameFields Δ ρ σ fs]
  | ρ, σ, .recExtend base updates => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ base, dynSubstFields_dynRenameFields Δ ρ σ updates]
  | ρ, σ, .getField e _ => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ e]
  | ρ, σ, .getFieldDirect e _ => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ e]
  | ρ, σ, .rowLit _ fs => by simp [dynRename, dynSubst, dynSubstFields_dynRenameFields Δ ρ σ fs]
  | ρ, σ, .rowLit1 a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rowGet a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rowHas a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rowColCount a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .rowColNameN a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableLit _ _ rows => by simp [dynRename, dynSubst, dynSubstRows_dynRenameRows Δ ρ σ rows]
  | ρ, σ, .tableEmpty1 a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .tableEmptyFromRow a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .tableLen a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .tableColCount a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .tableColNameN a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableRowN a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableCell a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .tableCellIndex a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .tableRow a es => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .tableEmpty a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .tableAddRow a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableStack a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableHConcat a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableReplaceCol a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .tableDrop a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tableRename a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .tableSelect a es => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .allocRef a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .deref a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .setRef a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rawArrayLit es => by simp [dynRename, dynSubst, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .rawArrayOf a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rawArrayGet a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .rawArraySet a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .rawArrayLen a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .adtCtor _ _ _ es => by simp [dynRename, dynSubst, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ scrut,
      dynSubstBranches_dynRenameBranches Δ adtId ρ σ branches, dynSubstOpt_dynRenameOpt Δ ρ σ elseBr]
  | ρ, σ, .isAdt _ a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .isVariant _ _ a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .asTag _ a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .app a es => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .primApp _ es => by simp [dynRename, dynSubst, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .eqStep _ _ _ es => by simp [dynRename, dynSubst, dynSubstExprs_dynRenameExprs Δ ρ σ es]
  | ρ, σ, .let_ a b => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a,
      dynSubst_dynRename Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) b]
    exact dynSubst_congr Δ (dynLiftN_dynRename Δ 1 ρ σ) b
  | ρ, σ, .if_ a b c => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b, dynSubst_dynRename Δ ρ σ c]
  | ρ, σ, .seq a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .tryCatch a b => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]
  | ρ, σ, .raise a => by simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a]
  | ρ, σ, .refineCast _ a b => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a,
      dynSubst_dynRename Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) b]
    exact dynSubst_congr Δ (dynLiftN_dynRename Δ 1 ρ σ) b
  | ρ, σ, .refineCheck _ a b => by
    simp [dynRename, dynSubst, dynSubst_dynRename Δ ρ σ a, dynSubst_dynRename Δ ρ σ b]

theorem dynSubstExprs_dynRenameExprs (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (es : List DynExpr) →
      dynSubstExprs Δ σ (dynRenameExprs Δ ρ es) = dynSubstExprs Δ (fun i => σ (ρ i)) es
  | [] => rfl
  | e :: es => by
    simp [dynRenameExprs, dynSubstExprs, dynSubst_dynRename Δ ρ σ e, dynSubstExprs_dynRenameExprs Δ ρ σ es]

theorem dynSubstFields_dynRenameFields (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (fs : List (PString × DynExpr)) →
      dynSubstFields Δ σ (dynRenameFields Δ ρ fs) = dynSubstFields Δ (fun i => σ (ρ i)) fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [dynRenameFields, dynSubstFields, dynSubst_dynRename Δ ρ σ e, dynSubstFields_dynRenameFields Δ ρ σ fs]

theorem dynSubstRows_dynRenameRows (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (rs : List (List DynExpr)) →
      dynSubstRows Δ σ (dynRenameRows Δ ρ rs) = dynSubstRows Δ (fun i => σ (ρ i)) rs
  | [] => rfl
  | r :: rs => by
    simp [dynRenameRows, dynSubstRows, dynSubstExprs_dynRenameExprs Δ ρ σ r, dynSubstRows_dynRenameRows Δ ρ σ rs]

theorem dynSubstBranches_dynRenameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (bs : List (Nat × DynExpr)) →
      dynSubstBranches Δ adtId σ (dynRenameBranches Δ adtId ρ bs) =
        dynSubstBranches Δ adtId (fun i => σ (ρ i)) bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp only [dynRenameBranches, dynSubstBranches,
      dynSubst_dynRename Δ (liftRen (branchArity Δ adtId vi) ρ) (dynLiftN Δ (branchArity Δ adtId vi) σ) b,
      dynSubstBranches_dynRenameBranches Δ adtId ρ σ bs]
    rw [dynSubst_congr Δ (dynLiftN_dynRename Δ (branchArity Δ adtId vi) ρ σ) b]

theorem dynSubstOpt_dynRenameOpt (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (opt : Option DynExpr) →
      dynSubstOpt Δ σ (dynRenameOpt Δ ρ opt) = dynSubstOpt Δ (fun i => σ (ρ i)) opt
  | none => rfl
  | some e => by simp [dynRenameOpt, dynSubstOpt, dynSubst_dynRename Δ ρ σ e]

theorem dynSubstBodies_dynRenameBodies (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (ρ : Nat → Nat) → (σ : Nat → DynExpr) → (bs : List DynExpr) →
      dynSubstBodies Δ arities nRec σ (dynRenameBodies Δ arities nRec ρ bs) =
        dynSubstBodies Δ arities nRec (fun i => σ (ρ i)) bs
  | _, _, _, _, [] => rfl
  | [], nRec, ρ, σ, b :: bs => by
    simp only [dynRenameBodies, dynSubstBodies,
      dynSubst_dynRename Δ (liftRen nRec ρ) (dynLiftN Δ nRec σ) b,
      dynSubstBodies_dynRenameBodies Δ [] nRec ρ σ bs]
    rw [dynSubst_congr Δ (dynLiftN_dynRename Δ nRec ρ σ) b]
  | ar :: ars, nRec, ρ, σ, b :: bs => by
    simp only [dynRenameBodies, dynSubstBodies,
      dynSubst_dynRename Δ (liftRen (ar + nRec) ρ) (dynLiftN Δ (ar + nRec) σ) b,
      dynSubstBodies_dynRenameBodies Δ ars nRec ρ σ bs]
    rw [dynSubst_congr Δ (dynLiftN_dynRename Δ (ar + nRec) ρ σ) b]
end

theorem dynRename_dynLiftN (Δ : Adts) (k : Nat) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    ∀ i, dynRename Δ (liftRen k ρ) (dynLiftN Δ k σ i) = dynLiftN Δ k (fun j => dynRename Δ ρ (σ j)) i := by
  intro i
  dsimp [dynLiftN, liftRen]
  by_cases h : i < k
  · simp [h, dynRename, liftRen]
  · simp only [h, ↓reduceIte]
    rw [dynRename_comp, dynRename_comp]
    refine dynRename_congr Δ (fun j => ?_) (σ (i - k))
    dsimp [liftRen]
    have hnl : ¬ (j + k < k) := by omega
    have hsub : j + k - k = j := by omega
    simp only [hnl, ↓reduceIte, hsub]
    omega

mutual
theorem dynRename_dynSubst (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (σ : Nat → DynExpr) (e : DynExpr),
      dynRename Δ ρ (dynSubst Δ σ e) = dynSubst Δ (fun i => dynRename Δ ρ (σ i)) e
  | _, _, .bvar _ | _, _, .gvar _ | _, _, .lit _
  | _, _, .refVal _ | _, _, .arrVal _ | _, _, .allocUninit => rfl
  | ρ, σ, .lam arity body => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ (liftRen arity ρ) (dynLiftN Δ arity σ) body]
    exact dynSubst_congr Δ (dynRename_dynLiftN Δ arity ρ σ) body
  | ρ, σ, .recLam arities bodies idx => by
    simp [dynRename, dynSubst, dynRenameBodies_dynSubstBodies Δ arities arities.length ρ σ bodies]
  | ρ, σ, .letrec arities bodies body => by
    simp [dynRename, dynSubst, dynRenameBodies_dynSubstBodies Δ arities arities.length ρ σ bodies,
      dynRename_dynSubst Δ (liftRen arities.length ρ) (dynLiftN Δ arities.length σ) body]
    exact dynSubst_congr Δ (dynRename_dynLiftN Δ arities.length ρ σ) body
  | ρ, σ, .methVal fnBody => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) fnBody]
    exact dynSubst_congr Δ (dynRename_dynLiftN Δ 1 ρ σ) fnBody
  | ρ, σ, .tuple _ es => by simp [dynRename, dynSubst, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .tupleGet e _ => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ e]
  | ρ, σ, .record _ fs => by simp [dynRename, dynSubst, dynRenameFields_dynSubstFields Δ ρ σ fs]
  | ρ, σ, .recExtend base updates => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ base, dynRenameFields_dynSubstFields Δ ρ σ updates]
  | ρ, σ, .getField e _ => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ e]
  | ρ, σ, .getFieldDirect e _ => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ e]
  | ρ, σ, .rowLit _ fs => by simp [dynRename, dynSubst, dynRenameFields_dynSubstFields Δ ρ σ fs]
  | ρ, σ, .rowLit1 a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rowGet a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rowHas a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rowColCount a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .rowColNameN a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableLit _ _ rows => by simp [dynRename, dynSubst, dynRenameRows_dynSubstRows Δ ρ σ rows]
  | ρ, σ, .tableEmpty1 a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .tableEmptyFromRow a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .tableLen a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .tableColCount a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .tableColNameN a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableRowN a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableCell a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .tableCellIndex a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .tableRow a es => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .tableEmpty a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .tableAddRow a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableStack a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableHConcat a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableReplaceCol a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .tableDrop a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tableRename a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .tableSelect a es => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .allocRef a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .deref a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .setRef a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rawArrayLit es => by simp [dynRename, dynSubst, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .rawArrayOf a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rawArrayGet a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .rawArraySet a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .rawArrayLen a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .adtCtor _ _ _ es => by simp [dynRename, dynSubst, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ scrut,
      dynRenameBranches_dynSubstBranches Δ adtId ρ σ branches, dynRenameOpt_dynSubstOpt Δ ρ σ elseBr]
  | ρ, σ, .isAdt _ a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .isVariant _ _ a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .asTag _ a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .app a es => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .primApp _ es => by simp [dynRename, dynSubst, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .eqStep _ _ _ es => by simp [dynRename, dynSubst, dynRenameExprs_dynSubstExprs Δ ρ σ es]
  | ρ, σ, .let_ a b => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a,
      dynRename_dynSubst Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) b]
    exact dynSubst_congr Δ (dynRename_dynLiftN Δ 1 ρ σ) b
  | ρ, σ, .if_ a b c => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b, dynRename_dynSubst Δ ρ σ c]
  | ρ, σ, .seq a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .tryCatch a b => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]
  | ρ, σ, .raise a => by simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a]
  | ρ, σ, .refineCast _ a b => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a,
      dynRename_dynSubst Δ (liftRen 1 ρ) (dynLiftN Δ 1 σ) b]
    exact dynSubst_congr Δ (dynRename_dynLiftN Δ 1 ρ σ) b
  | ρ, σ, .refineCheck _ a b => by
    simp [dynRename, dynSubst, dynRename_dynSubst Δ ρ σ a, dynRename_dynSubst Δ ρ σ b]

theorem dynRenameExprs_dynSubstExprs (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (es : List DynExpr) →
      dynRenameExprs Δ ρ (dynSubstExprs Δ σ es) = dynSubstExprs Δ (fun i => dynRename Δ ρ (σ i)) es
  | [] => rfl
  | e :: es => by
    simp [dynRenameExprs, dynSubstExprs, dynRename_dynSubst Δ ρ σ e, dynRenameExprs_dynSubstExprs Δ ρ σ es]

theorem dynRenameFields_dynSubstFields (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (fs : List (PString × DynExpr)) →
      dynRenameFields Δ ρ (dynSubstFields Δ σ fs) = dynSubstFields Δ (fun i => dynRename Δ ρ (σ i)) fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [dynRenameFields, dynSubstFields, dynRename_dynSubst Δ ρ σ e, dynRenameFields_dynSubstFields Δ ρ σ fs]

theorem dynRenameRows_dynSubstRows (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (rs : List (List DynExpr)) →
      dynRenameRows Δ ρ (dynSubstRows Δ σ rs) = dynSubstRows Δ (fun i => dynRename Δ ρ (σ i)) rs
  | [] => rfl
  | r :: rs => by
    simp [dynRenameRows, dynSubstRows, dynRenameExprs_dynSubstExprs Δ ρ σ r, dynRenameRows_dynSubstRows Δ ρ σ rs]

theorem dynRenameBranches_dynSubstBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (bs : List (Nat × DynExpr)) →
      dynRenameBranches Δ adtId ρ (dynSubstBranches Δ adtId σ bs) =
        dynSubstBranches Δ adtId (fun i => dynRename Δ ρ (σ i)) bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp only [dynRenameBranches, dynSubstBranches,
      dynRename_dynSubst Δ (liftRen (branchArity Δ adtId vi) ρ) (dynLiftN Δ (branchArity Δ adtId vi) σ) b,
      dynRenameBranches_dynSubstBranches Δ adtId ρ σ bs]
    rw [dynSubst_congr Δ (dynRename_dynLiftN Δ (branchArity Δ adtId vi) ρ σ) b]

theorem dynRenameOpt_dynSubstOpt (Δ : Adts) (ρ : Nat → Nat) (σ : Nat → DynExpr) :
    (opt : Option DynExpr) →
      dynRenameOpt Δ ρ (dynSubstOpt Δ σ opt) = dynSubstOpt Δ (fun i => dynRename Δ ρ (σ i)) opt
  | none => rfl
  | some e => by simp [dynRenameOpt, dynSubstOpt, dynRename_dynSubst Δ ρ σ e]

theorem dynRenameBodies_dynSubstBodies (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (ρ : Nat → Nat) → (σ : Nat → DynExpr) → (bs : List DynExpr) →
      dynRenameBodies Δ arities nRec ρ (dynSubstBodies Δ arities nRec σ bs) =
        dynSubstBodies Δ arities nRec (fun i => dynRename Δ ρ (σ i)) bs
  | _, _, _, _, [] => rfl
  | [], nRec, ρ, σ, b :: bs => by
    simp only [dynRenameBodies, dynSubstBodies,
      dynRename_dynSubst Δ (liftRen nRec ρ) (dynLiftN Δ nRec σ) b,
      dynRenameBodies_dynSubstBodies Δ [] nRec ρ σ bs]
    rw [dynSubst_congr Δ (dynRename_dynLiftN Δ nRec ρ σ) b]
  | ar :: ars, nRec, ρ, σ, b :: bs => by
    simp only [dynRenameBodies, dynSubstBodies,
      dynRename_dynSubst Δ (liftRen (ar + nRec) ρ) (dynLiftN Δ (ar + nRec) σ) b,
      dynRenameBodies_dynSubstBodies Δ ars nRec ρ σ bs]
    rw [dynSubst_congr Δ (dynRename_dynLiftN Δ (ar + nRec) ρ σ) b]
end

theorem dynLiftN_comp (Δ : Adts) (k : Nat) (σ₁ σ₂ : Nat → DynExpr) :
    ∀ i, dynSubst Δ (dynLiftN Δ k σ₂) (dynLiftN Δ k σ₁ i) = dynLiftN Δ k (fun j => dynSubst Δ σ₂ (σ₁ j)) i := by
  intro i
  dsimp [dynLiftN]
  by_cases h : i < k
  · simp [h, dynSubst, dynLiftN]
  · simp only [h, ↓reduceIte]
    rw [dynSubst_dynRename, dynRename_dynSubst]
    refine dynSubst_congr Δ (fun j => ?_) (σ₁ (i - k))
    dsimp [dynLiftN]
    have hnl : ¬ (j + k < k) := by omega
    have hsub : (j + k) - k = j := by omega
    simp [hnl, hsub]

mutual
theorem dynSubst_comp (Δ : Adts) :
    ∀ (σ₁ σ₂ : Nat → DynExpr) (e : DynExpr),
      dynSubst Δ σ₂ (dynSubst Δ σ₁ e) = dynSubst Δ (fun i => dynSubst Δ σ₂ (σ₁ i)) e
  | _, _, .bvar _ | _, _, .gvar _ | _, _, .lit _
  | _, _, .refVal _ | _, _, .arrVal _ | _, _, .allocUninit => rfl
  | σ₁, σ₂, .lam arity body => by
    simp [dynSubst, dynSubst_comp Δ (dynLiftN Δ arity σ₁) (dynLiftN Δ arity σ₂) body]
    exact dynSubst_congr Δ (dynLiftN_comp Δ arity σ₁ σ₂) body
  | σ₁, σ₂, .recLam arities bodies idx => by
    simp [dynSubst, dynSubstBodies_comp Δ arities arities.length σ₁ σ₂ bodies]
  | σ₁, σ₂, .letrec arities bodies body => by
    simp [dynSubst, dynSubstBodies_comp Δ arities arities.length σ₁ σ₂ bodies,
      dynSubst_comp Δ (dynLiftN Δ arities.length σ₁) (dynLiftN Δ arities.length σ₂) body]
    exact dynSubst_congr Δ (dynLiftN_comp Δ arities.length σ₁ σ₂) body
  | σ₁, σ₂, .methVal fnBody => by
    simp [dynSubst, dynSubst_comp Δ (dynLiftN Δ 1 σ₁) (dynLiftN Δ 1 σ₂) fnBody]
    exact dynSubst_congr Δ (dynLiftN_comp Δ 1 σ₁ σ₂) fnBody
  | σ₁, σ₂, .tuple _ es => by simp [dynSubst, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .tupleGet e _ => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ e]
  | σ₁, σ₂, .record _ fs => by simp [dynSubst, dynSubstFields_comp Δ σ₁ σ₂ fs]
  | σ₁, σ₂, .recExtend base updates => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ base, dynSubstFields_comp Δ σ₁ σ₂ updates]
  | σ₁, σ₂, .getField e _ => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ e]
  | σ₁, σ₂, .getFieldDirect e _ => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ e]
  | σ₁, σ₂, .rowLit _ fs => by simp [dynSubst, dynSubstFields_comp Δ σ₁ σ₂ fs]
  | σ₁, σ₂, .rowLit1 a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rowGet a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rowHas a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rowColCount a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .rowColNameN a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableLit _ _ rows => by simp [dynSubst, dynSubstRows_comp Δ σ₁ σ₂ rows]
  | σ₁, σ₂, .tableEmpty1 a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .tableEmptyFromRow a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .tableLen a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .tableColCount a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .tableColNameN a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableRowN a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableCell a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .tableCellIndex a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .tableRow a es => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .tableEmpty a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .tableAddRow a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableStack a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableHConcat a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableReplaceCol a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .tableDrop a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tableRename a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .tableSelect a es => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .allocRef a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .deref a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .setRef a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rawArrayLit es => by simp [dynSubst, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .rawArrayOf a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rawArrayGet a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .rawArraySet a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .rawArrayLen a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .adtCtor _ _ _ es => by simp [dynSubst, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .cases_ adtId scrut branches elseBr => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ scrut,
      dynSubstBranches_comp Δ adtId σ₁ σ₂ branches, dynSubstOpt_comp Δ σ₁ σ₂ elseBr]
  | σ₁, σ₂, .isAdt _ a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .isVariant _ _ a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .asTag _ a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .app a es => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .primApp _ es => by simp [dynSubst, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .eqStep _ _ _ es => by simp [dynSubst, dynSubstExprs_comp Δ σ₁ σ₂ es]
  | σ₁, σ₂, .let_ a b => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a,
      dynSubst_comp Δ (dynLiftN Δ 1 σ₁) (dynLiftN Δ 1 σ₂) b]
    exact dynSubst_congr Δ (dynLiftN_comp Δ 1 σ₁ σ₂) b
  | σ₁, σ₂, .if_ a b c => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b, dynSubst_comp Δ σ₁ σ₂ c]
  | σ₁, σ₂, .seq a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .tryCatch a b => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]
  | σ₁, σ₂, .raise a => by simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a]
  | σ₁, σ₂, .refineCast _ a b => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a,
      dynSubst_comp Δ (dynLiftN Δ 1 σ₁) (dynLiftN Δ 1 σ₂) b]
    exact dynSubst_congr Δ (dynLiftN_comp Δ 1 σ₁ σ₂) b
  | σ₁, σ₂, .refineCheck _ a b => by
    simp [dynSubst, dynSubst_comp Δ σ₁ σ₂ a, dynSubst_comp Δ σ₁ σ₂ b]

theorem dynSubstExprs_comp (Δ : Adts) (σ₁ σ₂ : Nat → DynExpr) :
    (es : List DynExpr) →
      dynSubstExprs Δ σ₂ (dynSubstExprs Δ σ₁ es) = dynSubstExprs Δ (fun i => dynSubst Δ σ₂ (σ₁ i)) es
  | [] => rfl
  | e :: es => by simp [dynSubstExprs, dynSubst_comp Δ σ₁ σ₂ e, dynSubstExprs_comp Δ σ₁ σ₂ es]

theorem dynSubstFields_comp (Δ : Adts) (σ₁ σ₂ : Nat → DynExpr) :
    (fs : List (PString × DynExpr)) →
      dynSubstFields Δ σ₂ (dynSubstFields Δ σ₁ fs) = dynSubstFields Δ (fun i => dynSubst Δ σ₂ (σ₁ i)) fs
  | [] => rfl
  | (_, e) :: fs => by simp [dynSubstFields, dynSubst_comp Δ σ₁ σ₂ e, dynSubstFields_comp Δ σ₁ σ₂ fs]

theorem dynSubstRows_comp (Δ : Adts) (σ₁ σ₂ : Nat → DynExpr) :
    (rs : List (List DynExpr)) →
      dynSubstRows Δ σ₂ (dynSubstRows Δ σ₁ rs) = dynSubstRows Δ (fun i => dynSubst Δ σ₂ (σ₁ i)) rs
  | [] => rfl
  | r :: rs => by simp [dynSubstRows, dynSubstExprs_comp Δ σ₁ σ₂ r, dynSubstRows_comp Δ σ₁ σ₂ rs]

theorem dynSubstBranches_comp (Δ : Adts) (adtId : Nat) (σ₁ σ₂ : Nat → DynExpr) :
    (bs : List (Nat × DynExpr)) →
      dynSubstBranches Δ adtId σ₂ (dynSubstBranches Δ adtId σ₁ bs) =
        dynSubstBranches Δ adtId (fun i => dynSubst Δ σ₂ (σ₁ i)) bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp only [dynSubstBranches,
      dynSubst_comp Δ (dynLiftN Δ (branchArity Δ adtId vi) σ₁) (dynLiftN Δ (branchArity Δ adtId vi) σ₂) b,
      dynSubstBranches_comp Δ adtId σ₁ σ₂ bs]
    rw [dynSubst_congr Δ (dynLiftN_comp Δ (branchArity Δ adtId vi) σ₁ σ₂) b]

theorem dynSubstOpt_comp (Δ : Adts) (σ₁ σ₂ : Nat → DynExpr) :
    (opt : Option DynExpr) →
      dynSubstOpt Δ σ₂ (dynSubstOpt Δ σ₁ opt) = dynSubstOpt Δ (fun i => dynSubst Δ σ₂ (σ₁ i)) opt
  | none => rfl
  | some e => by simp [dynSubstOpt, dynSubst_comp Δ σ₁ σ₂ e]

theorem dynSubstBodies_comp (Δ : Adts) :
    (arities : List Nat) → (nRec : Nat) → (σ₁ σ₂ : Nat → DynExpr) → (bs : List DynExpr) →
      dynSubstBodies Δ arities nRec σ₂ (dynSubstBodies Δ arities nRec σ₁ bs) =
        dynSubstBodies Δ arities nRec (fun i => dynSubst Δ σ₂ (σ₁ i)) bs
  | _, _, _, _, [] => rfl
  | [], nRec, σ₁, σ₂, b :: bs => by
    simp only [dynSubstBodies,
      dynSubst_comp Δ (dynLiftN Δ nRec σ₁) (dynLiftN Δ nRec σ₂) b,
      dynSubstBodies_comp Δ [] nRec σ₁ σ₂ bs]
    rw [dynSubst_congr Δ (dynLiftN_comp Δ nRec σ₁ σ₂) b]
  | ar :: ars, nRec, σ₁, σ₂, b :: bs => by
    simp only [dynSubstBodies,
      dynSubst_comp Δ (dynLiftN Δ (ar + nRec) σ₁) (dynLiftN Δ (ar + nRec) σ₂) b,
      dynSubstBodies_comp Δ ars nRec σ₁ σ₂ bs]
    rw [dynSubst_congr Δ (dynLiftN_comp Δ (ar + nRec) σ₁ σ₂) b]
end

theorem dynSubstList_nil (Δ : Adts) (e : DynExpr) :
    dynSubstList Δ [] e = e := by
  unfold dynSubstList
  have hEnv : dynSubstEnv [] = DynExpr.bvar := by
    funext i; simp [dynSubstEnv]
  rw [hEnv]
  exact dynSubst_bvar_id Δ e

theorem dynSubstList_singleton_dynLiftN_dynSubstEnv (Δ : Adts) (w : DynExpr) (vs : List DynExpr) (e : DynExpr) :
    dynSubstList Δ [w] (dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv vs)) e) =
      dynSubstList Δ (w :: vs) e := by
  unfold dynSubstList
  rw [dynSubst_comp]
  refine dynSubst_congr Δ (fun i => ?_) e
  cases i with
  | zero => rfl
  | succ j =>
    have hnl : ¬ (j + 1 < 1) := by omega
    simp only [dynLiftN, hnl, ↓reduceIte, Nat.add_sub_cancel]
    rw [dynSubst_dynRename]
    have hShift : (fun k => dynSubstEnv [w] (k + 1)) = DynExpr.bvar := by
      funext k
      simp [dynSubstEnv]
    rw [hShift, dynSubst_bvar_id]
    by_cases hj : j < vs.length
    · simp [dynSubstEnv, hj]
    · simp [dynSubstEnv, hj]

mutual
theorem eraseExpr_vcRenameExpr (Δ : Adts) (ρ : Nat → Nat) :
    (e : Expr) → eraseExpr (vcRenameExpr Δ ρ e) = dynRename Δ ρ (eraseExpr e)
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .lam ps body => by
    simp [vcRenameExpr, eraseExpr, dynRename, vcLiftRen_eq_liftRen,
      eraseExpr_vcRenameExpr Δ (liftRen ps.length ρ) body]
  | .recLam sig bodies idx _ => by
    simp [vcRenameExpr, eraseExpr, dynRename, recSigArities_length,
      eraseExprList_vcRenameBodies Δ sig sig.length ρ bodies]
  | .letrec sig bodies body => by
    simp [vcRenameExpr, eraseExpr, dynRename, vcLiftRen_eq_liftRen, recSigArities_length,
      eraseExprList_vcRenameBodies Δ sig sig.length ρ bodies,
      eraseExpr_vcRenameExpr Δ (liftRen sig.length ρ) body]
  | .methVal _ fnBody => by
    simp [vcRenameExpr, eraseExpr, dynRename, vcLiftRen_eq_liftRen,
      eraseExpr_vcRenameExpr Δ (liftRen 1 ρ) fnBody]
  | .tyLam b | .keyLam _ b | .rowLam _ b => eraseExpr_vcRenameExpr Δ ρ b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .instFields x _ | .sub x _ => eraseExpr_vcRenameExpr Δ ρ x
  | .verifiedCast _ _ val _ => eraseExpr_vcRenameExpr Δ ρ val
  | .tuple _ es => by simp [vcRenameExpr, eraseExpr, dynRename, eraseExprList_vcRenameExprs Δ ρ es]
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .raise x => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExpr_vcRenameExpr Δ ρ x]
  | .record _ fs | .rowLit _ fs => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExprFields_vcRenameFields Δ ρ fs]
  | .recExtend base updates => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExpr_vcRenameExpr Δ ρ base,
      eraseExprFields_vcRenameFields Δ ρ updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b => by
    simp [vcRenameExpr, eraseExpr, dynRename,
      eraseExpr_vcRenameExpr Δ ρ a, eraseExpr_vcRenameExpr Δ ρ b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => by
    simp [vcRenameExpr, eraseExpr, dynRename,
      eraseExpr_vcRenameExpr Δ ρ a, eraseExpr_vcRenameExpr Δ ρ b, eraseExpr_vcRenameExpr Δ ρ c]
  | .tableLit _ _ _ rows => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExprRows_vcRenameRows Δ ρ rows]
  | .tableRow a es | .tableSelect a es | .app a es => by
    simp [vcRenameExpr, eraseExpr, dynRename,
      eraseExpr_vcRenameExpr Δ ρ a, eraseExprList_vcRenameExprs Δ ρ es]
  | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExprList_vcRenameExprs Δ ρ es]
  | .cases_ adtId _ _ scrut branches elseBr => by
    simp [vcRenameExpr, eraseExpr, dynRename, eraseExpr_vcRenameExpr Δ ρ scrut,
      eraseExprBranches_vcRenameBranches Δ adtId ρ branches, eraseExprOpt_vcRenameOpt Δ ρ elseBr]
  | .let_ _ val body | .unverifiedCast _ _ val body => by
    simp [vcRenameExpr, eraseExpr, dynRename, vcLiftRen_eq_liftRen,
      eraseExpr_vcRenameExpr Δ ρ val, eraseExpr_vcRenameExpr Δ (liftRen 1 ρ) body]

theorem eraseExprList_vcRenameExprs (Δ : Adts) (ρ : Nat → Nat) :
    (es : List Expr) → eraseExprList (vcRenameExprs Δ ρ es) = dynRenameExprs Δ ρ (eraseExprList es)
  | [] => rfl
  | e :: es => by
    simp [vcRenameExprs, eraseExprList, dynRenameExprs,
      eraseExpr_vcRenameExpr Δ ρ e, eraseExprList_vcRenameExprs Δ ρ es]

theorem eraseExprFields_vcRenameFields (Δ : Adts) (ρ : Nat → Nat) :
    (fs : List (PString × Expr)) →
      eraseExprFields (vcRenameFields Δ ρ fs) = dynRenameFields Δ ρ (eraseExprFields fs)
  | [] => rfl
  | (_, e) :: fs => by
    simp [vcRenameFields, eraseExprFields, dynRenameFields,
      eraseExpr_vcRenameExpr Δ ρ e, eraseExprFields_vcRenameFields Δ ρ fs]

theorem eraseExprRows_vcRenameRows (Δ : Adts) (ρ : Nat → Nat) :
    (rs : List (List Expr)) → eraseExprRows (vcRenameRows Δ ρ rs) = dynRenameRows Δ ρ (eraseExprRows rs)
  | [] => rfl
  | r :: rs => by
    simp [vcRenameRows, eraseExprRows, dynRenameRows,
      eraseExprList_vcRenameExprs Δ ρ r, eraseExprRows_vcRenameRows Δ ρ rs]

theorem eraseExprBranches_vcRenameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    (bs : List (Nat × Expr)) →
      eraseExprBranches (vcRenameBranches Δ adtId ρ bs) = dynRenameBranches Δ adtId ρ (eraseExprBranches bs)
  | [] => rfl
  | (vi, b) :: bs => by
    simp [vcRenameBranches, eraseExprBranches, dynRenameBranches, vcLiftRen_eq_liftRen,
      vcBranchArity_eq_branchArity, eraseExpr_vcRenameExpr Δ (liftRen (branchArity Δ adtId vi) ρ) b,
      eraseExprBranches_vcRenameBranches Δ adtId ρ bs]

theorem eraseExprOpt_vcRenameOpt (Δ : Adts) (ρ : Nat → Nat) :
    (opt : Option Expr) → eraseExprOpt (vcRenameOpt Δ ρ opt) = dynRenameOpt Δ ρ (eraseExprOpt opt)
  | none => rfl
  | some e => by simp [vcRenameOpt, eraseExprOpt, dynRenameOpt, eraseExpr_vcRenameExpr Δ ρ e]

theorem eraseExprList_vcRenameBodies (Δ : Adts) :
    (sig : List RecSig) → (nRec : Nat) → (ρ : Nat → Nat) → (bs : List Expr) →
      eraseExprList (vcRenameBodies Δ sig nRec ρ bs) =
        dynRenameBodies Δ (recSigArities sig) nRec ρ (eraseExprList bs)
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [vcRenameBodies, eraseExprList, recSigArities, dynRenameBodies, vcLiftRen_eq_liftRen,
      eraseExpr_vcRenameExpr Δ (liftRen nRec ρ) b, eraseExprList_vcRenameBodies Δ [] nRec ρ bs]
  | (_, ps, _) :: ss, nRec, ρ, b :: bs => by
    simp [vcRenameBodies, eraseExprList, recSigArities, dynRenameBodies, vcLiftRen_eq_liftRen,
      eraseExpr_vcRenameExpr Δ (liftRen (ps.length + nRec) ρ) b,
      eraseExprList_vcRenameBodies Δ ss nRec ρ bs]
end

theorem eraseExpr_vcShiftExpr (Δ : Adts) (delta : Nat) (e : Expr) :
    eraseExpr (vcShiftExpr Δ delta e) = dynRename Δ (fun i => i + delta) (eraseExpr e) := by
  unfold vcShiftExpr
  by_cases hd : delta == 0
  · have h0 : delta = 0 := eq_of_beq hd
    subst h0
    simp [dynRename_id]
  · simp [hd, eraseExpr_vcRenameExpr]

private theorem renameTyList_length (ρT : Nat → Nat) :
    (ts : List Ty) → (renameTyList ρT ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (renameTyList_length ρT ts)

private theorem recSigArities_vcRenameTySig (ρT : Nat → Nat) :
    (sig : List RecSig) → recSigArities (vcRenameTySig ρT sig) = recSigArities sig
  | [] => rfl
  | (_, ps, _) :: ss => by
    dsimp [vcRenameTySig, recSigArities]
    rw [renameTyList_length, recSigArities_vcRenameTySig ρT ss]

mutual
theorem eraseExpr_vcRenameTyExpr :
    ∀ (ρT : Nat → Nat) (e : Expr), eraseExpr (vcRenameTyExpr ρT e) = eraseExpr e
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit _ => rfl
  | ρT, .lam ps body => by
    simp [vcRenameTyExpr, eraseExpr, renameTyList_length, eraseExpr_vcRenameTyExpr ρT body]
  | ρT, .recLam sig bodies idx _ => by
    simp [vcRenameTyExpr, eraseExpr, recSigArities_vcRenameTySig, eraseExprList_vcRenameTyBodies sig ρT bodies]
  | ρT, .letrec sig bodies body => by
    simp [vcRenameTyExpr, eraseExpr, recSigArities_vcRenameTySig,
      eraseExprList_vcRenameTyBodies sig ρT bodies, eraseExpr_vcRenameTyExpr ρT body]
  | ρT, .methVal _ fnBody => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT fnBody]
  | ρT, .tyLam body => eraseExpr_vcRenameTyExpr (liftTyRen 1 ρT) body
  | ρT, .keyLam _ body | ρT, .rowLam _ body => eraseExpr_vcRenameTyExpr ρT body
  | ρT, .tyApp x _ | ρT, .keyApp x _ | ρT, .rowApp x _ | ρT, .fold _ x | ρT, .unfold x
  | ρT, .instFields x _ | ρT, .sub x _ => eraseExpr_vcRenameTyExpr ρT x
  | ρT, .verifiedCast _ _ val _ => eraseExpr_vcRenameTyExpr ρT val
  | ρT, .tuple _ es => by simp [vcRenameTyExpr, eraseExpr, eraseExprList_vcRenameTyExprs ρT es]
  | ρT, .tupleGet x _ | ρT, .getField x _ | ρT, .getFieldDirect x _
  | ρT, .rowColCount x | ρT, .tableEmpty1 x _ | ρT, .tableEmptyFromRow x
  | ρT, .tableLen x | ρT, .tableColCount x | ρT, .tableEmpty x
  | ρT, .allocRef _ x | ρT, .deref x | ρT, .rawArrayLen x
  | ρT, .isAdt _ x | ρT, .isVariant _ _ x | ρT, .raise x => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT x]
  | ρT, .record _ fs | ρT, .rowLit _ fs => by
    simp [vcRenameTyExpr, eraseExpr, eraseExprFields_vcRenameTyFields ρT fs]
  | ρT, .recExtend base updates => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT base,
      eraseExprFields_vcRenameTyFields ρT updates]
  | ρT, .rowLit1 a b | ρT, .rowGet a b | ρT, .rowHas a b | ρT, .rowColNameN a b
  | ρT, .tableColNameN a b | ρT, .tableRowN a b | ρT, .tableAddRow a b | ρT, .tableStack a b | ρT, .tableHConcat a b
  | ρT, .tableDrop a b | ρT, .setRef a b | ρT, .rawArrayOf _ a b | ρT, .rawArrayGet a b
  | ρT, .asTag _ a b | ρT, .seq a b | ρT, .tryCatch a b | ρT, .let_ _ a b | ρT, .unverifiedCast _ _ a b => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT a, eraseExpr_vcRenameTyExpr ρT b]
  | ρT, .tableCell a b c | ρT, .tableCellIndex a b c | ρT, .tableReplaceCol a b c
  | ρT, .tableRename a b c | ρT, .rawArraySet a b c | ρT, .if_ a b c => by
    simp [vcRenameTyExpr, eraseExpr,
      eraseExpr_vcRenameTyExpr ρT a, eraseExpr_vcRenameTyExpr ρT b, eraseExpr_vcRenameTyExpr ρT c]
  | ρT, .tableLit _ _ _ rows => by
    simp [vcRenameTyExpr, eraseExpr, eraseExprRows_vcRenameTyRows ρT rows]
  | ρT, .tableRow a es | ρT, .tableSelect a es | ρT, .app a es => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT a, eraseExprList_vcRenameTyExprs ρT es]
  | ρT, .rawArrayLit _ es | ρT, .adtCtor _ _ _ _ es | ρT, .primApp _ es | ρT, .eqStep _ _ _ es => by
    simp [vcRenameTyExpr, eraseExpr, eraseExprList_vcRenameTyExprs ρT es]
  | ρT, .cases_ _ _ _ scrut branches elseBr => by
    simp [vcRenameTyExpr, eraseExpr, eraseExpr_vcRenameTyExpr ρT scrut,
      eraseExprBranches_vcRenameTyBranches ρT branches, eraseExprOpt_vcRenameTyOpt ρT elseBr]

theorem eraseExprList_vcRenameTyExprs (ρT : Nat → Nat) :
    (es : List Expr) → eraseExprList (vcRenameTyExprs ρT es) = eraseExprList es
  | [] => rfl
  | e :: es => by
    simp [vcRenameTyExprs, eraseExprList, eraseExpr_vcRenameTyExpr ρT e, eraseExprList_vcRenameTyExprs ρT es]

theorem eraseExprFields_vcRenameTyFields (ρT : Nat → Nat) :
    (fs : List (PString × Expr)) → eraseExprFields (vcRenameTyFields ρT fs) = eraseExprFields fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [vcRenameTyFields, eraseExprFields, eraseExpr_vcRenameTyExpr ρT e, eraseExprFields_vcRenameTyFields ρT fs]

theorem eraseExprRows_vcRenameTyRows (ρT : Nat → Nat) :
    (rs : List (List Expr)) → eraseExprRows (vcRenameTyRows ρT rs) = eraseExprRows rs
  | [] => rfl
  | r :: rs => by
    simp [vcRenameTyRows, eraseExprRows, eraseExprList_vcRenameTyExprs ρT r, eraseExprRows_vcRenameTyRows ρT rs]

theorem eraseExprBranches_vcRenameTyBranches (ρT : Nat → Nat) :
    (bs : List (Nat × Expr)) → eraseExprBranches (vcRenameTyBranches ρT bs) = eraseExprBranches bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [vcRenameTyBranches, eraseExprBranches, eraseExpr_vcRenameTyExpr ρT b, eraseExprBranches_vcRenameTyBranches ρT bs]

theorem eraseExprOpt_vcRenameTyOpt (ρT : Nat → Nat) :
    (opt : Option Expr) → eraseExprOpt (vcRenameTyOpt ρT opt) = eraseExprOpt opt
  | none => rfl
  | some e => by simp [vcRenameTyOpt, eraseExprOpt, eraseExpr_vcRenameTyExpr ρT e]

theorem eraseExprList_vcRenameTyBodies :
    (sig : List RecSig) → (ρT : Nat → Nat) → (bs : List Expr) →
      eraseExprList (vcRenameTyBodies sig ρT bs) = eraseExprList bs
  | _, _, [] => rfl
  | [], ρT, b :: bs => by
    simp [vcRenameTyBodies, eraseExprList, eraseExpr_vcRenameTyExpr ρT b, eraseExprList_vcRenameTyBodies [] ρT bs]
  | _ :: ss, ρT, b :: bs => by
    simp [vcRenameTyBodies, eraseExprList, eraseExpr_vcRenameTyExpr _ b, eraseExprList_vcRenameTyBodies ss ρT bs]
end

theorem eraseExpr_vcShiftTyExpr (dt : Nat) (e : Expr) :
    eraseExpr (vcShiftTyExpr dt e) = eraseExpr e := by
  unfold vcShiftTyExpr
  split
  · rfl
  · exact eraseExpr_vcRenameTyExpr _ e

end StaticPyretVerify
