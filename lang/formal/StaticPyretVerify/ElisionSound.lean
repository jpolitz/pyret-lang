import StaticPyretVerify.VerifyVC

namespace StaticPyretVerify

open StaticPyret

theorem vcBranchArity_eq_branchArity (Δ : Adts) (adtId varIdx : Nat) :
    vcBranchArity Δ adtId varIdx = branchArity Δ adtId varIdx := rfl

theorem vcLiftRen_eq_liftRen (k : Nat) (ρ : Nat → Nat) :
    vcLiftRen k ρ = liftRen k ρ := rfl

mutual
theorem vcRenameExpr_eq_rename (Δ : Adts) (ρ : Nat → Nat) :
    (e : Expr) → vcRenameExpr Δ ρ e = rename Δ ρ e
  | .bvar i => rfl
  | .gvar i => rfl
  | .lit l => rfl
  | .lam ps body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen, vcRenameExpr_eq_rename Δ _ body]
  | .recLam sig bodies idx pArgs => by
    simp [vcRenameExpr, rename, vcRenameBodies_eq_renameBodies Δ sig sig.length ρ bodies]
  | .letrec sig bodies body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen,
      vcRenameBodies_eq_renameBodies Δ sig sig.length ρ bodies,
      vcRenameExpr_eq_rename Δ _ body]
  | .methVal selfTy fnBody => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen, vcRenameExpr_eq_rename Δ _ fnBody]
  | .tyLam body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .tyApp e argTy => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .keyLam avoid body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .keyApp e k => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .rowLam avoid body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .rowApp e sch => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .fold muTy e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .unfold e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .tuple alloc es => by simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ es]
  | .tupleGet e idx => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .record alloc fs => by simp [vcRenameExpr, rename, vcRenameFields_eq_renameFields Δ ρ fs]
  | .recExtend base updates => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ base, vcRenameFields_eq_renameFields Δ ρ updates]
  | .instFields e insts => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .getField e k => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .getFieldDirect e k => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .rowLit alloc fs => by simp [vcRenameExpr, rename, vcRenameFields_eq_renameFields Δ ρ fs]
  | .rowLit1 col val => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ col, vcRenameExpr_eq_rename Δ ρ val]
  | .rowGet row col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ col]
  | .rowHas row col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ col]
  | .rowColCount row => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row]
  | .rowColNameN row idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ idx]
  | .tableLit alloc cols hintTys rows => by
    simp [vcRenameExpr, rename, vcRenameRows_eq_renameRows Δ ρ rows]
  | .tableEmpty1 col valTy => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ col]
  | .tableEmptyFromRow row => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row]
  | .tableLen tbl => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl]
  | .tableColCount tbl => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl]
  | .tableColNameN tbl idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExpr_eq_rename Δ ρ idx]
  | .tableRowN tbl idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExpr_eq_rename Δ ρ idx]
  | .tableCell tbl rowIdx col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl,
      vcRenameExpr_eq_rename Δ ρ rowIdx, vcRenameExpr_eq_rename Δ ρ col]
  | .tableCellIndex tbl rowIdx colIdx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl,
      vcRenameExpr_eq_rename Δ ρ rowIdx, vcRenameExpr_eq_rename Δ ρ colIdx]
  | .tableRow tbl args => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .tableEmpty tbl => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl]
  | .tableAddRow tbl row => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExpr_eq_rename Δ ρ row]
  | .tableStack t1 t2 => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ t1, vcRenameExpr_eq_rename Δ ρ t2]
  | .tableHConcat t1 t2 => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ t1, vcRenameExpr_eq_rename Δ ρ t2]
  | .tableReplaceCol tbl col valsTbl => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl,
      vcRenameExpr_eq_rename Δ ρ col, vcRenameExpr_eq_rename Δ ρ valsTbl]
  | .tableDrop tbl col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExpr_eq_rename Δ ρ col]
  | .tableRename tbl oldCol newCol => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl,
      vcRenameExpr_eq_rename Δ ρ oldCol, vcRenameExpr_eq_rename Δ ρ newCol]
  | .tableSelect tbl colsExprs => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ tbl, vcRenameExprs_eq_renameExprs Δ ρ colsExprs]
  | .refVal loc => rfl
  | .allocRef ty init => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ init]
  | .allocUninit ty => rfl
  | .deref e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .setRef r v => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ r, vcRenameExpr_eq_rename Δ ρ v]
  | .arrVal loc => rfl
  | .rawArrayLit elemTy elems => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ elems]
  | .rawArrayOf elemTy init count => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ init, vcRenameExpr_eq_rename Δ ρ count]
  | .rawArrayGet arr idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr, vcRenameExpr_eq_rename Δ ρ idx]
  | .rawArraySet arr idx val => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr,
      vcRenameExpr_eq_rename Δ ρ idx, vcRenameExpr_eq_rename Δ ρ val]
  | .rawArrayLen arr => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr]
  | .adtCtor adtId varIdx tyArgs alloc args => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .cases_ adtId tyArgs retTy scrut branches elseBr => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ scrut,
      vcRenameBranches_eq_renameBranches Δ adtId ρ branches, vcRenameOpt_eq_renameOpt Δ ρ elseBr]
  | .isAdt adtId e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .isVariant adtId varIdx e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .asTag tag s e => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ s, vcRenameExpr_eq_rename Δ ρ e]
  | .app fn args => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ fn, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .primApp p args => by simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .eqStep sId rId mId args => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .let_ ty val body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen,
      vcRenameExpr_eq_rename Δ ρ val, vcRenameExpr_eq_rename Δ _ body]
  | .if_ c t e => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ c,
      vcRenameExpr_eq_rename Δ ρ t, vcRenameExpr_eq_rename Δ ρ e]
  | .seq e1 e2 => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e1, vcRenameExpr_eq_rename Δ ρ e2]
  | .sub e ty => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .tryCatch b h => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ b, vcRenameExpr_eq_rename Δ ρ h]
  | .raise e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]

theorem vcRenameExprs_eq_renameExprs (Δ : Adts) (ρ : Nat → Nat) :
    (es : List Expr) → vcRenameExprs Δ ρ es = renameExprs Δ ρ es
  | [] => rfl
  | e :: es => by simp [vcRenameExprs, renameExprs, vcRenameExpr_eq_rename Δ ρ e, vcRenameExprs_eq_renameExprs Δ ρ es]

theorem vcRenameFields_eq_renameFields (Δ : Adts) (ρ : Nat → Nat) :
    (fs : List (PString × Expr)) → vcRenameFields Δ ρ fs = renameFields Δ ρ fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [vcRenameFields, renameFields, vcRenameExpr_eq_rename Δ ρ e, vcRenameFields_eq_renameFields Δ ρ fs]

theorem vcRenameRows_eq_renameRows (Δ : Adts) (ρ : Nat → Nat) :
    (rs : List (List Expr)) → vcRenameRows Δ ρ rs = renameRows Δ ρ rs
  | [] => rfl
  | r :: rs => by
    simp [vcRenameRows, renameRows, vcRenameExprs_eq_renameExprs Δ ρ r, vcRenameRows_eq_renameRows Δ ρ rs]

theorem vcRenameBranches_eq_renameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    (bs : List (Nat × Expr)) → vcRenameBranches Δ adtId ρ bs = renameBranches Δ adtId ρ bs
  | [] => rfl
  | (vIdx, b) :: bs => by
    simp [vcRenameBranches, renameBranches, vcLiftRen_eq_liftRen, vcBranchArity_eq_branchArity,
      vcRenameExpr_eq_rename Δ _ b, vcRenameBranches_eq_renameBranches Δ adtId ρ bs]

theorem vcRenameOpt_eq_renameOpt (Δ : Adts) (ρ : Nat → Nat) :
    (opt : Option Expr) → vcRenameOpt Δ ρ opt = renameOpt Δ ρ opt
  | none => rfl
  | some e => by simp [vcRenameOpt, renameOpt, vcRenameExpr_eq_rename Δ ρ e]

theorem vcRenameBodies_eq_renameBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) :
    (bs : List Expr) → vcRenameBodies Δ sig nRec ρ bs = renameBodies Δ sig nRec ρ bs
  | [] => rfl
  | b :: bs => by
    cases sig with
    | nil =>
      simp [vcRenameBodies, renameBodies, vcLiftRen_eq_liftRen,
        vcRenameExpr_eq_rename Δ _ b, vcRenameBodies_eq_renameBodies Δ [] nRec ρ bs]
    | cons s ss =>
      rcases s with ⟨pbs, ps, rt⟩
      simp [vcRenameBodies, renameBodies, vcLiftRen_eq_liftRen,
        vcRenameExpr_eq_rename Δ _ b, vcRenameBodies_eq_renameBodies Δ ss nRec ρ bs]
end

theorem liftRen_id (k : Nat) : liftRen k (fun i => i) = (fun i => i) := by
  funext i
  dsimp [liftRen]
  split <;> omega

mutual
theorem rename_id (Δ : Adts) : (e : Expr) → rename Δ (fun i => i) e = e
  | .bvar _ => rfl
  | .gvar _ => rfl
  | .lit _ => rfl
  | .lam ps body => by simp [rename, liftRen_id, rename_id Δ body]
  | .recLam sig bodies idx pArgs => by simp [rename, renameBodies_id Δ sig sig.length bodies]
  | .letrec sig bodies body => by simp [rename, liftRen_id, renameBodies_id Δ sig sig.length bodies, rename_id Δ body]
  | .methVal selfTy fnBody => by simp [rename, liftRen_id, rename_id Δ fnBody]
  | .tyLam body => by simp [rename, rename_id Δ body]
  | .tyApp e _ => by simp [rename, rename_id Δ e]
  | .keyLam _ body => by simp [rename, rename_id Δ body]
  | .keyApp e _ => by simp [rename, rename_id Δ e]
  | .rowLam _ body => by simp [rename, rename_id Δ body]
  | .rowApp e _ => by simp [rename, rename_id Δ e]
  | .fold _ e => by simp [rename, rename_id Δ e]
  | .unfold e => by simp [rename, rename_id Δ e]
  | .tuple _ es => by simp [rename, renameExprs_id Δ es]
  | .tupleGet e _ => by simp [rename, rename_id Δ e]
  | .record _ fs => by simp [rename, renameFields_id Δ fs]
  | .recExtend base updates => by simp [rename, rename_id Δ base, renameFields_id Δ updates]
  | .instFields e _ => by simp [rename, rename_id Δ e]
  | .getField e _ => by simp [rename, rename_id Δ e]
  | .getFieldDirect e _ => by simp [rename, rename_id Δ e]
  | .rowLit _ fs => by simp [rename, renameFields_id Δ fs]
  | .rowLit1 a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .rowGet a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .rowHas a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .rowColCount a => by simp [rename, rename_id Δ a]
  | .rowColNameN a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableLit _ _ _ rows => by simp [rename, renameRows_id Δ rows]
  | .tableEmpty1 a _ => by simp [rename, rename_id Δ a]
  | .tableEmptyFromRow a => by simp [rename, rename_id Δ a]
  | .tableLen a => by simp [rename, rename_id Δ a]
  | .tableColCount a => by simp [rename, rename_id Δ a]
  | .tableColNameN a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableRowN a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableCell a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .tableCellIndex a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .tableRow a es => by simp [rename, rename_id Δ a, renameExprs_id Δ es]
  | .tableEmpty a => by simp [rename, rename_id Δ a]
  | .tableAddRow a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableStack a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableHConcat a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableReplaceCol a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .tableDrop a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .tableRename a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .tableSelect a es => by simp [rename, rename_id Δ a, renameExprs_id Δ es]
  | .refVal _ => rfl
  | .allocRef _ a => by simp [rename, rename_id Δ a]
  | .allocUninit _ => rfl
  | .deref a => by simp [rename, rename_id Δ a]
  | .setRef a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .arrVal _ => rfl
  | .rawArrayLit _ es => by simp [rename, renameExprs_id Δ es]
  | .rawArrayOf _ a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .rawArrayGet a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .rawArraySet a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .rawArrayLen a => by simp [rename, rename_id Δ a]
  | .adtCtor _ _ _ _ es => by simp [rename, renameExprs_id Δ es]
  | .cases_ adtId _ _ scrut branches elseBr => by
    simp [rename, rename_id Δ scrut, renameBranches_id Δ adtId branches, renameOpt_id Δ elseBr]
  | .isAdt _ a => by simp [rename, rename_id Δ a]
  | .isVariant _ _ a => by simp [rename, rename_id Δ a]
  | .asTag _ a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .app a es => by simp [rename, rename_id Δ a, renameExprs_id Δ es]
  | .primApp _ es => by simp [rename, renameExprs_id Δ es]
  | .eqStep _ _ _ es => by simp [rename, renameExprs_id Δ es]
  | .let_ _ a b => by simp [rename, liftRen_id, rename_id Δ a, rename_id Δ b]
  | .if_ a b c => by simp [rename, rename_id Δ a, rename_id Δ b, rename_id Δ c]
  | .seq a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .sub a _ => by simp [rename, rename_id Δ a]
  | .tryCatch a b => by simp [rename, rename_id Δ a, rename_id Δ b]
  | .raise a => by simp [rename, rename_id Δ a]

theorem renameExprs_id (Δ : Adts) : (es : List Expr) → renameExprs Δ (fun i => i) es = es
  | [] => rfl
  | e :: es => by simp [renameExprs, rename_id Δ e, renameExprs_id Δ es]

theorem renameFields_id (Δ : Adts) : (fs : List (PString × Expr)) → renameFields Δ (fun i => i) fs = fs
  | [] => rfl
  | (_, e) :: fs => by simp [renameFields, rename_id Δ e, renameFields_id Δ fs]

theorem renameRows_id (Δ : Adts) : (rs : List (List Expr)) → renameRows Δ (fun i => i) rs = rs
  | [] => rfl
  | r :: rs => by simp [renameRows, renameExprs_id Δ r, renameRows_id Δ rs]

theorem renameBranches_id (Δ : Adts) (adtId : Nat) :
    (bs : List (Nat × Expr)) → renameBranches Δ adtId (fun i => i) bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp [renameBranches, liftRen_id, rename_id Δ b, renameBranches_id Δ adtId bs]

theorem renameOpt_id (Δ : Adts) : (opt : Option Expr) → renameOpt Δ (fun i => i) opt = opt
  | none => rfl
  | some e => by simp [renameOpt, rename_id Δ e]

theorem renameBodies_id (Δ : Adts) (sig : List RecSig) (nRec : Nat) :
    (bs : List Expr) → renameBodies Δ sig nRec (fun i => i) bs = bs
  | [] => rfl
  | b :: bs => by
    cases sig with
    | nil => simp [renameBodies, liftRen_id, rename_id Δ b, renameBodies_id Δ [] nRec bs]
    | cons s ss =>
      rcases s with ⟨pbs, ps, rt⟩
      simp [renameBodies, liftRen_id, rename_id Δ b, renameBodies_id Δ ss nRec bs]
end

theorem vcShiftExpr_eq_rename (Δ : Adts) (delta : Nat) (e : Expr) :
    vcShiftExpr Δ delta e = rename Δ (fun i => i + delta) e := by
  unfold vcShiftExpr
  by_cases h : delta = 0
  · subst h
    simp [rename_id]
  · have hb : (delta == 0) = false := beq_false_of_ne h
    rw [hb]
    exact vcRenameExpr_eq_rename Δ (fun i => i + delta) e

private theorem let_inv_val_aux {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e0 u : Expr}
    (h : PureRed Δ D a0 e0 a2 u) :
    ∀ {ty : Ty} {val cond : Expr},
      e0 = .let_ ty val cond →
      isVal u = true →
      ∃ a1 v, isVal v = true ∧ PureRed Δ D a0 val a1 v ∧ PureRed Δ D a1 (substList Δ [v] cond) a2 u := by
  induction h with
  | refl alloc e =>
    intro ty val cond he hu
    subst he
    cases hu
  | @head alloc alloc1 alloc2 e e1 e2 _ hstep hrest ih =>
    intro ty val cond he hu
    subst he
    by_cases hval : isVal val = true
    · have hs0 := hstep []
      simp [stepFn, hval] at hs0
      rcases hs0 with ⟨rfl, rfl⟩
      exact ⟨alloc, val, hval, .refl alloc val, hrest⟩
    · have hnv : isVal val = false := Bool.eq_false_iff.mpr hval
      have hs0 := hstep []
      simp [stepFn, hnv] at hs0
      cases hfn0 : stepFn Δ D [] alloc val with
      | none => simp [hfn0] at hs0
      | some res0 =>
        rcases res0 with ⟨σ0, aMid, out0⟩
        cases out0 with
        | err err0 optV0 => simp [hfn0] at hs0
        | step val' =>
          simp [hfn0] at hs0
          rcases hs0 with ⟨_, haEq, heEq⟩
          subst haEq
          subst heEq
          have hstepVal : ∀ σ : Store, stepFn Δ D σ alloc val = some (σ, aMid, .step val') := by
            intro σ
            have hs := hstep σ
            simp [stepFn, hnv] at hs
            cases hfn : stepFn Δ D σ alloc val with
            | none => simp [hfn] at hs
            | some res =>
              rcases res with ⟨σ', a', out⟩
              cases out with
              | err err1 optV1 => simp [hfn] at hs
              | step val'' =>
                simp [hfn] at hs
                rcases hs with ⟨hσ, ha, hvEq⟩
                subst hσ; subst ha; subst hvEq
                rfl
          obtain ⟨a1, v, hv, hValRest, hBody⟩ := ih rfl hu
          exact ⟨a1, v, hv, .head hnv hstepVal hValRest, hBody⟩

theorem PureRed.let_inv_val {Δ : Adts} {D : Defs} {a0 a2 : Nat} {ty : Ty} {val cond u : Expr}
    (h : PureRed Δ D a0 (.let_ ty val cond) a2 u) (hu : isVal u = true) :
    ∃ a1 v, isVal v = true ∧ PureRed Δ D a0 val a1 v ∧ PureRed Δ D a1 (substList Δ [v] cond) a2 u :=
  let_inv_val_aux h rfl hu

theorem substList_if_bvar0 (Δ : Adts) (v cond errExpr : Expr) :
    substList Δ [v] (.if_ cond (.bvar 0) errExpr) =
      .if_ (substList Δ [v] cond) v (substList Δ [v] errExpr) := rfl

theorem cast_elide_evalPureTrue_sound {Δ : Adts} {D : Defs}
    {ty : Ty} {val cond : Expr} (errExpr : Expr)
    (hvc : EvalPureTrue Δ D (.let_ ty val cond)) (a0 : Nat) :
    ∃ a1 a2 v,
      isVal v = true ∧
      PureRed Δ D a0 val a1 v ∧
      PureRed Δ D a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) a2 v := by
  obtain ⟨a2, hlet⟩ := hvc a0
  obtain ⟨a1, v, hv, hval, hcond⟩ := PureRed.let_inv_val hlet rfl
  refine ⟨a1, a2, v, hv, hval, ?_⟩
  refine PureRed.let_val hval hv ?_
  rw [substList_if_bvar0]
  exact PureRed.if_true hcond (.refl a2 v)

theorem cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {ty : Ty} {val cond : Expr} (errExpr : Expr)
    (hvc : EvalPureTrue Δ D (.let_ ty val cond)) (a0 : Nat) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store, evalSteps fuelElided Δ D σ a0 val = .val σ v) ∧
      (∀ σ : Store, evalSteps fuelCast Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) = .val σ v) := by
  obtain ⟨a1, a2, v, hv, hval, hcast⟩ := cast_elide_evalPureTrue_sound errExpr hvc a0
  obtain ⟨f1, hf1⟩ := PureRed.to_evalSteps hval hv
  obtain ⟨f2, hf2⟩ := PureRed.to_evalSteps hcast hv
  exact ⟨v, f1, f2, hv, hf1, hf2⟩

inductive StepFnStar (Δ : Adts) (D : Defs) : Store → Nat → Expr → Store → Nat → Expr → Prop where
  | refl (σ : Store) (alloc : Nat) (e : Expr) : StepFnStar Δ D σ alloc e σ alloc e
  | head {σ σ1 σ2 : Store} {a0 a1 a2 : Nat} {e0 e1 e2 : Expr} :
      isVal e0 = false →
      stepFn Δ D σ a0 e0 = some (σ1, a1, .step e1) →
      StepFnStar Δ D σ1 a1 e1 σ2 a2 e2 →
      StepFnStar Δ D σ a0 e0 σ2 a2 e2

theorem StepFnStar.trans {Δ : Adts} {D : Defs}
    {σ0 σ1 σ2 : Store} {a0 a1 a2 : Nat} {e0 e1 e2 : Expr}
    (h1 : StepFnStar Δ D σ0 a0 e0 σ1 a1 e1)
    (h2 : StepFnStar Δ D σ1 a1 e1 σ2 a2 e2) :
    StepFnStar Δ D σ0 a0 e0 σ2 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2)

theorem PureRed.to_stepFnStar {Δ : Adts} {D : Defs}
    {a0 a1 : Nat} {e0 e1 : Expr}
    (h : PureRed Δ D a0 e0 a1 e1) (σ : Store) :
    StepFnStar Δ D σ a0 e0 σ a1 e1 := by
  induction h with
  | refl alloc e => exact .refl σ alloc e
  | head hnv hstep _ ih => exact .head hnv (hstep σ) ih

theorem StepFnStar.to_evalSteps {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {e v : Expr}
    (h : StepFnStar Δ D σ a0 e σ' a1 v) (hv : isVal v = true) :
    ∃ fuel : Nat, evalSteps fuel Δ D σ a0 e = .val σ' v := by
  induction h with
  | refl s alloc e0 =>
    exact ⟨0, by simp [evalSteps, hv]⟩
  | head hnv hstep _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih hv
    exact ⟨fuel + 1, by simp [evalSteps, hnv, hstep, hfuel]⟩

theorem StepFnStar.congr_let_val {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {ty : Ty} {v v' body : Expr}
    (h : StepFnStar Δ D σ a0 v σ' a1 v') :
    StepFnStar Δ D σ a0 (.let_ ty v body) σ' a1 (.let_ ty v' body) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hnv, hstep]

theorem StepFnStar.congr_if_cond {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {c c' t e : Expr}
    (h : StepFnStar Δ D σ a0 c σ' a1 c') :
    StepFnStar Δ D σ a0 (.if_ c t e) σ' a1 (.if_ c' t e) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hnv, hstep]

theorem StepFnStar.let_val_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {ty : Ty} {v body res : Expr}
    (hv : isVal v = true)
    (hrest : StepFnStar Δ D σ a1 (substList Δ [v] body) σ' a2 res) :
    StepFnStar Δ D σ a1 (.let_ ty v body) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.let_ ty v body) = some (σ, a1, .step (substList Δ [v] body)) := by
    simp [stepFn, hv]
  exact .head rfl hs hrest

theorem StepFnStar.if_true_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {t e res : Expr}
    (hrest : StepFnStar Δ D σ a1 t σ' a2 res) :
    StepFnStar Δ D σ a1 (.if_ (.lit (.bool true)) t e) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.if_ (.lit (.bool true)) t e) = some (σ, a1, .step t) := by
    simp [stepFn, isVal]
  exact .head rfl hs hrest

theorem impure_cast_elide_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} {val cond : Expr} (errExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ a2 : Nat,
      StepFnStar Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) σ' a2 v := by
  obtain ⟨a2, hcondPure⟩ := hvc v hPv a1
  refine ⟨a2, ?_⟩
  refine (StepFnStar.congr_let_val hval).trans ?_
  refine StepFnStar.let_val_step hv ?_
  rw [substList_if_bvar0]
  refine (StepFnStar.congr_if_cond (hcondPure.to_stepFnStar σ')).trans ?_
  exact StepFnStar.if_true_step (.refl σ' a2 v)

theorem impure_cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} {val cond : Expr} (errExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided Δ D σ a0 val = .val σ' v ∧
      evalSteps fuelCast Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) = .val σ' v := by
  obtain ⟨a2, hcast⟩ := impure_cast_elide_sound errExpr hval hv hPv hvc
  obtain ⟨f1, hf1⟩ := hval.to_evalSteps hv
  obtain ⟨f2, hf2⟩ := hcast.to_evalSteps hv
  exact ⟨f1, f2, hf1, hf2⟩

end StaticPyretVerify
