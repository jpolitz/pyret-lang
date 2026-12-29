import StaticPyretVerify.ConeSim

namespace StaticPyretVerify

open StaticPyret

theorem vcBranchArity_eq_branchArity (Δ : Adts) (adtId varIdx : Nat) :
    vcBranchArity Δ adtId varIdx = branchArity Δ adtId varIdx := rfl

theorem vcLiftRen_eq_liftRen (k : Nat) (ρ : Nat → Nat) :
    vcLiftRen k ρ = liftRen k ρ := rfl

mutual
theorem vcRenameExpr_eq_rename (Δ : Adts) (ρ : Nat → Nat) :
    (e : Expr) → vcRenameExpr Δ ρ e = rename Δ ρ e
  | .bvar _ => rfl
  | .gvar _ => rfl
  | .lit _ => rfl
  | .lam ps body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen, vcRenameExpr_eq_rename Δ _ body]
  | .recLam sig bodies _ _ => by
    simp [vcRenameExpr, rename, vcRenameBodies_eq_renameBodies Δ sig sig.length ρ bodies]
  | .letrec sig bodies body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen,
      vcRenameBodies_eq_renameBodies Δ sig sig.length ρ bodies,
      vcRenameExpr_eq_rename Δ _ body]
  | .methVal _ fnBody => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen, vcRenameExpr_eq_rename Δ _ fnBody]
  | .tyLam body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .tyApp e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .keyLam _ body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .keyApp e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .rowLam _ body => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ body]
  | .rowApp e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .fold _ e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .unfold e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .tuple _ es => by simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ es]
  | .tupleGet e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .record _ fs => by simp [vcRenameExpr, rename, vcRenameFields_eq_renameFields Δ ρ fs]
  | .recExtend base updates => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ base, vcRenameFields_eq_renameFields Δ ρ updates]
  | .instFields e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .getField e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .getFieldDirect e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .rowLit _ fs => by simp [vcRenameExpr, rename, vcRenameFields_eq_renameFields Δ ρ fs]
  | .rowLit1 col val => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ col, vcRenameExpr_eq_rename Δ ρ val]
  | .rowGet row col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ col]
  | .rowHas row col => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ col]
  | .rowColCount row => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row]
  | .rowColNameN row idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ row, vcRenameExpr_eq_rename Δ ρ idx]
  | .tableLit _ _ _ rows => by
    simp [vcRenameExpr, rename, vcRenameRows_eq_renameRows Δ ρ rows]
  | .tableEmpty1 col _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ col]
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
  | .refVal _ => rfl
  | .allocRef _ init => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ init]
  | .allocUninit _ => rfl
  | .deref e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .setRef r v => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ r, vcRenameExpr_eq_rename Δ ρ v]
  | .arrVal _ => rfl
  | .rawArrayLit _ elems => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ elems]
  | .rawArrayOf _ init count => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ init, vcRenameExpr_eq_rename Δ ρ count]
  | .rawArrayGet arr idx => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr, vcRenameExpr_eq_rename Δ ρ idx]
  | .rawArraySet arr idx val => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr,
      vcRenameExpr_eq_rename Δ ρ idx, vcRenameExpr_eq_rename Δ ρ val]
  | .rawArrayLen arr => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ arr]
  | .adtCtor _ _ _ _ args => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .cases_ adtId _ _ scrut branches elseBr => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ scrut,
      vcRenameBranches_eq_renameBranches Δ adtId ρ branches, vcRenameOpt_eq_renameOpt Δ ρ elseBr]
  | .isAdt _ e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .isVariant _ _ e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .asTag _ s e => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ s, vcRenameExpr_eq_rename Δ ρ e]
  | .app fn args => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ fn, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .primApp _ args => by simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .eqStep _ _ _ args => by
    simp [vcRenameExpr, rename, vcRenameExprs_eq_renameExprs Δ ρ args]
  | .let_ _ val body => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen,
      vcRenameExpr_eq_rename Δ ρ val, vcRenameExpr_eq_rename Δ _ body]
  | .if_ c t e => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ c,
      vcRenameExpr_eq_rename Δ ρ t, vcRenameExpr_eq_rename Δ ρ e]
  | .seq e1 e2 => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e1, vcRenameExpr_eq_rename Δ ρ e2]
  | .sub e _ => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .tryCatch b h => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ b, vcRenameExpr_eq_rename Δ ρ h]
  | .raise e => by simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ e]
  | .refineCast _ _ val cond => by
    simp [vcRenameExpr, rename, vcLiftRen_eq_liftRen,
      vcRenameExpr_eq_rename Δ ρ val, vcRenameExpr_eq_rename Δ _ cond]
  | .refineCheck _ _ val cond => by
    simp [vcRenameExpr, rename, vcRenameExpr_eq_rename Δ ρ val, vcRenameExpr_eq_rename Δ ρ cond]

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
  | (_, b) :: bs => by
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
      rcases s with ⟨_, _, _⟩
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
  | .lam _ body => by simp [rename, liftRen_id, rename_id Δ body]
  | .recLam sig bodies _ _ => by simp [rename, renameBodies_id Δ sig sig.length bodies]
  | .letrec sig bodies body => by simp [rename, liftRen_id, renameBodies_id Δ sig sig.length bodies, rename_id Δ body]
  | .methVal _ fnBody => by simp [rename, liftRen_id, rename_id Δ fnBody]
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
  | .refineCast _ _ a b => by simp [rename, liftRen_id, rename_id Δ a, rename_id Δ b]
  | .refineCheck _ _ a b => by simp [rename, rename_id Δ a, rename_id Δ b]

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
      rcases s with ⟨_, _, _⟩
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

theorem vcInstTyList_length (τs : List Ty) (d : Nat) :
    ∀ (ts : List Ty), (vcInstTyList τs d ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (vcInstTyList_length τs d rest)

theorem vcInstRecSigs_length (τs : List Ty) (d : Nat) :
    ∀ (ss : List RecSig), (vcInstRecSigs τs d ss).length = ss.length
  | [] => rfl
  | (_, _, _) :: rest => congrArg (· + 1) (vcInstRecSigs_length τs d rest)

mutual
theorem vcInstExpr_rename (τs : List Ty) (Δ : Adts) :
    ∀ (e : Expr) (d : Nat) (ρ : Nat → Nat),
      vcInstExpr τs d (rename Δ ρ e) = rename Δ ρ (vcInstExpr τs d e)
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ => rfl
  | .lam ps body => fun d ρ => by
    simp [rename, vcInstExpr, vcInstTyList_length, vcInstExpr_rename τs Δ body d (liftRen ps.length ρ)]
  | .recLam sig bodies _ _ => fun d ρ => by
    simp [rename, vcInstExpr, vcInstRecSigs_length, vcInstRecBodies_rename τs Δ bodies d sig sig.length ρ]
  | .letrec sig bodies body => fun d ρ => by
    simp [rename, vcInstExpr, vcInstRecSigs_length,
      vcInstRecBodies_rename τs Δ bodies d sig sig.length ρ,
      vcInstExpr_rename τs Δ body d (liftRen sig.length ρ)]
  | .methVal _ fnBody => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ fnBody d (liftRen 1 ρ)]
  | .tyLam body => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ body (d + 1) ρ]
  | .tyApp x _ | .keyLam _ x | .keyApp x _ | .rowLam _ x | .rowApp x _
  | .fold _ x | .unfold x | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x
  | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ x d ρ]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExprList_rename τs Δ es d ρ]
  | .record _ fs | .rowLit _ fs => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExprFields_rename τs Δ fs d ρ]
  | .recExtend base updates => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ base d ρ, vcInstExprFields_rename τs Δ updates d ρ]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ a d ρ, vcInstExpr_rename τs Δ b d ρ]
  | .let_ _ a b | .refineCast _ _ a b => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ a d ρ, vcInstExpr_rename τs Δ b d (liftRen 1 ρ)]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ a d ρ,
      vcInstExpr_rename τs Δ b d ρ, vcInstExpr_rename τs Δ c d ρ]
  | .tableLit _ _ _ rows => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExprRows_rename τs Δ rows d ρ]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ tbl d ρ, vcInstExprList_rename τs Δ args d ρ]
  | .cases_ adtId _ _ scrut brs elseBr => fun d ρ => by
    simp [rename, vcInstExpr, vcInstExpr_rename τs Δ scrut d ρ,
      vcInstExprBranches_rename τs Δ adtId brs d ρ, vcInstExprOpt_rename τs Δ elseBr d ρ]

theorem vcInstExprList_rename (τs : List Ty) (Δ : Adts) :
    ∀ (es : List Expr) (d : Nat) (ρ : Nat → Nat),
      vcInstExprList τs d (renameExprs Δ ρ es) = renameExprs Δ ρ (vcInstExprList τs d es)
  | [], _, _ => rfl
  | x :: xs, d, ρ => by
    simp [renameExprs, vcInstExprList, vcInstExpr_rename τs Δ x d ρ, vcInstExprList_rename τs Δ xs d ρ]

theorem vcInstExprFields_rename (τs : List Ty) (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (d : Nat) (ρ : Nat → Nat),
      vcInstExprFields τs d (renameFields Δ ρ fs) = renameFields Δ ρ (vcInstExprFields τs d fs)
  | [], _, _ => rfl
  | (_, x) :: xs, d, ρ => by
    simp [renameFields, vcInstExprFields, vcInstExpr_rename τs Δ x d ρ, vcInstExprFields_rename τs Δ xs d ρ]

theorem vcInstExprRows_rename (τs : List Ty) (Δ : Adts) :
    ∀ (rs : List (List Expr)) (d : Nat) (ρ : Nat → Nat),
      vcInstExprRows τs d (renameRows Δ ρ rs) = renameRows Δ ρ (vcInstExprRows τs d rs)
  | [], _, _ => rfl
  | r :: rs, d, ρ => by
    simp [renameRows, vcInstExprRows, vcInstExprList_rename τs Δ r d ρ, vcInstExprRows_rename τs Δ rs d ρ]

theorem vcInstExprBranches_rename (τs : List Ty) (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (d : Nat) (ρ : Nat → Nat),
      vcInstExprBranches τs d (renameBranches Δ adtId ρ bs) =
      renameBranches Δ adtId ρ (vcInstExprBranches τs d bs)
  | [], _, _ => rfl
  | (vi, b) :: bs, d, ρ => by
    simp [renameBranches, vcInstExprBranches,
      vcInstExpr_rename τs Δ b d (liftRen (branchArity Δ adtId vi) ρ),
      vcInstExprBranches_rename τs Δ adtId bs d ρ]

theorem vcInstExprOpt_rename (τs : List Ty) (Δ : Adts) :
    ∀ (opt : Option Expr) (d : Nat) (ρ : Nat → Nat),
      vcInstExprOpt τs d (renameOpt Δ ρ opt) = renameOpt Δ ρ (vcInstExprOpt τs d opt)
  | none, _, _ => rfl
  | some e, d, ρ => by simp [renameOpt, vcInstExprOpt, vcInstExpr_rename τs Δ e d ρ]

theorem vcInstRecBodies_rename (τs : List Ty) (Δ : Adts) :
    ∀ (bs : List Expr) (d : Nat) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat),
      vcInstRecBodies τs d sig (renameBodies Δ sig nRec ρ bs) =
      renameBodies Δ (vcInstRecSigs τs d sig) nRec ρ (vcInstRecBodies τs d sig bs)
  | [], _, _, _, _ => rfl
  | b :: bs, d, [], nRec, ρ => by
    have ih := vcInstRecBodies_rename τs Δ bs d [] nRec ρ
    dsimp only [vcInstRecSigs] at ih
    simp [vcInstRecSigs, vcInstRecBodies, renameBodies, vcInstExpr_rename τs Δ b d (liftRen nRec ρ), ih]
  | b :: bs, d, (pbs, ps, _) :: ss, nRec, ρ => by
    simp [vcInstRecSigs, vcInstRecSig, vcInstRecBodies, renameBodies, vcInstTyList_length,
      vcInstExpr_rename τs Δ b (d + (countPolyBinders pbs).1) (liftRen (ps.length + nRec) ρ),
      vcInstRecBodies_rename τs Δ bs d ss nRec ρ]
end

private theorem liftN_comp_liftRen (Δ : Adts) (k : Nat) (σ : Nat → Expr) (ρ : Nat → Nat) :
    (fun i => liftN Δ k σ (liftRen k ρ i)) = liftN Δ k (fun i => σ (ρ i)) := by
  funext i
  unfold liftN liftRen
  by_cases hi : i < k
  · simp [hi]
  · have hnk : ¬ (k + ρ (i - k) < k) := by omega
    have hsub : k + ρ (i - k) - k = ρ (i - k) := by omega
    simp [hi, hnk, hsub]

private theorem shiftEnvByBinders_comp_ren (pbs : List PolyBinder) (σ : Nat → Expr) (ρ : Nat → Nat) :
    (fun i => shiftEnvByBinders pbs σ (ρ i)) = shiftEnvByBinders pbs (fun i => σ (ρ i)) := by
  induction pbs generalizing σ with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> exact ih _

mutual
theorem subst_rename (Δ : Adts) :
    ∀ (e : Expr) (σ : Nat → Expr) (ρ : Nat → Nat),
      subst Δ σ (rename Δ ρ e) = subst Δ (fun i => σ (ρ i)) e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ => rfl
  | .lam ps body => fun σ ρ => by
    simp [rename, subst, subst_rename Δ body (liftN Δ ps.length σ) (liftRen ps.length ρ), liftN_comp_liftRen]
  | .methVal _ fnBody => fun σ ρ => by
    simp [rename, subst, subst_rename Δ fnBody (liftN Δ 1 σ) (liftRen 1 ρ), liftN_comp_liftRen]
  | .tyLam body => fun σ ρ => by
    simp [rename, subst, subst_rename Δ body (shiftAllSubstEnv 1 0 0 σ) ρ]
    rfl
  | .keyLam _ body => fun σ ρ => by
    simp [rename, subst, subst_rename Δ body (shiftAllSubstEnv 0 1 0 σ) ρ]
    rfl
  | .rowLam _ body => fun σ ρ => by
    simp [rename, subst, subst_rename Δ body (shiftAllSubstEnv 0 0 1 σ) ρ]
    rfl
  | .recLam sig bodies _ _ => fun σ ρ => by
    simp [rename, subst, substBodies_renameBodies Δ bodies sig sig.length σ ρ]
  | .letrec sig bodies body => fun σ ρ => by
    simp [rename, subst, substBodies_renameBodies Δ bodies sig sig.length σ ρ,
      subst_rename Δ body (liftN Δ sig.length σ) (liftRen sig.length ρ), liftN_comp_liftRen]
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun σ ρ => by
    simp [rename, subst, subst_rename Δ x σ ρ]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun σ ρ => by
    simp [rename, subst, substExprs_renameExprs Δ es σ ρ]
  | .record _ fs | .rowLit _ fs => fun σ ρ => by
    simp [rename, subst, substFields_renameFields Δ fs σ ρ]
  | .recExtend base updates => fun σ ρ => by
    simp [rename, subst, subst_rename Δ base σ ρ, substFields_renameFields Δ updates σ ρ]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun σ ρ => by
    simp [rename, subst, subst_rename Δ a σ ρ, subst_rename Δ b σ ρ]
  | .let_ _ a b | .refineCast _ _ a b => fun σ ρ => by
    simp [rename, subst, subst_rename Δ a σ ρ, subst_rename Δ b (liftN Δ 1 σ) (liftRen 1 ρ), liftN_comp_liftRen]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun σ ρ => by
    simp [rename, subst, subst_rename Δ a σ ρ, subst_rename Δ b σ ρ, subst_rename Δ c σ ρ]
  | .tableLit _ _ _ rows => fun σ ρ => by
    simp [rename, subst, substRows_renameRows Δ rows σ ρ]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun σ ρ => by
    simp [rename, subst, subst_rename Δ tbl σ ρ, substExprs_renameExprs Δ args σ ρ]
  | .cases_ adtId _ _ scrut brs elseBr => fun σ ρ => by
    simp [rename, subst, subst_rename Δ scrut σ ρ,
      substBranches_renameBranches Δ adtId brs σ ρ, substOpt_renameOpt Δ elseBr σ ρ]

theorem substExprs_renameExprs (Δ : Adts) :
    ∀ (es : List Expr) (σ : Nat → Expr) (ρ : Nat → Nat),
      substExprs Δ σ (renameExprs Δ ρ es) = substExprs Δ (fun i => σ (ρ i)) es
  | [], _, _ => rfl
  | x :: xs, σ, ρ => by
    simp [renameExprs, substExprs, subst_rename Δ x σ ρ, substExprs_renameExprs Δ xs σ ρ]

theorem substFields_renameFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (σ : Nat → Expr) (ρ : Nat → Nat),
      substFields Δ σ (renameFields Δ ρ fs) = substFields Δ (fun i => σ (ρ i)) fs
  | [], _, _ => rfl
  | (_, x) :: xs, σ, ρ => by
    simp [renameFields, substFields, subst_rename Δ x σ ρ, substFields_renameFields Δ xs σ ρ]

theorem substRows_renameRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (σ : Nat → Expr) (ρ : Nat → Nat),
      substRows Δ σ (renameRows Δ ρ rs) = substRows Δ (fun i => σ (ρ i)) rs
  | [], _, _ => rfl
  | r :: rs, σ, ρ => by
    simp [renameRows, substRows, substExprs_renameExprs Δ r σ ρ, substRows_renameRows Δ rs σ ρ]

theorem substBranches_renameBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (σ : Nat → Expr) (ρ : Nat → Nat),
      substBranches Δ adtId σ (renameBranches Δ adtId ρ bs) =
      substBranches Δ adtId (fun i => σ (ρ i)) bs
  | [], _, _ => rfl
  | (vi, b) :: bs, σ, ρ => by
    simp [renameBranches, substBranches,
      subst_rename Δ b (liftN Δ (branchArity Δ adtId vi) σ) (liftRen (branchArity Δ adtId vi) ρ),
      liftN_comp_liftRen, substBranches_renameBranches Δ adtId bs σ ρ]

theorem substOpt_renameOpt (Δ : Adts) :
    ∀ (opt : Option Expr) (σ : Nat → Expr) (ρ : Nat → Nat),
      substOpt Δ σ (renameOpt Δ ρ opt) = substOpt Δ (fun i => σ (ρ i)) opt
  | none, _, _ => rfl
  | some e, σ, ρ => by simp [renameOpt, substOpt, subst_rename Δ e σ ρ]

theorem substBodies_renameBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (σ : Nat → Expr) (ρ : Nat → Nat),
      substBodies Δ sig nRec σ (renameBodies Δ sig nRec ρ bs) =
      substBodies Δ sig nRec (fun i => σ (ρ i)) bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], nRec, σ, ρ => by
    simp [renameBodies, substBodies,
      subst_rename Δ b (liftN Δ nRec σ) (liftRen nRec ρ), liftN_comp_liftRen,
      substBodies_renameBodies Δ bs [] nRec σ ρ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, σ, ρ => by
    simp [renameBodies, substBodies,
      subst_rename Δ b (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ)) (liftRen (ps.length + nRec) ρ),
      liftN_comp_liftRen, shiftEnvByBinders_comp_ren,
      substBodies_renameBodies Δ bs ss nRec σ ρ]
end

private theorem liftN_bvar (Δ : Adts) (k : Nat) : liftN Δ k Expr.bvar = Expr.bvar := by
  funext i
  unfold liftN
  by_cases hi : i < k
  · simp [hi]
  · simp only [hi, ↓reduceIte, rename]
    exact congrArg Expr.bvar (by omega)

private theorem shiftAllSubstEnv_bvar (dt dk dr : Nat) :
    shiftAllSubstEnv dt dk dr Expr.bvar = Expr.bvar := by
  funext i; rfl

private theorem shiftEnvByBinders_bvar :
    ∀ (pbs : List PolyBinder), shiftEnvByBinders pbs Expr.bvar = Expr.bvar
  | [] => rfl
  | .ty :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_bvar]; exact shiftEnvByBinders_bvar bs
  | .key _ :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_bvar]; exact shiftEnvByBinders_bvar bs
  | .row _ :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_bvar]; exact shiftEnvByBinders_bvar bs

mutual
theorem subst_bvar_id (Δ : Adts) : ∀ (e : Expr), subst Δ Expr.bvar e = e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .lam _ body => by simp [subst, liftN_bvar, subst_bvar_id Δ body]
  | .methVal _ fnBody => by simp [subst, liftN_bvar, subst_bvar_id Δ fnBody]
  | .tyLam body => by simp [subst, shiftAllSubstEnv_bvar, subst_bvar_id Δ body]
  | .keyLam _ body => by simp [subst, shiftAllSubstEnv_bvar, subst_bvar_id Δ body]
  | .rowLam _ body => by simp [subst, shiftAllSubstEnv_bvar, subst_bvar_id Δ body]
  | .recLam sig bodies _ _ => by simp [subst, substBodies_bvar_id Δ bodies sig sig.length]
  | .letrec sig bodies body => by
    simp [subst, substBodies_bvar_id Δ bodies sig sig.length, liftN_bvar, subst_bvar_id Δ body]
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => by simp [subst, subst_bvar_id Δ x]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => by simp [subst, substExprs_bvar_id Δ es]
  | .record _ fs | .rowLit _ fs => by simp [subst, substFields_bvar_id Δ fs]
  | .recExtend base updates => by simp [subst, subst_bvar_id Δ base, substFields_bvar_id Δ updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => by simp [subst, subst_bvar_id Δ a, subst_bvar_id Δ b]
  | .let_ _ a b | .refineCast _ _ a b => by simp [subst, liftN_bvar, subst_bvar_id Δ a, subst_bvar_id Δ b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => by
    simp [subst, subst_bvar_id Δ a, subst_bvar_id Δ b, subst_bvar_id Δ c]
  | .tableLit _ _ _ rows => by simp [subst, substRows_bvar_id Δ rows]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [subst, subst_bvar_id Δ tbl, substExprs_bvar_id Δ args]
  | .cases_ adtId _ _ scrut brs elseBr => by
    simp [subst, subst_bvar_id Δ scrut, substBranches_bvar_id Δ adtId brs, substOpt_bvar_id Δ elseBr]

theorem substExprs_bvar_id (Δ : Adts) : ∀ (es : List Expr), substExprs Δ Expr.bvar es = es
  | [] => rfl
  | x :: xs => by simp [substExprs, subst_bvar_id Δ x, substExprs_bvar_id Δ xs]

theorem substFields_bvar_id (Δ : Adts) : ∀ (fs : List (PString × Expr)), substFields Δ Expr.bvar fs = fs
  | [] => rfl
  | (_, x) :: xs => by simp [substFields, subst_bvar_id Δ x, substFields_bvar_id Δ xs]

theorem substRows_bvar_id (Δ : Adts) : ∀ (rs : List (List Expr)), substRows Δ Expr.bvar rs = rs
  | [] => rfl
  | r :: rs => by simp [substRows, substExprs_bvar_id Δ r, substRows_bvar_id Δ rs]

theorem substBranches_bvar_id (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)), substBranches Δ adtId Expr.bvar bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp [substBranches, liftN_bvar, subst_bvar_id Δ b, substBranches_bvar_id Δ adtId bs]

theorem substOpt_bvar_id (Δ : Adts) : ∀ (opt : Option Expr), substOpt Δ Expr.bvar opt = opt
  | none => rfl
  | some e => by simp [substOpt, subst_bvar_id Δ e]

theorem substBodies_bvar_id (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat), substBodies Δ sig nRec Expr.bvar bs = bs
  | [], _, _ => rfl
  | b :: bs, [], nRec => by simp [substBodies, liftN_bvar, subst_bvar_id Δ b, substBodies_bvar_id Δ bs [] nRec]
  | b :: bs, (pbs, _, _) :: ss, nRec => by
    simp [substBodies, shiftEnvByBinders_bvar, liftN_bvar, subst_bvar_id Δ b, substBodies_bvar_id Δ bs ss nRec]
end

private theorem liftRen_comp (k : Nat) (ρ1 ρ2 : Nat → Nat) :
    (fun i => liftRen k ρ1 (liftRen k ρ2 i)) = liftRen k (fun i => ρ1 (ρ2 i)) := by
  funext i
  unfold liftRen
  by_cases hi : i < k
  · simp [hi]
  · have hnk : ¬ (k + ρ2 (i - k) < k) := by omega
    have hsub : k + ρ2 (i - k) - k = ρ2 (i - k) := by omega
    simp [hi, hnk, hsub]

mutual
private theorem rename_comp (Δ : Adts) :
    ∀ (e : Expr) (ρ1 ρ2 : Nat → Nat),
      rename Δ ρ1 (rename Δ ρ2 e) = rename Δ (fun i => ρ1 (ρ2 i)) e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ => rfl
  | .lam ps body => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ body (liftRen ps.length ρ1) (liftRen ps.length ρ2), liftRen_comp]
  | .methVal _ fnBody => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ fnBody (liftRen 1 ρ1) (liftRen 1 ρ2), liftRen_comp]
  | .recLam sig bodies _ _ => fun ρ1 ρ2 => by
    simp [rename, renameBodies_comp Δ bodies sig sig.length ρ1 ρ2]
  | .letrec sig bodies body => fun ρ1 ρ2 => by
    simp [rename, renameBodies_comp Δ bodies sig sig.length ρ1 ρ2,
      rename_comp Δ body (liftRen sig.length ρ1) (liftRen sig.length ρ2), liftRen_comp]
  | .tyLam x | .keyLam _ x | .rowLam _ x | .tyApp x _ | .keyApp x _ | .rowApp x _
  | .fold _ x | .unfold x | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x
  | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ x ρ1 ρ2]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun ρ1 ρ2 => by
    simp [rename, renameExprs_comp Δ es ρ1 ρ2]
  | .record _ fs | .rowLit _ fs => fun ρ1 ρ2 => by
    simp [rename, renameFields_comp Δ fs ρ1 ρ2]
  | .recExtend base updates => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ base ρ1 ρ2, renameFields_comp Δ updates ρ1 ρ2]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ a ρ1 ρ2, rename_comp Δ b ρ1 ρ2]
  | .let_ _ a b | .refineCast _ _ a b => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ a ρ1 ρ2, rename_comp Δ b (liftRen 1 ρ1) (liftRen 1 ρ2), liftRen_comp]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ a ρ1 ρ2, rename_comp Δ b ρ1 ρ2, rename_comp Δ c ρ1 ρ2]
  | .tableLit _ _ _ rows => fun ρ1 ρ2 => by
    simp [rename, renameRows_comp Δ rows ρ1 ρ2]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ tbl ρ1 ρ2, renameExprs_comp Δ args ρ1 ρ2]
  | .cases_ adtId _ _ scrut brs elseBr => fun ρ1 ρ2 => by
    simp [rename, rename_comp Δ scrut ρ1 ρ2,
      renameBranches_comp Δ adtId brs ρ1 ρ2, renameOpt_comp Δ elseBr ρ1 ρ2]

private theorem renameExprs_comp (Δ : Adts) :
    ∀ (es : List Expr) (ρ1 ρ2 : Nat → Nat),
      renameExprs Δ ρ1 (renameExprs Δ ρ2 es) = renameExprs Δ (fun i => ρ1 (ρ2 i)) es
  | [], _, _ => rfl
  | x :: xs, ρ1, ρ2 => by simp [renameExprs, rename_comp Δ x ρ1 ρ2, renameExprs_comp Δ xs ρ1 ρ2]

private theorem renameFields_comp (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ1 ρ2 : Nat → Nat),
      renameFields Δ ρ1 (renameFields Δ ρ2 fs) = renameFields Δ (fun i => ρ1 (ρ2 i)) fs
  | [], _, _ => rfl
  | (_, x) :: xs, ρ1, ρ2 => by simp [renameFields, rename_comp Δ x ρ1 ρ2, renameFields_comp Δ xs ρ1 ρ2]

private theorem renameRows_comp (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ1 ρ2 : Nat → Nat),
      renameRows Δ ρ1 (renameRows Δ ρ2 rs) = renameRows Δ (fun i => ρ1 (ρ2 i)) rs
  | [], _, _ => rfl
  | r :: rs, ρ1, ρ2 => by simp [renameRows, renameExprs_comp Δ r ρ1 ρ2, renameRows_comp Δ rs ρ1 ρ2]

private theorem renameBranches_comp (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (ρ1 ρ2 : Nat → Nat),
      renameBranches Δ adtId ρ1 (renameBranches Δ adtId ρ2 bs) =
      renameBranches Δ adtId (fun i => ρ1 (ρ2 i)) bs
  | [], _, _ => rfl
  | (vi, b) :: bs, ρ1, ρ2 => by
    simp [renameBranches,
      rename_comp Δ b (liftRen (branchArity Δ adtId vi) ρ1) (liftRen (branchArity Δ adtId vi) ρ2),
      liftRen_comp, renameBranches_comp Δ adtId bs ρ1 ρ2]

private theorem renameOpt_comp (Δ : Adts) :
    ∀ (opt : Option Expr) (ρ1 ρ2 : Nat → Nat),
      renameOpt Δ ρ1 (renameOpt Δ ρ2 opt) = renameOpt Δ (fun i => ρ1 (ρ2 i)) opt
  | none, _, _ => rfl
  | some e, ρ1, ρ2 => by simp [renameOpt, rename_comp Δ e ρ1 ρ2]

private theorem renameBodies_comp (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (ρ1 ρ2 : Nat → Nat),
      renameBodies Δ sig nRec ρ1 (renameBodies Δ sig nRec ρ2 bs) =
      renameBodies Δ sig nRec (fun i => ρ1 (ρ2 i)) bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], nRec, ρ1, ρ2 => by
    simp [renameBodies, rename_comp Δ b (liftRen nRec ρ1) (liftRen nRec ρ2),
      liftRen_comp, renameBodies_comp Δ bs [] nRec ρ1 ρ2]
  | b :: bs, (_, ps, _) :: ss, nRec, ρ1, ρ2 => by
    simp [renameBodies, rename_comp Δ b (liftRen (ps.length + nRec) ρ1) (liftRen (ps.length + nRec) ρ2),
      liftRen_comp, renameBodies_comp Δ bs ss nRec ρ1 ρ2]
end

private theorem renameAllList_length_local (ρT ρK ρR : Nat → Nat) :
    ∀ (ts : List Ty), (renameAllList ρT ρK ρR ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (renameAllList_length_local ρT ρK ρR rest)

private theorem renameAllSig_length_local (ρT ρK ρR : Nat → Nat) :
    ∀ (ss : List RecSig), (renameAllSig ρT ρK ρR ss).length = ss.length
  | [] => rfl
  | (pbs, _, _) :: rest => by
    rcases h : liftAllRenBinders ρT ρK ρR pbs with ⟨_, _, _⟩
    simp [renameAllSig, h, renameAllSig_length_local ρT ρK ρR rest]

mutual
private theorem rename_renameAllExpr (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      rename Δ ρ (renameAllExpr ρT ρK ρR e) = renameAllExpr ρT ρK ρR (rename Δ ρ e)
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ _ _ => rfl
  | .lam ps body => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameAllList_length_local,
      rename_renameAllExpr Δ body (liftRen ps.length ρ) ρT ρK ρR]
  | .methVal _ fnBody => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ fnBody (liftRen 1 ρ) ρT ρK ρR]
  | .recLam sig bodies _ _ => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameAllSig_length_local,
      renameBodies_renameAllBodies Δ bodies sig sig.length ρ ρT ρK ρR]
  | .letrec sig bodies body => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameAllSig_length_local,
      renameBodies_renameAllBodies Δ bodies sig sig.length ρ ρT ρK ρR,
      rename_renameAllExpr Δ body (liftRen sig.length ρ) ρT ρK ρR]
  | .tyLam body => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ body ρ (liftTyRen 1 ρT) ρK ρR]
  | .keyLam _ body => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ body ρ ρT (liftTyRen 1 ρK) ρR]
  | .rowLam _ body => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ body ρ ρT ρK (liftTyRen 1 ρR)]
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ x ρ ρT ρK ρR]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameExprs_renameAllExprList Δ es ρ ρT ρK ρR]
  | .record _ fs | .rowLit _ fs => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameFields_renameAllExprFields Δ fs ρ ρT ρK ρR]
  | .recExtend base updates => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ base ρ ρT ρK ρR,
      renameFields_renameAllExprFields Δ updates ρ ρT ρK ρR]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ a ρ ρT ρK ρR,
      rename_renameAllExpr Δ b ρ ρT ρK ρR]
  | .let_ _ a b | .refineCast _ _ a b => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ a ρ ρT ρK ρR,
      rename_renameAllExpr Δ b (liftRen 1 ρ) ρT ρK ρR]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ a ρ ρT ρK ρR,
      rename_renameAllExpr Δ b ρ ρT ρK ρR, rename_renameAllExpr Δ c ρ ρT ρK ρR]
  | .tableLit _ _ _ rows => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, renameRows_renameAllExprRows Δ rows ρ ρT ρK ρR]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ tbl ρ ρT ρK ρR,
      renameExprs_renameAllExprList Δ args ρ ρT ρK ρR]
  | .cases_ adtId _ _ scrut brs elseBr => fun ρ ρT ρK ρR => by
    simp [rename, renameAllExpr, rename_renameAllExpr Δ scrut ρ ρT ρK ρR,
      renameBranches_renameAllExprBranches Δ adtId brs ρ ρT ρK ρR,
      renameOpt_renameAllExprOpt Δ elseBr ρ ρT ρK ρR]

private theorem renameExprs_renameAllExprList (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameExprs Δ ρ (renameAllExprList ρT ρK ρR es) = renameAllExprList ρT ρK ρR (renameExprs Δ ρ es)
  | [], _, _, _, _ => rfl
  | x :: xs, ρ, ρT, ρK, ρR => by
    simp [renameExprs, renameAllExprList, rename_renameAllExpr Δ x ρ ρT ρK ρR,
      renameExprs_renameAllExprList Δ xs ρ ρT ρK ρR]

private theorem renameFields_renameAllExprFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameFields Δ ρ (renameAllExprFields ρT ρK ρR fs) = renameAllExprFields ρT ρK ρR (renameFields Δ ρ fs)
  | [], _, _, _, _ => rfl
  | (_, x) :: xs, ρ, ρT, ρK, ρR => by
    simp [renameFields, renameAllExprFields, rename_renameAllExpr Δ x ρ ρT ρK ρR,
      renameFields_renameAllExprFields Δ xs ρ ρT ρK ρR]

private theorem renameRows_renameAllExprRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameRows Δ ρ (renameAllExprRows ρT ρK ρR rs) = renameAllExprRows ρT ρK ρR (renameRows Δ ρ rs)
  | [], _, _, _, _ => rfl
  | r :: rs, ρ, ρT, ρK, ρR => by
    simp [renameRows, renameAllExprRows, renameExprs_renameAllExprList Δ r ρ ρT ρK ρR,
      renameRows_renameAllExprRows Δ rs ρ ρT ρK ρR]

private theorem renameBranches_renameAllExprBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameBranches Δ adtId ρ (renameAllExprBranches ρT ρK ρR bs) =
      renameAllExprBranches ρT ρK ρR (renameBranches Δ adtId ρ bs)
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, ρ, ρT, ρK, ρR => by
    simp [renameBranches, renameAllExprBranches,
      rename_renameAllExpr Δ b (liftRen (branchArity Δ adtId vi) ρ) ρT ρK ρR,
      renameBranches_renameAllExprBranches Δ adtId bs ρ ρT ρK ρR]

private theorem renameOpt_renameAllExprOpt (Δ : Adts) :
    ∀ (opt : Option Expr) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameOpt Δ ρ (renameAllExprOpt ρT ρK ρR opt) = renameAllExprOpt ρT ρK ρR (renameOpt Δ ρ opt)
  | none, _, _, _, _ => rfl
  | some e, ρ, ρT, ρK, ρR => by simp [renameOpt, renameAllExprOpt, rename_renameAllExpr Δ e ρ ρT ρK ρR]

private theorem renameBodies_renameAllBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (ρT ρK ρR : Nat → Nat),
      renameBodies Δ (renameAllSig ρT ρK ρR sig) nRec ρ (renameAllBodies sig ρT ρK ρR bs) =
      renameAllBodies sig ρT ρK ρR (renameBodies Δ sig nRec ρ bs)
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, ρ, ρT, ρK, ρR => by
    have ih := renameBodies_renameAllBodies Δ bs [] nRec ρ ρT ρK ρR
    dsimp only [renameAllSig] at ih
    simp [renameAllSig, renameAllBodies, renameBodies,
      rename_renameAllExpr Δ b (liftRen nRec ρ) ρT ρK ρR, ih]
  | b :: bs, (pbs, ps, _) :: ss, nRec, ρ, ρT, ρK, ρR => by
    rcases h : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [renameAllSig, renameAllBodies, renameBodies, h, renameAllList_length_local,
      rename_renameAllExpr Δ b (liftRen (ps.length + nRec) ρ) ρT' ρK' ρR',
      renameBodies_renameAllBodies Δ bs ss nRec ρ ρT ρK ρR]
end

private theorem rename_liftN (Δ : Adts) (k : Nat) (ρ : Nat → Nat) (σ : Nat → Expr) :
    (fun i => rename Δ (liftRen k ρ) (liftN Δ k σ i)) = liftN Δ k (fun i => rename Δ ρ (σ i)) := by
  funext i
  unfold liftN
  by_cases hi : i < k
  · simp [hi, rename, liftRen]
  · simp only [hi, ↓reduceIte]
    rw [rename_comp, rename_comp]
    congr 1
    funext j
    unfold liftRen
    have hnk : ¬ (j + k < k) := by omega
    have hsub : j + k - k = j := by omega
    simp only [hnk, ↓reduceIte, hsub]
    omega

private theorem rename_shiftAllSubstEnv (Δ : Adts) (dt dk dr : Nat) (ρ : Nat → Nat) (σ : Nat → Expr) :
    (fun i => rename Δ ρ (shiftAllSubstEnv dt dk dr σ i)) =
      shiftAllSubstEnv dt dk dr (fun i => rename Δ ρ (σ i)) := by
  funext i
  unfold shiftAllSubstEnv shiftAllExpr
  exact rename_renameAllExpr Δ (σ i) ρ _ _ _

private theorem rename_shiftEnvByBinders (Δ : Adts) (pbs : List PolyBinder) (ρ : Nat → Nat) (σ : Nat → Expr) :
    (fun i => rename Δ ρ (shiftEnvByBinders pbs σ i)) =
      shiftEnvByBinders pbs (fun i => rename Δ ρ (σ i)) := by
  induction pbs generalizing σ with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> (dsimp only [shiftEnvByBinders]; rw [← rename_shiftAllSubstEnv]; exact ih _)

mutual
private theorem rename_subst (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat) (σ : Nat → Expr),
      rename Δ ρ (subst Δ σ e) = subst Δ (fun i => rename Δ ρ (σ i)) e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ => rfl
  | .lam ps body => fun ρ σ => by
    simp [subst, rename, rename_subst Δ body (liftRen ps.length ρ) (liftN Δ ps.length σ), rename_liftN]
  | .methVal _ fnBody => fun ρ σ => by
    simp [subst, rename, rename_subst Δ fnBody (liftRen 1 ρ) (liftN Δ 1 σ), rename_liftN]
  | .tyLam body => fun ρ σ => by
    simp [subst, rename, rename_subst Δ body ρ (shiftAllSubstEnv 1 0 0 σ), rename_shiftAllSubstEnv]
  | .keyLam _ body => fun ρ σ => by
    simp [subst, rename, rename_subst Δ body ρ (shiftAllSubstEnv 0 1 0 σ), rename_shiftAllSubstEnv]
  | .rowLam _ body => fun ρ σ => by
    simp [subst, rename, rename_subst Δ body ρ (shiftAllSubstEnv 0 0 1 σ), rename_shiftAllSubstEnv]
  | .recLam sig bodies _ _ => fun ρ σ => by
    simp [subst, rename, renameBodies_substBodies Δ bodies sig sig.length ρ σ]
  | .letrec sig bodies body => fun ρ σ => by
    simp [subst, rename, renameBodies_substBodies Δ bodies sig sig.length ρ σ,
      rename_subst Δ body (liftRen sig.length ρ) (liftN Δ sig.length σ), rename_liftN]
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun ρ σ => by
    simp [subst, rename, rename_subst Δ x ρ σ]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun ρ σ => by
    simp [subst, rename, renameExprs_substExprs Δ es ρ σ]
  | .record _ fs | .rowLit _ fs => fun ρ σ => by
    simp [subst, rename, renameFields_substFields Δ fs ρ σ]
  | .recExtend base updates => fun ρ σ => by
    simp [subst, rename, rename_subst Δ base ρ σ, renameFields_substFields Δ updates ρ σ]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun ρ σ => by
    simp [subst, rename, rename_subst Δ a ρ σ, rename_subst Δ b ρ σ]
  | .let_ _ a b | .refineCast _ _ a b => fun ρ σ => by
    simp [subst, rename, rename_subst Δ a ρ σ, rename_subst Δ b (liftRen 1 ρ) (liftN Δ 1 σ), rename_liftN]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun ρ σ => by
    simp [subst, rename, rename_subst Δ a ρ σ, rename_subst Δ b ρ σ, rename_subst Δ c ρ σ]
  | .tableLit _ _ _ rows => fun ρ σ => by
    simp [subst, rename, renameRows_substRows Δ rows ρ σ]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun ρ σ => by
    simp [subst, rename, rename_subst Δ tbl ρ σ, renameExprs_substExprs Δ args ρ σ]
  | .cases_ adtId _ _ scrut brs elseBr => fun ρ σ => by
    simp [subst, rename, rename_subst Δ scrut ρ σ,
      renameBranches_substBranches Δ adtId brs ρ σ, renameOpt_substOpt Δ elseBr ρ σ]

private theorem renameExprs_substExprs (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameExprs Δ ρ (substExprs Δ σ es) = substExprs Δ (fun i => rename Δ ρ (σ i)) es
  | [], _, _ => rfl
  | x :: xs, ρ, σ => by simp [substExprs, renameExprs, rename_subst Δ x ρ σ, renameExprs_substExprs Δ xs ρ σ]

private theorem renameFields_substFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameFields Δ ρ (substFields Δ σ fs) = substFields Δ (fun i => rename Δ ρ (σ i)) fs
  | [], _, _ => rfl
  | (_, x) :: xs, ρ, σ => by simp [substFields, renameFields, rename_subst Δ x ρ σ, renameFields_substFields Δ xs ρ σ]

private theorem renameRows_substRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameRows Δ ρ (substRows Δ σ rs) = substRows Δ (fun i => rename Δ ρ (σ i)) rs
  | [], _, _ => rfl
  | r :: rs, ρ, σ => by simp [substRows, renameRows, renameExprs_substExprs Δ r ρ σ, renameRows_substRows Δ rs ρ σ]

private theorem renameBranches_substBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameBranches Δ adtId ρ (substBranches Δ adtId σ bs) =
      substBranches Δ adtId (fun i => rename Δ ρ (σ i)) bs
  | [], _, _ => rfl
  | (vi, b) :: bs, ρ, σ => by
    simp [substBranches, renameBranches,
      rename_subst Δ b (liftRen (branchArity Δ adtId vi) ρ) (liftN Δ (branchArity Δ adtId vi) σ),
      rename_liftN, renameBranches_substBranches Δ adtId bs ρ σ]

private theorem renameOpt_substOpt (Δ : Adts) :
    ∀ (opt : Option Expr) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameOpt Δ ρ (substOpt Δ σ opt) = substOpt Δ (fun i => rename Δ ρ (σ i)) opt
  | none, _, _ => rfl
  | some e, ρ, σ => by simp [substOpt, renameOpt, rename_subst Δ e ρ σ]

private theorem renameBodies_substBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (σ : Nat → Expr),
      renameBodies Δ sig nRec ρ (substBodies Δ sig nRec σ bs) =
      substBodies Δ sig nRec (fun i => rename Δ ρ (σ i)) bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], nRec, ρ, σ => by
    simp [substBodies, renameBodies,
      rename_subst Δ b (liftRen nRec ρ) (liftN Δ nRec σ), rename_liftN,
      renameBodies_substBodies Δ bs [] nRec ρ σ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, ρ, σ => by
    simp [substBodies, renameBodies,
      rename_subst Δ b (liftRen (ps.length + nRec) ρ) (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ)),
      rename_liftN, rename_shiftEnvByBinders,
      renameBodies_substBodies Δ bs ss nRec ρ σ]
end

def TyClosedSubst (σ : Nat → Expr) : Prop :=
  ∀ i dt dk dr, shiftAllExpr dt dk dr (σ i) = σ i

private theorem tyClosedSubst_liftN (Δ : Adts) (k : Nat) {σ : Nat → Expr}
    (h : TyClosedSubst σ) : TyClosedSubst (liftN Δ k σ) := by
  intro i dt dk dr
  unfold liftN
  by_cases hi : i < k
  · simp [hi, shiftAllExpr, renameAllExpr]
  · simp only [hi, ↓reduceIte]
    unfold shiftAllExpr
    rw [← rename_renameAllExpr]
    exact congrArg (rename Δ (fun j => j + k)) (h (i - k) dt dk dr)

private theorem shiftAllSubstEnv_of_tyClosed {σ : Nat → Expr}
    (h : TyClosedSubst σ) (dt dk dr : Nat) :
    shiftAllSubstEnv dt dk dr σ = σ := by
  funext i
  exact h i dt dk dr

private theorem shiftEnvByBinders_of_tyClosed {σ : Nat → Expr}
    (h : TyClosedSubst σ) :
    ∀ (pbs : List PolyBinder), shiftEnvByBinders pbs σ = σ
  | [] => rfl
  | .ty :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_of_tyClosed h]; exact shiftEnvByBinders_of_tyClosed h bs
  | .key _ :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_of_tyClosed h]; exact shiftEnvByBinders_of_tyClosed h bs
  | .row _ :: bs => by rw [shiftEnvByBinders, shiftAllSubstEnv_of_tyClosed h]; exact shiftEnvByBinders_of_tyClosed h bs

private theorem subst_liftN_comp (Δ : Adts) (k : Nat) (τ σ : Nat → Expr) :
    (fun i => subst Δ (liftN Δ k τ) (liftN Δ k σ i)) =
      liftN Δ k (fun i => subst Δ τ (σ i)) := by
  funext i
  unfold liftN
  by_cases hi : i < k
  · simp [hi, subst]
  · simp only [hi, ↓reduceIte]
    rw [subst_rename, rename_subst]
    congr 1
    funext j
    have hnk : ¬ (j + k < k) := by omega
    have hsub : j + k - k = j := by omega
    simp [hnk, hsub]

mutual
private theorem subst_comp_tyClosed (Δ : Adts) :
    ∀ (e : Expr) (τ σ : Nat → Expr),
      TyClosedSubst τ →
      TyClosedSubst σ →
      TyClosedSubst (fun i => subst Δ τ (σ i)) →
      subst Δ τ (subst Δ σ e) = subst Δ (fun i => subst Δ τ (σ i)) e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ _ _ _ => rfl
  | .lam ps body => fun τ σ hτ hσ hτσ => by
    have hc := subst_comp_tyClosed Δ body (liftN Δ ps.length τ) (liftN Δ ps.length σ)
      (tyClosedSubst_liftN Δ ps.length hτ) (tyClosedSubst_liftN Δ ps.length hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ ps.length hτσ)
    simp [subst, hc, subst_liftN_comp]
  | .methVal _ fnBody => fun τ σ hτ hσ hτσ => by
    have hc := subst_comp_tyClosed Δ fnBody (liftN Δ 1 τ) (liftN Δ 1 σ)
      (tyClosedSubst_liftN Δ 1 hτ) (tyClosedSubst_liftN Δ 1 hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ 1 hτσ)
    simp [subst, hc, subst_liftN_comp]
  | .tyLam body => fun τ σ hτ hσ hτσ => by
    simp [subst, shiftAllSubstEnv_of_tyClosed hτ, shiftAllSubstEnv_of_tyClosed hσ,
      shiftAllSubstEnv_of_tyClosed hτσ, subst_comp_tyClosed Δ body τ σ hτ hσ hτσ]
  | .keyLam _ body => fun τ σ hτ hσ hτσ => by
    simp [subst, shiftAllSubstEnv_of_tyClosed hτ, shiftAllSubstEnv_of_tyClosed hσ,
      shiftAllSubstEnv_of_tyClosed hτσ, subst_comp_tyClosed Δ body τ σ hτ hσ hτσ]
  | .rowLam _ body => fun τ σ hτ hσ hτσ => by
    simp [subst, shiftAllSubstEnv_of_tyClosed hτ, shiftAllSubstEnv_of_tyClosed hσ,
      shiftAllSubstEnv_of_tyClosed hτσ, subst_comp_tyClosed Δ body τ σ hτ hσ hτσ]
  | .recLam sig bodies _ _ => fun τ σ hτ hσ hτσ => by
    simp [subst, substBodies_comp_tyClosed Δ bodies sig sig.length τ σ hτ hσ hτσ]
  | .letrec sig bodies body => fun τ σ hτ hσ hτσ => by
    have hc := subst_comp_tyClosed Δ body (liftN Δ sig.length τ) (liftN Δ sig.length σ)
      (tyClosedSubst_liftN Δ sig.length hτ) (tyClosedSubst_liftN Δ sig.length hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ sig.length hτσ)
    simp [subst, substBodies_comp_tyClosed Δ bodies sig sig.length τ σ hτ hσ hτσ, hc, subst_liftN_comp]
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ x τ σ hτ hσ hτσ]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun τ σ hτ hσ hτσ => by
    simp [subst, substExprs_comp_tyClosed Δ es τ σ hτ hσ hτσ]
  | .record _ fs | .rowLit _ fs => fun τ σ hτ hσ hτσ => by
    simp [subst, substFields_comp_tyClosed Δ fs τ σ hτ hσ hτσ]
  | .recExtend base updates => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ base τ σ hτ hσ hτσ, substFields_comp_tyClosed Δ updates τ σ hτ hσ hτσ]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ a τ σ hτ hσ hτσ, subst_comp_tyClosed Δ b τ σ hτ hσ hτσ]
  | .let_ _ a b | .refineCast _ _ a b => fun τ σ hτ hσ hτσ => by
    have hc := subst_comp_tyClosed Δ b (liftN Δ 1 τ) (liftN Δ 1 σ)
      (tyClosedSubst_liftN Δ 1 hτ) (tyClosedSubst_liftN Δ 1 hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ 1 hτσ)
    simp [subst, subst_comp_tyClosed Δ a τ σ hτ hσ hτσ, hc, subst_liftN_comp]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ a τ σ hτ hσ hτσ,
      subst_comp_tyClosed Δ b τ σ hτ hσ hτσ, subst_comp_tyClosed Δ c τ σ hτ hσ hτσ]
  | .tableLit _ _ _ rows => fun τ σ hτ hσ hτσ => by
    simp [subst, substRows_comp_tyClosed Δ rows τ σ hτ hσ hτσ]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ tbl τ σ hτ hσ hτσ, substExprs_comp_tyClosed Δ args τ σ hτ hσ hτσ]
  | .cases_ adtId _ _ scrut brs elseBr => fun τ σ hτ hσ hτσ => by
    simp [subst, subst_comp_tyClosed Δ scrut τ σ hτ hσ hτσ,
      substBranches_comp_tyClosed Δ adtId brs τ σ hτ hσ hτσ,
      substOpt_comp_tyClosed Δ elseBr τ σ hτ hσ hτσ]

private theorem substExprs_comp_tyClosed (Δ : Adts) :
    ∀ (es : List Expr) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substExprs Δ τ (substExprs Δ σ es) = substExprs Δ (fun i => subst Δ τ (σ i)) es
  | [], _, _, _, _, _ => rfl
  | x :: xs, τ, σ, hτ, hσ, hτσ => by
    simp [substExprs, subst_comp_tyClosed Δ x τ σ hτ hσ hτσ, substExprs_comp_tyClosed Δ xs τ σ hτ hσ hτσ]

private theorem substFields_comp_tyClosed (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substFields Δ τ (substFields Δ σ fs) = substFields Δ (fun i => subst Δ τ (σ i)) fs
  | [], _, _, _, _, _ => rfl
  | (_, x) :: xs, τ, σ, hτ, hσ, hτσ => by
    simp [substFields, subst_comp_tyClosed Δ x τ σ hτ hσ hτσ, substFields_comp_tyClosed Δ xs τ σ hτ hσ hτσ]

private theorem substRows_comp_tyClosed (Δ : Adts) :
    ∀ (rs : List (List Expr)) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substRows Δ τ (substRows Δ σ rs) = substRows Δ (fun i => subst Δ τ (σ i)) rs
  | [], _, _, _, _, _ => rfl
  | r :: rs, τ, σ, hτ, hσ, hτσ => by
    simp [substRows, substExprs_comp_tyClosed Δ r τ σ hτ hσ hτσ, substRows_comp_tyClosed Δ rs τ σ hτ hσ hτσ]

private theorem substBranches_comp_tyClosed (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substBranches Δ adtId τ (substBranches Δ adtId σ bs) =
      substBranches Δ adtId (fun i => subst Δ τ (σ i)) bs
  | [], _, _, _, _, _ => rfl
  | (vi, b) :: bs, τ, σ, hτ, hσ, hτσ => by
    let ar := branchArity Δ adtId vi
    have hc := subst_comp_tyClosed Δ b (liftN Δ ar τ) (liftN Δ ar σ)
      (tyClosedSubst_liftN Δ ar hτ) (tyClosedSubst_liftN Δ ar hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ ar hτσ)
    simp [substBranches, ar, hc, subst_liftN_comp, substBranches_comp_tyClosed Δ adtId bs τ σ hτ hσ hτσ]

private theorem substOpt_comp_tyClosed (Δ : Adts) :
    ∀ (opt : Option Expr) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substOpt Δ τ (substOpt Δ σ opt) = substOpt Δ (fun i => subst Δ τ (σ i)) opt
  | none, _, _, _, _, _ => rfl
  | some e, τ, σ, hτ, hσ, hτσ => by simp [substOpt, subst_comp_tyClosed Δ e τ σ hτ hσ hτσ]

private theorem substBodies_comp_tyClosed (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (τ σ : Nat → Expr),
      TyClosedSubst τ → TyClosedSubst σ → TyClosedSubst (fun i => subst Δ τ (σ i)) →
      substBodies Δ sig nRec τ (substBodies Δ sig nRec σ bs) =
      substBodies Δ sig nRec (fun i => subst Δ τ (σ i)) bs
  | [], _, _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, τ, σ, hτ, hσ, hτσ => by
    have hc := subst_comp_tyClosed Δ b (liftN Δ nRec τ) (liftN Δ nRec σ)
      (tyClosedSubst_liftN Δ nRec hτ) (tyClosedSubst_liftN Δ nRec hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ nRec hτσ)
    simp [substBodies, hc, subst_liftN_comp, substBodies_comp_tyClosed Δ bs [] nRec τ σ hτ hσ hτσ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, τ, σ, hτ, hσ, hτσ => by
    rw [substBodies, substBodies, substBodies,
        shiftEnvByBinders_of_tyClosed hτ, shiftEnvByBinders_of_tyClosed hσ,
        shiftEnvByBinders_of_tyClosed hτσ]
    have hc := subst_comp_tyClosed Δ b (liftN Δ (ps.length + nRec) τ) (liftN Δ (ps.length + nRec) σ)
      (tyClosedSubst_liftN Δ (ps.length + nRec) hτ) (tyClosedSubst_liftN Δ (ps.length + nRec) hσ)
      (by rw [subst_liftN_comp]; exact tyClosedSubst_liftN Δ (ps.length + nRec) hτσ)
    rw [hc, subst_liftN_comp, substBodies_comp_tyClosed Δ bs ss nRec τ σ hτ hσ hτσ]
end

theorem tyClosedSubst_substEnv {vs : List Expr}
    (hvs : ∀ v ∈ vs, ∀ dt dk dr, shiftAllExpr dt dk dr v = v) :
    TyClosedSubst (substEnv vs) := by
  intro i dt dk dr
  unfold substEnv
  by_cases hi : i < vs.length
  · simp only [hi, ↓reduceDIte]
    exact hvs vs[i] (List.getElem_mem hi) dt dk dr
  · simp [hi, shiftAllExpr, renameAllExpr]

theorem substEnv_cons_succ (w : Expr) (vs : List Expr) (j : Nat) :
    substEnv (w :: vs) (j + 1) = substEnv vs j := by
  unfold substEnv
  by_cases hj : j < vs.length
  · have hj1 : j + 1 < (w :: vs).length := by simp; omega
    simp only [hj, hj1, ↓reduceDIte, List.getElem_cons_succ]
  · have hj1 : ¬ (j + 1 < (w :: vs).length) := by simp; omega
    have hsub : (j + 1) - (w :: vs).length = j - vs.length := by simp
    simp only [hj, hj1, ↓reduceDIte, hsub]

theorem substList_singleton_liftN_substEnv (Δ : Adts) {w : Expr} {vs : List Expr}
    (hw : ∀ dt dk dr, shiftAllExpr dt dk dr w = w)
    (hvs : ∀ v ∈ vs, ∀ dt dk dr, shiftAllExpr dt dk dr v = v)
    (e : Expr) :
    substList Δ [w] (subst Δ (liftN Δ 1 (substEnv vs)) e) =
      substList Δ (w :: vs) e := by
  have hPointwise : (fun i => subst Δ (substEnv [w]) (liftN Δ 1 (substEnv vs) i)) =
      substEnv (w :: vs) := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
      rw [substEnv_cons_succ]
      unfold liftN
      have hnj : ¬ (j + 1 < 1) := by omega
      have hsub : j + 1 - 1 = j := by omega
      simp only [hnj, ↓reduceIte, hsub]
      rw [subst_rename]
      have hBvar : (fun m => substEnv [w] (m + 1)) = Expr.bvar := by
        funext m
        unfold substEnv
        have hnm : ¬ (m + 1 < [w].length) := by simp
        have hms : (m + 1) - [w].length = m := by simp
        simp only [hnm, ↓reduceDIte, hms]
      rw [hBvar, subst_bvar_id]
  unfold substList
  have hτ : TyClosedSubst (substEnv [w]) :=
    tyClosedSubst_substEnv (fun u hu => by simp at hu; subst hu; exact hw)
  have hσ : TyClosedSubst (liftN Δ 1 (substEnv vs)) :=
    tyClosedSubst_liftN Δ 1 (tyClosedSubst_substEnv hvs)
  have hτσ : TyClosedSubst (fun i => subst Δ (substEnv [w]) (liftN Δ 1 (substEnv vs) i)) := by
    rw [hPointwise]
    exact tyClosedSubst_substEnv (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hm
      · exact hw
      · exact hvs u hm)
  rw [subst_comp_tyClosed Δ e _ _ hτ hσ hτσ, hPointwise]

mutual
theorem collectFreeBvars_vcInstExpr (Δ : Adts) (τs : List Ty) :
    ∀ (e : Expr) (d cutoff : Nat) (acc : List Nat),
      collectFreeBvars Δ cutoff (vcInstExpr τs d e) acc = collectFreeBvars Δ cutoff e acc
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ _ => rfl
  | .lam ps body => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars, vcInstTyList_length,
      collectFreeBvars_vcInstExpr Δ τs body d (cutoff + ps.length) acc]
  | .recLam sig bodies _ _ => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars, vcInstRecSigs_length,
      collectFreeBvarsBodies_vcInstRecBodies Δ τs bodies d cutoff sig sig.length acc]
  | .letrec sig bodies body => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars, vcInstRecSigs_length,
      collectFreeBvarsBodies_vcInstRecBodies Δ τs bodies d cutoff sig sig.length acc,
      collectFreeBvars_vcInstExpr Δ τs body d (cutoff + sig.length)]
  | .methVal _ fnBody => fun d cutoff acc =>
    collectFreeBvars_vcInstExpr Δ τs fnBody d (cutoff + 1) acc
  | .tyLam body => fun d cutoff acc =>
    collectFreeBvars_vcInstExpr Δ τs body (d + 1) cutoff acc
  | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => fun d cutoff acc =>
    collectFreeBvars_vcInstExpr Δ τs x d cutoff acc
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun d cutoff acc =>
    collectFreeBvarsList_vcInstExprList Δ τs es d cutoff acc
  | .record _ fs | .rowLit _ fs => fun d cutoff acc =>
    collectFreeBvarsFields_vcInstExprFields Δ τs fs d cutoff acc
  | .recExtend base updates => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars,
      collectFreeBvars_vcInstExpr Δ τs base d cutoff acc,
      collectFreeBvarsFields_vcInstExprFields Δ τs updates d cutoff]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars,
      collectFreeBvars_vcInstExpr Δ τs a d cutoff acc,
      collectFreeBvars_vcInstExpr Δ τs b d cutoff]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars,
      collectFreeBvars_vcInstExpr Δ τs a d cutoff acc,
      collectFreeBvars_vcInstExpr Δ τs b d cutoff,
      collectFreeBvars_vcInstExpr Δ τs c d cutoff]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars,
      collectFreeBvars_vcInstExpr Δ τs tbl d cutoff acc,
      collectFreeBvarsList_vcInstExprList Δ τs args d cutoff]
  | .tableLit _ _ _ rows => fun d cutoff acc =>
    collectFreeBvarsRows_vcInstExprRows Δ τs rows d cutoff acc
  | .cases_ adtId _ _ scrut branches elseBr => fun d cutoff acc => by
    cases elseBr with
    | none =>
      simp [vcInstExpr, vcInstExprOpt, collectFreeBvars,
        collectFreeBvars_vcInstExpr Δ τs scrut d cutoff acc,
        collectFreeBvarsBranches_vcInstExprBranches Δ τs adtId branches d cutoff]
    | some eb =>
      simp [vcInstExpr, vcInstExprOpt, collectFreeBvars,
        collectFreeBvars_vcInstExpr Δ τs scrut d cutoff acc,
        collectFreeBvarsBranches_vcInstExprBranches Δ τs adtId branches d cutoff,
        collectFreeBvars_vcInstExpr Δ τs eb d cutoff]
  | .let_ _ val body | .refineCast _ _ val body => fun d cutoff acc => by
    simp [vcInstExpr, collectFreeBvars,
      collectFreeBvars_vcInstExpr Δ τs val d cutoff acc,
      collectFreeBvars_vcInstExpr Δ τs body d (cutoff + 1)]

theorem collectFreeBvarsList_vcInstExprList (Δ : Adts) (τs : List Ty) :
    ∀ (es : List Expr) (d cutoff : Nat) (acc : List Nat),
      collectFreeBvarsList Δ cutoff (vcInstExprList τs d es) acc = collectFreeBvarsList Δ cutoff es acc
  | [], _, _, _ => rfl
  | x :: xs, d, cutoff, acc => by
    simp [vcInstExprList, collectFreeBvarsList,
      collectFreeBvars_vcInstExpr Δ τs x d cutoff acc,
      collectFreeBvarsList_vcInstExprList Δ τs xs d cutoff]

theorem collectFreeBvarsFields_vcInstExprFields (Δ : Adts) (τs : List Ty) :
    ∀ (fs : List (PString × Expr)) (d cutoff : Nat) (acc : List Nat),
      collectFreeBvarsFields Δ cutoff (vcInstExprFields τs d fs) acc = collectFreeBvarsFields Δ cutoff fs acc
  | [], _, _, _ => rfl
  | (_, x) :: xs, d, cutoff, acc => by
    simp [vcInstExprFields, collectFreeBvarsFields,
      collectFreeBvars_vcInstExpr Δ τs x d cutoff acc,
      collectFreeBvarsFields_vcInstExprFields Δ τs xs d cutoff]

theorem collectFreeBvarsRows_vcInstExprRows (Δ : Adts) (τs : List Ty) :
    ∀ (rs : List (List Expr)) (d cutoff : Nat) (acc : List Nat),
      collectFreeBvarsRows Δ cutoff (vcInstExprRows τs d rs) acc = collectFreeBvarsRows Δ cutoff rs acc
  | [], _, _, _ => rfl
  | r :: rs, d, cutoff, acc => by
    simp [vcInstExprRows, collectFreeBvarsRows,
      collectFreeBvarsList_vcInstExprList Δ τs r d cutoff acc,
      collectFreeBvarsRows_vcInstExprRows Δ τs rs d cutoff]

theorem collectFreeBvarsBranches_vcInstExprBranches (Δ : Adts) (τs : List Ty) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (d cutoff : Nat) (acc : List Nat),
      collectFreeBvarsBranches Δ cutoff adtId (vcInstExprBranches τs d bs) acc =
      collectFreeBvarsBranches Δ cutoff adtId bs acc
  | [], _, _, _ => rfl
  | (vi, b) :: rest, d, cutoff, acc => by
    simp [vcInstExprBranches, collectFreeBvarsBranches,
      collectFreeBvars_vcInstExpr Δ τs b d (cutoff + vcBranchArity Δ adtId vi) acc,
      collectFreeBvarsBranches_vcInstExprBranches Δ τs adtId rest d cutoff]

theorem collectFreeBvarsBodies_vcInstRecBodies (Δ : Adts) (τs : List Ty) :
    ∀ (bs : List Expr) (d cutoff : Nat) (sig : List RecSig) (nRec : Nat) (acc : List Nat),
      collectFreeBvarsBodies Δ cutoff (vcInstRecSigs τs d sig) nRec (vcInstRecBodies τs d sig bs) acc =
      collectFreeBvarsBodies Δ cutoff sig nRec bs acc
  | [], _, _, _, _, _ => rfl
  | b :: bs, d, cutoff, [], nRec, acc => by
    have ih := collectFreeBvarsBodies_vcInstRecBodies Δ τs bs d cutoff [] nRec
    dsimp only [vcInstRecSigs] at ih
    simp [vcInstRecSigs, vcInstRecBodies, collectFreeBvarsBodies,
      collectFreeBvars_vcInstExpr Δ τs b d (cutoff + nRec) acc, ih]
  | b :: bs, d, cutoff, (pbs, ps, _) :: ss, nRec, acc => by
    simp [vcInstRecSigs, vcInstRecSig, vcInstRecBodies, collectFreeBvarsBodies, vcInstTyList_length,
      collectFreeBvars_vcInstExpr Δ τs b (d + (countPolyBinders pbs).1) (cutoff + ps.length + nRec) acc,
      collectFreeBvarsBodies_vcInstRecBodies Δ τs bs d cutoff ss nRec]
end

private theorem mem_of_list_contains_nat {x : Nat} :
    ∀ {xs : List Nat}, xs.contains x = true → x ∈ xs
  | [], h => by cases h
  | y :: ys, h => by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_list_contains_nat hrest)

mutual
private theorem mem_collectFreeBvars_acc (Δ : Adts) {x : Nat} :
    ∀ (e : Expr) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvars Δ cutoff e acc
  | .bvar i => fun cutoff acc hx => by
    unfold collectFreeBvars
    by_cases hge : i ≥ cutoff
    · simp only [hge, ↓reduceIte]
      by_cases hc : acc.contains (i - cutoff) = true
      · simp only [hc, ↓reduceIte]; exact hx
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ hx
    · simp only [hge, ↓reduceIte]; exact hx
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ hx => hx
  | .lam ps body => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ body (cutoff + ps.length) acc hx
  | .recLam sig bodies _ _ => fun cutoff acc hx =>
    mem_collectFreeBvarsBodies_acc Δ bodies cutoff sig sig.length acc hx
  | .letrec sig bodies body => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ body (cutoff + sig.length) _
      (mem_collectFreeBvarsBodies_acc Δ bodies cutoff sig sig.length acc hx)
  | .methVal _ fnBody => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ fnBody (cutoff + 1) acc hx
  | .tyLam u | .keyLam _ u | .rowLam _ u | .fold _ u | .unfold u
  | .tyApp u _ | .keyApp u _ | .rowApp u _ | .tupleGet u _ | .instFields u _
  | .getField u _ | .getFieldDirect u _ | .rowColCount u | .tableEmpty1 u _
  | .tableEmptyFromRow u | .tableLen u | .tableColCount u | .tableEmpty u
  | .allocRef _ u | .deref u | .rawArrayLen u | .isAdt _ u | .isVariant _ _ u
  | .sub u _ | .raise u => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ u cutoff acc hx
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun cutoff acc hx =>
    mem_collectFreeBvarsList_acc Δ es cutoff acc hx
  | .record _ fs | .rowLit _ fs => fun cutoff acc hx =>
    mem_collectFreeBvarsFields_acc Δ fs cutoff acc hx
  | .recExtend base updates => fun cutoff acc hx =>
    mem_collectFreeBvarsFields_acc Δ updates cutoff _ (mem_collectFreeBvars_acc Δ base cutoff acc hx)
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ b cutoff _ (mem_collectFreeBvars_acc Δ a cutoff acc hx)
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ c cutoff _
      (mem_collectFreeBvars_acc Δ b cutoff _ (mem_collectFreeBvars_acc Δ a cutoff acc hx))
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun cutoff acc hx =>
    mem_collectFreeBvarsList_acc Δ args cutoff _ (mem_collectFreeBvars_acc Δ tbl cutoff acc hx)
  | .tableLit _ _ _ rows => fun cutoff acc hx =>
    mem_collectFreeBvarsRows_acc Δ rows cutoff acc hx
  | .cases_ adtId _ _ scrut branches elseBr => fun cutoff acc hx => by
    have h1 := mem_collectFreeBvars_acc Δ scrut cutoff acc hx
    have h2 := mem_collectFreeBvarsBranches_acc Δ branches cutoff adtId _ h1
    cases elseBr with
    | none => exact h2
    | some eb => exact mem_collectFreeBvars_acc Δ eb cutoff _ h2
  | .let_ _ val body | .refineCast _ _ val body => fun cutoff acc hx =>
    mem_collectFreeBvars_acc Δ body (cutoff + 1) _ (mem_collectFreeBvars_acc Δ val cutoff acc hx)

private theorem mem_collectFreeBvarsList_acc (Δ : Adts) {x : Nat} :
    ∀ (es : List Expr) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvarsList Δ cutoff es acc
  | [], _, _, hx => hx
  | u :: us, cutoff, acc, hx =>
    mem_collectFreeBvarsList_acc Δ us cutoff _ (mem_collectFreeBvars_acc Δ u cutoff acc hx)

private theorem mem_collectFreeBvarsFields_acc (Δ : Adts) {x : Nat} :
    ∀ (fs : List (PString × Expr)) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvarsFields Δ cutoff fs acc
  | [], _, _, hx => hx
  | (_, u) :: us, cutoff, acc, hx =>
    mem_collectFreeBvarsFields_acc Δ us cutoff _ (mem_collectFreeBvars_acc Δ u cutoff acc hx)

private theorem mem_collectFreeBvarsRows_acc (Δ : Adts) {x : Nat} :
    ∀ (rs : List (List Expr)) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvarsRows Δ cutoff rs acc
  | [], _, _, hx => hx
  | r :: rs, cutoff, acc, hx =>
    mem_collectFreeBvarsRows_acc Δ rs cutoff _ (mem_collectFreeBvarsList_acc Δ r cutoff acc hx)

private theorem mem_collectFreeBvarsBranches_acc (Δ : Adts) {x : Nat} :
    ∀ (bs : List (Nat × Expr)) (cutoff adtId : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvarsBranches Δ cutoff adtId bs acc
  | [], _, _, _, hx => hx
  | (vi, b) :: rest, cutoff, adtId, acc, hx =>
    mem_collectFreeBvarsBranches_acc Δ rest cutoff adtId _
      (mem_collectFreeBvars_acc Δ b (cutoff + vcBranchArity Δ adtId vi) acc hx)

private theorem mem_collectFreeBvarsBodies_acc (Δ : Adts) {x : Nat} :
    ∀ (bs : List Expr) (cutoff : Nat) (sig : List RecSig) (nRec : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectFreeBvarsBodies Δ cutoff sig nRec bs acc
  | [], _, _, _, _, hx => hx
  | b :: bs, cutoff, [], nRec, acc, hx =>
    mem_collectFreeBvarsBodies_acc Δ bs cutoff [] nRec _
      (mem_collectFreeBvars_acc Δ b (cutoff + nRec) acc hx)
  | b :: bs, cutoff, (_, ps, _) :: ss, nRec, acc, hx =>
    mem_collectFreeBvarsBodies_acc Δ bs cutoff ss nRec _
      (mem_collectFreeBvars_acc Δ b (cutoff + ps.length + nRec) acc hx)
end

private theorem bvar_mem_collectFreeBvars (Δ : Adts) (cutoff i : Nat) (acc : List Nat)
    (hi : cutoff ≤ i) :
    (i - cutoff) ∈ collectFreeBvars Δ cutoff (.bvar i) acc := by
  unfold collectFreeBvars
  have hge : i ≥ cutoff := hi
  simp only [hge, ↓reduceIte]
  by_cases hc : acc.contains (i - cutoff) = true
  · simp only [hc, ↓reduceIte]; exact mem_of_list_contains_nat hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self

def EnvAgreeOn (P : Nat → Prop) (cutoff : Nat) (σ1 σ2 : Nat → Expr) : Prop :=
  (∀ i, i < cutoff → σ1 i = σ2 i) ∧
  (∀ i, cutoff ≤ i → P (i - cutoff) → σ1 i = σ2 i)

private theorem envAgreeOn_liftN (Δ : Adts) {P : Nat → Prop} {cutoff : Nat} (k : Nat)
    {σ1 σ2 : Nat → Expr} (h : EnvAgreeOn P cutoff σ1 σ2) :
    EnvAgreeOn P (cutoff + k) (liftN Δ k σ1) (liftN Δ k σ2) := by
  refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
  · unfold liftN
    by_cases hik : i < k
    · simp [hik]
    · simp only [hik, ↓reduceIte]
      exact congrArg (rename Δ (fun j => j + k)) (h.1 (i - k) (by omega))
  · unfold liftN
    have hik : ¬ (i < k) := by omega
    simp only [hik, ↓reduceIte]
    have hsub : (i - k) - cutoff = i - (cutoff + k) := by omega
    exact congrArg (rename Δ (fun j => j + k)) (h.2 (i - k) (by omega) (hsub ▸ hP))

private theorem envAgreeOn_shiftAll {P : Nat → Prop} {cutoff : Nat} (dt dk dr : Nat)
    {σ1 σ2 : Nat → Expr} (h : EnvAgreeOn P cutoff σ1 σ2) :
    EnvAgreeOn P cutoff (shiftAllSubstEnv dt dk dr σ1) (shiftAllSubstEnv dt dk dr σ2) :=
  ⟨fun i hi => congrArg (shiftAllExpr dt dk dr) (h.1 i hi),
   fun i hi hP => congrArg (shiftAllExpr dt dk dr) (h.2 i hi hP)⟩

private theorem envAgreeOn_shiftBinders {P : Nat → Prop} {cutoff : Nat}
    (pbs : List PolyBinder) {σ1 σ2 : Nat → Expr} (h : EnvAgreeOn P cutoff σ1 σ2) :
    EnvAgreeOn P cutoff (shiftEnvByBinders pbs σ1) (shiftEnvByBinders pbs σ2) := by
  induction pbs generalizing σ1 σ2 with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | ty => exact ih (envAgreeOn_shiftAll 1 0 0 h)
    | key _ => exact ih (envAgreeOn_shiftAll 0 1 0 h)
    | row _ => exact ih (envAgreeOn_shiftAll 0 0 1 h)

mutual
theorem subst_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (e : Expr) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvars Δ cutoff e acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      subst Δ σ1 e = subst Δ σ2 e
  | .bvar i => fun cutoff acc σ1 σ2 hB hEnv => by
    dsimp only [subst]
    by_cases hlt : i < cutoff
    · exact hEnv.1 i hlt
    · have hge : cutoff ≤ i := by omega
      exact hEnv.2 i hge (hB (i - cutoff) (bvar_mem_collectFreeBvars Δ cutoff i acc hge))
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => fun _ _ _ _ _ _ => rfl
  | .lam ps body => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P body (cutoff + ps.length) acc
      (liftN Δ ps.length σ1) (liftN Δ ps.length σ2) hB (envAgreeOn_liftN Δ ps.length hEnv)]
  | .methVal _ fnBody => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P fnBody (cutoff + 1) acc
      (liftN Δ 1 σ1) (liftN Δ 1 σ2) hB (envAgreeOn_liftN Δ 1 hEnv)]
  | .tyLam body => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P body cutoff acc
      (shiftAllSubstEnv 1 0 0 σ1) (shiftAllSubstEnv 1 0 0 σ2) hB (envAgreeOn_shiftAll 1 0 0 hEnv)]
  | .keyLam _ body => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P body cutoff acc
      (shiftAllSubstEnv 0 1 0 σ1) (shiftAllSubstEnv 0 1 0 σ2) hB (envAgreeOn_shiftAll 0 1 0 hEnv)]
  | .rowLam _ body => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P body cutoff acc
      (shiftAllSubstEnv 0 0 1 σ1) (shiftAllSubstEnv 0 0 1 σ2) hB (envAgreeOn_shiftAll 0 0 1 hEnv)]
  | .recLam sig bodies _ _ => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, substBodies_congr_of_collectFreeBvars Δ P bodies cutoff sig sig.length acc σ1 σ2 hB hEnv]
  | .letrec sig bodies body => fun cutoff acc σ1 σ2 hB hEnv => by
    have hBs : ∀ b ∈ collectFreeBvarsBodies Δ cutoff sig sig.length bodies acc, P b :=
      fun b hb => hB b (mem_collectFreeBvars_acc Δ body (cutoff + sig.length) _ hb)
    simp [subst,
      substBodies_congr_of_collectFreeBvars Δ P bodies cutoff sig sig.length acc σ1 σ2 hBs hEnv,
      subst_congr_of_collectFreeBvars Δ P body (cutoff + sig.length) _
        (liftN Δ sig.length σ1) (liftN Δ sig.length σ2) hB (envAgreeOn_liftN Δ sig.length hEnv)]
  | .fold _ x | .unfold x | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, subst_congr_of_collectFreeBvars Δ P x cutoff acc σ1 σ2 hB hEnv]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, substExprs_congr_of_collectFreeBvars Δ P es cutoff acc σ1 σ2 hB hEnv]
  | .record _ fs | .rowLit _ fs => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, substFields_congr_of_collectFreeBvars Δ P fs cutoff acc σ1 σ2 hB hEnv]
  | .recExtend base updates => fun cutoff acc σ1 σ2 hB hEnv => by
    have hBase : ∀ b ∈ collectFreeBvars Δ cutoff base acc, P b :=
      fun b hb => hB b (mem_collectFreeBvarsFields_acc Δ updates cutoff _ hb)
    simp [subst,
      subst_congr_of_collectFreeBvars Δ P base cutoff acc σ1 σ2 hBase hEnv,
      substFields_congr_of_collectFreeBvars Δ P updates cutoff _ σ1 σ2 hB hEnv]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => fun cutoff acc σ1 σ2 hB hEnv => by
    have hA : ∀ x ∈ collectFreeBvars Δ cutoff a acc, P x :=
      fun x hx => hB x (mem_collectFreeBvars_acc Δ b cutoff _ hx)
    simp [subst,
      subst_congr_of_collectFreeBvars Δ P a cutoff acc σ1 σ2 hA hEnv,
      subst_congr_of_collectFreeBvars Δ P b cutoff _ σ1 σ2 hB hEnv]
  | .let_ _ val body | .refineCast _ _ val body => fun cutoff acc σ1 σ2 hB hEnv => by
    have hVal : ∀ x ∈ collectFreeBvars Δ cutoff val acc, P x :=
      fun x hx => hB x (mem_collectFreeBvars_acc Δ body (cutoff + 1) _ hx)
    simp [subst,
      subst_congr_of_collectFreeBvars Δ P val cutoff acc σ1 σ2 hVal hEnv,
      subst_congr_of_collectFreeBvars Δ P body (cutoff + 1) _
        (liftN Δ 1 σ1) (liftN Δ 1 σ2) hB (envAgreeOn_liftN Δ 1 hEnv)]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun cutoff acc σ1 σ2 hB hEnv => by
    have hAB : ∀ x ∈ collectFreeBvars Δ cutoff b (collectFreeBvars Δ cutoff a acc), P x :=
      fun x hx => hB x (mem_collectFreeBvars_acc Δ c cutoff _ hx)
    have hA : ∀ x ∈ collectFreeBvars Δ cutoff a acc, P x :=
      fun x hx => hAB x (mem_collectFreeBvars_acc Δ b cutoff _ hx)
    simp [subst,
      subst_congr_of_collectFreeBvars Δ P a cutoff acc σ1 σ2 hA hEnv,
      subst_congr_of_collectFreeBvars Δ P b cutoff _ σ1 σ2 hAB hEnv,
      subst_congr_of_collectFreeBvars Δ P c cutoff _ σ1 σ2 hB hEnv]
  | .tableLit _ _ _ rows => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [subst, substRows_congr_of_collectFreeBvars Δ P rows cutoff acc σ1 σ2 hB hEnv]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun cutoff acc σ1 σ2 hB hEnv => by
    have hTbl : ∀ x ∈ collectFreeBvars Δ cutoff tbl acc, P x :=
      fun x hx => hB x (mem_collectFreeBvarsList_acc Δ args cutoff _ hx)
    simp [subst,
      subst_congr_of_collectFreeBvars Δ P tbl cutoff acc σ1 σ2 hTbl hEnv,
      substExprs_congr_of_collectFreeBvars Δ P args cutoff _ σ1 σ2 hB hEnv]
  | .cases_ adtId _ _ scrut branches elseBr => fun cutoff acc σ1 σ2 hB hEnv => by
    cases elseBr with
    | none =>
      have hScrut : ∀ x ∈ collectFreeBvars Δ cutoff scrut acc, P x :=
        fun x hx => hB x (mem_collectFreeBvarsBranches_acc Δ branches cutoff adtId _ hx)
      simp [subst, substOpt,
        subst_congr_of_collectFreeBvars Δ P scrut cutoff acc σ1 σ2 hScrut hEnv,
        substBranches_congr_of_collectFreeBvars Δ P adtId branches cutoff _ σ1 σ2 hB hEnv]
    | some eb =>
      have hBr : ∀ x ∈ collectFreeBvarsBranches Δ cutoff adtId branches (collectFreeBvars Δ cutoff scrut acc), P x :=
        fun x hx => hB x (mem_collectFreeBvars_acc Δ eb cutoff _ hx)
      have hScrut : ∀ x ∈ collectFreeBvars Δ cutoff scrut acc, P x :=
        fun x hx => hBr x (mem_collectFreeBvarsBranches_acc Δ branches cutoff adtId _ hx)
      simp [subst, substOpt,
        subst_congr_of_collectFreeBvars Δ P scrut cutoff acc σ1 σ2 hScrut hEnv,
        substBranches_congr_of_collectFreeBvars Δ P adtId branches cutoff _ σ1 σ2 hBr hEnv,
        subst_congr_of_collectFreeBvars Δ P eb cutoff _ σ1 σ2 hB hEnv]

theorem substExprs_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (es : List Expr) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvarsList Δ cutoff es acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      substExprs Δ σ1 es = substExprs Δ σ2 es
  | [], _, _, _, _, _, _ => rfl
  | x :: xs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hX : ∀ b ∈ collectFreeBvars Δ cutoff x acc, P b :=
      fun b hb => hB b (mem_collectFreeBvarsList_acc Δ xs cutoff _ hb)
    simp [substExprs,
      subst_congr_of_collectFreeBvars Δ P x cutoff acc σ1 σ2 hX hEnv,
      substExprs_congr_of_collectFreeBvars Δ P xs cutoff _ σ1 σ2 hB hEnv]

theorem substFields_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (fs : List (PString × Expr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvarsFields Δ cutoff fs acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      substFields Δ σ1 fs = substFields Δ σ2 fs
  | [], _, _, _, _, _, _ => rfl
  | (_, x) :: xs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hX : ∀ b ∈ collectFreeBvars Δ cutoff x acc, P b :=
      fun b hb => hB b (mem_collectFreeBvarsFields_acc Δ xs cutoff _ hb)
    simp [substFields,
      subst_congr_of_collectFreeBvars Δ P x cutoff acc σ1 σ2 hX hEnv,
      substFields_congr_of_collectFreeBvars Δ P xs cutoff _ σ1 σ2 hB hEnv]

theorem substRows_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (rs : List (List Expr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvarsRows Δ cutoff rs acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      substRows Δ σ1 rs = substRows Δ σ2 rs
  | [], _, _, _, _, _, _ => rfl
  | r :: rs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hR : ∀ b ∈ collectFreeBvarsList Δ cutoff r acc, P b :=
      fun b hb => hB b (mem_collectFreeBvarsRows_acc Δ rs cutoff _ hb)
    simp [substRows,
      substExprs_congr_of_collectFreeBvars Δ P r cutoff acc σ1 σ2 hR hEnv,
      substRows_congr_of_collectFreeBvars Δ P rs cutoff _ σ1 σ2 hB hEnv]

theorem substBranches_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvarsBranches Δ cutoff adtId bs acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      substBranches Δ adtId σ1 bs = substBranches Δ adtId σ2 bs
  | [], _, _, _, _, _, _ => rfl
  | (vi, b) :: rest, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectFreeBvars Δ (cutoff + vcBranchArity Δ adtId vi) b acc, P x :=
      fun x hx => hB x (mem_collectFreeBvarsBranches_acc Δ rest cutoff adtId _ hx)
    rw [vcBranchArity_eq_branchArity] at hHead
    simp [substBranches,
      subst_congr_of_collectFreeBvars Δ P b (cutoff + branchArity Δ adtId vi) acc
        (liftN Δ (branchArity Δ adtId vi) σ1) (liftN Δ (branchArity Δ adtId vi) σ2)
        hHead (envAgreeOn_liftN Δ _ hEnv),
      substBranches_congr_of_collectFreeBvars Δ P adtId rest cutoff _ σ1 σ2 hB hEnv]

theorem substBodies_congr_of_collectFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (bs : List Expr) (cutoff : Nat) (sig : List RecSig) (nRec : Nat) (acc : List Nat) (σ1 σ2 : Nat → Expr),
      (∀ b ∈ collectFreeBvarsBodies Δ cutoff sig nRec bs acc, P b) →
      EnvAgreeOn P cutoff σ1 σ2 →
      substBodies Δ sig nRec σ1 bs = substBodies Δ sig nRec σ2 bs
  | [], _, _, _, _, _, _, _, _ => rfl
  | b :: bs, cutoff, [], nRec, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectFreeBvars Δ (cutoff + nRec) b acc, P x :=
      fun x hx => hB x (mem_collectFreeBvarsBodies_acc Δ bs cutoff [] nRec _ hx)
    simp [substBodies,
      subst_congr_of_collectFreeBvars Δ P b (cutoff + nRec) acc
        (liftN Δ nRec σ1) (liftN Δ nRec σ2) hHead (envAgreeOn_liftN Δ nRec hEnv),
      substBodies_congr_of_collectFreeBvars Δ P bs cutoff [] nRec _ σ1 σ2 hB hEnv]
  | b :: bs, cutoff, (pbs, ps, _) :: ss, nRec, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectFreeBvars Δ (cutoff + ps.length + nRec) b acc, P x :=
      fun x hx => hB x (mem_collectFreeBvarsBodies_acc Δ bs cutoff ss nRec _ hx)
    rw [Nat.add_assoc] at hHead
    have hSh := envAgreeOn_shiftBinders pbs hEnv
    simp [substBodies,
      subst_congr_of_collectFreeBvars Δ P b (cutoff + (ps.length + nRec)) acc
        (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ1))
        (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ2))
        hHead (envAgreeOn_liftN Δ (ps.length + nRec) hSh),
      substBodies_congr_of_collectFreeBvars Δ P bs cutoff ss nRec _ σ1 σ2 hB hEnv]
end

mutual
private theorem mem_collectValPredBvars_acc {x : Nat} :
    ∀ (p : ValPredSpec) (acc : List Nat),
      x ∈ acc → x ∈ collectValPredBvars p acc
  | .anyVal | .num | .str | .bool | .nothing => fun _ hx => hx
  | .list _ _ ep => fun acc hx => mem_collectValPredBvars_acc ep acc hx
  | .adtOther _ _ aps | .recordSeedOnly aps => fun acc hx =>
    mem_collectValPredBvarsList_acc aps acc hx
  | .record fs => fun acc hx => mem_collectValPredBvarsFields_acc fs acc hx
  | .refine base _ _ vas => fun acc hx => by
    unfold collectValPredBvars
    have h1 := mem_collectValPredBvars_acc base acc hx
    generalize collectValPredBvars base acc = acc1 at h1
    induction vas generalizing acc1 with
    | nil => exact h1
    | cons va rest ih =>
      dsimp only [List.foldl]
      refine ih _ ?_
      cases va with
      | localBvar i =>
        by_cases hc : acc1.contains i = true
        · simp only [hc, ↓reduceIte]; exact h1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ h1
      | _ => exact h1

private theorem mem_collectValPredBvarsList_acc {x : Nat} :
    ∀ (ps : List ValPredSpec) (acc : List Nat),
      x ∈ acc → x ∈ collectValPredBvarsList ps acc
  | [], _, hx => hx
  | p :: ps, acc, hx => mem_collectValPredBvarsList_acc ps _ (mem_collectValPredBvars_acc p acc hx)

private theorem mem_collectValPredBvarsFields_acc {x : Nat} :
    ∀ (fs : List (PString × ValPredSpec)) (acc : List Nat),
      x ∈ acc → x ∈ collectValPredBvarsFields fs acc
  | [], _, hx => hx
  | (_, p) :: fs, acc, hx => mem_collectValPredBvarsFields_acc fs _ (mem_collectValPredBvars_acc p acc hx)
end

private theorem foldl_valPredArgs_mem {P : Nat → Prop} :
    ∀ (vas : List ValPredArg) (acc : List Nat),
      (∀ b ∈ vas.foldl (fun a va =>
        match va with
        | .localBvar i => if a.contains i then a else i :: a
        | _ => a) acc, P b) →
      (∀ b ∈ acc, P b) ∧ (∀ i, ValPredArg.localBvar i ∈ vas → P i)
  | [], acc, h => ⟨h, fun _ hm => (nomatch hm)⟩
  | va :: rest, acc, h => by
    dsimp only [List.foldl] at h
    obtain ⟨hAccNext, hRest⟩ := foldl_valPredArgs_mem rest _ h
    cases va with
    | localBvar k =>
      dsimp only at hAccNext
      have hAcc : ∀ b ∈ acc, P b := by
        intro b hb
        by_cases hc : acc.contains k = true
        · simp only [hc, ↓reduceIte] at hAccNext; exact hAccNext b hb
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hAccNext
          exact hAccNext b (List.mem_cons_of_mem _ hb)
      have hk : P k := by
        by_cases hc : acc.contains k = true
        · exact hAcc k (mem_of_list_contains_nat hc)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hAccNext
          exact hAccNext k List.mem_cons_self
      refine ⟨hAcc, fun i hm => ?_⟩
      rcases List.mem_cons.mp hm with heq | htail
      · cases heq; exact hk
      · exact hRest i htail
    | globalDef _ =>
      exact ⟨hAccNext, fun i hm => by
        rcases List.mem_cons.mp hm with heq | htail
        · cases heq
        · exact hRest i htail⟩
    | unresolvable =>
      exact ⟨hAccNext, fun i hm => by
        rcases List.mem_cons.mp hm with heq | htail
        · cases heq
        · exact hRest i htail⟩

private theorem foldl_nat_dedup_mem {P : Nat → Prop} :
    ∀ (fIdxs : List Nat) (acc : List Nat),
      (∀ b ∈ fIdxs.foldl (fun a i => if a.contains i then a else i :: a) acc, P b) →
      (∀ b ∈ acc, P b) ∧ (∀ i ∈ fIdxs, P i)
  | [], acc, h => ⟨h, fun _ hm => (nomatch hm)⟩
  | k :: rest, acc, h => by
    dsimp only [List.foldl] at h
    obtain ⟨hAccNext, hRest⟩ := foldl_nat_dedup_mem rest _ h
    have hAcc : ∀ b ∈ acc, P b := by
      intro b hb
      by_cases hc : acc.contains k = true
      · simp only [hc, ↓reduceIte] at hAccNext; exact hAccNext b hb
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hAccNext
        exact hAccNext b (List.mem_cons_of_mem _ hb)
    have hk : P k := by
      by_cases hc : acc.contains k = true
      · exact hAcc k (mem_of_list_contains_nat hc)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hAccNext
        exact hAccNext k List.mem_cons_self
    refine ⟨hAcc, fun i hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | htail
    · exact hk
    · exact hRest i htail

private theorem buildPruneMapAux_spec (live : Nat → Bool) :
    ∀ (rem oldIdx nextNew : Nat),
      let res := buildPruneMapAux live rem oldIdx nextNew
      res.1.length = rem ∧
      res.2.length ≤ rem ∧
      (∀ p, p < res.2.length →
        ∃ idx, res.2[p]? = some idx ∧
          oldIdx ≤ idx ∧ idx < oldIdx + rem ∧
          live idx = true ∧
          res.1[idx - oldIdx]? = some (nextNew + p)) ∧
      (∀ j, j < rem → live (oldIdx + j) = true →
        ∃ p, p < res.2.length ∧
          res.1[j]? = some (nextNew + p) ∧
          res.2[p]? = some (oldIdx + j))
  | 0, _, _ => ⟨rfl, Nat.le_refl 0, fun _ hp => by simp [buildPruneMapAux] at hp, fun _ hj => by omega⟩
  | rem + 1, oldIdx, nextNew => by
    by_cases h0 : live oldIdx = true
    · obtain ⟨hLen, hKLe, hP, hJ⟩ := buildPruneMapAux_spec live rem (oldIdx + 1) (nextNew + 1)
      rcases hRec : buildPruneMapAux live rem (oldIdx + 1) (nextNew + 1) with ⟨mRest, kRest⟩
      rw [hRec] at hLen hKLe hP hJ
      dsimp only at hLen hKLe hP hJ
      unfold buildPruneMapAux
      simp only [h0, ↓reduceIte, hRec]
      refine ⟨by simp [hLen], by simp; omega, ?_, ?_⟩
      · intro p hp
        cases p with
        | zero =>
          refine ⟨oldIdx, rfl, Nat.le_refl _, by omega, h0, ?_⟩
          simp
        | succ p' =>
          have hp' : p' < kRest.length := by simp at hp; omega
          obtain ⟨idx, hk, hlo, hhi, hlive, hm⟩ := hP p' hp'
          refine ⟨idx, by simpa using hk, by omega, by omega, hlive, ?_⟩
          have hsub : idx - oldIdx = (idx - (oldIdx + 1)) + 1 := by omega
          have hadd : (nextNew + 1) + p' = nextNew + (p' + 1) := by omega
          rw [hsub, List.getElem?_cons_succ, hm, hadd]
      · intro j hj hlive
        cases j with
        | zero =>
          exact ⟨0, by simp, by simp, by simp⟩
        | succ j' =>
          have hj' : j' < rem := by omega
          have hsh : oldIdx + (j' + 1) = (oldIdx + 1) + j' := by omega
          rw [hsh] at hlive ⊢
          obtain ⟨p', hp', hm, hk⟩ := hJ j' hj' hlive
          have hadd : (nextNew + 1) + p' = nextNew + (p' + 1) := by omega
          exact ⟨p' + 1, by simp; omega, by simpa [hadd] using hm, by simpa using hk⟩
    · obtain ⟨hLen, hKLe, hP, hJ⟩ := buildPruneMapAux_spec live rem (oldIdx + 1) nextNew
      rcases hRec : buildPruneMapAux live rem (oldIdx + 1) nextNew with ⟨mRest, kRest⟩
      rw [hRec] at hLen hKLe hP hJ
      dsimp only at hLen hKLe hP hJ
      unfold buildPruneMapAux
      simp only [h0, Bool.false_eq_true, ↓reduceIte, hRec]
      refine ⟨by simp [hLen], by omega, ?_, ?_⟩
      · intro p hp
        obtain ⟨idx, hk, hlo, hhi, hlive, hm⟩ := hP p hp
        refine ⟨idx, hk, by omega, by omega, hlive, ?_⟩
        have hsub : idx - oldIdx = (idx - (oldIdx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ, hm]
      · intro j hj hlive
        cases j with
        | zero =>
          simp only [Nat.add_zero] at hlive
          exact absurd hlive h0
        | succ j' =>
          have hj' : j' < rem := by omega
          have hsh : oldIdx + (j' + 1) = (oldIdx + 1) + j' := by omega
          rw [hsh] at hlive ⊢
          obtain ⟨p, hp, hm, hk⟩ := hJ j' hj' hlive
          exact ⟨p, hp, by simpa using hm, hk⟩

private theorem filterMap_getElem?_spec {α β : Type} (xs : List α) (f : α → β) :
    ∀ (ks : List Nat),
      (∀ i ∈ ks, i < xs.length) →
      (ks.filterMap (fun i => (xs[i]?).map f)).length = ks.length ∧
      ∀ (p i : Nat), ks[p]? = some i →
        (ks.filterMap (fun j => (xs[j]?).map f))[p]? = (xs[i]?).map f
  | [], _ => ⟨rfl, fun _ _ h => by cases h⟩
  | idx :: rest, hlt => by
    have hIdx : idx < xs.length := hlt idx List.mem_cons_self
    obtain ⟨ihLen, ihGet⟩ := filterMap_getElem?_spec xs f rest (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    have hSome : (xs[idx]?).map f = some (f xs[idx]) := by simp [List.getElem?_eq_getElem hIdx]
    dsimp only [List.filterMap]
    rw [hSome]
    refine ⟨by simp [ihLen], fun p i hp => ?_⟩
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp [hSome]
    | succ p' =>
      simp only [List.getElem?_cons_succ] at hp ⊢
      exact ihGet p' i hp

private theorem filterMap_id_eq {α : Type} (xs : List α) (ks : List Nat) :
    ks.filterMap (fun i => xs[i]?) = ks.filterMap (fun i => (xs[i]?).map id) := by
  congr 1
  funext i
  cases xs[i]? <;> rfl

private theorem filterMap_mem_raw {α : Type} (xs : List α) {v : α} :
    ∀ (ks : List Nat),
      v ∈ ks.filterMap (fun i => xs[i]?) → v ∈ xs
  | [], hm => by cases hm
  | idx :: rest, hm => by
    dsimp only [List.filterMap] at hm
    cases hx : xs[idx]? with
    | none =>
      rw [hx] at hm
      exact filterMap_mem_raw xs rest hm
    | some val =>
      rw [hx] at hm
      rcases List.mem_cons.mp hm with rfl | htail
      · exact List.mem_of_getElem? hx
      · exact filterMap_mem_raw xs rest htail

private def mapPruneValPredArg (ρ : Nat → Nat) : ValPredArg → ValPredArg
  | .localBvar i => .localBvar (ρ i)
  | .globalDef d => .globalDef d
  | .unresolvable => .unresolvable

private theorem renameValPredSpec_refine_eq (ρ : Nat → Nat)
    (base : ValPredSpec) (predIdx : Option Nat) (tyArgs : List Ty) (valArgs : List ValPredArg) :
    renameValPredSpec ρ (.refine base predIdx tyArgs valArgs) =
      .refine (renameValPredSpec ρ base) predIdx tyArgs (valArgs.map (mapPruneValPredArg ρ)) := by
  dsimp only [renameValPredSpec]
  congr 1
  refine List.map_congr_left (fun va _ => ?_)
  cases va <;> rfl

private theorem resolveFullValPredArgs_prune_eq
    (Δ : Adts) (n nextIdx : Nat) (ρ : Nat → Nat)
    (live : Nat → Bool)
    (env newEnv : List VcBinderEntry)
    (rawVs subVs : List Expr)
    (hEnvLen : env.length = n)
    (hNewEnvLen : newEnv.length = nextIdx)
    (hRawLen : rawVs.length = n)
    (hSubLen : subVs.length = nextIdx)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧
      newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder Δ ρ) ∧
      subVs[ρ idx]? = rawVs[idx]?)
    (hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx) :
    ∀ (vas : List ValPredArg),
      (∀ i, ValPredArg.localBvar i ∈ vas → n ≤ i ∨ live i = true) →
      resolveFullValPredArgs newEnv subVs (vas.map (mapPruneValPredArg ρ)) =
      resolveFullValPredArgs env rawVs vas
  | [], _ => rfl
  | va :: rest, hLive => by
    have hTail := resolveFullValPredArgs_prune_eq Δ n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut rest
      (fun i hi => hLive i (List.mem_cons_of_mem _ hi))
    cases va with
    | unresolvable => rfl
    | globalDef d =>
      dsimp only [List.map, mapPruneValPredArg, resolveFullValPredArgs]
      rw [hTail]
    | localBvar idx =>
      dsimp only [List.map, mapPruneValPredArg, resolveFullValPredArgs]
      rcases Nat.lt_or_ge idx n with hlt | hge
      · have hlv : live idx = true := by
          rcases hLive idx List.mem_cons_self with hge | hlv
          · omega
          · exact hlv
        obtain ⟨_, hne, hsv⟩ := hRhoIn idx hlt hlv
        rw [hne, hsv, hTail]
        cases env[idx]? with
        | none => rfl
        | some ent =>
          cases rawVs[idx]? with
          | none => rfl
          | some v => rfl
      · have hOut := hRhoOut idx hge
        have hne1 : newEnv[ρ idx]? = none := List.getElem?_eq_none (by omega)
        have hne2 : env[idx]? = none := List.getElem?_eq_none (by omega)
        rw [hne1, hne2]

mutual
private theorem FullValPredHolds_prune_iff
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry) (rawVs subVs : List Expr)
    (hEnvLen : env.length = n) (hNewEnvLen : newEnv.length = nextIdx)
    (hRawLen : rawVs.length = n) (hSubLen : subVs.length = nextIdx)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧
      newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) ∧
      subVs[ρ idx]? = rawVs[idx]?)
    (hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx) :
    ∀ (spec : ValPredSpec) (acc : List Nat) (x : Expr),
      (∀ b ∈ collectValPredBvars spec acc, n ≤ b ∨ live b = true) →
      (FullValPredHolds allAdts canonDefs τs newEnv subVs (renameValPredSpec ρ spec) x ↔
       FullValPredHolds allAdts canonDefs τs env rawVs spec x)
  | .num | .str | .bool | .nothing | .anyVal => fun _ _ _ => Iff.rfl
  | .adtOther _ _ _ | .recordSeedOnly _ => fun _ _ _ => Iff.rfl
  | .list adtId elemTy elemPred => fun acc x hB => by
    dsimp only [renameValPredSpec, FullValPredHolds]
    constructor
    · intro h
      induction h with
      | empty aid => exact .empty aid
      | @link aid _ hd tl hhd _ iht =>
        exact .link aid
          ((FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
            hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut elemPred acc hd hB).mp hhd)
          iht
    · intro h
      induction h with
      | empty aid => exact .empty aid
      | @link aid _ hd tl hhd _ iht =>
        exact .link aid
          ((FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
            hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut elemPred acc hd hB).mpr hhd)
          iht
  | .record [] => fun _ _ _ => Iff.rfl
  | .record (f :: fs) => fun acc r hB => by
    dsimp only [renameValPredSpec, renameValPredSpecFields]
    rcases f with ⟨fnm, fp⟩
    dsimp only [renameValPredSpecFields, FullValPredHolds]
    exact and_congr Iff.rfl
      (FullValPredRecordFieldsHold_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
        hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut ((fnm, fp) :: fs) acc r hB)
  | .refine base none tyArgs valArgs => fun acc x hB => by
    dsimp only [collectValPredBvars] at hB
    obtain ⟨hBaseB, _⟩ := foldl_valPredArgs_mem valArgs (collectValPredBvars base acc) hB
    dsimp only [renameValPredSpec, FullValPredHolds]
    exact FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut base acc x hBaseB
  | .refine base (some predDefIdx) tyArgs valArgs => fun acc x hB => by
    dsimp only [collectValPredBvars] at hB
    obtain ⟨hBaseB, hVasB⟩ := foldl_valPredArgs_mem valArgs (collectValPredBvars base acc) hB
    rw [renameValPredSpec_refine_eq]
    dsimp only [FullValPredHolds]
    have hBaseIff := FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut base acc x hBaseB
    have hResEq := resolveFullValPredArgs_prune_eq allAdts n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut valArgs hVasB
    simp only [hResEq]
    refine and_congr hBaseIff ?_
    have hGlobIff : ∀ defIdx,
        (ValPredArg.globalDef defIdx ∈ valArgs.map (mapPruneValPredArg ρ)) ↔
        (ValPredArg.globalDef defIdx ∈ valArgs) := by
      intro defIdx
      rw [List.mem_map]
      constructor
      · rintro ⟨a, ha, heq⟩
        cases a <;> cases heq
        exact ha
      · intro hm
        exact ⟨.globalDef defIdx, hm, rfl⟩
    constructor
    · intro h1 hp hg
      exact h1 hp (fun d hd => hg d ((hGlobIff d).mp hd))
    · intro h2 hp hg
      exact h2 hp (fun d hd => hg d ((hGlobIff d).mpr hd))

private theorem FullValPredRecordFieldsHold_prune_iff
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry) (rawVs subVs : List Expr)
    (hEnvLen : env.length = n) (hNewEnvLen : newEnv.length = nextIdx)
    (hRawLen : rawVs.length = n) (hSubLen : subVs.length = nextIdx)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧
      newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) ∧
      subVs[ρ idx]? = rawVs[idx]?)
    (hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx) :
    ∀ (fs : List (PString × ValPredSpec)) (acc : List Nat) (r : Expr),
      (∀ b ∈ collectValPredBvarsFields fs acc, n ≤ b ∨ live b = true) →
      (FullValPredRecordFieldsHold allAdts canonDefs τs newEnv subVs (renameValPredSpecFields ρ fs) r ↔
       FullValPredRecordFieldsHold allAdts canonDefs τs env rawVs fs r)
  | [], _, _, _ => Iff.rfl
  | [(fnm, fp)], acc, r, hB => by
    dsimp only [collectValPredBvarsFields] at hB
    dsimp only [renameValPredSpecFields, FullValPredRecordFieldsHold]
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hB).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hB).mpr hfp⟩
  | (fnm, fp) :: f2 :: rest, acc, r, hB => by
    dsimp only [collectValPredBvarsFields] at hB
    have hHeadB : ∀ b ∈ collectValPredBvars fp acc, n ≤ b ∨ live b = true :=
      fun b hb => hB b (mem_collectValPredBvarsFields_acc (f2 :: rest) _ hb)
    rcases f2 with ⟨fnm2, fp2⟩
    dsimp only [renameValPredSpecFields, FullValPredRecordFieldsHold]
    refine and_congr ?_
      (FullValPredRecordFieldsHold_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
        hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut ((fnm2, fp2) :: rest) _ r hB)
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hHeadB).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hHeadB).mpr hfp⟩
end

theorem FullBindersHold_iff_forall_getElem?
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty)
    (allB : List VcBinderEntry) (allV : List Expr)
    {bs : List VcBinderEntry} {vs : List Expr}
    (h : bs.length = vs.length) :
    FullBindersHold allAdts canonDefs τs allB allV bs vs ↔
      ∀ (p : Nat) ent v, bs[p]? = some ent → vs[p]? = some v →
        FullBinderAt allAdts canonDefs τs allB allV ent v := by
  induction bs generalizing vs with
  | nil =>
    cases vs with
    | nil =>
      constructor
      · intro _ _ _ _ hb _; simp at hb
      · intro _; trivial
    | cons _ _ => simp at h
  | cons b bs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      have hRest : bs.length = vs.length := by simp at h; omega
      dsimp only [FullBindersHold]
      rw [ih hRest]
      constructor
      · rintro ⟨h0, hTail⟩ p ent u hb hv
        cases p with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv
          subst hb; subst hv; exact h0
        | succ p' =>
          simp only [List.getElem?_cons_succ] at hb hv
          exact hTail p' ent u hb hv
      · intro hall
        exact ⟨hall 0 b v rfl rfl, fun p' ent u hb hv => hall (p' + 1) ent u hb hv⟩

theorem FullPathFactsHold_iff_forall_mem
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty) (allVs : List Expr) :
    ∀ (pfs : List VcPathFact),
      FullPathFactsHold allAdts canonDefs τs allVs pfs ↔
      ∀ pf ∈ pfs, ∃ cm, FullPathFactAt allAdts canonDefs τs allVs pf cm
  | [] => ⟨fun _ _ hm => (nomatch hm), fun _ => trivial⟩
  | .ifCond pol c :: rest => by
    dsimp only [FullPathFactsHold]
    rw [FullPathFactsHold_iff_forall_mem allAdts canonDefs τs allVs rest]
    constructor
    · rintro ⟨h0, hTail⟩ pf hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨(0, []), h0⟩
      · exact hTail pf hmem
    · intro hall
      obtain ⟨_, h0⟩ := hall (.ifCond pol c) List.mem_cons_self
      refine ⟨?_, fun pf hm => hall pf (List.mem_cons_of_mem _ hm)⟩
      cases pol <;> exact h0
  | .casesMatch s adtId vi ts fIdxs :: rest => by
    dsimp only [FullPathFactsHold]
    rw [FullPathFactsHold_iff_forall_mem allAdts canonDefs τs allVs rest]
    constructor
    · rintro ⟨h0, hTail⟩ pf hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact h0
      · exact hTail pf hmem
    · intro hall
      exact ⟨hall (.casesMatch s adtId vi ts fIdxs) List.mem_cons_self,
        fun pf hm => hall pf (List.mem_cons_of_mem _ hm)⟩

private theorem fullOpenExpr_prune_eq0
    (allAdts : Adts) (τs : List Ty)
    (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List Expr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → substEnv subVs (ρ j) = substEnv rawVs j)
    {e : Expr}
    (he : ∀ b ∈ collectFreeBvars allAdts 0 e [], n ≤ b ∨ live b = true) :
    fullOpenExpr allAdts τs subVs (vcRenameExpr allAdts ρ e) =
      fullOpenExpr allAdts τs rawVs e := by
  unfold fullOpenExpr substList
  rw [vcRenameExpr_eq_rename, vcInstExpr_rename, subst_rename]
  refine subst_congr_of_collectFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (vcInstExpr τs 0 e) 0 [] _ _ ?_ ?_
  · rw [collectFreeBvars_vcInstExpr]; exact he
  · exact ⟨fun i hi => by omega, fun i _ hP => by simpa using hAgree i hP⟩

private theorem fullOpenExpr_prune_eq1_cons
    (allAdts : Adts) (τs : List Ty)
    (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List Expr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → substEnv subVs (ρ j) = substEnv rawVs j)
    (w : Expr) {cond : Expr}
    (hc : ∀ b ∈ collectFreeBvars allAdts 1 cond [], n ≤ b ∨ live b = true) :
    fullOpenExpr allAdts τs (w :: subVs) (vcRenameExpr allAdts (vcLiftRen 1 ρ) cond) =
      fullOpenExpr allAdts τs (w :: rawVs) cond := by
  unfold fullOpenExpr substList
  rw [vcRenameExpr_eq_rename, vcLiftRen_eq_liftRen, vcInstExpr_rename, subst_rename]
  refine subst_congr_of_collectFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (vcInstExpr τs 0 cond) 1 [] _ _ ?_ ?_
  · rw [collectFreeBvars_vcInstExpr]; exact hc
  · refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · cases i with
      | zero => omega
      | succ j =>
        have hlr : liftRen 1 ρ (j + 1) = ρ j + 1 := by
          unfold liftRen
          have hnj : ¬ (j + 1 < 1) := by omega
          have hsub : j + 1 - 1 = j := by omega
          simp only [hnj, ↓reduceIte, hsub]
          omega
        dsimp only
        rw [hlr, substEnv_cons_succ, substEnv_cons_succ]
        exact hAgree j (by simpa using hP)

private theorem fullOpenExpr_prune_let_eq
    (allAdts : Adts) (τs : List Ty)
    (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List Expr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → substEnv subVs (ρ j) = substEnv rawVs j)
    (baseTy : Ty) {val cond : Expr}
    (hv : ∀ b ∈ collectFreeBvars allAdts 0 val [], n ≤ b ∨ live b = true)
    (hc : ∀ b ∈ collectFreeBvars allAdts 1 cond [], n ≤ b ∨ live b = true) :
    fullOpenExpr allAdts τs subVs
        (.let_ baseTy (vcRenameExpr allAdts ρ val) (vcRenameExpr allAdts (vcLiftRen 1 ρ) cond)) =
      fullOpenExpr allAdts τs rawVs (.let_ baseTy val cond) := by
  have hValEq := fullOpenExpr_prune_eq0 allAdts τs n live ρ rawVs subVs hAgree hv
  unfold fullOpenExpr substList at hValEq ⊢
  dsimp only [vcInstExpr, subst]
  rw [hValEq]
  congr 1
  rw [vcRenameExpr_eq_rename, vcLiftRen_eq_liftRen, vcInstExpr_rename, subst_rename]
  refine subst_congr_of_collectFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (vcInstExpr τs 0 cond) 1 [] _ _ ?_ ?_
  · rw [collectFreeBvars_vcInstExpr]; exact hc
  · refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · cases i with
      | zero => omega
      | succ j =>
        unfold liftN liftRen
        have hnj : ¬ (j + 1 < 1) := by omega
        have hnr : ¬ (1 + ρ j < 1) := by omega
        have hs1 : j + 1 - 1 = j := by omega
        have hs2 : 1 + ρ j - 1 = ρ j := by omega
        simp only [hnj, hnr, ↓reduceIte, hs1, hs2]
        exact congrArg (rename allAdts (fun m => m + 1)) (hAgree j (by simpa using hP))

theorem pruneDeadAnonBinders_sound
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool)
    (τs : List Ty)
    (env : List VcBinderEntry) (purePathFacts : List VcPathFact)
    (isValPure : Bool) (baseTy : Ty)
    (canonValExpr canonCondExpr : Expr) (actualPred : ValPredSpec)
    {rawVs : List Expr}
    (hLen : rawVs.length = env.length)
    (hBinders : FullBindersHold allAdts canonDefs τs env rawVs env rawVs)
    (hFacts : FullPathFactsHold allAdts canonDefs τs rawVs purePathFacts) :
    let res := pruneDeadAnonBinders allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred
    let newEnv := res.1
    let newFacts := res.2.1
    let newVal := res.2.2.1
    let newCond := res.2.2.2.1
    let newActualPred := res.2.2.2.2
    ∃ subVs : List Expr,
      subVs.length = newEnv.length ∧
      (∀ v ∈ subVs, v ∈ rawVs) ∧
      FullBindersHold allAdts canonDefs τs newEnv subVs newEnv subVs ∧
      FullPathFactsHold allAdts canonDefs τs subVs newFacts ∧
      ((∀ ent ∈ env, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs → rtStoreFree defPure rhs = true) →
        ∀ ent ∈ newEnv, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs → rtStoreFree defPure rhs = true) ∧
      ((∀ pol c, VcPathFact.ifCond pol c ∈ purePathFacts → rtStoreFree defPure c = true) →
        ∀ pol c, VcPathFact.ifCond pol c ∈ newFacts → rtStoreFree defPure c = true) ∧
      ((∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ purePathFacts → rtStoreFree defPure s = true) →
        ∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ newFacts → rtStoreFree defPure s = true) ∧
      (isValPure = true → rtStoreFree defPure canonValExpr = true → rtStoreFree defPure newVal = true) ∧
      (rtStoreFree defPure canonCondExpr = true → rtStoreFree defPure newCond = true) ∧
      (isValPure = true →
        fullOpenExpr allAdts τs subVs (.let_ baseTy newVal newCond) =
          fullOpenExpr allAdts τs rawVs (.let_ baseTy canonValExpr canonCondExpr)) ∧
      (isValPure = false →
        ∀ w, FullValPredHolds allAdts canonDefs τs env rawVs actualPred w →
          FullValPredHolds allAdts canonDefs τs newEnv subVs newActualPred w) ∧
      (∀ w, fullOpenExpr allAdts τs (w :: subVs) newCond =
          fullOpenExpr allAdts τs (w :: rawVs) canonCondExpr) := by
  unfold pruneDeadAnonBinders
  by_cases hAllUser : env.all (·.isUserBinder) = true
  · simp only [hAllUser, ↓reduceIte]
    exact ⟨rawVs, hLen, fun _ h => h, hBinders, hFacts, id, id, id, fun _ => id, id,
      fun _ => rfl, fun _ _ h => h, fun _ => rfl⟩
  · simp only [hAllUser, Bool.false_eq_true, ↓reduceIte]
    let n := env.length
    let liveArr := computePruneLiveMask allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred
    by_cases hNotClosed : (!isClosedPruneLive allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred liveArr) = true
    · have hNotClosed' : (!isClosedPruneLive allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred
          (computePruneLiveMask allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred)) = true := hNotClosed
      simp only [hNotClosed', ↓reduceIte]
      exact ⟨rawVs, hLen, fun _ h => h, hBinders, hFacts, id, id, id, fun _ => id, id,
        fun _ => rfl, fun _ _ h => h, fun _ => rfl⟩
    · have hNotClosed' : ¬ ((!isClosedPruneLive allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred
          (computePruneLiveMask allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred)) = true) := hNotClosed
      simp only [hNotClosed', Bool.false_eq_true, ↓reduceIte]
      have hClosed : isClosedPruneLive allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred liveArr = true := by
        revert hNotClosed
        cases isClosedPruneLive allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred liveArr <;> simp
      let live (i : Nat) : Bool := liveArr.getD i false
      obtain ⟨hMapLen, hKeptLe, hKeptSpec, hLiveSpec⟩ := buildPruneMapAux_spec live n 0 0
      rcases hBuild : buildPruneMapAux live n 0 0 with ⟨oldToNewList, keptIndices⟩
      rw [hBuild] at hMapLen hKeptLe hKeptSpec hLiveSpec
      dsimp only at hMapLen hKeptLe hKeptSpec hLiveSpec ⊢
      let nextIdx := keptIndices.length
      by_cases hAllKept : (keptIndices.length == env.length) = true
      · simp only [hAllKept, ↓reduceIte]
        exact ⟨rawVs, hLen, fun _ h => h, hBinders, hFacts, id, id, id, fun _ => id, id,
          fun _ => rfl, fun _ _ h => h, fun _ => rfl⟩
      · simp only [hAllKept, Bool.false_eq_true, ↓reduceIte]
        let oldToNewArr := oldToNewList.toArray
        let ρ := pruneRenameFn n nextIdx oldToNewArr
        let newEnv := keptIndices.filterMap (fun i => (env[i]?).map (pruneRenameBinder allAdts ρ))
        let newFacts := purePathFacts.filterMap (fun pf =>
          let fvs := pathFactFreeBvars allAdts pf
          if !(isPathFactRelevant n live fvs) then none
          else some (pruneRenamePathFact allAdts ρ pf))
        let subVs := keptIndices.filterMap (fun i => rawVs[i]?)
        have hKeptLtEnv : ∀ i ∈ keptIndices, i < env.length := by
          intro i hi
          obtain ⟨p, hget⟩ := List.mem_iff_getElem?.mp hi
          have hp : p < keptIndices.length := (List.getElem?_eq_some_iff.mp hget).1
          obtain ⟨idx, hk, _, hhi, _, _⟩ := hKeptSpec p hp
          rw [hget] at hk
          rcases Option.some.inj hk with rfl
          simpa using hhi
        have hKeptLtRaw : ∀ i ∈ keptIndices, i < rawVs.length := by
          intro i hi; rw [hLen]; exact hKeptLtEnv i hi
        obtain ⟨hNewEnvLen, hNewEnvGet⟩ := filterMap_getElem?_spec env (pruneRenameBinder allAdts ρ) keptIndices hKeptLtEnv
        obtain ⟨hSubLen0, hSubGet0⟩ := filterMap_getElem?_spec rawVs id keptIndices hKeptLtRaw
        have hSubEqId : subVs = keptIndices.filterMap (fun i => (rawVs[i]?).map id) :=
          filterMap_id_eq rawVs keptIndices
        have hSubLen : subVs.length = nextIdx := by
          dsimp only [nextIdx]; rw [hSubEqId, hSubLen0]
        have hSubGet : ∀ (p i : Nat), keptIndices[p]? = some i → subVs[p]? = rawVs[i]? := by
          intro p i hp
          rw [hSubEqId, hSubGet0 p i hp]
          cases rawVs[i]? <;> rfl
        have hRhoEqIn : ∀ idx, idx < n → ∀ p, oldToNewList[idx]? = some p → ρ idx = p := by
          intro idx hlt p hm
          dsimp only [ρ]
          unfold pruneRenameFn
          have hsz : oldToNewArr.size = n := by
            dsimp only [oldToNewArr]; simp [hMapLen]
          have hltArr : idx < oldToNewArr.size := by omega
          simp only [hltArr, ↓reduceDIte]
          have hgetArr : oldToNewArr[idx]? = some p := by
            dsimp only [oldToNewArr]
            have : (oldToNewList.toArray)[idx]? = oldToNewList[idx]? := by simp
            rw [this, hm]
          rw [Array.getElem?_eq_getElem hltArr, Option.some.injEq] at hgetArr
          exact hgetArr
        have hRhoIn : ∀ idx, idx < n → live idx = true →
            ρ idx < nextIdx ∧
            newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) ∧
            subVs[ρ idx]? = rawVs[idx]? := by
          intro idx hlt hlv
          obtain ⟨p, hp, hm, hk⟩ := hLiveSpec idx hlt (by simpa using hlv)
          simp only [Nat.zero_add] at hm hk
          have hrp : ρ idx = p := hRhoEqIn idx hlt p hm
          rw [hrp]
          exact ⟨hp, hNewEnvGet p idx hk, hSubGet p idx hk⟩
        have hRhoOutEq : ∀ idx, n ≤ idx → ρ idx = idx - (n - nextIdx) := by
          intro idx hge
          dsimp only [ρ]
          unfold pruneRenameFn
          have hsz : oldToNewArr.size = n := by
            dsimp only [oldToNewArr]; simp [hMapLen]
          have hnl : ¬ (idx < oldToNewArr.size) := by omega
          simp [hnl]
        have hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx := by
          intro idx hge
          rw [hRhoOutEq idx hge]
          dsimp only [nextIdx] at *
          omega
        have hAgree : ∀ j, n ≤ j ∨ live j = true → substEnv subVs (ρ j) = substEnv rawVs j := by
          intro j hj
          rcases Nat.lt_or_ge j n with hlt | hge
          · have hlv : live j = true := hj.elim (fun _ => by omega) id
            obtain ⟨hrLt, _, hsv⟩ := hRhoIn j hlt hlv
            unfold substEnv
            have hrSub : ρ j < subVs.length := by omega
            have hjRaw : j < rawVs.length := by omega
            simp only [hrSub, hjRaw, ↓reduceDIte]
            rw [List.getElem?_eq_getElem hrSub, List.getElem?_eq_getElem hjRaw, Option.some.injEq] at hsv
            exact hsv
          · have hrOut := hRhoOut j hge
            have hrEq := hRhoOutEq j hge
            unfold substEnv
            have hnSub : ¬ (ρ j < subVs.length) := by omega
            have hnRaw : ¬ (j < rawVs.length) := by omega
            simp only [hnSub, hnRaw, ↓reduceDIte]
            refine congrArg Expr.bvar ?_
            rw [hrEq, hSubLen, hLen]
            dsimp only [n, nextIdx] at *
            omega
        have hUnf := hClosed
        unfold isClosedPruneLive at hUnf
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hUnf
        have hFactsCl := hUnf.2
        have hBindersCl := hUnf.1.2
        have hCondCl := hUnf.1.1.2
        have hValOrPredCl := hUnf.1.1.1.2
        have hRawForall := (FullBindersHold_iff_forall_getElem? allAdts canonDefs τs env rawVs hLen.symm).mp hBinders
        have hNewBinders : FullBindersHold allAdts canonDefs τs newEnv subVs newEnv subVs := by
          rw [FullBindersHold_iff_forall_getElem? allAdts canonDefs τs newEnv subVs (hNewEnvLen.trans hSubLen.symm)]
          intro p newEnt v hne hsv
          have hpLt : p < keptIndices.length := by
            have := (List.getElem?_eq_some_iff.mp hne).1
            omega
          obtain ⟨idx, hk, _, hIdxLt, hIdxLive, _⟩ := hKeptSpec p hpLt
          simp only [Nat.zero_add] at hIdxLt
          have hneEq := hNewEnvGet p idx hk
          have hsvEq := hSubGet p idx hk
          rw [hneEq] at hne
          rw [hsvEq] at hsv
          cases hEnt : env[idx]? with
          | none => rw [hEnt] at hne; cases hne
          | some ent =>
            rw [hEnt, Option.map_some, Option.some.injEq] at hne
            subst hne
            have hOrigB := hRawForall idx ent v hEnt hsv
            have hClRow := hBindersCl idx (List.mem_range.mpr hIdxLt)
            have hIdxLive' : liveArr.getD idx false = true := hIdxLive
            simp only [hIdxLive', Bool.not_true, Bool.false_eq_true, false_or, hEnt, Bool.and_eq_true,
              List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hClRow
            unfold FullBinderAt at hOrigB ⊢
            dsimp only [pruneRenameBinder]
            by_cases hipr : ent.isPolyOrRef = true
            · simp only [hipr, ↓reduceIte] at hOrigB ⊢; exact hOrigB
            · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hOrigB ⊢
              have hPredIff := FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live
                env newEnv rawVs subVs rfl hNewEnvLen hLen hSubLen hRhoIn hRhoOut ent.predSpec [] v hClRow.1
              cases hRhs : ent.letRhs? with
              | none =>
                simp only [hRhs, Option.map] at hOrigB ⊢
                exact hPredIff.mpr hOrigB
              | some rhs =>
                simp only [hRhs, Option.map] at hOrigB ⊢
                simp only [hRhs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hClRow
                refine ⟨hPredIff.mpr hOrigB.1, ?_⟩
                rw [fullOpenExpr_prune_eq0 allAdts τs n live ρ rawVs subVs hAgree hClRow.2]
                exact hOrigB.2
        have hFactsForall := (FullPathFactsHold_iff_forall_mem allAdts canonDefs τs rawVs purePathFacts).mp hFacts
        have hNewFacts : FullPathFactsHold allAdts canonDefs τs subVs newFacts := by
          rw [FullPathFactsHold_iff_forall_mem]
          intro newPf hMemNew
          rcases List.mem_filterMap.mp hMemNew with ⟨pf, hMemOrig, hFm⟩
          by_cases hIrrel : (!(isPathFactRelevant n live (pathFactFreeBvars allAdts pf))) = true
          · simp only [hIrrel, ↓reduceIte] at hFm; cases hFm
          · simp only [hIrrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hFm
            subst hFm
            have hRel : isPathFactRelevant n live (pathFactFreeBvars allAdts pf) = true := by
              revert hIrrel
              cases isPathFactRelevant n live (pathFactFreeBvars allAdts pf) <;> simp
            have hPfCl0 := hFactsCl pf hMemOrig
            have hRel' : isPathFactRelevant env.length (fun i => liveArr.getD i false) (pathFactFreeBvars allAdts pf) = true := hRel
            simp only [hRel', Bool.not_true, Bool.false_eq_true, false_or] at hPfCl0
            obtain ⟨aid, hOrigPf⟩ := hFactsForall pf hMemOrig
            refine ⟨aid, ?_⟩
            cases pf with
            | ifCond pol c =>
              dsimp only [pathFactFreeBvars] at hPfCl0
              dsimp only [pruneRenamePathFact, FullPathFactAt] at hOrigPf ⊢
              cases pol <;>
                (dsimp only at hOrigPf ⊢
                 rw [fullOpenExpr_prune_eq0 allAdts τs n live ρ rawVs subVs hAgree hPfCl0]
                 exact hOrigPf)
            | casesMatch s adtId vi ts fIdxs =>
              dsimp only [pathFactFreeBvars] at hPfCl0
              obtain ⟨hScrutCl, hFIdxsCl⟩ := foldl_nat_dedup_mem fIdxs (collectFreeBvars allAdts 0 s []) hPfCl0
              unfold pruneRenamePathFact
              unfold FullPathFactAt at hOrigPf ⊢
              dsimp only at hOrigPf ⊢
              rw [fullOpenExpr_prune_eq0 allAdts τs n live ρ rawVs subVs hAgree hScrutCl]
              have hFieldsEq : (fIdxs.map ρ).map (fun idx => if h : idx < subVs.length then subVs[idx] else .lit .nothing) =
                  fIdxs.map (fun idx => if h : idx < rawVs.length then rawVs[idx] else .lit .nothing) := by
                rw [List.map_map]
                refine List.map_congr_left (fun idx hIdxMem => ?_)
                dsimp only [Function.comp]
                rcases Nat.lt_or_ge idx n with hlt | hge
                · have hlv : live idx = true := (hFIdxsCl idx hIdxMem).elim (fun _ => by omega) id
                  obtain ⟨hrLt, _, hsv⟩ := hRhoIn idx hlt hlv
                  have hrSub : ρ idx < subVs.length := by omega
                  have hjRaw : idx < rawVs.length := by omega
                  simp only [hrSub, hjRaw, ↓reduceDIte]
                  rw [List.getElem?_eq_getElem hrSub, List.getElem?_eq_getElem hjRaw, Option.some.injEq] at hsv
                  exact hsv
                · have hrOut := hRhoOut idx hge
                  have hnSub : ¬ (ρ idx < subVs.length) := by omega
                  have hnRaw : ¬ (idx < rawVs.length) := by omega
                  simp [hnSub, hnRaw]
              rw [hFieldsEq]
              cases s with
              | bvar bIdx =>
                dsimp only [vcRenameExpr]
                have hbCl := hScrutCl bIdx (bvar_mem_collectFreeBvars allAdts 0 bIdx [] (Nat.zero_le _))
                rcases Nat.lt_or_ge bIdx n with hlt | hge
                · have hlv : live bIdx = true := hbCl.elim (fun _ => by omega) id
                  obtain ⟨hrLt, _, _⟩ := hRhoIn bIdx hlt hlv
                  have hrSub : ρ bIdx < subVs.length := by omega
                  have hbRaw : bIdx < rawVs.length := by omega
                  simp only [hrSub, hbRaw, ↓reduceIte] at hOrigPf ⊢
                  exact hOrigPf
                · have hrOut := hRhoOut bIdx hge
                  have hnSub : ¬ (ρ bIdx < subVs.length) := by omega
                  have hnRaw : ¬ (bIdx < rawVs.length) := by omega
                  simp only [hnSub, hnRaw, ↓reduceIte] at hOrigPf ⊢
                  exact hOrigPf
              | _ => exact hOrigPf
        refine ⟨subVs, hSubLen.trans hNewEnvLen.symm, fun v hv => filterMap_mem_raw rawVs keptIndices hv,
          hNewBinders, hNewFacts, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hRhsSf ent hMem hnp rhs hrhs
          rcases List.mem_filterMap.mp hMem with ⟨idx, _, hMap⟩
          cases hEnt : env[idx]? with
          | none => rw [hEnt] at hMap; cases hMap
          | some origEnt =>
            rw [hEnt, Option.map_some, Option.some.injEq] at hMap
            subst hMap
            dsimp only [pruneRenameBinder] at hnp hrhs
            cases hOrigRhs : origEnt.letRhs? with
            | none => rw [hOrigRhs] at hrhs; cases hrhs
            | some origRhs =>
              rw [hOrigRhs, Option.map_some, Option.some.injEq] at hrhs
              subst hrhs
              unfold rtStoreFree
              rw [vcRenameExpr_eq_rename, exprStoreFreeParam_rename]
              exact hRhsSf origEnt (List.mem_of_getElem? hEnt) hnp origRhs hOrigRhs
        · intro hIfSf pol c hMem
          rcases List.mem_filterMap.mp hMem with ⟨pf, hOrigMem, hFm⟩
          split at hFm
          · cases hFm
          · simp only [Option.some.injEq] at hFm
            cases pf with
            | casesMatch _ _ _ _ _ => cases hFm
            | ifCond pol0 c0 =>
              dsimp only [pruneRenamePathFact] at hFm
              rcases VcPathFact.ifCond.inj hFm with ⟨rfl, rfl⟩
              unfold rtStoreFree
              rw [vcRenameExpr_eq_rename, exprStoreFreeParam_rename]
              exact hIfSf pol0 c0 hOrigMem
        · intro hCasesSf s aid vi ts fIdxs hMem
          rcases List.mem_filterMap.mp hMem with ⟨pf, hOrigMem, hFm⟩
          split at hFm
          · cases hFm
          · simp only [Option.some.injEq] at hFm
            cases pf with
            | ifCond _ _ => cases hFm
            | casesMatch s0 aid0 vi0 ts0 f0 =>
              dsimp only [pruneRenamePathFact] at hFm
              rcases VcPathFact.casesMatch.inj hFm with ⟨rfl, rfl, rfl, rfl, rfl⟩
              unfold rtStoreFree
              rw [vcRenameExpr_eq_rename, exprStoreFreeParam_rename]
              exact hCasesSf s0 aid0 vi0 ts0 f0 hOrigMem
        · intro _ hSf
          unfold rtStoreFree
          rw [vcRenameExpr_eq_rename, exprStoreFreeParam_rename]
          exact hSf
        · intro hSf
          unfold rtStoreFree
          rw [vcRenameExpr_eq_rename, exprStoreFreeParam_rename]
          exact hSf
        · intro hvp
          simp only [hvp, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hValOrPredCl
          exact fullOpenExpr_prune_let_eq allAdts τs n live ρ rawVs subVs hAgree baseTy hValOrPredCl hCondCl
        · intro hvp w hw
          simp only [hvp, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hValOrPredCl
          exact (FullValPredHolds_prune_iff allAdts canonDefs τs n nextIdx ρ live
            env newEnv rawVs subVs rfl hNewEnvLen hLen hSubLen hRhoIn hRhoOut actualPred [] w hValOrPredCl).mpr hw
        · intro w
          exact fullOpenExpr_prune_eq1_cons allAdts τs n live ρ rawVs subVs hAgree w hCondCl

private theorem resolveFullValPredArgs_filterEnvPureRhs
    (defPure : Nat → Bool) :
    ∀ (rawEnv : List VcBinderEntry) (rawVs : List Expr) (vas : List ValPredArg),
      resolveFullValPredArgs (filterEnvPureRhs defPure rawEnv) rawVs vas =
      resolveFullValPredArgs rawEnv rawVs vas := by
  have hGet : ∀ (es : List VcBinderEntry) (i : Nat),
      ((filterEnvPureRhs defPure es)[i]?).map (·.isPolyOrRef) =
        (es[i]?).map (·.isPolyOrRef) := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons ent rest ih =>
      intro i
      cases i with
      | zero =>
        dsimp only [filterEnvPureRhs, List.getElem?_cons_zero]
        cases ent.letRhs? with
        | none => rfl
        | some rhs => by_cases h : ent.isPolyOrRef <;> simp [h]
      | succ j => exact ih j
  intro rawEnv rawVs vas
  induction vas with
  | nil => rfl
  | cons va rest ih =>
    cases va with
    | unresolvable => rfl
    | globalDef _ =>
      dsimp only [resolveFullValPredArgs]
      rw [ih]
    | localBvar idx =>
      dsimp only [resolveFullValPredArgs]
      have hg := hGet rawEnv idx
      cases h1 : (filterEnvPureRhs defPure rawEnv)[idx]? with
      | none =>
        rw [h1] at hg
        cases h2 : rawEnv[idx]? with
        | none => rfl
        | some _ => rw [h2] at hg; cases hg
      | some ent1 =>
        rw [h1] at hg
        cases h2 : rawEnv[idx]? with
        | none => rw [h2] at hg; cases hg
        | some ent2 =>
          rw [h2, Option.map_some, Option.map_some, Option.some.injEq] at hg
          cases rawVs[idx]? with
          | none => rfl
          | some v =>
            dsimp only
            rw [hg, ih]

mutual
private theorem FullValPredHolds_filterEnvPureRhs
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool)
    (τs : List Ty) (rawEnv : List VcBinderEntry) (rawVs : List Expr) :
    ∀ (spec : ValPredSpec) (x : Expr),
      FullValPredHolds allAdts canonDefs τs (filterEnvPureRhs defPure rawEnv) rawVs spec x ↔
      FullValPredHolds allAdts canonDefs τs rawEnv rawVs spec x
  | .num | .str | .bool | .nothing | .anyVal => fun _ => Iff.rfl
  | .adtOther _ _ _ | .recordSeedOnly _ => fun _ => Iff.rfl
  | .list _ _ ep => fun x => by
    dsimp only [FullValPredHolds]
    constructor
    · intro h; induction h with
      | empty aid => exact .empty aid
      | @link aid _ hd tl hhd _ iht =>
        exact .link aid ((FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs ep hd).mp hhd) iht
    · intro h; induction h with
      | empty aid => exact .empty aid
      | @link aid _ hd tl hhd _ iht =>
        exact .link aid ((FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs ep hd).mpr hhd) iht
  | .record [] => fun _ => Iff.rfl
  | .record (f :: fs) => fun r =>
    and_congr Iff.rfl
      (FullValPredRecordFieldsHold_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs (f :: fs) r)
  | .refine base none _ _ => fun x =>
    FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs base x
  | .refine base (some _) _ valArgs => fun x => by
    dsimp only [FullValPredHolds]
    rw [resolveFullValPredArgs_filterEnvPureRhs]
    exact and_congr (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs base x) Iff.rfl

private theorem FullValPredRecordFieldsHold_filterEnvPureRhs
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool)
    (τs : List Ty) (rawEnv : List VcBinderEntry) (rawVs : List Expr) :
    ∀ (fs : List (PString × ValPredSpec)) (r : Expr),
      FullValPredRecordFieldsHold allAdts canonDefs τs (filterEnvPureRhs defPure rawEnv) rawVs fs r ↔
      FullValPredRecordFieldsHold allAdts canonDefs τs rawEnv rawVs fs r
  | [], _ => Iff.rfl
  | [(fnm, fp)], r => by
    dsimp only [FullValPredRecordFieldsHold]
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs fp fv).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs fp fv).mpr hfp⟩
  | (fnm, fp) :: f2 :: rest, r => by
    dsimp only [FullValPredRecordFieldsHold]
    refine and_congr ?_
      (FullValPredRecordFieldsHold_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs (f2 :: rest) r)
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs fp fv).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs fp fv).mpr hfp⟩
end

theorem filterEnvPureRhs_length (defPure : Nat → Bool) :
    ∀ (es : List VcBinderEntry), (filterEnvPureRhs defPure es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (filterEnvPureRhs_length defPure rest)

theorem filterEnvPureRhs_sound
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool)
    (τs : List Ty) (rawEnv : List VcBinderEntry) (rawVs : List Expr)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs) :
    let filtEnv := filterEnvPureRhs defPure rawEnv
    FullBindersHold allAdts canonDefs τs filtEnv rawVs filtEnv rawVs ∧
    (∀ ent ∈ filtEnv, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
      rtStoreFree defPure rhs = true) ∧
    (∀ spec w,
      FullValPredHolds allAdts canonDefs τs rawEnv rawVs spec w →
      FullValPredHolds allAdts canonDefs τs filtEnv rawVs spec w) := by
  have hAux : ∀ (bs : List VcBinderEntry) (vs : List Expr),
      FullBindersHold allAdts canonDefs τs rawEnv rawVs bs vs →
      FullBindersHold allAdts canonDefs τs (filterEnvPureRhs defPure rawEnv) rawVs
        (filterEnvPureRhs defPure bs) vs := by
    intro bs
    induction bs with
    | nil =>
      intro vs h
      cases vs with
      | nil => trivial
      | cons _ _ => exact False.elim h
    | cons ent rest ih =>
      intro vs h
      cases vs with
      | nil => exact False.elim h
      | cons v vRest =>
        rcases h with ⟨hHead, hTail⟩
        refine ⟨?_, ih vRest hTail⟩
        unfold FullBinderAt at hHead ⊢
        cases hRhs : ent.letRhs? with
        | none =>
          dsimp only [filterEnvPureRhs]
          by_cases hipr : ent.isPolyOrRef = true
          · simp only [hipr, ↓reduceIte] at hHead ⊢; exact hHead
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte, hRhs] at hHead ⊢
            exact (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs ent.predSpec v).mpr hHead
        | some rhs =>
          dsimp only [filterEnvPureRhs]
          simp only [hRhs] at hHead ⊢
          by_cases hipr : ent.isPolyOrRef = true
          · simp only [hipr, ↓reduceIte] at hHead ⊢; exact hHead
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
            by_cases hsf : exprStoreFreeGiven defPure rhs = true
            · simp only [hsf, ↓reduceIte]
              exact ⟨(FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs ent.predSpec v).mpr hHead.1, hHead.2⟩
            · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
              exact (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs ent.predSpec v).mpr hHead.1
  have hSf : ∀ (bs : List VcBinderEntry),
      ∀ ent ∈ filterEnvPureRhs defPure bs, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
        rtStoreFree defPure rhs = true := by
    intro bs
    induction bs with
    | nil => intro _ hm; cases hm
    | cons b rest ih =>
      intro ent hm hnp rhs hrhs
      dsimp only [filterEnvPureRhs] at hm
      rcases List.mem_cons.mp hm with rfl | htail
      · cases hbRhs : b.letRhs? with
        | none => simp [hbRhs] at hrhs
        | some r0 =>
          simp only [hbRhs] at hnp hrhs
          by_cases hipr : b.isPolyOrRef = true
          · simp [hipr] at hrhs
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hrhs
            by_cases hsf : exprStoreFreeGiven defPure r0 = true
            · simp only [hsf, ↓reduceIte, Option.some.injEq] at hrhs
              subst hrhs
              exact exprStoreFreeGiven_implies_param true defPure hsf
            · simp [hsf] at hrhs
      · exact ih ent htail hnp rhs hrhs
  exact ⟨hAux rawEnv rawVs hBinders, hSf rawEnv,
    fun spec w hw => (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure τs rawEnv rawVs spec w).mpr hw⟩

theorem filterPurePathFacts_sound
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool)
    (τs : List Ty) (rawVs : List Expr) (rawPathFacts : List VcPathFact)
    (hFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts) :
    let pureFacts := filterPurePathFacts defPure rawPathFacts
    FullPathFactsHold allAdts canonDefs τs rawVs pureFacts ∧
    (∀ pol c, VcPathFact.ifCond pol c ∈ pureFacts → rtStoreFree defPure c = true) ∧
    (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pureFacts →
      rtStoreFree defPure s = true) := by
  unfold filterPurePathFacts
  have hOrig := (FullPathFactsHold_iff_forall_mem allAdts canonDefs τs rawVs rawPathFacts).mp hFacts
  refine ⟨(FullPathFactsHold_iff_forall_mem allAdts canonDefs τs rawVs _).mpr
    (fun pf hm => hOrig pf (List.mem_filter.mp hm).1), ?_, ?_⟩
  · intro pol c hm
    have hsf := (List.mem_filter.mp hm).2
    dsimp only [isPathFactStoreFree] at hsf
    exact exprStoreFreeGiven_implies_param true defPure hsf
  · intro s aid vi ts fIdxs hm
    have hsf := (List.mem_filter.mp hm).2
    dsimp only [isPathFactStoreFree] at hsf
    exact exprStoreFreeGiven_implies_param true defPure hsf

end StaticPyretVerify
