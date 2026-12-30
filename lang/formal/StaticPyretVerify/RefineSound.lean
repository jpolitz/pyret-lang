import StaticPyretVerify.PureDefsBridge

namespace StaticPyretVerify

open StaticPyret

mutual
def isDataSkeleton : Expr → Bool
  | .lit _ => true
  | .fold _ e => isDataSkeleton e
  | .tuple (some _) es => isDataSkeletonList es
  | .adtCtor _ _ _ (some _) es => isDataSkeletonList es
  | .record (some _) fs => isDataSkeletonFields fs
  | .rowLit (some _) fs => isDataSkeletonFields fs
  | .tableLit (some _) _ _ rs => isDataSkeletonRows rs
  | _ => false

def isDataSkeletonList : List Expr → Bool
  | [] => true
  | e :: es => isDataSkeleton e && isDataSkeletonList es

def isDataSkeletonFields : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => isDataSkeleton e && isDataSkeletonFields fs

def isDataSkeletonRows : List (List Expr) → Bool
  | [] => true
  | r :: rs => isDataSkeletonList r && isDataSkeletonRows rs
end

mutual
theorem isDataSkeleton_isVal : ∀ (e : Expr), isDataSkeleton e = true → isVal e = true
  | .lit _, _ => rfl
  | .fold _ x, h => isDataSkeleton_isVal x h
  | .tuple (some _) es, h => isDataSkeletonList_isValList es h
  | .adtCtor _ _ _ (some _) es, h => isDataSkeletonList_isValList es h
  | .record (some _) fs, h => isDataSkeletonFields_isValFields fs h
  | .rowLit (some _) fs, h => isDataSkeletonFields_isValFields fs h
  | .tableLit (some _) _ _ rs, h => isDataSkeletonRows_isValRows rs h

theorem isDataSkeletonList_isValList : ∀ (es : List Expr), isDataSkeletonList es = true → isValList es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [isDataSkeletonList, Bool.and_eq_true] at h
    simp [isValList, isDataSkeleton_isVal e h.1, isDataSkeletonList_isValList es h.2]

theorem isDataSkeletonFields_isValFields :
    ∀ (fs : List (PString × Expr)), isDataSkeletonFields fs = true → isValFields fs = true
  | [], _ => rfl
  | (_, e) :: fs, h => by
    simp only [isDataSkeletonFields, Bool.and_eq_true] at h
    simp [isValFields, isDataSkeleton_isVal e h.1, isDataSkeletonFields_isValFields fs h.2]

theorem isDataSkeletonRows_isValRows :
    ∀ (rs : List (List Expr)), isDataSkeletonRows rs = true → isValRows rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [isDataSkeletonRows, Bool.and_eq_true] at h
    simp [isValRows, isDataSkeletonList_isValList r h.1, isDataSkeletonRows_isValRows rs h.2]
end

mutual
theorem isDataSkeleton_storeFreeParam (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (e : Expr), isDataSkeleton e = true → exprStoreFreeParam allowLoc defPure e = true
  | .lit _, _ => rfl
  | .fold _ x, h => isDataSkeleton_storeFreeParam allowLoc defPure x h
  | .tuple (some _) es, h => isDataSkeletonList_storeFreeParam allowLoc defPure es h
  | .adtCtor _ _ _ (some _) es, h => isDataSkeletonList_storeFreeParam allowLoc defPure es h
  | .record (some _) fs, h => isDataSkeletonFields_storeFreeParam allowLoc defPure fs h
  | .rowLit (some _) fs, h => isDataSkeletonFields_storeFreeParam allowLoc defPure fs h
  | .tableLit (some _) _ _ rs, h => isDataSkeletonRows_storeFreeParam allowLoc defPure rs h

theorem isDataSkeletonList_storeFreeParam (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (es : List Expr), isDataSkeletonList es = true → exprListStoreFreeParam allowLoc defPure es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [isDataSkeletonList, Bool.and_eq_true] at h
    simp [exprListStoreFreeParam, isDataSkeleton_storeFreeParam allowLoc defPure e h.1,
      isDataSkeletonList_storeFreeParam allowLoc defPure es h.2]

theorem isDataSkeletonFields_storeFreeParam (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)), isDataSkeletonFields fs = true → exprFieldsStoreFreeParam allowLoc defPure fs = true
  | [], _ => rfl
  | (_, e) :: fs, h => by
    simp only [isDataSkeletonFields, Bool.and_eq_true] at h
    simp [exprFieldsStoreFreeParam, isDataSkeleton_storeFreeParam allowLoc defPure e h.1,
      isDataSkeletonFields_storeFreeParam allowLoc defPure fs h.2]

theorem isDataSkeletonRows_storeFreeParam (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List Expr)), isDataSkeletonRows rs = true → exprRowsStoreFreeParam allowLoc defPure rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [isDataSkeletonRows, Bool.and_eq_true] at h
    simp [exprRowsStoreFreeParam, isDataSkeletonList_storeFreeParam allowLoc defPure r h.1,
      isDataSkeletonRows_storeFreeParam allowLoc defPure rs h.2]
end

theorem isDataSkeleton_rtStoreFree (defPure : Nat → Bool) {e : Expr}
    (h : isDataSkeleton e = true) : rtStoreFree defPure e = true :=
  isDataSkeleton_storeFreeParam true defPure e h

theorem isDataSkeleton_storeFreeGiven (defPure : Nat → Bool) {e : Expr}
    (h : isDataSkeleton e = true) : exprStoreFreeGiven defPure e = true := by
  rw [← exprStoreFreeParam_false_eq]
  exact isDataSkeleton_storeFreeParam false defPure e h

mutual
theorem isDataSkeleton_noTvarSelf : ∀ (e : Expr), isDataSkeleton e = true → noTvarSelf e = true
  | .lit _, _ => rfl
  | .fold _ x, h => isDataSkeleton_noTvarSelf x h
  | .tuple (some _) es, h => isDataSkeletonList_noTvarSelf es h
  | .adtCtor _ _ _ (some _) es, h => isDataSkeletonList_noTvarSelf es h
  | .record (some _) fs, h => isDataSkeletonFields_noTvarSelf fs h
  | .rowLit (some _) fs, h => isDataSkeletonFields_noTvarSelf fs h
  | .tableLit (some _) _ _ rs, h => isDataSkeletonRows_noTvarSelf rs h

theorem isDataSkeletonList_noTvarSelf :
    ∀ (es : List Expr), isDataSkeletonList es = true → noTvarSelfList es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [isDataSkeletonList, Bool.and_eq_true] at h
    simp [noTvarSelfList, isDataSkeleton_noTvarSelf e h.1, isDataSkeletonList_noTvarSelf es h.2]

theorem isDataSkeletonFields_noTvarSelf :
    ∀ (fs : List (PString × Expr)), isDataSkeletonFields fs = true → noTvarSelfFields fs = true
  | [], _ => rfl
  | (_, e) :: fs, h => by
    simp only [isDataSkeletonFields, Bool.and_eq_true] at h
    simp [noTvarSelfFields, isDataSkeleton_noTvarSelf e h.1, isDataSkeletonFields_noTvarSelf fs h.2]

theorem isDataSkeletonRows_noTvarSelf :
    ∀ (rs : List (List Expr)), isDataSkeletonRows rs = true → noTvarSelfRows rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [isDataSkeletonRows, Bool.and_eq_true] at h
    simp [noTvarSelfRows, isDataSkeletonList_noTvarSelf r h.1, isDataSkeletonRows_noTvarSelf rs h.2]
end

mutual
theorem isDataSkeleton_noFreeBvars (Δ : Adts) (nv : Nat) :
    ∀ (e : Expr), isDataSkeleton e = true → noFreeBvars Δ nv e = true
  | .lit _, _ => rfl
  | .fold _ x, h => isDataSkeleton_noFreeBvars Δ nv x h
  | .tuple (some _) es, h => isDataSkeletonList_noFreeBvars Δ nv es h
  | .adtCtor _ _ _ (some _) es, h => isDataSkeletonList_noFreeBvars Δ nv es h
  | .record (some _) fs, h => isDataSkeletonFields_noFreeBvars Δ nv fs h
  | .rowLit (some _) fs, h => isDataSkeletonFields_noFreeBvars Δ nv fs h
  | .tableLit (some _) _ _ rs, h => isDataSkeletonRows_noFreeBvars Δ nv rs h

theorem isDataSkeletonList_noFreeBvars (Δ : Adts) (nv : Nat) :
    ∀ (es : List Expr), isDataSkeletonList es = true → noFreeBvarsList Δ nv es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [isDataSkeletonList, Bool.and_eq_true] at h
    simp [noFreeBvarsList, isDataSkeleton_noFreeBvars Δ nv e h.1, isDataSkeletonList_noFreeBvars Δ nv es h.2]

theorem isDataSkeletonFields_noFreeBvars (Δ : Adts) (nv : Nat) :
    ∀ (fs : List (PString × Expr)), isDataSkeletonFields fs = true → noFreeBvarsFields Δ nv fs = true
  | [], _ => rfl
  | (_, e) :: fs, h => by
    simp only [isDataSkeletonFields, Bool.and_eq_true] at h
    simp [noFreeBvarsFields, isDataSkeleton_noFreeBvars Δ nv e h.1, isDataSkeletonFields_noFreeBvars Δ nv fs h.2]

theorem isDataSkeletonRows_noFreeBvars (Δ : Adts) (nv : Nat) :
    ∀ (rs : List (List Expr)), isDataSkeletonRows rs = true → noFreeBvarsRows Δ nv rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [isDataSkeletonRows, Bool.and_eq_true] at h
    simp [noFreeBvarsRows, isDataSkeletonList_noFreeBvars Δ nv r h.1, isDataSkeletonRows_noFreeBvars Δ nv rs h.2]
end

theorem isDataSkeleton_rename_id (Δ : Adts) (ρ : Nat → Nat) {e : Expr}
    (h : isDataSkeleton e = true) : rename Δ ρ e = e :=
  rename_closed_id Δ ρ (isDataSkeleton_noFreeBvars Δ 0 e h)

theorem isDataSkeleton_subst_id (Δ : Adts) (σ : Nat → Expr) {e : Expr}
    (h : isDataSkeleton e = true) : subst Δ σ e = e :=
  subst_closed_id Δ σ (isDataSkeleton_noFreeBvars Δ 0 e h)

mutual
theorem isDataSkeleton_renameAllExpr :
    ∀ (e : Expr) (ρT ρK ρR : Nat → Nat), isDataSkeleton (renameAllExpr ρT ρK ρR e) = isDataSkeleton e
  | .lit _, _, _, _ => rfl
  | .fold _ x, ρT, ρK, ρR => isDataSkeleton_renameAllExpr x ρT ρK ρR
  | .tuple al es, ρT, ρK, ρR => by
    cases al <;> simp [renameAllExpr, isDataSkeleton, isDataSkeletonList_renameAllExprList es ρT ρK ρR]
  | .adtCtor _ _ _ al es, ρT, ρK, ρR => by
    cases al <;> simp [renameAllExpr, isDataSkeleton, isDataSkeletonList_renameAllExprList es ρT ρK ρR]
  | .record al fs, ρT, ρK, ρR | .rowLit al fs, ρT, ρK, ρR => by
    cases al <;> simp [renameAllExpr, isDataSkeleton, isDataSkeletonFields_renameAllExprFields fs ρT ρK ρR]
  | .tableLit al _ _ rs, ρT, ρK, ρR => by
    cases al <;> simp [renameAllExpr, isDataSkeleton, isDataSkeletonRows_renameAllExprRows rs ρT ρK ρR]
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lam _ _, _, _, _ | .recLam _ _ _ _, _, _, _
  | .letrec _ _ _, _, _, _ | .methVal _ _, _, _, _ | .tyLam _, _, _, _ | .tyApp _ _, _, _, _
  | .keyLam _ _, _, _, _ | .keyApp _ _, _, _, _ | .rowLam _ _, _, _, _ | .rowApp _ _, _, _, _
  | .unfold _, _, _, _ | .tupleGet _ _, _, _, _ | .recExtend _ _, _, _, _ | .instFields _ _, _, _, _
  | .getField _ _, _, _, _ | .getFieldDirect _ _, _, _, _ | .rowLit1 _ _, _, _, _ | .rowGet _ _, _, _, _
  | .rowHas _ _, _, _, _ | .rowColCount _, _, _, _ | .rowColNameN _ _, _, _, _
  | .tableEmpty1 _ _, _, _, _ | .tableEmptyFromRow _, _, _, _ | .tableLen _, _, _, _
  | .tableColCount _, _, _, _ | .tableColNameN _ _, _, _, _ | .tableRowN _ _, _, _, _
  | .tableCell _ _ _, _, _, _ | .tableCellIndex _ _ _, _, _, _ | .tableRow _ _, _, _, _
  | .tableEmpty _, _, _, _ | .tableAddRow _ _, _, _, _ | .tableStack _ _, _, _, _
  | .tableHConcat _ _, _, _, _ | .tableReplaceCol _ _ _, _, _, _ | .tableDrop _ _, _, _, _
  | .tableRename _ _ _, _, _, _ | .tableSelect _ _, _, _, _
  | .refVal _, _, _, _ | .allocRef _ _, _, _, _ | .allocUninit _, _, _, _ | .deref _, _, _, _ | .setRef _ _, _, _, _
  | .arrVal _, _, _, _ | .rawArrayLit _ _, _, _, _ | .rawArrayOf _ _ _, _, _, _
  | .rawArrayGet _ _, _, _, _ | .rawArraySet _ _ _, _, _, _ | .rawArrayLen _, _, _, _
  | .cases_ _ _ _ _ _ _, _, _, _ | .isAdt _ _, _, _, _ | .isVariant _ _ _, _, _, _ | .asTag _ _ _, _, _, _
  | .app _ _, _, _, _ | .primApp _ _, _, _, _ | .eqStep _ _ _ _, _, _, _
  | .let_ _ _ _, _, _, _ | .if_ _ _ _, _, _, _ | .seq _ _, _, _, _ | .sub _ _, _, _, _
  | .tryCatch _ _, _, _, _ | .raise _, _, _, _ | .refineCast _ _ _ _, _, _, _ | .refineCheck _ _ _ _, _, _, _ => rfl

theorem isDataSkeletonList_renameAllExprList :
    ∀ (es : List Expr) (ρT ρK ρR : Nat → Nat),
      isDataSkeletonList (renameAllExprList ρT ρK ρR es) = isDataSkeletonList es
  | [], _, _, _ => rfl
  | e :: es, ρT, ρK, ρR => by
    simp [renameAllExprList, isDataSkeletonList, isDataSkeleton_renameAllExpr e ρT ρK ρR,
      isDataSkeletonList_renameAllExprList es ρT ρK ρR]

theorem isDataSkeletonFields_renameAllExprFields :
    ∀ (fs : List (PString × Expr)) (ρT ρK ρR : Nat → Nat),
      isDataSkeletonFields (renameAllExprFields ρT ρK ρR fs) = isDataSkeletonFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, ρT, ρK, ρR => by
    simp [renameAllExprFields, isDataSkeletonFields, isDataSkeleton_renameAllExpr e ρT ρK ρR,
      isDataSkeletonFields_renameAllExprFields fs ρT ρK ρR]

theorem isDataSkeletonRows_renameAllExprRows :
    ∀ (rs : List (List Expr)) (ρT ρK ρR : Nat → Nat),
      isDataSkeletonRows (renameAllExprRows ρT ρK ρR rs) = isDataSkeletonRows rs
  | [], _, _, _ => rfl
  | r :: rs, ρT, ρK, ρR => by
    simp [renameAllExprRows, isDataSkeletonRows, isDataSkeletonList_renameAllExprList r ρT ρK ρR,
      isDataSkeletonRows_renameAllExprRows rs ρT ρK ρR]
end

mutual
theorem isDataSkeleton_substAllExpr :
    ∀ (e : Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isDataSkeleton (substAllExpr σT σK σR e) = isDataSkeleton e
  | .lit _, _, _, _ => rfl
  | .fold _ x, σT, σK, σR => isDataSkeleton_substAllExpr x σT σK σR
  | .tuple al es, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isDataSkeleton, isDataSkeletonList_substAllExprList es σT σK σR]
  | .adtCtor _ _ _ al es, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isDataSkeleton, isDataSkeletonList_substAllExprList es σT σK σR]
  | .record al fs, σT, σK, σR | .rowLit al fs, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isDataSkeleton, isDataSkeletonFields_substAllExprFields fs σT σK σR]
  | .tableLit al _ _ rs, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isDataSkeleton, isDataSkeletonRows_substAllExprRows rs σT σK σR]
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lam _ _, _, _, _ | .recLam _ _ _ _, _, _, _
  | .letrec _ _ _, _, _, _ | .methVal _ _, _, _, _ | .tyLam _, _, _, _ | .tyApp _ _, _, _, _
  | .keyLam _ _, _, _, _ | .keyApp _ _, _, _, _ | .rowLam _ _, _, _, _ | .rowApp _ _, _, _, _
  | .unfold _, _, _, _ | .tupleGet _ _, _, _, _ | .recExtend _ _, _, _, _ | .instFields _ _, _, _, _
  | .getField _ _, _, _, _ | .getFieldDirect _ _, _, _, _ | .rowLit1 _ _, _, _, _ | .rowGet _ _, _, _, _
  | .rowHas _ _, _, _, _ | .rowColCount _, _, _, _ | .rowColNameN _ _, _, _, _
  | .tableEmpty1 _ _, _, _, _ | .tableEmptyFromRow _, _, _, _ | .tableLen _, _, _, _
  | .tableColCount _, _, _, _ | .tableColNameN _ _, _, _, _ | .tableRowN _ _, _, _, _
  | .tableCell _ _ _, _, _, _ | .tableCellIndex _ _ _, _, _, _ | .tableRow _ _, _, _, _
  | .tableEmpty _, _, _, _ | .tableAddRow _ _, _, _, _ | .tableStack _ _, _, _, _
  | .tableHConcat _ _, _, _, _ | .tableReplaceCol _ _ _, _, _, _ | .tableDrop _ _, _, _, _
  | .tableRename _ _ _, _, _, _ | .tableSelect _ _, _, _, _
  | .refVal _, _, _, _ | .allocRef _ _, _, _, _ | .allocUninit _, _, _, _ | .deref _, _, _, _ | .setRef _ _, _, _, _
  | .arrVal _, _, _, _ | .rawArrayLit _ _, _, _, _ | .rawArrayOf _ _ _, _, _, _
  | .rawArrayGet _ _, _, _, _ | .rawArraySet _ _ _, _, _, _ | .rawArrayLen _, _, _, _
  | .cases_ _ _ _ _ _ _, _, _, _ | .isAdt _ _, _, _, _ | .isVariant _ _ _, _, _, _ | .asTag _ _ _, _, _, _
  | .app _ _, _, _, _ | .primApp _ _, _, _, _ | .eqStep _ _ _ _, _, _, _
  | .let_ _ _ _, _, _, _ | .if_ _ _ _, _, _, _ | .seq _ _, _, _, _ | .sub _ _, _, _, _
  | .tryCatch _ _, _, _, _ | .raise _, _, _, _ | .refineCast _ _ _ _, _, _, _ | .refineCheck _ _ _ _, _, _, _ => rfl

theorem isDataSkeletonList_substAllExprList :
    ∀ (es : List Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isDataSkeletonList (substAllExprList σT σK σR es) = isDataSkeletonList es
  | [], _, _, _ => rfl
  | e :: es, σT, σK, σR => by
    simp [substAllExprList, isDataSkeletonList, isDataSkeleton_substAllExpr e σT σK σR,
      isDataSkeletonList_substAllExprList es σT σK σR]

theorem isDataSkeletonFields_substAllExprFields :
    ∀ (fs : List (PString × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isDataSkeletonFields (substAllExprFields σT σK σR fs) = isDataSkeletonFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, σT, σK, σR => by
    simp [substAllExprFields, isDataSkeletonFields, isDataSkeleton_substAllExpr e σT σK σR,
      isDataSkeletonFields_substAllExprFields fs σT σK σR]

theorem isDataSkeletonRows_substAllExprRows :
    ∀ (rs : List (List Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isDataSkeletonRows (substAllExprRows σT σK σR rs) = isDataSkeletonRows rs
  | [], _, _, _ => rfl
  | r :: rs, σT, σK, σR => by
    simp [substAllExprRows, isDataSkeletonRows, isDataSkeletonList_substAllExprList r σT σK σR,
      isDataSkeletonRows_substAllExprRows rs σT σK σR]
end

mutual
theorem isDataSkeleton_rename (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat), isDataSkeleton (rename Δ ρ e) = isDataSkeleton e
  | .lit _, _ => rfl
  | .fold _ x, ρ => isDataSkeleton_rename Δ x ρ
  | .tuple al es, ρ => by
    cases al <;> simp [rename, isDataSkeleton, isDataSkeletonList_renameExprs Δ es ρ]
  | .adtCtor _ _ _ al es, ρ => by
    cases al <;> simp [rename, isDataSkeleton, isDataSkeletonList_renameExprs Δ es ρ]
  | .record al fs, ρ | .rowLit al fs, ρ => by
    cases al <;> simp [rename, isDataSkeleton, isDataSkeletonFields_renameFields Δ fs ρ]
  | .tableLit al _ _ rs, ρ => by
    cases al <;> simp [rename, isDataSkeleton, isDataSkeletonRows_renameRows Δ rs ρ]
  | .bvar _, _ | .gvar _, _ | .lam _ _, _ | .recLam _ _ _ _, _
  | .letrec _ _ _, _ | .methVal _ _, _ | .tyLam _, _ | .tyApp _ _, _
  | .keyLam _ _, _ | .keyApp _ _, _ | .rowLam _ _, _ | .rowApp _ _, _
  | .unfold _, _ | .tupleGet _ _, _ | .recExtend _ _, _ | .instFields _ _, _
  | .getField _ _, _ | .getFieldDirect _ _, _ | .rowLit1 _ _, _ | .rowGet _ _, _
  | .rowHas _ _, _ | .rowColCount _, _ | .rowColNameN _ _, _
  | .tableEmpty1 _ _, _ | .tableEmptyFromRow _, _ | .tableLen _, _
  | .tableColCount _, _ | .tableColNameN _ _, _ | .tableRowN _ _, _
  | .tableCell _ _ _, _ | .tableCellIndex _ _ _, _ | .tableRow _ _, _
  | .tableEmpty _, _ | .tableAddRow _ _, _ | .tableStack _ _, _
  | .tableHConcat _ _, _ | .tableReplaceCol _ _ _, _ | .tableDrop _ _, _
  | .tableRename _ _ _, _ | .tableSelect _ _, _
  | .refVal _, _ | .allocRef _ _, _ | .allocUninit _, _ | .deref _, _ | .setRef _ _, _
  | .arrVal _, _ | .rawArrayLit _ _, _ | .rawArrayOf _ _ _, _
  | .rawArrayGet _ _, _ | .rawArraySet _ _ _, _ | .rawArrayLen _, _
  | .cases_ _ _ _ _ _ _, _ | .isAdt _ _, _ | .isVariant _ _ _, _ | .asTag _ _ _, _
  | .app _ _, _ | .primApp _ _, _ | .eqStep _ _ _ _, _
  | .let_ _ _ _, _ | .if_ _ _ _, _ | .seq _ _, _ | .sub _ _, _
  | .tryCatch _ _, _ | .raise _, _ | .refineCast _ _ _ _, _ | .refineCheck _ _ _ _, _ => rfl

theorem isDataSkeletonList_renameExprs (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat), isDataSkeletonList (renameExprs Δ ρ es) = isDataSkeletonList es
  | [], _ => rfl
  | e :: es, ρ => by
    simp [renameExprs, isDataSkeletonList, isDataSkeleton_rename Δ e ρ, isDataSkeletonList_renameExprs Δ es ρ]

theorem isDataSkeletonFields_renameFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat),
      isDataSkeletonFields (renameFields Δ ρ fs) = isDataSkeletonFields fs
  | [], _ => rfl
  | (_, e) :: fs, ρ => by
    simp [renameFields, isDataSkeletonFields, isDataSkeleton_rename Δ e ρ, isDataSkeletonFields_renameFields Δ fs ρ]

theorem isDataSkeletonRows_renameRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat),
      isDataSkeletonRows (renameRows Δ ρ rs) = isDataSkeletonRows rs
  | [], _ => rfl
  | r :: rs, ρ => by
    simp [renameRows, isDataSkeletonRows, isDataSkeletonList_renameExprs Δ r ρ, isDataSkeletonRows_renameRows Δ rs ρ]
end

mutual
theorem isDataSkeleton_subst_of_isVal (Δ : Adts) :
    ∀ (e : Expr) (σ : Nat → Expr), isVal e = true → isDataSkeleton (subst Δ σ e) = isDataSkeleton e
  | .bvar _, _, hv => by cases hv
  | .lit _, _, _ => rfl
  | .fold _ x, σ, hv => isDataSkeleton_subst_of_isVal Δ x σ hv
  | .tuple none _, _, hv => by cases hv
  | .tuple (some _) es, σ, hv => isDataSkeletonList_substExprs_of_isVal Δ es σ hv
  | .adtCtor _ _ _ none _, _, hv => by cases hv
  | .adtCtor _ _ _ (some _) es, σ, hv => isDataSkeletonList_substExprs_of_isVal Δ es σ hv
  | .record none _, _, hv | .rowLit none _, _, hv => by cases hv
  | .record (some _) fs, σ, hv | .rowLit (some _) fs, σ, hv =>
    isDataSkeletonFields_substFields_of_isVal Δ fs σ hv
  | .tableLit none _ _ _, _, hv => by cases hv
  | .tableLit (some _) _ _ rs, σ, hv => isDataSkeletonRows_substRows_of_isVal Δ rs σ hv
  | .gvar _, _, _ | .lam _ _, _, _ | .recLam _ _ _ _, _, _
  | .letrec _ _ _, _, _ | .methVal _ _, _, _ | .tyLam _, _, _ | .tyApp _ _, _, _
  | .keyLam _ _, _, _ | .keyApp _ _, _, _ | .rowLam _ _, _, _ | .rowApp _ _, _, _
  | .unfold _, _, _ | .tupleGet _ _, _, _ | .recExtend _ _, _, _ | .instFields _ _, _, _
  | .getField _ _, _, _ | .getFieldDirect _ _, _, _ | .rowLit1 _ _, _, _ | .rowGet _ _, _, _
  | .rowHas _ _, _, _ | .rowColCount _, _, _ | .rowColNameN _ _, _, _
  | .tableEmpty1 _ _, _, _ | .tableEmptyFromRow _, _, _ | .tableLen _, _, _
  | .tableColCount _, _, _ | .tableColNameN _ _, _, _ | .tableRowN _ _, _, _
  | .tableCell _ _ _, _, _ | .tableCellIndex _ _ _, _, _ | .tableRow _ _, _, _
  | .tableEmpty _, _, _ | .tableAddRow _ _, _, _ | .tableStack _ _, _, _
  | .tableHConcat _ _, _, _ | .tableReplaceCol _ _ _, _, _ | .tableDrop _ _, _, _
  | .tableRename _ _ _, _, _ | .tableSelect _ _, _, _
  | .refVal _, _, _ | .allocRef _ _, _, _ | .allocUninit _, _, _ | .deref _, _, _ | .setRef _ _, _, _
  | .arrVal _, _, _ | .rawArrayLit _ _, _, _ | .rawArrayOf _ _ _, _, _
  | .rawArrayGet _ _, _, _ | .rawArraySet _ _ _, _, _ | .rawArrayLen _, _, _
  | .cases_ _ _ _ _ _ _, _, _ | .isAdt _ _, _, _ | .isVariant _ _ _, _, _ | .asTag _ _ _, _, _
  | .app _ _, _, _ | .primApp _ _, _, _ | .eqStep _ _ _ _, _, _
  | .let_ _ _ _, _, _ | .if_ _ _ _, _, _ | .seq _ _, _, _ | .sub _ _, _, _
  | .tryCatch _ _, _, _ | .raise _, _, _ | .refineCast _ _ _ _, _, _ | .refineCheck _ _ _ _, _, _ => rfl

theorem isDataSkeletonList_substExprs_of_isVal (Δ : Adts) :
    ∀ (es : List Expr) (σ : Nat → Expr), isValList es = true → isDataSkeletonList (substExprs Δ σ es) = isDataSkeletonList es
  | [], _, _ => rfl
  | e :: es, σ, hv => by
    simp only [isValList, Bool.and_eq_true] at hv
    simp [substExprs, isDataSkeletonList, isDataSkeleton_subst_of_isVal Δ e σ hv.1,
      isDataSkeletonList_substExprs_of_isVal Δ es σ hv.2]

theorem isDataSkeletonFields_substFields_of_isVal (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (σ : Nat → Expr),
      isValFields fs = true → isDataSkeletonFields (substFields Δ σ fs) = isDataSkeletonFields fs
  | [], _, _ => rfl
  | (_, e) :: fs, σ, hv => by
    simp only [isValFields, Bool.and_eq_true] at hv
    simp [substFields, isDataSkeletonFields, isDataSkeleton_subst_of_isVal Δ e σ hv.1,
      isDataSkeletonFields_substFields_of_isVal Δ fs σ hv.2]

theorem isDataSkeletonRows_substRows_of_isVal (Δ : Adts) :
    ∀ (rs : List (List Expr)) (σ : Nat → Expr),
      isValRows rs = true → isDataSkeletonRows (substRows Δ σ rs) = isDataSkeletonRows rs
  | [], _, _ => rfl
  | r :: rs, σ, hv => by
    simp only [isValRows, Bool.and_eq_true] at hv
    simp [substRows, isDataSkeletonRows, isDataSkeletonList_substExprs_of_isVal Δ r σ hv.1,
      isDataSkeletonRows_substRows_of_isVal Δ rs σ hv.2]
end

inductive SubChain (target : Expr) : Expr → Prop where
  | base : SubChain target target
  | sub {e : Expr} (t : Ty) : SubChain target e → SubChain target (.sub e t)

inductive PredFnChain (predIdx : Nat) : Nat → Expr → Prop where
  | gvar : PredFnChain predIdx 0 (.gvar predIdx)
  | sub {k : Nat} {e : Expr} (t : Ty) : PredFnChain predIdx k e → PredFnChain predIdx k (.sub e t)
  | tyApp {k : Nat} {e : Expr} (t : Ty) : PredFnChain predIdx k e → PredFnChain predIdx (k + 1) (.tyApp e t)

def CastCondShape (predIdx k : Nat) (cond : Expr) : Prop :=
  ∃ fn arg, SubChain (.app fn [arg]) cond ∧ PredFnChain predIdx k fn ∧ SubChain (.bvar 0) arg

theorem peelSubOnly_subChain : ∀ (e : Expr), SubChain (peelSubOnly e) e
  | .sub x t => .sub t (peelSubOnly_subChain x)
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyLam _ | .tyApp _ _ | .keyLam _ _ | .keyApp _ _ | .rowLam _ _ | .rowApp _ _
  | .fold _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _ | .record _ _ | .recExtend _ _
  | .instFields _ _ | .getField _ _ | .getFieldDirect _ _ | .rowLit _ _ | .rowLit1 _ _
  | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _ | .tableLit _ _ _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _
  | .rawArraySet _ _ _ | .rawArrayLen _ | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _
  | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _
  | .let_ _ _ _ | .if_ _ _ _ | .seq _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => .base

theorem extractPredFnGvar_predFnChain :
    ∀ {fn : Expr} {predIdx : Nat} {ts : List Ty},
      extractPredFnGvar fn = some (predIdx, ts) → PredFnChain predIdx ts.length fn
  | .gvar idx, predIdx, ts, h => by
    simp only [extractPredFnGvar, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .gvar
  | .sub x t, predIdx, ts, h =>
    .sub t (extractPredFnGvar_predFnChain h)
  | .tyApp x t, predIdx, ts, h => by
    simp only [extractPredFnGvar] at h
    cases hx : extractPredFnGvar x with
    | none => simp [hx] at h
    | some pair =>
      rcases pair with ⟨idx0, acc0⟩
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [List.length_append]
      exact .tyApp t (extractPredFnGvar_predFnChain hx)
  | .bvar _, _, _, h | .lit _, _, _, h | .lam _ _, _, _, h | .recLam _ _ _ _, _, _, h
  | .letrec _ _ _, _, _, h | .methVal _ _, _, _, h | .tyLam _, _, _, h
  | .keyLam _ _, _, _, h | .keyApp _ _, _, _, h | .rowLam _ _, _, _, h | .rowApp _ _, _, _, h
  | .fold _ _, _, _, h | .unfold _, _, _, h | .tuple _ _, _, _, h | .tupleGet _ _, _, _, h
  | .record _ _, _, _, h | .recExtend _ _, _, _, h | .instFields _ _, _, _, h
  | .getField _ _, _, _, h | .getFieldDirect _ _, _, _, h | .rowLit _ _, _, _, h | .rowLit1 _ _, _, _, h
  | .rowGet _ _, _, _, h | .rowHas _ _, _, _, h | .rowColCount _, _, _, h | .rowColNameN _ _, _, _, h
  | .tableLit _ _ _ _, _, _, h | .tableEmpty1 _ _, _, _, h | .tableEmptyFromRow _, _, _, h
  | .tableLen _, _, _, h | .tableColCount _, _, _, h | .tableColNameN _ _, _, _, h | .tableRowN _ _, _, _, h
  | .tableCell _ _ _, _, _, h | .tableCellIndex _ _ _, _, _, h | .tableRow _ _, _, _, h
  | .tableEmpty _, _, _, h | .tableAddRow _ _, _, _, h | .tableStack _ _, _, _, h | .tableHConcat _ _, _, _, h
  | .tableReplaceCol _ _ _, _, _, h | .tableDrop _ _, _, _, h | .tableRename _ _ _, _, _, h
  | .tableSelect _ _, _, _, h | .refVal _, _, _, h | .allocRef _ _, _, _, h | .allocUninit _, _, _, h
  | .deref _, _, _, h | .setRef _ _, _, _, h | .arrVal _, _, _, h | .rawArrayLit _ _, _, _, h
  | .rawArrayOf _ _ _, _, _, h | .rawArrayGet _ _, _, _, h | .rawArraySet _ _ _, _, _, h
  | .rawArrayLen _, _, _, h | .adtCtor _ _ _ _ _, _, _, h | .cases_ _ _ _ _ _ _, _, _, h
  | .isAdt _ _, _, _, h | .isVariant _ _ _, _, _, h | .asTag _ _ _, _, _, h
  | .app _ _, _, _, h | .primApp _ _, _, _, h | .eqStep _ _ _ _, _, _, h
  | .let_ _ _ _, _, _, h | .if_ _ _ _, _, _, h | .seq _ _, _, _, h
  | .tryCatch _ _, _, _, h | .raise _, _, _, h
  | .refineCast _ _ _ _, _, _, h | .refineCheck _ _ _ _, _, _, h => by cases h

private theorem tyEqList_length : ∀ {xs ys : List Ty}, tyEqList xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqList] at h
  | _ :: _, [], h => by simp [tyEqList] at h
  | _ :: xs, _ :: ys, h => by
    simp only [tyEqList, Bool.and_eq_true] at h
    exact congrArg (· + 1) (tyEqList_length h.2)

theorem checkRefineCastCond_to_shape {rd : RefineDecl} {args : List (Variance × Ty)}
    {valArgs : List ValIndex} {cond : Expr} {predIdx : Nat}
    (hvp : rd.valParamTys = [])
    (hp : rd.predDefIdx = some predIdx)
    (hargs : args.length = rd.variances.length)
    (hvas : valArgs.length = rd.valParamTys.length)
    (hchk : checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true) :
    CastCondShape predIdx rd.variances.length cond := by
  have hvasNil : valArgs = [] := List.eq_nil_of_length_eq_zero (by rw [hvas, hvp]; rfl)
  subst hvasNil
  unfold checkRefineCastCond at hchk
  rw [hp] at hchk
  dsimp only at hchk
  cases hpeel : peelSubOnly cond with
  | app fn callArgs =>
    rw [hpeel] at hchk
    dsimp only at hchk
    cases hfn : extractPredFnGvar fn with
    | none => simp [hfn] at hchk
    | some pair =>
      rcases pair with ⟨fnIdx, fnTyArgs⟩
      rw [hfn] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨rfl, htyEq⟩, hmatch⟩
      cases callArgs with
      | nil => simp [matchCastValArgs] at hmatch
      | cons arg rest =>
        cases rest with
        | cons _ _ => simp [matchCastValArgs] at hmatch
        | nil =>
          unfold matchCastValArgs at hmatch
          cases harg : peelSubOnly arg <;> rw [harg] at hmatch <;> try cases hmatch
          rename_i bidx
          cases bidx with
          | succ _ => cases hmatch
          | zero =>
            have hlen : fnTyArgs.length = rd.variances.length := by
              rw [tyEqList_length htyEq, List.length_map, List.length_map, hargs]
            have hc1 : SubChain (.app fn [arg]) cond := hpeel ▸ peelSubOnly_subChain cond
            have hc2 : PredFnChain fnIdx rd.variances.length fn :=
              hlen ▸ extractPredFnGvar_predFnChain hfn
            have hc3 : SubChain (.bvar 0) arg := harg ▸ peelSubOnly_subChain arg
            exact ⟨fn, arg, hc1, hc2, hc3⟩
  | _ => rw [hpeel] at hchk; cases hchk

theorem SubChain.renameAll {target e : Expr} (ρT ρK ρR : Nat → Nat)
    (h : SubChain target e) : SubChain (renameAllExpr ρT ρK ρR target) (renameAllExpr ρT ρK ρR e) := by
  induction h with
  | base => exact .base
  | sub t _ ih => exact .sub (StaticPyret.renameAll ρT ρK ρR t) ih

theorem SubChain.substAll {target e : Expr} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (h : SubChain target e) : SubChain (substAllExpr σT σK σR target) (substAllExpr σT σK σR e) := by
  induction h with
  | base => exact .base
  | sub t _ ih => exact .sub (StaticPyret.substAll σT σK σR t) ih

theorem SubChain.rename {target e : Expr} (Δ : Adts) (ρ : Nat → Nat)
    (h : SubChain target e) : SubChain (StaticPyret.rename Δ ρ target) (StaticPyret.rename Δ ρ e) := by
  induction h with
  | base => exact .base
  | sub t _ ih => exact .sub t ih

theorem SubChain.subst {target e : Expr} (Δ : Adts) (σ : Nat → Expr)
    (h : SubChain target e) : SubChain (StaticPyret.subst Δ σ target) (StaticPyret.subst Δ σ e) := by
  induction h with
  | base => exact .base
  | sub t _ ih => exact .sub t ih

theorem PredFnChain.renameAll {predIdx k : Nat} {fn : Expr} (ρT ρK ρR : Nat → Nat)
    (h : PredFnChain predIdx k fn) : PredFnChain predIdx k (renameAllExpr ρT ρK ρR fn) := by
  induction h with
  | gvar => exact .gvar
  | sub t _ ih => exact .sub (StaticPyret.renameAll ρT ρK ρR t) ih
  | tyApp t _ ih => exact .tyApp (StaticPyret.renameAll ρT ρK ρR t) ih

theorem PredFnChain.substAll {predIdx k : Nat} {fn : Expr}
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (h : PredFnChain predIdx k fn) : PredFnChain predIdx k (substAllExpr σT σK σR fn) := by
  induction h with
  | gvar => exact .gvar
  | sub t _ ih => exact .sub (StaticPyret.substAll σT σK σR t) ih
  | tyApp t _ ih => exact .tyApp (StaticPyret.substAll σT σK σR t) ih

theorem PredFnChain.rename_id {predIdx k : Nat} {fn : Expr} (Δ : Adts) (ρ : Nat → Nat)
    (h : PredFnChain predIdx k fn) : StaticPyret.rename Δ ρ fn = fn := by
  induction h with
  | gvar => rfl
  | sub _ _ ih => simp [StaticPyret.rename, ih]
  | tyApp _ _ ih => simp [StaticPyret.rename, ih]

theorem PredFnChain.subst_id {predIdx k : Nat} {fn : Expr} (Δ : Adts) (σ : Nat → Expr)
    (h : PredFnChain predIdx k fn) : StaticPyret.subst Δ σ fn = fn := by
  induction h with
  | gvar => rfl
  | sub _ _ ih => simp [StaticPyret.subst, ih]
  | tyApp _ _ ih => simp [StaticPyret.subst, ih]

theorem CastCondShape.renameAll {predIdx k : Nat} {cond : Expr} (ρT ρK ρR : Nat → Nat)
    (h : CastCondShape predIdx k cond) : CastCondShape predIdx k (renameAllExpr ρT ρK ρR cond) := by
  rcases h with ⟨fn, arg, h1, h2, h3⟩
  exact ⟨renameAllExpr ρT ρK ρR fn, renameAllExpr ρT ρK ρR arg,
    h1.renameAll ρT ρK ρR, h2.renameAll ρT ρK ρR, h3.renameAll ρT ρK ρR⟩

theorem CastCondShape.substAll {predIdx k : Nat} {cond : Expr}
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (h : CastCondShape predIdx k cond) : CastCondShape predIdx k (substAllExpr σT σK σR cond) := by
  rcases h with ⟨fn, arg, h1, h2, h3⟩
  exact ⟨substAllExpr σT σK σR fn, substAllExpr σT σK σR arg,
    h1.substAll σT σK σR, h2.substAll σT σK σR, h3.substAll σT σK σR⟩

theorem CastCondShape.rename_lift1 {predIdx k : Nat} {cond : Expr} (Δ : Adts) (ρ : Nat → Nat)
    (h : CastCondShape predIdx k cond) : CastCondShape predIdx k (StaticPyret.rename Δ (liftRen 1 ρ) cond) := by
  rcases h with ⟨fn, arg, h1, h2, h3⟩
  refine ⟨fn, StaticPyret.rename Δ (liftRen 1 ρ) arg, ?_, h2, ?_⟩
  · have hc := h1.rename Δ (liftRen 1 ρ)
    dsimp only [StaticPyret.rename, renameExprs] at hc
    rw [h2.rename_id Δ (liftRen 1 ρ)] at hc
    exact hc
  · have ha := h3.rename Δ (liftRen 1 ρ)
    simpa [StaticPyret.rename, liftRen] using ha

theorem CastCondShape.subst_lift1 {predIdx k : Nat} {cond : Expr} (Δ : Adts) (σ : Nat → Expr)
    (h : CastCondShape predIdx k cond) : CastCondShape predIdx k (StaticPyret.subst Δ (liftN Δ 1 σ) cond) := by
  rcases h with ⟨fn, arg, h1, h2, h3⟩
  refine ⟨fn, StaticPyret.subst Δ (liftN Δ 1 σ) arg, ?_, h2, ?_⟩
  · have hc := h1.subst Δ (liftN Δ 1 σ)
    dsimp only [StaticPyret.subst, substExprs] at hc
    rw [h2.subst_id Δ (liftN Δ 1 σ)] at hc
    exact hc
  · have ha := h3.subst Δ (liftN Δ 1 σ)
    simpa [StaticPyret.subst, liftN] using ha

private theorem substList_single_bvar0 (Δ : Adts) (v : Expr) :
    substList Δ [v] (.bvar 0) = v := by
  rfl

private theorem SubChain.rtStoreFree_eq {target e : Expr} (defPure : Nat → Bool)
    (h : SubChain target e) : rtStoreFree defPure e = rtStoreFree defPure target := by
  induction h with
  | base => rfl
  | sub _ _ ih => exact ih

private theorem SubChain.noTvarSelf_eq {target e : Expr}
    (h : SubChain target e) : noTvarSelf e = noTvarSelf target := by
  induction h with
  | base => rfl
  | sub _ _ ih => exact ih

private theorem SubChain.noFreeBvars_eq {target e : Expr} (Δ : Adts) (nv : Nat)
    (h : SubChain target e) : noFreeBvars Δ nv e = noFreeBvars Δ nv target := by
  induction h with
  | base => rfl
  | sub _ _ ih => exact ih

private theorem PredFnChain.rtStoreFree_true {predIdx k : Nat} {fn : Expr} {defPure : Nat → Bool}
    (hp : defPure predIdx = true) (h : PredFnChain predIdx k fn) :
    rtStoreFree defPure fn = true := by
  induction h with
  | gvar => exact hp
  | sub _ _ ih => exact ih
  | tyApp _ _ ih => exact ih

private theorem PredFnChain.noTvarSelf_true {predIdx k : Nat} {fn : Expr}
    (h : PredFnChain predIdx k fn) : noTvarSelf fn = true := by
  induction h with
  | gvar => rfl
  | sub _ _ ih => exact ih
  | tyApp _ _ ih => exact ih

private theorem PredFnChain.noFreeBvars_true {predIdx k : Nat} {fn : Expr} (Δ : Adts) (nv : Nat)
    (h : PredFnChain predIdx k fn) : noFreeBvars Δ nv fn = true := by
  induction h with
  | gvar => rfl
  | sub _ _ ih => exact ih
  | tyApp _ _ ih => exact ih

theorem castCondShape_substList_wf (Δ : Adts) {defPure : Nat → Bool} {predIdx k : Nat}
    {v cond : Expr}
    (hvSkel : isDataSkeleton v = true)
    (hp : defPure predIdx = true)
    (hShape : CastCondShape predIdx k cond) :
    rtStoreFree defPure (substList Δ [v] cond) = true ∧
    noTvarSelf (substList Δ [v] cond) = true ∧
    noFreeBvars Δ 0 (substList Δ [v] cond) = true := by
  rcases hShape with ⟨fn, arg, hc1, hc2, hc3⟩
  have hSubCond : SubChain (.app fn [substList Δ [v] arg]) (substList Δ [v] cond) := by
    have h := hc1.subst Δ (substEnv [v])
    dsimp only [substList, StaticPyret.subst, substExprs] at h ⊢
    rw [hc2.subst_id Δ (substEnv [v])] at h
    exact h
  have hSubArg : SubChain v (substList Δ [v] arg) := by
    have h := hc3.subst Δ (substEnv [v])
    have h0 : StaticPyret.subst Δ (substEnv [v]) (.bvar 0) = v := rfl
    rw [h0] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hSubCond.rtStoreFree_eq]
    simp [exprStoreFreeParam, exprListStoreFreeParam, hc2.rtStoreFree_true hp,
      hSubArg.rtStoreFree_eq, isDataSkeleton_rtStoreFree defPure hvSkel]
  · rw [hSubCond.noTvarSelf_eq]
    simp [noTvarSelf, noTvarSelfList, hc2.noTvarSelf_true,
      hSubArg.noTvarSelf_eq, isDataSkeleton_noTvarSelf v hvSkel]
  · rw [hSubCond.noFreeBvars_eq]
    simp [noFreeBvars, noFreeBvarsList, hc2.noFreeBvars_true Δ 0,
      hSubArg.noFreeBvars_eq, isDataSkeleton_noFreeBvars Δ 0 v hvSkel]

private theorem subChain_pureRed_sub_congr {Δ : Adts} {D : Defs} {a0 a1 : Nat} {x y : Expr} (t : Ty)
    (h : PureRed Δ D a0 x a1 y) : PureRed Δ D a0 (.sub x t) a1 (.sub y t) := by
  induction h with
  | refl alloc e0 => exact .refl alloc (.sub e0 t)
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

private theorem subChain_val_pureRed {Δ : Adts} {D : Defs} {v a : Expr}
    (hv : isVal v = true) (h : SubChain v a) (a0 : Nat) :
    PureRed Δ D a0 a a0 v := by
  induction h with
  | base => exact .refl a0 v
  | sub t _ ih =>
    refine (subChain_pureRed_sub_congr t ih).trans ?_
    exact .single rfl (fun σ => by simp [stepFn, hv])

private theorem subChain_pureRed_val_inv {Δ : Adts} {D : Defs} {target e u : Expr} {a0 a2 : Nat}
    (h : SubChain target e) (hred : PureRed Δ D a0 e a2 u) (hu : isVal u = true) :
    PureRed Δ D a0 target a2 u := by
  induction h with
  | base => exact hred
  | sub _ _ ih => exact ih (pureRed_sub_val_inv hred hu)

private theorem pureRed_tyApp_fn_val_inv_aux {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e0 w : Expr}
    (h : PureRed Δ D a0 e0 a2 w) :
    ∀ {e : Expr} {t : Ty},
      e0 = .tyApp e t → isVal w = true →
      ∃ am ve, PureRed Δ D a0 e am ve ∧ isVal ve = true ∧ PureRed Δ D am (.tyApp ve t) a2 w := by
  induction h with
  | refl alloc _ =>
    intro e t he hw; subst he; cases hw
  | @head alloc alloc1 alloc2 _ e1 _ hnv hstep hrest ih =>
    intro e t he hw; subst he
    by_cases hve : isVal e = true
    · exact ⟨alloc, e, .refl alloc e, hve, .head hnv hstep hrest⟩
    · have hnve : isVal e = false := Bool.eq_false_iff.mpr hve
      have hs0 := hstep []
      simp [stepFn, hnve] at hs0
      cases hfn0 : stepFn Δ D [] alloc e with
      | none => simp [hfn0] at hs0
      | some res0 =>
        rcases res0 with ⟨σ0, aMid, out0⟩
        cases out0 with
        | err _ _ => simp [hfn0] at hs0
        | step e' =>
          simp [hfn0] at hs0
          rcases hs0 with ⟨_, haEq, rfl⟩
          subst haEq
          have hallE : ∀ σ : Store, stepFn Δ D σ alloc e = some (σ, aMid, .step e') := by
            intro σ
            have hs := hstep σ
            simp [stepFn, hnve] at hs
            cases hfn : stepFn Δ D σ alloc e with
            | none => simp [hfn] at hs
            | some res =>
              rcases res with ⟨σ', a', out⟩
              cases out with
              | err _ _ => simp [hfn] at hs
              | step e'' =>
                simp [hfn] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                rfl
          obtain ⟨am, ve, hredE, hve', hredRest⟩ := ih rfl hw
          exact ⟨am, ve, .head hnve hallE hredE, hve', hredRest⟩

private theorem pureRed_tyApp_fn_val_inv {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e w : Expr} {t : Ty}
    (h : PureRed Δ D a0 (.tyApp e t) a2 w) (hw : isVal w = true) :
    ∃ am ve, PureRed Δ D a0 e am ve ∧ isVal ve = true ∧ PureRed Δ D am (.tyApp ve t) a2 w :=
  pureRed_tyApp_fn_val_inv_aux h rfl hw

private theorem pureRed_app_fn_val_inv_aux {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e0 w : Expr}
    (h : PureRed Δ D a0 e0 a2 w) :
    ∀ {fn : Expr} {args : List Expr},
      e0 = .app fn args → isVal w = true →
      ∃ am vfn, PureRed Δ D a0 fn am vfn ∧ isVal vfn = true ∧ PureRed Δ D am (.app vfn args) a2 w := by
  induction h with
  | refl alloc _ =>
    intro fn args he hw; subst he; cases hw
  | @head alloc alloc1 alloc2 _ e1 _ hnv hstep hrest ih =>
    intro fn args he hw; subst he
    by_cases hvfn : isVal fn = true
    · exact ⟨alloc, fn, .refl alloc fn, hvfn, .head hnv hstep hrest⟩
    · have hnvfn : isVal fn = false := Bool.eq_false_iff.mpr hvfn
      have hs0 := hstep []
      simp [stepFn, hnvfn] at hs0
      cases hfn0 : stepFn Δ D [] alloc fn with
      | none => simp [hfn0] at hs0
      | some res0 =>
        rcases res0 with ⟨σ0, aMid, out0⟩
        cases out0 with
        | err _ _ => simp [hfn0] at hs0
        | step fn' =>
          simp [hfn0] at hs0
          rcases hs0 with ⟨_, haEq, rfl⟩
          subst haEq
          have hallF : ∀ σ : Store, stepFn Δ D σ alloc fn = some (σ, aMid, .step fn') := by
            intro σ
            have hs := hstep σ
            simp [stepFn, hnvfn] at hs
            cases hfn : stepFn Δ D σ alloc fn with
            | none => simp [hfn] at hs
            | some res =>
              rcases res with ⟨σ', a', out⟩
              cases out with
              | err _ _ => simp [hfn] at hs
              | step fn'' =>
                simp [hfn] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                rfl
          obtain ⟨am, vfn, hredF, hvfn', hredRest⟩ := ih rfl hw
          exact ⟨am, vfn, .head hnvfn hallF hredF, hvfn', hredRest⟩

private theorem pureRed_app_fn_val_inv {Δ : Adts} {D : Defs} {a0 a2 : Nat} {fn w : Expr} {args : List Expr}
    (h : PureRed Δ D a0 (.app fn args) a2 w) (hw : isVal w = true) :
    ∃ am vfn, PureRed Δ D a0 fn am vfn ∧ isVal vfn = true ∧ PureRed Δ D am (.app vfn args) a2 w :=
  pureRed_app_fn_val_inv_aux h rfl hw

def extractChainTyArgs : Expr → List Ty
  | .gvar _ => []
  | .sub e _ => extractChainTyArgs e
  | .tyApp e t => extractChainTyArgs e ++ [t]
  | _ => []

private theorem foldl_tyApp_rtStoreFree {defPure : Nat → Bool} :
    ∀ (ts : List Ty) (acc : Expr),
      rtStoreFree defPure acc = true → rtStoreFree defPure (ts.foldl Expr.tyApp acc) = true
  | [], _, h => h
  | t :: ts, acc, h => foldl_tyApp_rtStoreFree ts (.tyApp acc t) h

private theorem foldl_tyApp_gvar_rtStoreFree {defPure : Nat → Bool} {predIdx : Nat}
    (hp : defPure predIdx = true) (ts : List Ty) :
    rtStoreFree defPure (ts.foldl Expr.tyApp (.gvar predIdx)) = true :=
  foldl_tyApp_rtStoreFree ts (.gvar predIdx) hp

private theorem foldl_tyApp_noTvarSelf :
    ∀ (ts : List Ty) (acc : Expr),
      noTvarSelf acc = true → noTvarSelf (ts.foldl Expr.tyApp acc) = true
  | [], _, h => h
  | t :: ts, acc, h => foldl_tyApp_noTvarSelf ts (.tyApp acc t) h

private theorem foldl_tyApp_gvar_noTvarSelf (predIdx : Nat) (ts : List Ty) :
    noTvarSelf (ts.foldl Expr.tyApp (.gvar predIdx)) = true :=
  foldl_tyApp_noTvarSelf ts (.gvar predIdx) rfl

private theorem pureCtx_tyApp (Δ : Adts) (defPure : Nat → Bool) (t : Ty) :
    PureCtx Δ defPure (fun u => .tyApp u t) where
  lift_step hs := .s_tyApp_step hs
  erase_congr heq := by simp [eraseToDyn, heq]
  wf_pres hsf hnt := ⟨hsf, hnt⟩

private theorem pureCtx_app_fn1 (Δ : Adts) (defPure : Nat → Bool) {v : Expr}
    (hsfV : rtStoreFree defPure v = true) (hntV : noTvarSelf v = true) :
    PureCtx Δ defPure (fun u => .app u [v]) where
  lift_step hs := .s_app_fn_step hs
  erase_congr heq := by simp [eraseToDyn, eraseToDynList, heq]
  wf_pres hsf hnt := by
    simp [exprStoreFreeParam, exprListStoreFreeParam, noTvarSelf, noTvarSelfList, hsf, hnt, hsfV, hntV]

private theorem pureCtx_app_arg1 (Δ : Adts) (defPure : Nat → Bool) {vfn : Expr}
    (hvfn : isVal vfn = true)
    (hsfF : rtStoreFree defPure vfn = true) (hntF : noTvarSelf vfn = true) :
    PureCtx Δ defPure (fun u => .app vfn [u]) where
  lift_step hs := .s_app_arg_step (vs := []) hvfn (fun _ hm => by cases hm) hs
  erase_congr heq := by simp [eraseToDyn, eraseToDynList, heq]
  wf_pres hsf hnt := by
    simp [exprStoreFreeParam, exprListStoreFreeParam, noTvarSelf, noTvarSelfList, hsf, hnt, hsfF, hntF]

private theorem predFnChain_clean_sim {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {predIdx k : Nat} {fn : Expr}
    (hp : defPure predIdx = true)
    (hChain : PredFnChain predIdx k fn) :
    (extractChainTyArgs fn).length = k ∧
    (∀ {a0 a1 : Nat} {vfn : Expr},
      PureRed Δ D a0 fn a1 vfn →
      isVal vfn = true →
      ∀ b0 : Nat,
        ∃ b1 vfn',
          PureRed Δ D b0 ((extractChainTyArgs fn).foldl Expr.tyApp (.gvar predIdx)) b1 vfn' ∧
          isVal vfn' = true ∧
          eraseToDyn vfn' = eraseToDyn vfn) := by
  induction hChain with
  | gvar =>
    refine ⟨rfl, fun {a0 a1 vfn} hred hvfn b0 => ?_⟩
    dsimp only [extractChainTyArgs, List.foldl]
    obtain ⟨b1, vfn', hred', hvEq⟩ :=
      pureRed_congr_eraseToDyn (e2 := .gvar predIdx) hDefsSF hDefsNT hred b0 hp rfl hp rfl rfl
    have hv' : isVal vfn' = true := by rw [← isVal_eraseToDyn, hvEq, isVal_eraseToDyn]; exact hvfn
    exact ⟨b1, vfn', hred', hv', hvEq⟩
  | sub t hfn ih =>
    refine ⟨ih.1, fun {a0 a1 vfn} hred hvfn b0 => ?_⟩
    dsimp only [extractChainTyArgs]
    exact ih.2 (pureRed_sub_val_inv hred hvfn) hvfn b0
  | @tyApp k0 e t hfn ih =>
    refine ⟨by simp [extractChainTyArgs, ih.1], fun {a0 a2 vfn} hred hvfn b0 => ?_⟩
    dsimp only [extractChainTyArgs]
    rw [List.foldl_append]
    dsimp only [List.foldl]
    obtain ⟨am, ve, hredE, hve, hredApp⟩ := pureRed_tyApp_fn_val_inv hred hvfn
    obtain ⟨bm, ve', hredEClean, hve', hveEq⟩ := ih.2 hredE hve b0
    let eClean := (extractChainTyArgs e).foldl Expr.tyApp (.gvar predIdx)
    have hsfClean : rtStoreFree defPure eClean = true := foldl_tyApp_gvar_rtStoreFree hp _
    have hntClean : noTvarSelf eClean = true := foldl_tyApp_gvar_noTvarSelf predIdx _
    have hredStep1 : PureRed Δ D b0 (.tyApp eClean t) bm (.tyApp ve' t) :=
      (pureCtx_tyApp Δ defPure t).lift_pureRed hDefsSF hredEClean hsfClean
    have ⟨hsfVe, hntVe⟩ := pureRed_preserves_wf hDefsSF hDefsNT hredE (hfn.rtStoreFree_true hp) hfn.noTvarSelf_true
    have ⟨hsfVe', hntVe'⟩ := pureRed_preserves_wf hDefsSF hDefsNT hredEClean hsfClean hntClean
    have hEraseApp : eraseToDyn (.tyApp ve' t) = eraseToDyn (.tyApp ve t) := by
      simp [eraseToDyn, hveEq]
    obtain ⟨b2, vfn', hredStep2, hvfnEq⟩ :=
      pureRed_congr_eraseToDyn (e2 := .tyApp ve' t) hDefsSF hDefsNT hredApp bm hsfVe hntVe hsfVe' hntVe' hEraseApp
    have hvfn' : isVal vfn' = true := by rw [← isVal_eraseToDyn, hvfnEq, isVal_eraseToDyn]; exact hvfn
    exact ⟨b2, vfn', hredStep1.trans hredStep2, hvfn', hvfnEq⟩

theorem evalPureTrue_castCond_to_app {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {predIdx k : Nat} {v cond : Expr}
    (hvSkel : isDataSkeleton v = true)
    (hp : defPure predIdx = true)
    (hShape : CastCondShape predIdx k cond)
    (hEval : EvalPureTrue Δ D (substList Δ [v] cond)) :
    ∃ tyArgs : List Ty,
      tyArgs.length = k ∧
      EvalPureTrue Δ D (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) := by
  rcases hShape with ⟨fn, arg, hc1, hc2, hc3⟩
  have hvVal : isVal v = true := isDataSkeleton_isVal v hvSkel
  have hsfV : rtStoreFree defPure v = true := isDataSkeleton_rtStoreFree defPure hvSkel
  have hntV : noTvarSelf v = true := isDataSkeleton_noTvarSelf v hvSkel
  let argSub := substList Δ [v] arg
  have hSubCond : SubChain (.app fn [argSub]) (substList Δ [v] cond) := by
    have h := hc1.subst Δ (substEnv [v])
    dsimp only [substList, StaticPyret.subst, substExprs] at h ⊢
    rw [hc2.subst_id Δ (substEnv [v])] at h
    exact h
  have hSubArg : SubChain v argSub := by
    have h := hc3.subst Δ (substEnv [v])
    have h0 : StaticPyret.subst Δ (substEnv [v]) (.bvar 0) = v := rfl
    rw [h0] at h
    exact h
  obtain ⟨hLen, hCleanSim⟩ := predFnChain_clean_sim hDefsSF hDefsNT hp hc2
  refine ⟨extractChainTyArgs fn, hLen, fun b0 => ?_⟩
  obtain ⟨aEnd, hRedCond⟩ := hEval 1
  have hRedApp : PureRed Δ D 1 (.app fn [argSub]) aEnd (.lit (.bool true)) :=
    subChain_pureRed_val_inv hSubCond hRedCond rfl
  obtain ⟨aMid, vfn, hRedFn, hvfn, hRedAfterFn⟩ := pureRed_app_fn_val_inv hRedApp rfl
  have ⟨hsfVfn, hntVfn⟩ := pureRed_preserves_wf hDefsSF hDefsNT hRedFn (hc2.rtStoreFree_true hp) hc2.noTvarSelf_true
  have hRedArgV : PureRed Δ D aMid argSub aMid v := subChain_val_pureRed hvVal hSubArg aMid
  have hsfArgSub : rtStoreFree defPure argSub = true := by rw [hSubArg.rtStoreFree_eq]; exact hsfV
  have hRedLiftArg : PureRed Δ D aMid (.app vfn [argSub]) aMid (.app vfn [v]) :=
    (pureCtx_app_arg1 Δ defPure hvfn hsfVfn hntVfn).lift_pureRed hDefsSF hRedArgV hsfArgSub
  obtain ⟨kArg, hkArg⟩ := hRedLiftArg.to_pureRedN
  obtain ⟨mTot, hmTot⟩ := hRedAfterFn.to_pureRedN
  have hRedVfnV : PureRed Δ D aMid (.app vfn [v]) aEnd (.lit (.bool true)) :=
    (pureRedN_drop_prefix hmTot rfl hkArg).2.to_pureRed
  obtain ⟨bMid, vfn', hRedFnClean, _, hvfnEq⟩ := hCleanSim hRedFn hvfn b0
  let fnClean := (extractChainTyArgs fn).foldl Expr.tyApp (.gvar predIdx)
  have hsfClean : rtStoreFree defPure fnClean = true := foldl_tyApp_gvar_rtStoreFree hp _
  have hntClean : noTvarSelf fnClean = true := foldl_tyApp_gvar_noTvarSelf predIdx _
  have ⟨hsfVfn', hntVfn'⟩ := pureRed_preserves_wf hDefsSF hDefsNT hRedFnClean hsfClean hntClean
  have hRedCleanStep1 : PureRed Δ D b0 (.app fnClean [v]) bMid (.app vfn' [v]) :=
    (pureCtx_app_fn1 Δ defPure hsfV hntV).lift_pureRed hDefsSF hRedFnClean hsfClean
  have hsfCall1 : rtStoreFree defPure (.app vfn [v]) = true := by
    simp [exprStoreFreeParam, exprListStoreFreeParam, hsfVfn, hsfV]
  have hntCall1 : noTvarSelf (.app vfn [v]) = true := by
    simp [noTvarSelf, noTvarSelfList, hntVfn, hntV]
  have hsfCall2 : rtStoreFree defPure (.app vfn' [v]) = true := by
    simp [exprStoreFreeParam, exprListStoreFreeParam, hsfVfn', hsfV]
  have hntCall2 : noTvarSelf (.app vfn' [v]) = true := by
    simp [noTvarSelf, noTvarSelfList, hntVfn', hntV]
  have hEraseCall : eraseToDyn (.app vfn' [v]) = eraseToDyn (.app vfn [v]) := by
    simp [eraseToDyn, eraseToDynList, hvfnEq]
  obtain ⟨bEnd, vOut, hRedCleanStep2, hvOutEq⟩ :=
    pureRed_congr_eraseToDyn hDefsSF hDefsNT hRedVfnV bMid hsfCall1 hntCall1 hsfCall2 hntCall2 hEraseCall
  rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hvOutEq
  subst hvOutEq
  exact ⟨bEnd, hRedCleanStep1.trans hRedCleanStep2⟩

mutual
private theorem isVal_substAllExpr_eq :
    ∀ (e : Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isVal (substAllExpr σT σK σR e) = isVal e
  | .lit _, _, _, _ | .lam _ _, _, _, _ | .recLam _ _ _ _, _, _, _
  | .methVal _ _, _, _, _ | .tyLam _, _, _, _ | .keyLam _ _, _, _, _ | .rowLam _ _, _, _, _
  | .refVal _, _, _, _ | .arrVal _, _, _, _ => rfl
  | .fold _ x, σT, σK, σR => isVal_substAllExpr_eq x σT σK σR
  | .tuple al es, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isVal, isValList_substAllExprList_eq es σT σK σR]
  | .adtCtor _ _ _ al es, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isVal, isValList_substAllExprList_eq es σT σK σR]
  | .record al fs, σT, σK, σR | .rowLit al fs, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isVal, isValFields_substAllExprFields_eq fs σT σK σR]
  | .tableLit al _ _ rs, σT, σK, σR => by
    cases al <;> simp [substAllExpr, isVal, isValRows_substAllExprRows_eq rs σT σK σR]
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .letrec _ _ _, _, _, _
  | .tyApp _ _, _, _, _ | .keyApp _ _, _, _, _ | .rowApp _ _, _, _, _
  | .unfold _, _, _, _ | .tupleGet _ _, _, _, _ | .recExtend _ _, _, _, _ | .instFields _ _, _, _, _
  | .getField _ _, _, _, _ | .getFieldDirect _ _, _, _, _ | .rowLit1 _ _, _, _, _ | .rowGet _ _, _, _, _
  | .rowHas _ _, _, _, _ | .rowColCount _, _, _, _ | .rowColNameN _ _, _, _, _
  | .tableEmpty1 _ _, _, _, _ | .tableEmptyFromRow _, _, _, _ | .tableLen _, _, _, _
  | .tableColCount _, _, _, _ | .tableColNameN _ _, _, _, _ | .tableRowN _ _, _, _, _
  | .tableCell _ _ _, _, _, _ | .tableCellIndex _ _ _, _, _, _ | .tableRow _ _, _, _, _
  | .tableEmpty _, _, _, _ | .tableAddRow _ _, _, _, _ | .tableStack _ _, _, _, _
  | .tableHConcat _ _, _, _, _ | .tableReplaceCol _ _ _, _, _, _ | .tableDrop _ _, _, _, _
  | .tableRename _ _ _, _, _, _ | .tableSelect _ _, _, _, _
  | .allocRef _ _, _, _, _ | .allocUninit _, _, _, _ | .deref _, _, _, _ | .setRef _ _, _, _, _
  | .rawArrayLit _ _, _, _, _ | .rawArrayOf _ _ _, _, _, _
  | .rawArrayGet _ _, _, _, _ | .rawArraySet _ _ _, _, _, _ | .rawArrayLen _, _, _, _
  | .cases_ _ _ _ _ _ _, _, _, _ | .isAdt _ _, _, _, _ | .isVariant _ _ _, _, _, _ | .asTag _ _ _, _, _, _
  | .app _ _, _, _, _ | .primApp _ _, _, _, _ | .eqStep _ _ _ _, _, _, _
  | .let_ _ _ _, _, _, _ | .if_ _ _ _, _, _, _ | .seq _ _, _, _, _ | .sub _ _, _, _, _
  | .tryCatch _ _, _, _, _ | .raise _, _, _, _ | .refineCast _ _ _ _, _, _, _ | .refineCheck _ _ _ _, _, _, _ => rfl

private theorem isValList_substAllExprList_eq :
    ∀ (es : List Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isValList (substAllExprList σT σK σR es) = isValList es
  | [], _, _, _ => rfl
  | e :: es, σT, σK, σR => by
    simp [substAllExprList, isValList, isVal_substAllExpr_eq e σT σK σR,
      isValList_substAllExprList_eq es σT σK σR]

private theorem isValFields_substAllExprFields_eq :
    ∀ (fs : List (PString × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isValFields (substAllExprFields σT σK σR fs) = isValFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, σT, σK, σR => by
    simp [substAllExprFields, isValFields, isVal_substAllExpr_eq e σT σK σR,
      isValFields_substAllExprFields_eq fs σT σK σR]

private theorem isValRows_substAllExprRows_eq :
    ∀ (rs : List (List Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isValRows (substAllExprRows σT σK σR rs) = isValRows rs
  | [], _, _, _ => rfl
  | r :: rs, σT, σK, σR => by
    simp [substAllExprRows, isValRows, isValList_substAllExprList_eq r σT σK σR,
      isValRows_substAllExprRows_eq rs σT σK σR]
end

mutual
private theorem isVal_subst_true (Δ : Adts) :
    ∀ (e : Expr) (σ : Nat → Expr), isVal e = true → isVal (StaticPyret.subst Δ σ e) = true
  | .bvar _, _, hv => by cases hv
  | .lit _, _, _ | .lam _ _, _, _ | .recLam _ _ _ _, _, _
  | .methVal _ _, _, _ | .tyLam _, _, _ | .keyLam _ _, _, _ | .rowLam _ _, _, _
  | .refVal _, _, _ | .arrVal _, _, _ => rfl
  | .fold _ x, σ, hv => isVal_subst_true Δ x σ hv
  | .tuple none _, _, hv => by cases hv
  | .tuple (some _) es, σ, hv => isValList_substExprs_true Δ es σ hv
  | .adtCtor _ _ _ none _, _, hv => by cases hv
  | .adtCtor _ _ _ (some _) es, σ, hv => isValList_substExprs_true Δ es σ hv
  | .record none _, _, hv | .rowLit none _, _, hv => by cases hv
  | .record (some _) fs, σ, hv | .rowLit (some _) fs, σ, hv => isValFields_substFields_true Δ fs σ hv
  | .tableLit none _ _ _, _, hv => by cases hv
  | .tableLit (some _) _ _ rs, σ, hv => isValRows_substRows_true Δ rs σ hv
  | .gvar _, _, hv | .letrec _ _ _, _, hv
  | .tyApp _ _, _, hv | .keyApp _ _, _, hv | .rowApp _ _, _, hv
  | .unfold _, _, hv | .tupleGet _ _, _, hv | .recExtend _ _, _, hv | .instFields _ _, _, hv
  | .getField _ _, _, hv | .getFieldDirect _ _, _, hv | .rowLit1 _ _, _, hv | .rowGet _ _, _, hv
  | .rowHas _ _, _, hv | .rowColCount _, _, hv | .rowColNameN _ _, _, hv
  | .tableEmpty1 _ _, _, hv | .tableEmptyFromRow _, _, hv | .tableLen _, _, hv
  | .tableColCount _, _, hv | .tableColNameN _ _, _, hv | .tableRowN _ _, _, hv
  | .tableCell _ _ _, _, hv | .tableCellIndex _ _ _, _, hv | .tableRow _ _, _, hv
  | .tableEmpty _, _, hv | .tableAddRow _ _, _, hv | .tableStack _ _, _, hv
  | .tableHConcat _ _, _, hv | .tableReplaceCol _ _ _, _, hv | .tableDrop _ _, _, hv
  | .tableRename _ _ _, _, hv | .tableSelect _ _, _, hv
  | .allocRef _ _, _, hv | .allocUninit _, _, hv | .deref _, _, hv | .setRef _ _, _, hv
  | .rawArrayLit _ _, _, hv | .rawArrayOf _ _ _, _, hv
  | .rawArrayGet _ _, _, hv | .rawArraySet _ _ _, _, hv | .rawArrayLen _, _, hv
  | .cases_ _ _ _ _ _ _, _, hv | .isAdt _ _, _, hv | .isVariant _ _ _, _, hv | .asTag _ _ _, _, hv
  | .app _ _, _, hv | .primApp _ _, _, hv | .eqStep _ _ _ _, _, hv
  | .let_ _ _ _, _, hv | .if_ _ _ _, _, hv | .seq _ _, _, hv | .sub _ _, _, hv
  | .tryCatch _ _, _, hv | .raise _, _, hv | .refineCast _ _ _ _, _, hv | .refineCheck _ _ _ _, _, hv => by
    cases hv

private theorem isValList_substExprs_true (Δ : Adts) :
    ∀ (es : List Expr) (σ : Nat → Expr), isValList es = true → isValList (substExprs Δ σ es) = true
  | [], _, _ => rfl
  | e :: es, σ, hv => by
    simp only [isValList, Bool.and_eq_true] at hv
    simp [substExprs, isValList, isVal_subst_true Δ e σ hv.1, isValList_substExprs_true Δ es σ hv.2]

private theorem isValFields_substFields_true (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (σ : Nat → Expr), isValFields fs = true → isValFields (substFields Δ σ fs) = true
  | [], _, _ => rfl
  | (_, e) :: fs, σ, hv => by
    simp only [isValFields, Bool.and_eq_true] at hv
    simp [substFields, isValFields, isVal_subst_true Δ e σ hv.1, isValFields_substFields_true Δ fs σ hv.2]

private theorem isValRows_substRows_true (Δ : Adts) :
    ∀ (rs : List (List Expr)) (σ : Nat → Expr), isValRows rs = true → isValRows (substRows Δ σ rs) = true
  | [], _, _ => rfl
  | r :: rs, σ, hv => by
    simp only [isValRows, Bool.and_eq_true] at hv
    simp [substRows, isValRows, isValList_substExprs_true Δ r σ hv.1, isValRows_substRows_true Δ rs σ hv.2]
end

mutual
private theorem isVal_rename_eq (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat), isVal (StaticPyret.rename Δ ρ e) = isVal e
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _
  | .methVal _ _, _ | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _
  | .refVal _, _ | .arrVal _, _ => rfl
  | .fold _ x, ρ => isVal_rename_eq Δ x ρ
  | .tuple al es, ρ => by cases al <;> simp [StaticPyret.rename, isVal, isValList_renameExprs_eq Δ es ρ]
  | .adtCtor _ _ _ al es, ρ => by cases al <;> simp [StaticPyret.rename, isVal, isValList_renameExprs_eq Δ es ρ]
  | .record al fs, ρ | .rowLit al fs, ρ => by
    cases al <;> simp [StaticPyret.rename, isVal, isValFields_renameFields_eq Δ fs ρ]
  | .tableLit al _ _ rs, ρ => by cases al <;> simp [StaticPyret.rename, isVal, isValRows_renameRows_eq Δ rs ρ]
  | .bvar _, _ | .gvar _, _ | .letrec _ _ _, _
  | .tyApp _ _, _ | .keyApp _ _, _ | .rowApp _ _, _
  | .unfold _, _ | .tupleGet _ _, _ | .recExtend _ _, _ | .instFields _ _, _
  | .getField _ _, _ | .getFieldDirect _ _, _ | .rowLit1 _ _, _ | .rowGet _ _, _
  | .rowHas _ _, _ | .rowColCount _, _ | .rowColNameN _ _, _
  | .tableEmpty1 _ _, _ | .tableEmptyFromRow _, _ | .tableLen _, _
  | .tableColCount _, _ | .tableColNameN _ _, _ | .tableRowN _ _, _
  | .tableCell _ _ _, _ | .tableCellIndex _ _ _, _ | .tableRow _ _, _
  | .tableEmpty _, _ | .tableAddRow _ _, _ | .tableStack _ _, _
  | .tableHConcat _ _, _ | .tableReplaceCol _ _ _, _ | .tableDrop _ _, _
  | .tableRename _ _ _, _ | .tableSelect _ _, _
  | .allocRef _ _, _ | .allocUninit _, _ | .deref _, _ | .setRef _ _, _
  | .rawArrayLit _ _, _ | .rawArrayOf _ _ _, _
  | .rawArrayGet _ _, _ | .rawArraySet _ _ _, _ | .rawArrayLen _, _
  | .cases_ _ _ _ _ _ _, _ | .isAdt _ _, _ | .isVariant _ _ _, _ | .asTag _ _ _, _
  | .app _ _, _ | .primApp _ _, _ | .eqStep _ _ _ _, _
  | .let_ _ _ _, _ | .if_ _ _ _, _ | .seq _ _, _ | .sub _ _, _
  | .tryCatch _ _, _ | .raise _, _ | .refineCast _ _ _ _, _ | .refineCheck _ _ _ _, _ => rfl

private theorem isValList_renameExprs_eq (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat), isValList (renameExprs Δ ρ es) = isValList es
  | [], _ => rfl
  | e :: es, ρ => by simp [renameExprs, isValList, isVal_rename_eq Δ e ρ, isValList_renameExprs_eq Δ es ρ]

private theorem isValFields_renameFields_eq (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat), isValFields (renameFields Δ ρ fs) = isValFields fs
  | [], _ => rfl
  | (_, e) :: fs, ρ => by
    simp [renameFields, isValFields, isVal_rename_eq Δ e ρ, isValFields_renameFields_eq Δ fs ρ]

private theorem isValRows_renameRows_eq (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat), isValRows (renameRows Δ ρ rs) = isValRows rs
  | [], _ => rfl
  | r :: rs, ρ => by simp [renameRows, isValRows, isValList_renameExprs_eq Δ r ρ, isValRows_renameRows_eq Δ rs ρ]
end

def ActivePureRefine (R_all : Refines) (defPure : Nat → Bool) (rId predIdx k : Nat) : Prop :=
  ∃ rd, R_all[rId]? = some rd ∧ rd.valParamTys = [] ∧ rd.predDefIdx = some predIdx ∧
    defPure predIdx = true ∧ rd.variances.length = k

@[instance_reducible]
def semanticRefineInv (Δ_all : Adts) (R_all : Refines) (D_rt : Defs) (defPure : Nat → Bool) : RefineTypeInv where
  castCond _ rId cond :=
    ∀ predIdx k, ActivePureRefine R_all defPure rId predIdx k → CastCondShape predIdx k cond
  checkCond Δ rId v cond :=
    isVal v = true ∧
    ∀ predIdx k, ActivePureRefine R_all defPure rId predIdx k →
      isDataSkeleton v = true →
      rtStoreFree defPure cond = true ∧
      noTvarSelf cond = true ∧
      noFreeBvars Δ 0 cond = true ∧
      (EvalPureTrue Δ_all D_rt cond →
        ∃ tyArgs : List Ty,
          tyArgs.length = k ∧
          EvalPureTrue Δ_all D_rt (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]))
  valWitness _ rId v :=
    isVal v = true ∧
    ∀ predIdx k, ActivePureRefine R_all defPure rId predIdx k →
      isDataSkeleton v = true →
      ∃ tyArgs : List Ty,
        tyArgs.length = k ∧
        EvalPureTrue Δ_all D_rt (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v])
  cast_adtsExt h := h
  check_adtsExt h := ⟨h.1, fun predIdx k hAct hvSkel =>
    let ⟨hsf, hnt, hnfb, himp⟩ := h.2 predIdx k hAct hvSkel
    ⟨hsf, hnt, noFreeBvars_adtsExt _ hnfb, himp⟩⟩
  val_adtsExt h := h

theorem semanticRefineSubstInv (Δ_all : Adts) (R_all : Refines) (D_rt : Defs) (defPure : Nat → Bool)
    (hDefsSF : DefsStoreFreeOn D_rt defPure)
    (hDefsNT : DefsNoTvarSelfOn D_rt defPure) :
    @RefineSubstInv (semanticRefineInv Δ_all R_all D_rt defPure) := by
  let _ : RefineTypeInv := semanticRefineInv Δ_all R_all D_rt defPure
  refine
    { cast_renameAll := fun ρT ρK ρR h predIdx k hAct => (h predIdx k hAct).renameAll ρT ρK ρR
      cast_substAll := fun σT σK σR h predIdx k hAct => (h predIdx k hAct).substAll σT σK σR
      cast_rename := fun ρ h predIdx k hAct => (h predIdx k hAct).rename_lift1 _ ρ
      cast_subst := fun σ h predIdx k hAct => (h predIdx k hAct).subst_lift1 _ σ
      check_renameAll := fun {Δ _ v cond} ρT ρK ρR h => ?_
      check_substAll := fun {Δ _ v cond} σT σK σR h => ?_
      check_rename := fun {Δ _ v cond} ρ h => ?_
      check_subst := fun {Δ _ v cond} σ h => ?_
      val_renameAll := fun {_ _ v} ρT ρK ρR h => ?_
      val_substAll := fun {_ _ v} σT σK σR h => ?_
      val_rename := fun {Δ _ v} ρ h => ?_
      val_subst := fun {Δ _ v} σ h => ?_ }
  · refine ⟨by rw [← isVal_eraseToDyn (renameAllExpr ρT ρK ρR v), eraseToDyn_renameAllExpr, isVal_eraseToDyn]; exact h.1,
      fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_renameAllExpr] at hvSkel
    obtain ⟨hsf, hnt, hnfb, himp⟩ := h.2 predIdx k hAct hvSkel
    have hsf' : rtStoreFree defPure (renameAllExpr ρT ρK ρR cond) = true := by
      dsimp only [rtStoreFree] at hsf ⊢; rw [exprStoreFreeParam_renameAllExpr]; exact hsf
    have hnt' : noTvarSelf (renameAllExpr ρT ρK ρR cond) = true := by
      rw [noTvarSelf_renameAllExpr]; exact hnt
    have hnfb' : noFreeBvars Δ 0 (renameAllExpr ρT ρK ρR cond) = true := by
      rw [noFreeBvars_renameAllExpr]; exact hnfb
    refine ⟨hsf', hnt', hnfb', fun hEv => ?_⟩
    have hEv0 : EvalPureTrue Δ_all D_rt cond :=
      (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT hsf' hnt' hsf hnt
        (eraseToDyn_renameAllExpr cond ρT ρK ρR)).mp hEv
    obtain ⟨tyArgs, hLen, hApp⟩ := himp hEv0
    rcases hAct with ⟨_, _, _, _, hp, _⟩
    have hsfF := foldl_tyApp_gvar_rtStoreFree (defPure := defPure) hp tyArgs
    have hntF := foldl_tyApp_gvar_noTvarSelf predIdx tyArgs
    have hsfV := isDataSkeleton_rtStoreFree defPure hvSkel
    have hntV := isDataSkeleton_noTvarSelf v hvSkel
    have hsfV' : rtStoreFree defPure (renameAllExpr ρT ρK ρR v) = true := by
      dsimp only [rtStoreFree] at hsfV ⊢; rw [exprStoreFreeParam_renameAllExpr]; exact hsfV
    have hntV' : noTvarSelf (renameAllExpr ρT ρK ρR v) = true := by
      rw [noTvarSelf_renameAllExpr]; exact hntV
    refine ⟨tyArgs, hLen, (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT
      (by dsimp only [rtStoreFree] at hsfF hsfV ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV])
      (by dsimp only [rtStoreFree] at hsfF hsfV' ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV'])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV'])
      (by simp [eraseToDyn, eraseToDynList, eraseToDyn_renameAllExpr])).mp hApp⟩
  · refine ⟨by rw [isVal_substAllExpr_eq]; exact h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_substAllExpr] at hvSkel
    obtain ⟨hsf, hnt, hnfb, himp⟩ := h.2 predIdx k hAct hvSkel
    have hsf' : rtStoreFree defPure (substAllExpr σT σK σR cond) = true := by
      dsimp only [rtStoreFree] at hsf ⊢; rw [exprStoreFreeParam_substAllExpr]; exact hsf
    have hnt' : noTvarSelf (substAllExpr σT σK σR cond) = true :=
      noTvarSelf_substAllExpr cond σT σK σR hnt
    have hnfb' : noFreeBvars Δ 0 (substAllExpr σT σK σR cond) = true := by
      rw [noFreeBvars_substAllExpr]; exact hnfb
    refine ⟨hsf', hnt', hnfb', fun hEv => ?_⟩
    have hEv0 : EvalPureTrue Δ_all D_rt cond :=
      (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT hsf' hnt' hsf hnt
        (eraseToDyn_substAllExpr cond σT σK σR hnt)).mp hEv
    obtain ⟨tyArgs, hLen, hApp⟩ := himp hEv0
    rcases hAct with ⟨_, _, _, _, hp, _⟩
    have hsfF := foldl_tyApp_gvar_rtStoreFree (defPure := defPure) hp tyArgs
    have hntF := foldl_tyApp_gvar_noTvarSelf predIdx tyArgs
    have hsfV := isDataSkeleton_rtStoreFree defPure hvSkel
    have hntV := isDataSkeleton_noTvarSelf v hvSkel
    have hsfV' : rtStoreFree defPure (substAllExpr σT σK σR v) = true := by
      dsimp only [rtStoreFree] at hsfV ⊢; rw [exprStoreFreeParam_substAllExpr]; exact hsfV
    have hntV' : noTvarSelf (substAllExpr σT σK σR v) = true :=
      noTvarSelf_substAllExpr v σT σK σR hntV
    refine ⟨tyArgs, hLen, (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT
      (by dsimp only [rtStoreFree] at hsfF hsfV ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV])
      (by dsimp only [rtStoreFree] at hsfF hsfV' ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV'])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV'])
      (by simp [eraseToDyn, eraseToDynList, eraseToDyn_substAllExpr v σT σK σR hntV])).mp hApp⟩
  · refine ⟨by rw [isVal_rename_eq]; exact h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_rename] at hvSkel
    obtain ⟨hsf, hnt, hnfb, himp⟩ := h.2 predIdx k hAct hvSkel
    rw [isDataSkeleton_rename_id Δ ρ hvSkel, rename_closed_id Δ ρ hnfb]
    exact ⟨hsf, hnt, hnfb, himp⟩
  · refine ⟨isVal_subst_true Δ v σ h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_subst_of_isVal Δ v σ h.1] at hvSkel
    obtain ⟨hsf, hnt, hnfb, himp⟩ := h.2 predIdx k hAct hvSkel
    rw [isDataSkeleton_subst_id Δ σ hvSkel, subst_closed_id Δ σ hnfb]
    exact ⟨hsf, hnt, hnfb, himp⟩
  · refine ⟨by rw [← isVal_eraseToDyn (renameAllExpr ρT ρK ρR v), eraseToDyn_renameAllExpr, isVal_eraseToDyn]; exact h.1,
      fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_renameAllExpr] at hvSkel
    obtain ⟨tyArgs, hLen, hApp⟩ := h.2 predIdx k hAct hvSkel
    rcases hAct with ⟨_, _, _, _, hp, _⟩
    have hsfF := foldl_tyApp_gvar_rtStoreFree (defPure := defPure) hp tyArgs
    have hntF := foldl_tyApp_gvar_noTvarSelf predIdx tyArgs
    have hsfV := isDataSkeleton_rtStoreFree defPure hvSkel
    have hntV := isDataSkeleton_noTvarSelf v hvSkel
    have hsfV' : rtStoreFree defPure (renameAllExpr ρT ρK ρR v) = true := by
      dsimp only [rtStoreFree] at hsfV ⊢; rw [exprStoreFreeParam_renameAllExpr]; exact hsfV
    have hntV' : noTvarSelf (renameAllExpr ρT ρK ρR v) = true := by
      rw [noTvarSelf_renameAllExpr]; exact hntV
    exact ⟨tyArgs, hLen, (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT
      (by dsimp only [rtStoreFree] at hsfF hsfV ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV])
      (by dsimp only [rtStoreFree] at hsfF hsfV' ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV'])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV'])
      (by simp [eraseToDyn, eraseToDynList, eraseToDyn_renameAllExpr])).mp hApp⟩
  · refine ⟨by rw [isVal_substAllExpr_eq]; exact h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_substAllExpr] at hvSkel
    obtain ⟨tyArgs, hLen, hApp⟩ := h.2 predIdx k hAct hvSkel
    rcases hAct with ⟨_, _, _, _, hp, _⟩
    have hsfF := foldl_tyApp_gvar_rtStoreFree (defPure := defPure) hp tyArgs
    have hntF := foldl_tyApp_gvar_noTvarSelf predIdx tyArgs
    have hsfV := isDataSkeleton_rtStoreFree defPure hvSkel
    have hntV := isDataSkeleton_noTvarSelf v hvSkel
    have hsfV' : rtStoreFree defPure (substAllExpr σT σK σR v) = true := by
      dsimp only [rtStoreFree] at hsfV ⊢; rw [exprStoreFreeParam_substAllExpr]; exact hsfV
    have hntV' : noTvarSelf (substAllExpr σT σK σR v) = true :=
      noTvarSelf_substAllExpr v σT σK σR hntV
    exact ⟨tyArgs, hLen, (evalPureTrue_congr_eraseToDyn hDefsSF hDefsNT
      (by dsimp only [rtStoreFree] at hsfF hsfV ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV])
      (by dsimp only [rtStoreFree] at hsfF hsfV' ⊢; simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV'])
      (by simp [noTvarSelf, noTvarSelfList, hntF, hntV'])
      (by simp [eraseToDyn, eraseToDynList, eraseToDyn_substAllExpr v σT σK σR hntV])).mp hApp⟩
  · refine ⟨by rw [isVal_rename_eq]; exact h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_rename] at hvSkel
    rw [isDataSkeleton_rename_id Δ ρ hvSkel]
    exact h.2 predIdx k hAct hvSkel
  · refine ⟨isVal_subst_true Δ v σ h.1, fun predIdx k hAct hvSkel => ?_⟩
    rw [isDataSkeleton_subst_of_isVal Δ v σ h.1] at hvSkel
    rw [isDataSkeleton_subst_id Δ σ hvSkel]
    exact h.2 predIdx k hAct hvSkel

theorem semanticCheckerRefineInv (Δ_all : Adts) (R_all : Refines) (D_rt : Defs) (defPure : Nat → Bool) :
    @CheckerRefineInv R_all (semanticRefineInv Δ_all R_all D_rt defPure) := by
  let _ : RefineTypeInv := semanticRefineInv Δ_all R_all D_rt defPure
  refine { cast_ok := fun hrd hargs hvas hchk predIdx k hAct => ?_ }
  rcases hAct with ⟨rd', hrd', hvp, hp, _, hk⟩
  rw [hrd] at hrd'
  injection hrd' with heq
  subst heq
  subst hk
  exact checkRefineCastCond_to_shape hvp hp hargs hvas hchk

theorem semanticValidStepRefineInv (Δ_all : Adts) (R_all : Refines) {D_cur D_rt : Defs} (defPure : Nat → Bool)
    (hDefsSF : DefsStoreFreeOn D_rt defPure)
    (hDefsNT : DefsNoTvarSelfOn D_rt defPure)
    (hDefsNFB : DefsNoFreeBvarsOn Δ_all D_rt defPure)
    (hPre : ∃ tail, D_cur ++ tail = D_rt) :
    @ValidStepRefineInv Δ_all D_cur (semanticRefineInv Δ_all R_all D_rt defPure) := by
  let _ : RefineTypeInv := semanticRefineInv Δ_all R_all D_rt defPure
  obtain ⟨tail, hTail⟩ := hPre
  have hMap : ∀ (i : Nat) (d : DefEntry), D_cur[i]? = some d → D_rt[i]? = some d := by
    intro i d hd
    have hlt : i < D_cur.length := (List.getElem?_eq_some_iff.mp hd).1
    rw [← hTail, List.getElem?_append_left hlt]
    exact hd
  refine
    { cast_to_check := fun hv _ _ hCast => ?_
      check_step := fun {ST ST' σ σ' alloc alloc' rId v cond cond'} hv htCond hChk hStep _ => ?_
      check_true := fun hv hChk => ?_ }
  · refine ⟨hv, fun predIdx k hAct hvSkel => ?_⟩
    have hShape := hCast predIdx k hAct
    rcases hAct with ⟨_, _, _, _, hp, _⟩
    obtain ⟨hsf, hnt, hnfb⟩ := castCondShape_substList_wf Δ_all hvSkel hp hShape
    exact ⟨hsf, hnt, hnfb, fun hEv =>
      evalPureTrue_castCond_to_app hDefsSF hDefsNT hvSkel hp hShape hEv⟩
  · refine ⟨hv, fun predIdx k hAct hvSkel => ?_⟩
    obtain ⟨hsf, hnt, hnfb, himp⟩ := hChk.2 predIdx k hAct hvSkel
    have hStepRt : Step Δ_all D_rt σ alloc cond σ' alloc' (.step cond') :=
      step_mapDefs_of_rtStoreFree (fun i d _ hd => hMap i d hd) hStep hsf
    have hFnRt :=
      @stepFn_complete trivialRefineInv trivialRefineSubstInv _ _ _ _ _ _ _ _ hStepRt
    obtain ⟨_, hsfOut, hallFn⟩ := rtStoreFree_stepFn_pure hDefsSF hsf hFnRt
    have hsf' := hsfOut cond' rfl
    have ⟨_, hntFn⟩ := stepFn_eraseToDyn_sim Δ_all hDefsNT [] alloc cond hsf hnt
    have hnt' := hntFn [] alloc' cond' (hallFn [])
    have hCurNFB : ∀ i d, defPure i = true → D_cur[i]? = some d → noFreeBvars Δ_all 0 d.body = true := by
      intro i d hi hd
      obtain ⟨d', hd', hnfbD⟩ := hDefsNFB i hi
      rw [hMap i d hd] at hd'
      injection hd' with heq; subst heq
      exact hnfbD
    have hnfb' :=
      step_preserves_noFreeBvars_of_typed hCurNFB hStep rfl hsf hnfb (hasType_to_trivial htCond)
    refine ⟨hsf', hnt', hnfb', fun hEv' => ?_⟩
    have hnv : isVal cond = false :=
      @step_not_val trivialRefineInv trivialRefineSubstInv _ _ _ _ _ _ _ _ hStepRt
    refine himp (fun a0 => ?_)
    obtain ⟨aEnd, hRed'⟩ := hEv' alloc'
    have hRedAt : PureRed Δ_all D_rt alloc cond aEnd (.lit (.bool true)) :=
      .head hnv hallFn hRed'
    exact pureRed_lit_alloc_indep hDefsSF hDefsNT hsf hnt hRedAt a0
  · refine ⟨hv, fun predIdx k hAct hvSkel => ?_⟩
    obtain ⟨_, _, _, himp⟩ := hChk.2 predIdx k hAct hvSkel
    exact himp (fun a0 => ⟨a0, .refl a0 (.lit (.bool true))⟩)

def ValSatTy [RI : RefineTypeInv] (Δ : Adts) (v : Expr) : Ty → Prop
  | .bot => False
  | .refine rId _ _ u => RI.valWitness Δ rId v ∧ ValSatTy Δ v u
  | .union a b => ValSatTy Δ v a ∨ ValSatTy Δ v b
  | _ => True

theorem sepSub_valSatTy [RI : RefineTypeInv] {Δ : Adts} {v : Expr}
    {ΓK ΓR : List (List ColKey)} {S T : Ty}
    (hsub : SepSub ΓK ΓR S T) :
    ValSatTy Δ v S → ValSatTy Δ v T := by
  have hrec := @SepSub.rec
    (fun _ _ S T _ => ValSatTy Δ v S → ValSatTy Δ v T)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
  apply hrec
  case sep_refl => intro _ _ _ _ h; exact h
  case sep_bot => intro _ _ _ _ h; exact False.elim h
  case sep_refine_unfold => intro _ _ _ _ _ _ _ _ _ ih h; exact ih h.2
  case sep_refine_same => intro _ _ _ _ _ _ _ _ _ _ _ _ ih h; exact ⟨h.1, ih h.2⟩
  case sep_union_l => intro _ _ _ _ _ _ _ ih h; exact Or.inl (ih h)
  case sep_union_r => intro _ _ _ _ _ _ _ ih h; exact Or.inr (ih h)
  case sep_union_elim => intro _ _ _ _ _ _ _ ih1 ih2 h; exact h.elim ih1 ih2
  case sep_trans => intro _ _ _ _ _ _ _ ih1 ih2 h; exact ih2 (ih1 h)
  case t => exact hsub
  all_goals (intros; exact True.intro)

theorem hasType_val_valSatTy [RI : RefineTypeInv] {Δ : Adts} {D : Defs} {ST : StoreTy}
    {v : Expr} {T : Ty}
    (ht : HasType Δ D ST 0 [] [] [] v T) (hv : isVal v = true) :
    ValSatTy Δ v T := by
  suffices hmain : ∀ {tvars ΓK ΓR Γ e U},
      HasType Δ D ST tvars ΓK ΓR Γ e U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → isVal e = true → ValSatTy Δ e U from
    hmain ht rfl rfl rfl rfl hv
  intro tvars ΓK ΓR Γ e U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e U _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → isVal e = true → ValSatTy Δ e U)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_lit_num => intros; exact True.intro
  case t_lit_str => intros; exact True.intro
  case t_lit_bool => intros; exact True.intro
  case t_lit_nothing => intros; exact True.intro
  case t_lam => intros; exact True.intro
  case t_recLam =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ happ _ _ htv hgk hgr _ _
    subst htv; subst hgk; subst hgr
    rcases @applyPolyArgsRel_wrapPolyBinders_shape trivialRefineInv trivialRefineSubstInv _ _ _ _ _ happ with
      ⟨_, _, _, rfl⟩ | ⟨_, hq⟩
    · exact True.intro
    · rcases hq with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact True.intro
  case t_methVal => intros; exact True.intro
  case t_tyLam => intros; exact True.intro
  case t_keyLam => intros; exact True.intro
  case t_rowLam => intros; exact True.intro
  case t_fold => intros; exact True.intro
  case t_tuple => intros; exact True.intro
  case t_record => intros; exact True.intro
  case t_record_val => intros; exact True.intro
  case t_rowLit => intros; exact True.intro
  case t_tableLit => intros; exact True.intro
  case t_refVal => intros; exact True.intro
  case t_arrVal => intros; exact True.intro
  case t_adtCtor => intros; exact True.intro
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hri ih htv hgk hgr hg hval
    exact ⟨hri, ih htv hgk hgr hg hval⟩
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ hsub ih htv hgk hgr hg hval
    exact sepSub_valSatTy hsub (ih htv hgk hgr hg hval)
  case t => exact h
  all_goals
    first
    | (intros; exact True.intro)
    | (intro _ _ _ _; intros; rename_i hval; cases hval)

theorem evalTopDecls_error_not_val {Δ : Adts} :
    ∀ (decls : List TopDecl) {fuel alloc : Nat} {D_rt : Defs} {σ : Store} {r : EvalResult},
      evalTopDecls fuel Δ D_rt σ alloc decls = .error r →
      ∀ σ' v, r ≠ .val σ' v
  | [], _, _, _, _, _, h => by cases h
  | .funGroup _ :: rest, _, _, _, _, _, h => evalTopDecls_error_not_val rest h
  | .valDecl ty init :: rest, fuel, alloc, D_rt, σ, _, h => by
    unfold evalTopDecls at h
    cases hres : evalStepsRem fuel Δ D_rt σ alloc (.sub init ty) with
    | mk res pair =>
      rcases pair with ⟨rf1, al1⟩
      rw [hres] at h
      cases res with
      | val _ _ => exact evalTopDecls_error_not_val rest h
      | dynErr _ => cases h; intro _ _ hc; cases hc
      | outOfFuel => cases h; intro _ _ hc; cases hc
      | stuck => cases h; intro _ _ hc; cases hc

theorem evalDAG_refine_sound
    {fuel : Nat} {mods : List ModuleUnit} {leaf : ModuleUnit}
    {σ : Store} {v mainE : Expr}
    {rId : Nat} {rArgs : List (Variance × Ty)} {baseTy : Ty}
    {rd : RefineDecl} {predIdx : Nat}
    (hCheck : checkDAG mods leaf = .ok ())
    (hMain : leaf.main = some (mainE, .refine rId rArgs [] baseTy))
    (hEval : evalDAG fuel mods leaf = .val σ v)
    (hRd : ((collectDagEnv mods leaf).2.1)[rId]? = some rd)
    (hNoDep : rd.valParamTys = [])
    (hPred : rd.predDefIdx = some predIdx)
    (hPurePred : storeFreeDefPred (collectDagEnv mods leaf).2.2 predIdx = true)
    (hSkel : isDataSkeleton v = true) :
    let env := collectDagEnv mods leaf
    let allAdts := env.1
    let allDefs := env.2.2
    ∃ tyArgs : List Ty,
      tyArgs.length = rd.variances.length ∧
      EvalPureTrue allAdts allDefs (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) ∧
      ∃ D_rt σ_rt remFuel alloc_rt,
        evalTopDecls fuel allAdts [] [] 1 ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) =
          .ok (D_rt, σ_rt, remFuel, alloc_rt) ∧
        EvalPureTrue allAdts D_rt (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) := by
  intro env allAdts allDefs
  have hfold := collectDagEnv_eq_folds mods leaf
  have hAdtsEq : allAdts = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [] :=
    congrArg Prod.fst hfold
  have hRefEq : env.2.1 = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) [] :=
    congrArg (fun p => p.2.1) hfold
  let Δ_all := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []
  let R_all := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) []
  let allDecls := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []
  unfold evalDAG at hEval
  dsimp only at hEval
  cases hTop : evalTopDecls fuel Δ_all [] [] 1 allDecls with
  | error r =>
    rw [hTop] at hEval
    exact False.elim (evalTopDecls_error_not_val allDecls hTop σ v hEval)
  | ok quad =>
    rcases quad with ⟨D_rt, σ_rt, remFuel, alloc_rt⟩
    rw [hTop, hMain] at hEval
    dsimp only at hEval
    obtain ⟨hSF, hNT, hNFB0, hIff0⟩ := evalTopDecls_pure_defs_sound hCheck hTop
    let defPure := storeFreeDefPred allDefs
    have hAdtsRaw : (collectDagEnv mods leaf).1 = Δ_all := hAdtsEq
    have hNFB : DefsNoFreeBvarsOn Δ_all D_rt defPure := hAdtsRaw ▸ hNFB0
    have hIff : ∀ {e : Expr} {b : Bool},
        rtStoreFree defPure e = true → noTvarSelf e = true →
        (EvalPureBool Δ_all allDefs e b ↔ EvalPureBool Δ_all D_rt e b) :=
      hAdtsRaw ▸ hIff0
    let _ : RefineTypeInv := semanticRefineInv Δ_all R_all D_rt defPure
    have _ : RefineSubstInv := semanticRefineSubstInv Δ_all R_all D_rt defPure hSF hNT
    have _ : CheckerRefineInv R_all := semanticCheckerRefineInv Δ_all R_all D_rt defPure
    obtain ⟨D_all, hwfΔ, _, hwfHooksAll, _, htopWf, hmainWf⟩ := checkDAG_sound hCheck
    have hwfRt0 : WfDefsAt Δ_all [] [] := fun _ hd => by cases hd
    obtain ⟨hsame, ST_rt, _, hwfRt', hwt'⟩ :=
      evalTopDecls_ok_sound hwfΔ
        (fun D_cur hPre => semanticValidStepRefineInv Δ_all R_all defPure hSF hNT hNFB hPre)
        hwfHooksAll htopWf rfl hwfRt0 wellTypedStore_empty hTop
    rw [hMain] at hmainWf
    obtain ⟨_, _, htMain⟩ := hmainWf
    have htMainRt : HasType Δ_all D_rt ST_rt 0 [] [] [] mainE (.refine rId rArgs [] baseTy) :=
      hasType_storeExt (storeTyExt_empty ST_rt) (hasType_sameDefTys hsame.symm htMain)
    have hwfHooksRt : WfHooksAt Δ_all D_rt :=
      wfHooksAt_of_prefixTys (tail := []) hwfHooksAll (by simp [hsame])
    have _ : ValidStepRefineInv Δ_all D_rt :=
      semanticValidStepRefineInv Δ_all R_all defPure hSF hNT hNFB ⟨[], List.append_nil _⟩
    have hRemSound := evalStepsRem_sound remFuel alloc_rt hwfΔ hwfHooksRt hwfRt' hwt' htMainRt
    rw [evalStepsRem_fst] at hRemSound
    obtain ⟨hv, ST_end, _, _, htVal⟩ := hRemSound.2 σ v hEval
    have hSat := (hasType_val_valSatTy htVal hv).1
    have hRd' : R_all[rId]? = some rd := by
      dsimp only [R_all]; rw [← hRefEq]; exact hRd
    have hAct : ActivePureRefine R_all defPure rId predIdx rd.variances.length :=
      ⟨rd, hRd', hNoDep, hPred, hPurePred, rfl⟩
    obtain ⟨tyArgs, hLen, hEvalRt⟩ := hSat.2 predIdx rd.variances.length hAct hSkel
    have hsfF := foldl_tyApp_gvar_rtStoreFree (defPure := defPure) hPurePred tyArgs
    have hsfV := isDataSkeleton_rtStoreFree defPure hSkel
    have hsfCall : rtStoreFree defPure (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) = true := by
      dsimp only [rtStoreFree] at hsfF hsfV ⊢
      simp [exprStoreFreeParam, exprListStoreFreeParam, hsfF, hsfV]
    have hntCall : noTvarSelf (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) = true := by
      simp [noTvarSelf, noTvarSelfList, foldl_tyApp_gvar_noTvarSelf predIdx tyArgs, isDataSkeleton_noTvarSelf v hSkel]
    have hEvalStatic : EvalPureTrue Δ_all allDefs (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) :=
      (hIff hsfCall hntCall).mpr hEvalRt
    dsimp only [allAdts, Δ_all] at hAdtsEq hEvalStatic hEvalRt hTop ⊢
    rw [← hAdtsEq] at hEvalStatic hEvalRt hTop
    exact ⟨tyArgs, hLen, hEvalStatic, D_rt, σ_rt, remFuel, alloc_rt, hTop, hEvalRt⟩

theorem evalDAG_refine_mono_sound
    {fuel : Nat} {mods : List ModuleUnit} {leaf : ModuleUnit}
    {σ : Store} {v mainE : Expr}
    {rId : Nat} {baseTy : Ty}
    {rd : RefineDecl} {predIdx : Nat}
    (hCheck : checkDAG mods leaf = .ok ())
    (hMain : leaf.main = some (mainE, .refine rId [] [] baseTy))
    (hEval : evalDAG fuel mods leaf = .val σ v)
    (hRd : ((collectDagEnv mods leaf).2.1)[rId]? = some rd)
    (hMono : rd.variances = [])
    (hNoDep : rd.valParamTys = [])
    (hPred : rd.predDefIdx = some predIdx)
    (hPurePred : storeFreeDefPred (collectDagEnv mods leaf).2.2 predIdx = true)
    (hSkel : isDataSkeleton v = true) :
    let env := collectDagEnv mods leaf
    EvalPureTrue env.1 env.2.2 (.app (.gvar predIdx) [v]) := by
  intro env
  obtain ⟨tyArgs, hLen, hEvalStatic, _⟩ :=
    evalDAG_refine_sound hCheck hMain hEval hRd hNoDep hPred hPurePred hSkel
  rw [hMono] at hLen
  have hNil : tyArgs = [] := List.eq_nil_of_length_eq_zero hLen
  subst hNil
  exact hEvalStatic

mutual
def isFirstOrderPoly (okAdt : Nat → Bool) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .bot | .tvar _ => true
  | .tuple ts => isFirstOrderPolyList okAdt ts
  | .data adtId args => okAdt adtId && isFirstOrderPolyDataArgs okAdt args
  | .refine _ _ _ u => isFirstOrderPoly okAdt u
  | .union a b => isFirstOrderPoly okAdt a && isFirstOrderPoly okAdt b
  | _ => false

def isFirstOrderPolyList (okAdt : Nat → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => isFirstOrderPoly okAdt t && isFirstOrderPolyList okAdt ts

def isFirstOrderPolyDataArgs (okAdt : Nat → Bool) : List (Variance × Ty) → Bool
  | [] => true
  | (v, t) :: as_ =>
    (v == .cov || v == .inv) && isFirstOrderPoly okAdt t && isFirstOrderPolyDataArgs okAdt as_
end

def isFirstOrderAdtDecl (okAdt : Nat → Bool) (adt : AdtDecl) : Bool :=
  adt.variances.all (fun v => v == .cov || v == .inv) &&
  adt.variants.all (fun vd => vd.fields.all (fun (_, ft) => isFirstOrderPoly okAdt ft))

private def isValidFirstOrderAdtMaskLoop (Δ : Adts) (mask : Array Bool) : Nat → List AdtDecl → Bool
  | _, [] => true
  | idx, adt :: rest =>
    (!(mask.getD idx false) || isFirstOrderAdtDecl (fun j => mask.getD j false) adt) &&
    isValidFirstOrderAdtMaskLoop Δ mask (idx + 1) rest

def isValidFirstOrderAdtMask (Δ : Adts) (mask : Array Bool) : Bool :=
  mask.size == Δ.length && isValidFirstOrderAdtMaskLoop Δ mask 0 Δ

private def stepFirstOrderAdtMask (adts : Array AdtDecl) (mask : Array Bool) : Bool × Array Bool := Id.run do
  let mut changed := false
  let mut next := mask
  for i in [0:adts.size] do
    if next.getD i false then
      if h : i < adts.size then
        if !isFirstOrderAdtDecl (fun j => mask.getD j false) adts[i] then
          next := next.set! i false
          changed := true
  return (changed, next)

private def computeFirstOrderAdtMaskLoop (adts : Array AdtDecl) : Nat → Array Bool → Array Bool
  | 0, mask => mask
  | fuel + 1, mask =>
    let (changed, next) := stepFirstOrderAdtMask adts mask
    if !changed then next else computeFirstOrderAdtMaskLoop adts fuel next

def computeFirstOrderAdtMask (Δ : Adts) : Array Bool :=
  let arr := Δ.toArray
  computeFirstOrderAdtMaskLoop arr arr.size ((List.replicate arr.size true).toArray)

def firstOrderAdtPred (Δ : Adts) : Nat → Bool :=
  let mask := computeFirstOrderAdtMask Δ
  if isValidFirstOrderAdtMask Δ mask then
    fun j => mask.getD j false
  else
    fun _ => false

def isFirstOrderDataTy (Δ : Adts) (t : Ty) : Bool :=
  isFirstOrderPoly (firstOrderAdtPred Δ) t

private theorem isValidFirstOrderAdtMaskLoop_sound {Δ : Adts} {mask : Array Bool} :
    ∀ (rest : List AdtDecl) (offset k : Nat),
      isValidFirstOrderAdtMaskLoop Δ mask offset rest = true →
      mask.getD (offset + k) false = true →
      k < rest.length →
      ∃ adt, rest[k]? = some adt ∧ isFirstOrderAdtDecl (fun j => mask.getD j false) adt = true
  | [], _, _, _, _, hlt => by simp at hlt
  | adt :: _, offset, 0, hloop, hmask, _ => by
    simp only [isValidFirstOrderAdtMaskLoop, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hloop
    rw [Nat.add_zero] at hmask
    rcases hloop.1 with hf | hok
    · rw [hf] at hmask; cases hmask
    · exact ⟨adt, rfl, hok⟩
  | _ :: rest, offset, k + 1, hloop, hmask, hlt => by
    simp only [isValidFirstOrderAdtMaskLoop, Bool.and_eq_true] at hloop
    have hmask' : mask.getD ((offset + 1) + k) false = true := by
      have heq : (offset + 1) + k = offset + (k + 1) := by omega
      rw [heq]; exact hmask
    have hlt' : k < rest.length := by simp at hlt; omega
    exact isValidFirstOrderAdtMaskLoop_sound rest (offset + 1) k hloop.2 hmask' hlt'

theorem firstOrderAdtPred_sound (Δ : Adts) :
    ∀ id, firstOrderAdtPred Δ id = true →
      ∃ adt, Δ[id]? = some adt ∧ isFirstOrderAdtDecl (firstOrderAdtPred Δ) adt = true := by
  intro id hid
  unfold firstOrderAdtPred at hid ⊢
  dsimp only at hid ⊢
  by_cases hvalid : isValidFirstOrderAdtMask Δ (computeFirstOrderAdtMask Δ) = true
  · simp only [hvalid, ↓reduceIte] at hid ⊢
    unfold isValidFirstOrderAdtMask at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    by_cases hlt : id < Δ.length
    · have hmask0 : (computeFirstOrderAdtMask Δ).getD (0 + id) false = true := by
        simpa using hid
      exact isValidFirstOrderAdtMaskLoop_sound Δ 0 id hvalid.2 hmask0 hlt
    · have hge : (computeFirstOrderAdtMask Δ).size ≤ id := by rw [hvalid.1]; omega
      simp [Array.getD, Nat.not_lt.mpr hge] at hid
  · simp [hvalid] at hid

mutual
private theorem isFirstOrderPoly_substAll {okAdt : Nat → Bool}
    {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hσ : ∀ i, isFirstOrderPoly okAdt (σT i) = true) :
    ∀ (t : Ty), isFirstOrderPoly okAdt t = true → isFirstOrderPoly okAdt (substAll σT σK σR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .bot, _ => rfl
  | .tvar i, _ => hσ i
  | .tuple ts, h => isFirstOrderPolyList_substAll σK σR hσ ts h
  | .data _ args, h => by
    simp only [isFirstOrderPoly, Bool.and_eq_true] at h
    simp [substAll, isFirstOrderPoly, h.1, isFirstOrderPolyDataArgs_substAll σK σR hσ args h.2]
  | .refine _ _ _ u, h => isFirstOrderPoly_substAll σK σR hσ u h
  | .union a b, h => by
    simp only [isFirstOrderPoly, Bool.and_eq_true] at h
    simp [substAll, isFirstOrderPoly, isFirstOrderPoly_substAll σK σR hσ a h.1,
      isFirstOrderPoly_substAll σK σR hσ b h.2]
  | .top, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .ref _, h | .rawArray _, h | .record _, h
  | .openRec _, h | .table _, h | .row _, h => by cases h

private theorem isFirstOrderPolyList_substAll {okAdt : Nat → Bool}
    {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hσ : ∀ i, isFirstOrderPoly okAdt (σT i) = true) :
    ∀ (ts : List Ty), isFirstOrderPolyList okAdt ts = true →
      isFirstOrderPolyList okAdt (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [isFirstOrderPolyList, Bool.and_eq_true] at h
    simp [substAllList, isFirstOrderPolyList, isFirstOrderPoly_substAll σK σR hσ t h.1,
      isFirstOrderPolyList_substAll σK σR hσ ts h.2]

private theorem isFirstOrderPolyDataArgs_substAll {okAdt : Nat → Bool}
    {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hσ : ∀ i, isFirstOrderPoly okAdt (σT i) = true) :
    ∀ (as_ : List (Variance × Ty)), isFirstOrderPolyDataArgs okAdt as_ = true →
      isFirstOrderPolyDataArgs okAdt (substAllVarList σT σK σR as_) = true
  | [], _ => rfl
  | (_, t) :: as_, h => by
    simp only [isFirstOrderPolyDataArgs, Bool.and_eq_true] at h
    simp [substAllVarList, isFirstOrderPolyDataArgs, h.1.1, isFirstOrderPoly_substAll σK σR hσ t h.1.2,
      isFirstOrderPolyDataArgs_substAll σK σR hσ as_ h.2]
end

private theorem isFirstOrderPolyList_forall {okAdt : Nat → Bool} :
    ∀ {ts : List Ty}, isFirstOrderPolyList okAdt ts = true ↔ ∀ t ∈ ts, isFirstOrderPoly okAdt t = true
  | [] => by simp [isFirstOrderPolyList]
  | _ :: ts => by simp [isFirstOrderPolyList, isFirstOrderPolyList_forall (ts := ts)]

private theorem isFirstOrderPolyDataArgs_to_list {okAdt : Nat → Bool} :
    ∀ {vs : List Variance} {ts : List Ty},
      ts.length = vs.length →
      isFirstOrderPolyDataArgs okAdt (vs.zip ts) = true →
      isFirstOrderPolyList okAdt ts = true
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | _ :: vs, _ :: ts, hlen, h => by
    simp only [List.zip_cons_cons, isFirstOrderPolyDataArgs, Bool.and_eq_true] at h
    simp [isFirstOrderPolyList, h.1.2,
      isFirstOrderPolyDataArgs_to_list (Nat.succ.inj hlen) h.2]

private theorem sepSub_isFirstOrderPoly {okAdt : Nat → Bool}
    {ΓK ΓR : List (List ColKey)} {S T : Ty}
    (hsub : SepSub ΓK ΓR S T) :
    isFirstOrderPoly okAdt T = true → isFirstOrderPoly okAdt S = true := by
  have hrec := @SepSub.rec
    (fun _ _ S T _ => isFirstOrderPoly okAdt T = true → isFirstOrderPoly okAdt S = true)
    (fun _ _ ts1 ts2 _ => isFirstOrderPolyList okAdt ts2 = true → isFirstOrderPolyList okAdt ts1 = true)
    (fun _ _ _ _ _ => True)
    (fun _ _ as1 as2 _ => isFirstOrderPolyDataArgs okAdt as2 = true → isFirstOrderPolyDataArgs okAdt as1 = true)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
  apply hrec
  case sep_refl => intro _ _ _ _ h; exact h
  case sep_bot => intros; rfl
  case sep_sing_str => intros; rfl
  case sep_tuple => intro _ _ _ _ _ ih h; exact ih h
  case sep_data =>
    intro _ _ _ _ _ _ ih h
    simp only [isFirstOrderPoly, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case sep_refine_unfold => intro _ _ _ _ _ _ _ _ _ ih h; exact ih h
  case sep_refine_same => intro _ _ _ _ _ _ _ _ _ _ _ _ ih h; exact ih h
  case sep_union_l =>
    intro _ _ _ _ _ _ _ ih h
    simp only [isFirstOrderPoly, Bool.and_eq_true] at h
    exact ih h.1
  case sep_union_r =>
    intro _ _ _ _ _ _ _ ih h
    simp only [isFirstOrderPoly, Bool.and_eq_true] at h
    exact ih h.2
  case sep_union_elim =>
    intro _ _ _ _ _ _ _ ih1 ih2 h
    simp [isFirstOrderPoly, ih1 h, ih2 h]
  case sep_trans => intro _ _ _ _ _ _ _ ih1 ih2 h; exact ih1 (ih2 h)
  case nil => intros; rfl
  case cons =>
    intro _ _ _ _ _ _ _ _ ih1 ih2 h
    simp only [isFirstOrderPolyList, Bool.and_eq_true] at h
    simp [isFirstOrderPolyList, ih1 h.1, ih2 h.2]
  case nil => intros; exact True.intro
  case cons => intros; exact True.intro
  case nil => intros; rfl
  case cons_cov =>
    intro _ _ _ _ _ _ _ _ ih1 ih2 h
    simp only [isFirstOrderPolyDataArgs, Bool.and_eq_true] at h
    simp [isFirstOrderPolyDataArgs, ih1 h.1.2, ih2 h.2]
  case cons_contra =>
    intro _ _ _ _ _ _ _ _ _ _ h
    simp [isFirstOrderPolyDataArgs] at h
  case cons_inv =>
    intro _ _ _ _ _ _ _ _ _ ih1 _ ih2 h
    simp only [isFirstOrderPolyDataArgs, Bool.and_eq_true] at h
    simp [isFirstOrderPolyDataArgs, ih1 h.1.2, ih2 h.2]
  case cons_bivar =>
    intro _ _ _ _ _ _ _ _ _ _ h
    simp [isFirstOrderPolyDataArgs] at h
  case t => exact hsub
  all_goals
    (intros; first | exact True.intro | (rename_i hT; cases hT))

theorem hasType_val_isDataSkeleton [RI : RefineTypeInv] {Δ : Adts} {D : Defs} {ST : StoreTy}
    {v : Expr} {T : Ty}
    (ht : HasType Δ D ST 0 [] [] [] v T)
    (hv : isVal v = true)
    (hfo : isFirstOrderDataTy Δ T = true) :
    isDataSkeleton v = true := by
  let okAdt := firstOrderAdtPred Δ
  suffices hmain : ∀ {tvars ΓK ΓR Γ e U},
      HasType Δ D ST tvars ΓK ΓR Γ e U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → isVal e = true →
      isFirstOrderPoly okAdt U = true → isDataSkeleton e = true from
    hmain ht rfl rfl rfl rfl hv hfo
  intro tvars ΓK ΓR Γ e U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e U _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → isVal e = true →
      isFirstOrderPoly okAdt U = true → isDataSkeleton e = true)
    (fun tvars ΓK ΓR Γ es ts _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → isValList es = true →
      isFirstOrderPolyList okAdt ts = true → isDataSkeletonList es = true)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_lit_num => intros; rfl
  case t_lit_str => intros; rfl
  case t_lit_bool => intros; rfl
  case t_lit_nothing => intros; rfl
  case t_lam => intros; rename_i hU; cases hU
  case t_recLam =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ happ _ _ htv hgk hgr _ _ hU
    subst htv; subst hgk; subst hgr
    rcases @applyPolyArgsRel_wrapPolyBinders_shape trivialRefineInv trivialRefineSubstInv _ _ _ _ _ happ with
      ⟨_, _, _, rfl⟩ | ⟨_, hq⟩
    · cases hU
    · rcases hq with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hU
  case t_methVal => intros; rename_i hU; cases hU
  case t_tyLam => intros; rename_i hU; cases hU
  case t_keyLam => intros; rename_i hU; cases hU
  case t_rowLam => intros; rename_i hU; cases hU
  case t_fold => intros; rename_i hU; cases hU
  case t_tuple =>
    intro _ _ _ _ alloc _ _ _ ih htv hgk hgr hg hval hU
    cases alloc with
    | none => cases hval
    | some _ => exact ih htv hgk hgr hg hval hU
  case t_record => intros; rename_i hU; cases hU
  case t_record_val => intros; rename_i hU; cases hU
  case t_rowLit => intros; rename_i hU; cases hU
  case t_tableLit => intros; rename_i hU; cases hU
  case t_refVal => intros; rename_i hU; cases hU
  case t_arrVal => intros; rename_i hU; cases hU
  case t_adtCtor =>
    intro _ _ _ _ adtId varIdx tyArgs alloc _ adt vdecl hadt hvar hlen _ _ _ _ ih htv hgk hgr hg hval hU
    cases alloc with
    | none => cases hval
    | some _ =>
      simp only [isFirstOrderPoly, Bool.and_eq_true] at hU
      obtain ⟨adt', hadt', hadtDecl⟩ := firstOrderAdtPred_sound Δ adtId hU.1
      rw [hadt] at hadt'; injection hadt' with heq; subst heq
      have htyArgsFo : isFirstOrderPolyList okAdt tyArgs = true :=
        isFirstOrderPolyDataArgs_to_list hlen hU.2
      unfold isFirstOrderAdtDecl at hadtDecl
      simp only [Bool.and_eq_true, List.all_eq_true] at hadtDecl
      have hvdFo := hadtDecl.2 vdecl (List.mem_of_getElem? hvar)
      have hσ : ∀ i, isFirstOrderPoly okAdt
          (match tyArgs[i]? with | some u => u | none => .tvar (i - tyArgs.length)) = true := by
        intro i
        cases hg : tyArgs[i]? with
        | none => rfl
        | some u => exact isFirstOrderPolyList_forall.mp htyArgsFo u (List.mem_of_getElem? hg)
      have hInstFo : isFirstOrderPolyList okAdt (instantiateVariantFields vdecl tyArgs) = true := by
        rw [isFirstOrderPolyList_forall]
        intro t ht
        unfold instantiateVariantFields at ht
        rcases List.mem_map.mp ht with ⟨⟨fk, ft⟩, hmem, rfl⟩
        exact isFirstOrderPoly_substAll ColKey.kvar idRowSubst hσ ft (hvdFo (fk, ft) hmem)
      exact ih htv hgk hgr hg hval hInstFo
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg hval hU
    exact ih htv hgk hgr hg hval hU
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ hsub ih htv hgk hgr hg hval hU
    exact ih htv hgk hgr hg hval (sepSub_isFirstOrderPoly hsub hU)
  case nil => intros; rfl
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 htv hgk hgr hg hval hts
    simp only [isValList, Bool.and_eq_true] at hval
    simp only [isFirstOrderPolyList, Bool.and_eq_true] at hts
    simp [isDataSkeletonList, ih1 htv hgk hgr hg hval.1 hts.1, ih2 htv hgk hgr hg hval.2 hts.2]
  case t => exact h
  all_goals
    (intros; first | exact True.intro | (rename_i hval _; cases hval))

theorem evalDAG_refine_firstOrder_sound
    {fuel : Nat} {mods : List ModuleUnit} {leaf : ModuleUnit}
    {σ : Store} {v mainE : Expr}
    {rId : Nat} {rArgs : List (Variance × Ty)} {baseTy : Ty}
    {rd : RefineDecl} {predIdx : Nat}
    (hCheck : checkDAG mods leaf = .ok ())
    (hMain : leaf.main = some (mainE, .refine rId rArgs [] baseTy))
    (hEval : evalDAG fuel mods leaf = .val σ v)
    (hRd : ((collectDagEnv mods leaf).2.1)[rId]? = some rd)
    (hNoDep : rd.valParamTys = [])
    (hPred : rd.predDefIdx = some predIdx)
    (hPurePred : storeFreeDefPred (collectDagEnv mods leaf).2.2 predIdx = true)
    (hFo : isFirstOrderDataTy (collectDagEnv mods leaf).1 baseTy = true) :
    let env := collectDagEnv mods leaf
    let allAdts := env.1
    let allDefs := env.2.2
    ∃ tyArgs : List Ty,
      tyArgs.length = rd.variances.length ∧
      EvalPureTrue allAdts allDefs (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) ∧
      ∃ D_rt σ_rt remFuel alloc_rt,
        evalTopDecls fuel allAdts [] [] 1 ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) =
          .ok (D_rt, σ_rt, remFuel, alloc_rt) ∧
        EvalPureTrue allAdts D_rt (.app (tyArgs.foldl Expr.tyApp (.gvar predIdx)) [v]) := by
  have hSkel : isDataSkeleton v = true := by
    let _ : RefineTypeInv := trivialRefineInv
    have _ : RefineSubstInv := trivialRefineSubstInv
    have _ : CheckerRefineInv ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) []) :=
      trivialCheckerRefineInv _
    have hAdtsEq : (collectDagEnv mods leaf).1 = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [] :=
      congrArg Prod.fst (collectDagEnv_eq_folds mods leaf)
    let Δ_all := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []
    let allDecls := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []
    obtain ⟨D_all, hwfΔ, _, hwfHooksAll, _, htopWf, hmainWf⟩ := checkDAG_sound hCheck
    have hEval' := hEval
    unfold evalDAG at hEval'
    dsimp only at hEval'
    cases hTop : evalTopDecls fuel Δ_all [] [] 1 allDecls with
    | error r =>
      rw [hTop] at hEval'
      exact False.elim (evalTopDecls_error_not_val allDecls hTop σ v hEval')
    | ok quad =>
      rcases quad with ⟨D_rt, σ_rt, remFuel, alloc_rt⟩
      rw [hTop, hMain] at hEval'
      dsimp only at hEval'
      have hwfRt0 : WfDefsAt Δ_all [] [] := fun _ hd => by cases hd
      obtain ⟨hsame, ST_rt, _, hwfRt', hwt'⟩ :=
        evalTopDecls_ok_sound hwfΔ (fun D_cur _ => trivialValidStepRefineInv Δ_all D_cur)
          hwfHooksAll htopWf rfl hwfRt0 wellTypedStore_empty hTop
      rw [hMain] at hmainWf
      obtain ⟨_, _, htMain⟩ := hmainWf
      have htMainRt : HasType Δ_all D_rt ST_rt 0 [] [] [] mainE (.refine rId rArgs [] baseTy) :=
        hasType_storeExt (storeTyExt_empty ST_rt) (hasType_sameDefTys hsame.symm htMain)
      have hwfHooksRt : WfHooksAt Δ_all D_rt :=
        wfHooksAt_of_prefixTys (tail := []) hwfHooksAll (by simp [hsame])
      have _ : ValidStepRefineInv Δ_all D_rt := trivialValidStepRefineInv Δ_all D_rt
      have hRemSound := evalStepsRem_sound remFuel alloc_rt hwfΔ hwfHooksRt hwfRt' hwt' htMainRt
      rw [evalStepsRem_fst] at hRemSound
      obtain ⟨hv, _, _, _, htVal⟩ := hRemSound.2 σ v hEval'
      have hFo' : isFirstOrderDataTy Δ_all (.refine rId rArgs [] baseTy) = true := by
        dsimp only [Δ_all, isFirstOrderDataTy, isFirstOrderPoly]
        rw [← hAdtsEq]
        exact hFo
      exact hasType_val_isDataSkeleton htVal hv hFo'
  exact evalDAG_refine_sound hCheck hMain hEval hRd hNoDep hPred hPurePred hSkel

theorem evalDAG_refine_mono_firstOrder_sound
    {fuel : Nat} {mods : List ModuleUnit} {leaf : ModuleUnit}
    {σ : Store} {v mainE : Expr}
    {rId : Nat} {baseTy : Ty}
    {rd : RefineDecl} {predIdx : Nat}
    (hCheck : checkDAG mods leaf = .ok ())
    (hMain : leaf.main = some (mainE, .refine rId [] [] baseTy))
    (hEval : evalDAG fuel mods leaf = .val σ v)
    (hRd : ((collectDagEnv mods leaf).2.1)[rId]? = some rd)
    (hMono : rd.variances = [])
    (hNoDep : rd.valParamTys = [])
    (hPred : rd.predDefIdx = some predIdx)
    (hPurePred : storeFreeDefPred (collectDagEnv mods leaf).2.2 predIdx = true)
    (hFo : isFirstOrderDataTy (collectDagEnv mods leaf).1 baseTy = true) :
    let env := collectDagEnv mods leaf
    EvalPureTrue env.1 env.2.2 (.app (.gvar predIdx) [v]) := by
  intro env
  obtain ⟨tyArgs, hLen, hEvalStatic, _⟩ :=
    evalDAG_refine_firstOrder_sound hCheck hMain hEval hRd hNoDep hPred hPurePred hFo
  rw [hMono] at hLen
  have hNil : tyArgs = [] := List.eq_nil_of_length_eq_zero hLen
  subst hNil
  exact hEvalStatic

private theorem noTvarSelfBranches_forall :
    ∀ {bs : List (Nat × Expr)}, noTvarSelfBranches bs = true ↔ ∀ p ∈ bs, noTvarSelf p.2 = true
  | [] => by simp [noTvarSelfBranches]
  | p :: bs => by rcases p with ⟨_, _⟩; simp [noTvarSelfBranches, noTvarSelfBranches_forall (bs := bs)]

private theorem directChildren_noTvarSelf {parent child : Expr}
    (hmem : child ∈ directChildren parent)
    (hnt : noTvarSelf parent = true) :
    noTvarSelf child = true := by
  cases parent with
  | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ => cases hmem
  | methVal _ b =>
    simp only [directChildren, List.mem_singleton] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    subst hmem; exact hnt.2
  | lam _ b | tyLam b | keyLam _ b | rowLam _ b | fold _ b | unfold b
  | tyApp b _ | keyApp b _ | rowApp b _ | tupleGet b _ | instFields b _
  | getField b _ | getFieldDirect b _ | rowColCount b | tableEmpty1 b _
  | tableEmptyFromRow b | tableLen b | tableColCount b | tableEmpty b
  | allocRef _ b | deref b | rawArrayLen b | isAdt _ b | isVariant _ _ b
  | sub b _ | raise b =>
    simp only [directChildren, List.mem_singleton] at hmem
    subst hmem; exact hnt
  | recLam _ bodies _ _ =>
    exact noTvarSelfList_forall.mp hnt child hmem
  | letrec _ bodies body =>
    simp only [directChildren, List.mem_cons] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | hb
    · exact hnt.2
    · exact noTvarSelfList_forall.mp hnt.1 child hb
  | tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
    exact noTvarSelfList_forall.mp hnt child hmem
  | record _ fs | rowLit _ fs =>
    simp only [directChildren, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    exact noTvarSelfFields_forall.mp hnt p hp
  | recExtend base updates =>
    simp only [directChildren, List.mem_cons, List.mem_map] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | ⟨p, hp, rfl⟩
    · exact hnt.1
    · exact noTvarSelfFields_forall.mp hnt.2 p hp
  | rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
  | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
  | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
  | asTag _ a b | let_ _ a b | seq a b | tryCatch a b | refineCast _ _ a b | refineCheck _ _ a b =>
    simp only [directChildren, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | rfl
    · exact hnt.1
    · exact hnt.2
  | tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c
  | rawArraySet a b c | if_ a b c =>
    simp only [directChildren, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | rfl | rfl
    · exact hnt.1.1
    · exact hnt.1.2
    · exact hnt.2
  | tableRow tbl args | tableSelect tbl args | app tbl args =>
    simp only [directChildren, List.mem_cons] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | ha
    · exact hnt.1
    · exact noTvarSelfList_forall.mp hnt.2 child ha
  | tableLit _ _ _ rows =>
    dsimp only [directChildren] at hmem
    dsimp only [noTvarSelf] at hnt
    induction rows with
    | nil => cases hmem
    | cons r rs ih =>
      dsimp only [List.foldr] at hmem
      simp only [noTvarSelfRows, Bool.and_eq_true] at hnt
      rcases List.mem_append.mp hmem with hr | hrs
      · exact noTvarSelfList_forall.mp hnt.1 child hr
      · exact ih hrs hnt.2
  | cases_ _ _ _ scrut branches elseBr =>
    simp only [directChildren, List.mem_cons, List.mem_append, List.mem_map] at hmem
    simp only [noTvarSelf, Bool.and_eq_true] at hnt
    rcases hmem with rfl | ⟨p, hp, rfl⟩ | helse
    · exact hnt.1.1
    · exact noTvarSelfBranches_forall.mp hnt.1.2 p hp
    · cases elseBr with
      | none => cases helse
      | some eb =>
        simp only [List.mem_singleton] at helse
        subst helse; exact hnt.2

private theorem isSubExprOf_noTvarSelf {target root : Expr}
    (h : IsSubExprOf target root) (hnt : noTvarSelf root = true) :
    noTvarSelf target = true := by
  induction h with
  | refl => exact hnt
  | step hmem _ ih => exact ih (directChildren_noTvarSelf hmem hnt)

private theorem mem_topDeclsRawDefs_of_mem :
    ∀ {ds : List TopDecl} {decl : TopDecl} {d : DefEntry},
      decl ∈ ds → d ∈ declRawDefs decl → d ∈ topDeclsRawDefs ds
  | [], _, _, h, _ => by cases h
  | x :: xs, decl, d, hmem, hd => by
    have hsplit : topDeclsRawDefs (x :: xs) = declRawDefs x ++ topDeclsRawDefs xs := by
      simp [topDeclsRawDefs]
    rw [hsplit]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact List.mem_append_left _ hd
    · exact List.mem_append_right _ (mem_topDeclsRawDefs_of_mem hrest hd)

private theorem inLeafModule_noTvarSelf {mods : List ModuleUnit} {leaf : ModuleUnit} {target : Expr}
    (hCheck : checkDAG mods leaf = .ok ())
    (hIn : InLeafModule leaf target) :
    noTvarSelf target = true := by
  obtain ⟨hallWf, hmainWf⟩ := checkDAG_allDefs_wf hCheck
  have hDefsEq : (collectDagEnv mods leaf).2.2 =
      topDeclsRawDefs ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) :=
    congrArg (fun p => p.2.2) (collectDagEnv_eq_folds mods leaf)
  have hLeafSub : ∀ d ∈ topDeclsRawDefs leaf.decls, d ∈ (collectDagEnv mods leaf).2.2 := by
    intro d hd
    rw [hDefsEq, List.foldl_append]
    dsimp only [List.foldl]
    rw [topDeclsRawDefs_append]
    exact List.mem_append_right _ hd
  rcases hIn with ⟨fds, hfgMem, fd, hfdMem, hsub⟩ | ⟨ty, init, hvdMem, hsub⟩ | ⟨mainE, mainTy, hmEq, hsub⟩
  · have hmem : fd ∈ (collectDagEnv mods leaf).2.2 :=
      hLeafSub fd (mem_topDeclsRawDefs_of_mem hfgMem hfdMem)
    exact isSubExprOf_noTvarSelf hsub (hallWf fd hmem).1
  · have hmem : { ty := ty, body := init } ∈ (collectDagEnv mods leaf).2.2 :=
      hLeafSub { ty := ty, body := init } (mem_topDeclsRawDefs_of_mem hvdMem List.mem_cons_self)
    exact isSubExprOf_noTvarSelf hsub (hallWf { ty := ty, body := init } hmem).1
  · exact isSubExprOf_noTvarSelf hsub (hmainWf mainE mainTy hmEq).1

private theorem wfVcEnvVal_substEnv_storeFree {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    {cone : ReachableCone} {vs : List Expr}
    (hvs : ∀ v ∈ vs, WfVcEnvVal Δ D defPure cone v) :
    ∀ i, rtStoreFree defPure (substEnv vs i) = true := by
  intro i
  unfold substEnv
  split
  · rename_i hlt
    exact (hvs vs[i] (List.getElem_mem hlt)).store_free
  · rfl

private theorem substEnv_noTvarSelf {vs : List Expr}
    (hvs : ∀ v ∈ vs, noTvarSelf v = true) :
    ∀ i, noTvarSelf (substEnv vs i) = true := by
  intro i
  unfold substEnv
  split
  · rename_i hlt
    exact hvs vs[i] (List.getElem_mem hlt)
  · rfl

private theorem liftN_rtStoreFree (Δ : Adts) (k : Nat) {defPure : Nat → Bool} {σ : Nat → Expr}
    (hσ : ∀ i, rtStoreFree defPure (σ i) = true) :
    ∀ i, rtStoreFree defPure (liftN Δ k σ i) = true := by
  intro i
  unfold liftN
  split
  · rfl
  · dsimp only [rtStoreFree]
    rw [exprStoreFreeParam_rename]
    exact hσ (i - k)

private theorem liftN_noTvarSelf (Δ : Adts) (k : Nat) {σ : Nat → Expr}
    (hσ : ∀ i, noTvarSelf (σ i) = true) :
    ∀ i, noTvarSelf (liftN Δ k σ i) = true := by
  intro i
  unfold liftN
  split
  · rfl
  · rw [noTvarSelf_rename]
    exact hσ (i - k)

theorem runVcGenAndElide_vc_drt_sound
    {fuel remFuel alloc_rt : Nat}
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    {D_rt : Defs} {σ_rt : Store}
    {vc : GeneratedVcItem}
    (hCheck : checkDAG depUnits leafUnit = .ok ())
    (hEvalTop : evalTopDecls fuel
      ((depUnits ++ [leafUnit]).foldl (fun acc m => acc ++ m.adts) [])
      [] [] 1
      ((depUnits ++ [leafUnit]).foldl (fun acc m => acc ++ m.decls) []) =
        .ok (D_rt, σ_rt, remFuel, alloc_rt))
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs)
    (hPredPure : vc.isPredicateStoreFree = true)
    (hDenote : vc.Denote) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    ∃ (raw : RawVc)
      (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
      (predIdx : Nat) (origLbl : PString),
      raw ∈ collectRawVcsInModule depUnits leafUnit ∧
      raw.castPath = vc.castPath ∧
      (allRefines[rId]?).bind (·.predDefIdx) = some predIdx ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      InLeafModule leafUnit
        (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      RawVc.Denote allAdts allDefs (storeFreeDefPred allDefs) vc.cone raw ∧
      (vc.isValStoreFree = true →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = raw.rawEnv.length →
          (∀ v ∈ rawVs, WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone v) →
          (∀ v ∈ rawVs, noTvarSelf v = true) →
          FullBindersHold allAdts allDefs τs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts allDefs τs rawVs raw.rawPathFacts →
          EvalPureTrue allAdts D_rt
            (.let_ (substTyList τs vc.baseTy)
              (substList allAdts rawVs (substTyListExpr τs raw.valExpr))
              (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) ∧
          ∀ (a0 : Nat),
            ∃ (v : Expr) (fuelElided fuelCast : Nat),
              isVal v = true ∧
              (∀ σ : Store,
                evalSteps fuelElided allAdts D_rt σ a0
                  (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = .val σ v) ∧
              (∀ σ : Store,
                evalSteps fuelCast allAdts D_rt σ a0
                  (substList allAdts rawVs
                    (substTyListExpr τs
                      (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                        raw.valExpr raw.condOnBvar0Expr))) = .val σ v)) ∧
      (vc.isValStoreFree = false →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = raw.rawEnv.length →
          (∀ u ∈ rawVs, WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone u) →
          (∀ u ∈ rawVs, noTvarSelf u = true) →
          FullBindersHold allAdts allDefs τs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts allDefs τs rawVs raw.rawPathFacts →
          (∀ w : Expr,
            WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone w →
            noTvarSelf w = true →
            FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w →
            EvalPureTrue allAdts D_rt
              (substList allAdts [w]
                (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)))) ∧
          ∀ (σ σ' : Store) (a0 a1 : Nat) (v : Expr),
            StepFnStar allAdts D_rt σ a0
              (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) σ' a1 v →
            WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone v →
            noTvarSelf v = true →
            FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred v →
            ∃ fuelElided fuelCast : Nat,
              evalSteps fuelElided allAdts D_rt σ a0
                (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = .val σ' v ∧
              evalSteps fuelCast allAdts D_rt σ a0
                (substList allAdts rawVs
                  (substTyListExpr τs
                    (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                      raw.valExpr raw.condOnBvar0Expr))) = .val σ' v) := by
  intro env allAdts allRefines allDefs
  let defPure := storeFreeDefPred allDefs
  obtain ⟨_, _, _, hIff⟩ := evalTopDecls_pure_defs_sound hCheck hEvalTop
  obtain ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hPred, hPredSf, hValSf,
      hBaseTy, hTyVar, hCastPath, hAtPath, hInLeaf, hVcEq⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hPredPure' := hPredPure; rw [hVcEq] at hPredPure'
  have hDenote' := hDenote; rw [hVcEq] at hDenote'
  have hRawDenote0 :
      RawVc.Denote allAdts allDefs defPure
        (optimizeVc allAdts allAdts.toArray allDefs.toArray defPure raw).cone raw :=
    optimizeVc_sound
      (@List.toList_toArray _ allAdts).symm
      (@List.toList_toArray _ allDefs).symm
      (storeFreeDefPred_sound allDefs)
      hPredSf hValSf hPredPure' hDenote'
  have hRawDenote : RawVc.Denote allAdts allDefs defPure vc.cone raw := by
    rw [hVcEq]; exact hRawDenote0
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq
    allAdts allAdts.toArray allDefs.toArray defPure raw
  have hPredField : vc.isPredicateStoreFree = raw.isPredicateStoreFree := by
    rw [hVcEq, hOptFields]
  have hValField : vc.isValStoreFree = raw.isValStoreFree := by
    rw [hVcEq, hOptFields]
  have hRawCondSf : rtStoreFree defPure raw.condOnBvar0Expr = true := by
    have hGiven : exprStoreFreeGiven defPure raw.condOnBvar0Expr = true := by
      rw [← hPredSf, ← hPredField]; exact hPredPure
    exact exprStoreFreeGiven_implies_param true defPure hGiven
  have hCastNt : noTvarSelf (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) = true :=
    inLeafModule_noTvarSelf hCheck hInLeaf
  simp only [noTvarSelf, Bool.and_eq_true] at hCastNt
  refine ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hCastPath, hPred, hAtPath, hInLeaf, hRawDenote, ?_, ?_⟩
  · intro hValPure τs rawVs hτsLen hτsClosed hVsLen hVsWf hVsNt hBinders hPathFacts
    have hRawValTrue : raw.isValStoreFree = true := by rw [← hValField]; exact hValPure
    have hEvalStatic := hRawDenote τs rawVs (by rw [hTyVar]; exact hτsLen) hτsClosed hVsLen hVsWf hBinders hPathFacts
    rw [hRawValTrue] at hEvalStatic
    simp only [↓reduceIte] at hEvalStatic
    rw [hBaseTy] at hEvalStatic
    have hRawValSf : rtStoreFree defPure raw.valExpr = true := by
      have hGiven : exprStoreFreeGiven defPure raw.valExpr = true := by
        rw [← hValSf, ← hValField]; exact hValPure
      exact exprStoreFreeGiven_implies_param true defPure hGiven
    have hValSubSf : rtStoreFree defPure (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = true := by
      refine exprStoreFreeParam_subst true defPure allAdts (wfVcEnvVal_substEnv_storeFree hVsWf) ?_
      unfold substTyListExpr
      rw [exprStoreFreeParam_substAllExpr]
      exact hRawValSf
    have hCondSubSf : rtStoreFree defPure
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)) = true := by
      refine exprStoreFreeParam_subst true defPure allAdts
        (liftN_rtStoreFree allAdts 1 (wfVcEnvVal_substEnv_storeFree hVsWf)) ?_
      unfold substTyListExpr
      rw [exprStoreFreeParam_substAllExpr]
      exact hRawCondSf
    have hValSubNt : noTvarSelf (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = true := by
      refine noTvarSelf_subst allAdts _ ?_ (substEnv_noTvarSelf hVsNt)
      exact noTvarSelf_substAllExpr _ _ _ _ hCastNt.1
    have hCondSubNt : noTvarSelf
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)) = true := by
      refine noTvarSelf_subst allAdts _ ?_ (liftN_noTvarSelf allAdts 1 (substEnv_noTvarSelf hVsNt))
      exact noTvarSelf_substAllExpr _ _ _ _ hCastNt.2
    have hLetSf : rtStoreFree defPure
        (.let_ (substTyList τs vc.baseTy)
          (substList allAdts rawVs (substTyListExpr τs raw.valExpr))
          (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) = true := by
      dsimp only [rtStoreFree] at hValSubSf hCondSubSf ⊢
      simp [exprStoreFreeParam, hValSubSf, hCondSubSf]
    have hLetNt : noTvarSelf
        (.let_ (substTyList τs vc.baseTy)
          (substList allAdts rawVs (substTyListExpr τs raw.valExpr))
          (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) = true := by
      simp [noTvarSelf, hValSubNt, hCondSubNt]
    have hEvalRt := (hIff hLetSf hLetNt).mp hEvalStatic
    exact ⟨hEvalRt, fun a0 => cast_elide_evalSteps_sound origLbl hEvalRt a0⟩
  · intro hValImpure τs rawVs hτsLen hτsClosed hVsLen hVsWf hVsNt hBinders hPathFacts
    have hRawValFalse : raw.isValStoreFree = false := by rw [← hValField]; exact hValImpure
    have hForallStatic := hRawDenote τs rawVs (by rw [hTyVar]; exact hτsLen) hτsClosed hVsLen hVsWf hBinders hPathFacts
    rw [hRawValFalse] at hForallStatic
    simp only [Bool.false_eq_true, ↓reduceIte] at hForallStatic
    have hCondSubSf : rtStoreFree defPure
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)) = true := by
      refine exprStoreFreeParam_subst true defPure allAdts
        (liftN_rtStoreFree allAdts 1 (wfVcEnvVal_substEnv_storeFree hVsWf)) ?_
      unfold substTyListExpr
      rw [exprStoreFreeParam_substAllExpr]
      exact hRawCondSf
    have hCondSubNt : noTvarSelf
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)) = true := by
      refine noTvarSelf_subst allAdts _ ?_ (liftN_noTvarSelf allAdts 1 (substEnv_noTvarSelf hVsNt))
      exact noTvarSelf_substAllExpr _ _ _ _ hCastNt.2
    have hForallRt : ∀ w : Expr,
        WfVcEnvVal allAdts allDefs defPure vc.cone w →
        noTvarSelf w = true →
        FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w →
        EvalPureTrue allAdts D_rt
          (substList allAdts [w]
            (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) := by
      intro w hwWf hwNt hwPred
      have hEvStatic := hForallStatic w hwWf hwPred
      have hwSf : rtStoreFree defPure
          (substList allAdts [w]
            (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) = true := by
        refine exprStoreFreeParam_substList true defPure allAdts ?_ hCondSubSf
        have hwsf0 := hwWf.store_free
        dsimp only [rtStoreFree] at hwsf0
        simp [exprListStoreFreeParam, hwsf0]
      have hwNtSub : noTvarSelf
          (substList allAdts [w]
            (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) = true := by
        exact noTvarSelf_substList allAdts (by simp [noTvarSelfList, hwNt]) hCondSubNt
      exact (hIff hwSf hwNtSub).mp hEvStatic
    refine ⟨hForallRt, fun σ σ' a0 a1 v hValEval hvWf hvNt hvPred => ?_⟩
    let P : Expr → Prop := fun w =>
      WfVcEnvVal allAdts allDefs defPure vc.cone w ∧
      noTvarSelf w = true ∧
      FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w
    exact impure_cast_elide_evalSteps_sound
      (P := P)
      (ty := substTyList τs (.refine rId rArgs rValArgs vc.baseTy))
      origLbl
      (val := substList allAdts rawVs (substTyListExpr τs raw.valExpr))
      (cond := subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))
      hValEval
      hvWf.is_val
      ⟨hvWf, hvNt, hvPred⟩
      (fun w ⟨hwWf, hwNt, hwPred⟩ => hForallRt w hwWf hwNt hwPred)

private theorem liftN_bvar_all (Δ : Adts) (k : Nat) {σ : Nat → Expr}
    (h : ∀ i, σ i = .bvar i) : ∀ i, liftN Δ k σ i = .bvar i := by
  intro i
  unfold liftN
  split
  · rfl
  · rw [h (i - k)]
    dsimp only [StaticPyret.rename]
    congr 1
    omega

private theorem shiftAllSubstEnv_bvar_all (dt dk dr : Nat) {σ : Nat → Expr}
    (h : ∀ i, σ i = .bvar i) : ∀ i, shiftAllSubstEnv dt dk dr σ i = .bvar i := by
  intro i
  unfold shiftAllSubstEnv shiftAllExpr
  rw [h i]
  rfl

private theorem shiftEnvByBinders_bvar_all :
    ∀ (pbs : List PolyBinder) {σ : Nat → Expr},
      (∀ i, σ i = .bvar i) → ∀ i, shiftEnvByBinders pbs σ i = .bvar i
  | [], _, h => h
  | .ty :: bs, _, h => shiftEnvByBinders_bvar_all bs (shiftAllSubstEnv_bvar_all 1 0 0 h)
  | .key _ :: bs, _, h => shiftEnvByBinders_bvar_all bs (shiftAllSubstEnv_bvar_all 0 1 0 h)
  | .row _ :: bs, _, h => shiftEnvByBinders_bvar_all bs (shiftAllSubstEnv_bvar_all 0 0 1 h)

mutual
private theorem subst_bvar_all_id (Δ : Adts) :
    ∀ (e : Expr) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → StaticPyret.subst Δ σ e = e
  | .bvar i, _, hσ => hσ i
  | .gvar _, _, _ | .lit _, _, _ | .refVal _, _, _ | .arrVal _, _, _ | .allocUninit _, _, _ => rfl
  | .lam ps b, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ b (liftN_bvar_all Δ ps.length hσ)]
  | .recLam sig bs _ _, _, hσ => by
    simp [StaticPyret.subst, substBodies_bvar_all_id Δ bs sig sig.length hσ]
  | .letrec sig bs b, _, hσ => by
    simp [StaticPyret.subst, substBodies_bvar_all_id Δ bs sig sig.length hσ,
      subst_bvar_all_id Δ b (liftN_bvar_all Δ sig.length hσ)]
  | .methVal _ b, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ b (liftN_bvar_all Δ 1 hσ)]
  | .tyLam b, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ b (shiftAllSubstEnv_bvar_all 1 0 0 hσ)]
  | .keyLam _ b, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ b (shiftAllSubstEnv_bvar_all 0 1 0 hσ)]
  | .rowLam _ b, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ b (shiftAllSubstEnv_bvar_all 0 0 1 hσ)]
  | .fold _ x, _, hσ | .unfold x, _, hσ | .tyApp x _, _, hσ
  | .keyApp x _, _, hσ | .rowApp x _, _, hσ | .tupleGet x _, _, hσ
  | .instFields x _, _, hσ | .getField x _, _, hσ | .getFieldDirect x _, _, hσ
  | .rowColCount x, _, hσ | .tableEmpty1 x _, _, hσ | .tableEmptyFromRow x, _, hσ
  | .tableLen x, _, hσ | .tableColCount x, _, hσ | .tableEmpty x, _, hσ
  | .allocRef _ x, _, hσ | .deref x, _, hσ | .rawArrayLen x, _, hσ
  | .isAdt _ x, _, hσ | .isVariant _ _ x, _, hσ | .sub x _, _, hσ
  | .raise x, _, hσ => by simp [StaticPyret.subst, subst_bvar_all_id Δ x hσ]
  | .tuple _ es, _, hσ | .rawArrayLit _ es, _, hσ | .adtCtor _ _ _ _ es, _, hσ
  | .primApp _ es, _, hσ | .eqStep _ _ _ es, _, hσ => by
    simp [StaticPyret.subst, substExprs_bvar_all_id Δ es hσ]
  | .record _ fs, _, hσ | .rowLit _ fs, _, hσ => by
    simp [StaticPyret.subst, substFields_bvar_all_id Δ fs hσ]
  | .recExtend base upd, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ base hσ, substFields_bvar_all_id Δ upd hσ]
  | .rowLit1 a b, _, hσ | .rowGet a b, _, hσ | .rowHas a b, _, hσ
  | .rowColNameN a b, _, hσ | .tableColNameN a b, _, hσ | .tableRowN a b, _, hσ
  | .tableAddRow a b, _, hσ | .tableStack a b, _, hσ | .tableHConcat a b, _, hσ
  | .tableDrop a b, _, hσ | .setRef a b, _, hσ | .rawArrayOf _ a b, _, hσ
  | .rawArrayGet a b, _, hσ | .asTag _ a b, _, hσ | .seq a b, _, hσ
  | .tryCatch a b, _, hσ | .refineCheck _ _ a b, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ a hσ, subst_bvar_all_id Δ b hσ]
  | .let_ _ a b, _, hσ | .refineCast _ _ a b, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ a hσ, subst_bvar_all_id Δ b (liftN_bvar_all Δ 1 hσ)]
  | .tableCell a b c, _, hσ | .tableCellIndex a b c, _, hσ
  | .tableReplaceCol a b c, _, hσ | .tableRename a b c, _, hσ
  | .rawArraySet a b c, _, hσ | .if_ a b c, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ a hσ, subst_bvar_all_id Δ b hσ, subst_bvar_all_id Δ c hσ]
  | .tableRow tbl args, _, hσ | .tableSelect tbl args, _, hσ | .app tbl args, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ tbl hσ, substExprs_bvar_all_id Δ args hσ]
  | .tableLit _ _ _ rs, _, hσ => by simp [StaticPyret.subst, substRows_bvar_all_id Δ rs hσ]
  | .cases_ adtId _ _ s brs eb, _, hσ => by
    simp [StaticPyret.subst, subst_bvar_all_id Δ s hσ,
      substBranches_bvar_all_id Δ adtId brs hσ, substOpt_bvar_all_id Δ eb hσ]

private theorem substExprs_bvar_all_id (Δ : Adts) :
    ∀ (es : List Expr) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → substExprs Δ σ es = es
  | [], _, _ => rfl
  | e :: es, _, hσ => by simp [substExprs, subst_bvar_all_id Δ e hσ, substExprs_bvar_all_id Δ es hσ]

private theorem substFields_bvar_all_id (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → substFields Δ σ fs = fs
  | [], _, _ => rfl
  | (_, e) :: fs, _, hσ => by simp [substFields, subst_bvar_all_id Δ e hσ, substFields_bvar_all_id Δ fs hσ]

private theorem substRows_bvar_all_id (Δ : Adts) :
    ∀ (rs : List (List Expr)) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → substRows Δ σ rs = rs
  | [], _, _ => rfl
  | r :: rs, _, hσ => by simp [substRows, substExprs_bvar_all_id Δ r hσ, substRows_bvar_all_id Δ rs hσ]

private theorem substBranches_bvar_all_id (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → substBranches Δ adtId σ bs = bs
  | [], _, _ => rfl
  | (vi, b) :: bs, _, hσ => by
    simp [substBranches, subst_bvar_all_id Δ b (liftN_bvar_all Δ (branchArity Δ adtId vi) hσ),
      substBranches_bvar_all_id Δ adtId bs hσ]

private theorem substOpt_bvar_all_id (Δ : Adts) :
    ∀ (o : Option Expr) {σ : Nat → Expr}, (∀ i, σ i = .bvar i) → substOpt Δ σ o = o
  | none, _, _ => rfl
  | some e, _, hσ => by simp [substOpt, subst_bvar_all_id Δ e hσ]

private theorem substBodies_bvar_all_id (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {σ : Nat → Expr},
      (∀ i, σ i = .bvar i) → substBodies Δ sig nRec σ bs = bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], nRec, _, hσ => by
    simp [substBodies, subst_bvar_all_id Δ b (liftN_bvar_all Δ nRec hσ), substBodies_bvar_all_id Δ bs [] nRec hσ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, _, hσ => by
    simp [substBodies,
      subst_bvar_all_id Δ b (liftN_bvar_all Δ (ps.length + nRec) (shiftEnvByBinders_bvar_all pbs hσ)),
      substBodies_bvar_all_id Δ bs ss nRec hσ]
end

private theorem substEnv_nil_eq : ∀ i, substEnv ([] : List Expr) i = .bvar i := by
  intro i
  simp [substEnv]

theorem runVcGenAndElide_closed_cast_drt_sound
    {fuel remFuel alloc_rt : Nat}
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    {D_rt : Defs} {σ_rt : Store}
    {vc : GeneratedVcItem}
    (hCheck : checkDAG depUnits leafUnit = .ok ())
    (hEvalTop : evalTopDecls fuel
      ((depUnits ++ [leafUnit]).foldl (fun acc m => acc ++ m.adts) [])
      [] [] 1
      ((depUnits ++ [leafUnit]).foldl (fun acc m => acc ++ m.decls) []) =
        .ok (D_rt, σ_rt, remFuel, alloc_rt))
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs)
    (hPredPure : vc.isPredicateStoreFree = true)
    (hValPure : vc.isValStoreFree = true)
    (hMono : vc.tyVarCount = 0)
    (hDenote : vc.Denote) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    ∃ (raw : RawVc)
      (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
      (predIdx : Nat) (origLbl : PString),
      raw ∈ collectRawVcsInModule depUnits leafUnit ∧
      raw.castPath = vc.castPath ∧
      (allRefines[rId]?).bind (·.predDefIdx) = some predIdx ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      (raw.rawEnv = [] → raw.rawPathFacts = [] →
        EvalPureTrue allAdts allDefs (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) ∧
        EvalPureTrue allAdts D_rt (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) ∧
        ∀ (a0 : Nat),
          ∃ (v : Expr) (fuelElided fuelCast : Nat),
            isVal v = true ∧
            (∀ σ : Store, evalSteps fuelElided allAdts D_rt σ a0 raw.valExpr = .val σ v) ∧
            (∀ σ : Store,
              evalSteps fuelCast allAdts D_rt σ a0
                (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                  raw.valExpr raw.condOnBvar0Expr) = .val σ v)) := by
  intro env allAdts allRefines allDefs
  let defPure := storeFreeDefPred allDefs
  obtain ⟨hSF, hNT, _, hIff⟩ := evalTopDecls_pure_defs_sound hCheck hEvalTop
  obtain ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hCastPath, hPred, hAtPath, hInLeaf, _, hPureBr, _⟩ :=
    runVcGenAndElide_vc_drt_sound hCheck hEvalTop hMem hPredPure hDenote
  obtain ⟨raw0, rId0, rArgs0, rValArgs0, _, origLbl0, _, _, hPredSf0, hValSf0, _, _, _, hAtPath0, _, hVcEq0⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hSameAt :
      some (Expr.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) =
      some (Expr.refineCast (.refine rId0 rArgs0 rValArgs0 vc.baseTy) origLbl0 raw0.valExpr raw0.condOnBvar0Expr) := by
    rw [← hAtPath, ← hAtPath0]
  injection hSameAt with hCastEq
  injection hCastEq with _ _ hValEq hCondEq
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq allAdts allAdts.toArray allDefs.toArray defPure raw0
  have hPredField : vc.isPredicateStoreFree = raw0.isPredicateStoreFree := by rw [hVcEq0, hOptFields]
  have hValField : vc.isValStoreFree = raw0.isValStoreFree := by rw [hVcEq0, hOptFields]
  refine ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hCastPath, hPred, hAtPath, fun hEnvNil hPfNil => ?_⟩
  have hSub := hPureBr hValPure [] []
    (by simp [hMono])
    (fun _ hm => by cases hm)
    (by simp [hEnvNil])
    (fun _ hm => by cases hm)
    (fun _ hm => by cases hm)
    (by simp [hEnvNil, FullBindersHold])
    (by simp [hPfNil, FullPathFactsHold])
  have hEvRtSub := hSub.1
  have hCastNt := inLeafModule_noTvarSelf hCheck hInLeaf
  simp only [noTvarSelf, Bool.and_eq_true] at hCastNt
  have hValSf : rtStoreFree defPure raw.valExpr = true := by
    rw [hValEq]
    exact exprStoreFreeGiven_implies_param true defPure (by rw [← hValSf0, ← hValField]; exact hValPure)
  have hCondSf : rtStoreFree defPure raw.condOnBvar0Expr = true := by
    rw [hCondEq]
    exact exprStoreFreeGiven_implies_param true defPure (by rw [← hPredSf0, ← hPredField]; exact hPredPure)
  have hValId : substList allAdts [] (substTyListExpr [] raw.valExpr) = substTyListExpr [] raw.valExpr :=
    subst_bvar_all_id allAdts _ substEnv_nil_eq
  have hCondId : subst allAdts (liftN allAdts 1 (substEnv [])) (substTyListExpr [] raw.condOnBvar0Expr) =
      substTyListExpr [] raw.condOnBvar0Expr :=
    subst_bvar_all_id allAdts _ (liftN_bvar_all allAdts 1 substEnv_nil_eq)
  rw [hValId, hCondId] at hEvRtSub
  have hValSubSf : rtStoreFree defPure (substTyListExpr [] raw.valExpr) = true := by
    unfold substTyListExpr; dsimp only [rtStoreFree]; rw [exprStoreFreeParam_substAllExpr]; exact hValSf
  have hCondSubSf : rtStoreFree defPure (substTyListExpr [] raw.condOnBvar0Expr) = true := by
    unfold substTyListExpr; dsimp only [rtStoreFree]; rw [exprStoreFreeParam_substAllExpr]; exact hCondSf
  have hValSubNt : noTvarSelf (substTyListExpr [] raw.valExpr) = true :=
    noTvarSelf_substAllExpr _ _ _ _ hCastNt.1
  have hCondSubNt : noTvarSelf (substTyListExpr [] raw.condOnBvar0Expr) = true :=
    noTvarSelf_substAllExpr _ _ _ _ hCastNt.2
  have hLetSubSf : rtStoreFree defPure
      (.let_ (substTyList [] vc.baseTy) (substTyListExpr [] raw.valExpr) (substTyListExpr [] raw.condOnBvar0Expr)) = true := by
    dsimp only [rtStoreFree] at hValSubSf hCondSubSf ⊢
    simp [exprStoreFreeParam, hValSubSf, hCondSubSf]
  have hLetSubNt : noTvarSelf
      (.let_ (substTyList [] vc.baseTy) (substTyListExpr [] raw.valExpr) (substTyListExpr [] raw.condOnBvar0Expr)) = true := by
    simp [noTvarSelf, hValSubNt, hCondSubNt]
  have hLetOrigSf : rtStoreFree defPure (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) = true := by
    dsimp only [rtStoreFree] at hValSf hCondSf ⊢
    simp [exprStoreFreeParam, hValSf, hCondSf]
  have hLetOrigNt : noTvarSelf (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) = true := by
    simp [noTvarSelf, hCastNt.1, hCastNt.2]
  have hEraseEq :
      eraseToDyn (.let_ (substTyList [] vc.baseTy) (substTyListExpr [] raw.valExpr) (substTyListExpr [] raw.condOnBvar0Expr)) =
      eraseToDyn (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) := by
    unfold substTyListExpr
    simp [eraseToDyn, eraseToDyn_substAllExpr _ _ _ _ hCastNt.1, eraseToDyn_substAllExpr _ _ _ _ hCastNt.2]
  have hEvRtOrig : EvalPureTrue allAdts D_rt (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) :=
    (evalPureTrue_congr_eraseToDyn hSF hNT hLetSubSf hLetSubNt hLetOrigSf hLetOrigNt hEraseEq).mp hEvRtSub
  have hEvStaticOrig : EvalPureTrue allAdts allDefs (.let_ vc.baseTy raw.valExpr raw.condOnBvar0Expr) :=
    (hIff hLetOrigSf hLetOrigNt).mpr hEvRtOrig
  exact ⟨hEvStaticOrig, hEvRtOrig, fun a0 => cast_elide_evalSteps_sound origLbl hEvRtOrig a0⟩

private theorem runVcGenAndElide_elidedUnit_eq
    (depUnits : List ModuleUnit) (leafUnit : ModuleUnit) (verifiedHashes : List String) :
    (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit =
      let paths := (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedCastPaths
      if paths.isEmpty then leafUnit else elideApprovedCastsInModule paths leafUnit := by
  unfold runVcGenAndElide
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rfl

theorem runVcGenAndElide_noop_sound
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    (hNoop : (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedCastPaths = []) :
    (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit = leafUnit ∧
    ∀ fuel, evalDAG fuel depUnits (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit =
      evalDAG fuel depUnits leafUnit := by
  have hUnit : (runVcGenAndElide depUnits leafUnit verifiedHashes).elidedUnit = leafUnit := by
    rw [runVcGenAndElide_elidedUnit_eq]
    dsimp only
    rw [hNoop]
    rfl
  exact ⟨hUnit, fun fuel => by rw [hUnit]⟩

private def NotSingleton2 (p : AstPath) : Prop :=
  ∀ rest, p ++ rest ≠ [2]

private theorem notSingleton2_ext {p : AstPath} (h : NotSingleton2 p) (sfx : AstPath) :
    NotSingleton2 (p ++ sfx) := by
  intro rest
  rw [List.append_assoc]
  exact h (sfx ++ rest)

private def RootMainClosed (raw : RawVc) : Prop :=
  raw.castPath = [2] → raw.tyVarCount = 0 ∧ raw.rawEnv = [] ∧ raw.rawPathFacts = []

private def RootMainClosedSt (st : Nat × List RawVc) : Prop :=
  ∀ raw ∈ st.2, RootMainClosed raw

private theorem foldl_inv_local {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (xs : List α) (init : β),
      P init →
      (∀ st x, x ∈ xs → P st → P (f st x)) →
      P (xs.foldl f init)
  | [], _, hinit, _ => hinit
  | x :: xs, init, hinit, hstep =>
    foldl_inv_local P f xs (f init x)
      (hstep init x List.mem_cons_self hinit)
      (fun st y hy hst => hstep st y (List.mem_cons_of_mem _ hy) hst)

private theorem collectRawVcsInExprFuel_notSingleton2
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool) :
    ∀ (fuel : Nat) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
      (env : List VcBinderEntry) (pathFacts : List VcPathFact)
      (e : Expr) (st : Nat × List RawVc) (curAbsPath : AstPath),
      NotSingleton2 curAbsPath →
      RootMainClosedSt st →
      RootMainClosedSt (collectRawVcsInExprFuel fuel Δ R D defPure tvars ΓK ΓR Γ env pathFacts e st curAbsPath)
  | 0, _, _, _, _, _, _, _, st, _, _, hst => hst
  | fuel + 1, tvars, ΓK, ΓR, Γ, env, pathFacts, e, st, curAbsPath, hns, hst => by
    unfold collectRawVcsInExprFuel
    by_cases hHas : (!exprHasRefineCast e) = true
    · simp [hHas]; exact hst
    · simp only [hHas, Bool.false_eq_true, ↓reduceIte]
      have hChild : ∀ (idx : Nat) (tv : Nat) (gk gr : List (List ColKey)) (g : List Ty)
          (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr) (st0 : Nat × List RawVc),
          RootMainClosedSt st0 →
          RootMainClosedSt (collectRawVcsInExprFuel fuel Δ R D defPure tv gk gr g ev pfs ce st0 (curAbsPath ++ [idx])) :=
        fun idx tv gk gr g ev pfs ce st0 h0 =>
          collectRawVcsInExprFuel_notSingleton2 Δ R D defPure fuel tv gk gr g ev pfs ce st0
            (curAbsPath ++ [idx]) (notSingleton2_ext hns [idx]) h0
      cases e with
      | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
        dsimp only; exact hst
      | lam _ b | methVal _ b | tyLam b | keyLam _ b | rowLam _ b
      | tyApp b _ | keyApp b _ | rowApp b _ | fold _ b | unfold b
      | tupleGet b _ | instFields b _ | getField b _ | getFieldDirect b _
      | rowColCount b | tableEmpty1 b _ | tableEmptyFromRow b | tableLen b | tableColCount b | tableEmpty b
      | allocRef _ b | deref b | rawArrayLen b | isAdt _ b | isVariant _ _ b | sub b _ | raise b =>
        dsimp only; exact hChild 0 _ _ _ _ _ _ b st hst
      | let_ _ val body =>
        dsimp only
        exact hChild 1 _ _ _ _ _ _ body _ (hChild 0 _ _ _ _ _ _ val st hst)
      | if_ c t eb =>
        dsimp only
        exact hChild 2 _ _ _ _ _ _ eb _ (hChild 1 _ _ _ _ _ _ t _ (hChild 0 _ _ _ _ _ _ c st hst))
      | refineCast castTy _ valExpr condExpr =>
        dsimp only
        cases castTy with
        | refine rId _ _ unfolded =>
          dsimp only
          cases (R[rId]?).bind (·.predDefIdx) with
          | some _ =>
            dsimp only
            refine hChild 0 _ _ _ _ _ _ valExpr _ ?_
            intro raw hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · intro hc
              exact False.elim (hns [] (by simpa using hc))
            · exact hst raw hrest
          | none =>
            dsimp only
            exact hChild 1 _ _ _ _ _ _ condExpr _ (hChild 0 _ _ _ _ _ _ valExpr st hst)
        | _ =>
          dsimp only
          exact hChild 1 _ _ _ _ _ _ condExpr _ (hChild 0 _ _ _ _ _ _ valExpr st hst)
      | cases_ _ _ _ scrut branches elseBr =>
        dsimp only
        cases elseBr with
        | none =>
          dsimp only
          exact foldl_inv_local RootMainClosedSt _ (enumList branches) _
            (hChild 0 _ _ _ _ _ _ scrut st hst)
            (fun cur p _ hcur => by
              rcases p with ⟨bi, _, brBody⟩
              exact hChild (bi + 1) _ _ _ _ _ _ brBody cur hcur)
        | some eb =>
          dsimp only
          refine hChild (branches.length + 1) _ _ _ _ _ _ eb _ ?_
          exact foldl_inv_local RootMainClosedSt _ (enumList branches) _
            (hChild 0 _ _ _ _ _ _ scrut st hst)
            (fun cur p _ hcur => by
              rcases p with ⟨bi, _, brBody⟩
              exact hChild (bi + 1) _ _ _ _ _ _ brBody cur hcur)
      | letrec _ bodies body =>
        dsimp only
        refine hChild bodies.length _ _ _ _ _ _ body _ ?_
        exact foldl_inv_local RootMainClosedSt _ (enumList bodies) _ hst
          (fun cur p _ hcur => by
            rcases p with ⟨bi, bExpr⟩
            exact hChild bi _ _ _ _ _ _ bExpr cur hcur)
      | recLam _ bodies _ _ =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList bodies) _ hst
          (fun cur p _ hcur => by
            rcases p with ⟨bi, bExpr⟩
            exact hChild bi _ _ _ _ _ _ bExpr cur hcur)
      | tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList es) _ hst
          (fun cur p _ hcur => by
            rcases p with ⟨i, x⟩
            exact hChild i _ _ _ _ _ _ x cur hcur)
      | record _ fs | rowLit _ fs =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList fs) _ hst
          (fun cur p _ hcur => by
            rcases p with ⟨i, _, x⟩
            exact hChild i _ _ _ _ _ _ x cur hcur)
      | recExtend base updates =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList updates) _
          (hChild 0 _ _ _ _ _ _ base st hst)
          (fun cur p _ hcur => by
            rcases p with ⟨i, _, x⟩
            exact hChild (i + 1) _ _ _ _ _ _ x cur hcur)
      | tableRow tbl args | tableSelect tbl args | app tbl args =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList args) _
          (hChild 0 _ _ _ _ _ _ tbl st hst)
          (fun cur p _ hcur => by
            rcases p with ⟨i, x⟩
            exact hChild (i + 1) _ _ _ _ _ _ x cur hcur)
      | tableLit _ _ _ rows =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList rows) _ hst
          (fun stR pR _ hstR => by
            rcases pR with ⟨r, row⟩
            exact foldl_inv_local RootMainClosedSt _ (enumList row) _ hstR
              (fun stC pC _ hstC => by
                rcases pC with ⟨c, cell⟩
                exact collectRawVcsInExprFuel_notSingleton2 Δ R D defPure fuel tvars ΓK ΓR Γ env pathFacts
                  cell stC (curAbsPath ++ [r, c]) (notSingleton2_ext hns [r, c]) hstC))
      | rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
      | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
      | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
      | asTag _ a b | seq a b | tryCatch a b | refineCheck _ _ a b =>
        dsimp only
        exact hChild 1 _ _ _ _ _ _ b _ (hChild 0 _ _ _ _ _ _ a st hst)
      | tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c | rawArraySet a b c =>
        dsimp only
        exact hChild 2 _ _ _ _ _ _ c _ (hChild 1 _ _ _ _ _ _ b _ (hChild 0 _ _ _ _ _ _ a st hst))

private theorem collectRawVcsInExpr_root2
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool)
    (e : Expr) (st : Nat × List RawVc) (hst : RootMainClosedSt st) :
    RootMainClosedSt (collectRawVcsInExpr Δ R D defPure e st [2]) := by
  unfold collectRawVcsInExpr
  by_cases h0 : (!exprHasRefineCast e) = true
  · simp [h0]; exact hst
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    generalize exprAstDepth e = d
    unfold collectRawVcsInExprFuel
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hChild : ∀ (idx : Nat) (tv : Nat) (gk gr : List (List ColKey)) (g : List Ty)
        (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr) (st0 : Nat × List RawVc),
        RootMainClosedSt st0 →
        RootMainClosedSt (collectRawVcsInExprFuel d Δ R D defPure tv gk gr g ev pfs ce st0 ([2] ++ [idx])) :=
      fun idx tv gk gr g ev pfs ce st0 h1 =>
        collectRawVcsInExprFuel_notSingleton2 Δ R D defPure d tv gk gr g ev pfs ce st0
          [2, idx] (fun rest hc => by cases hc) h1
    cases e with
    | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
      dsimp only; exact hst
    | lam _ b | methVal _ b | tyLam b | keyLam _ b | rowLam _ b
    | tyApp b _ | keyApp b _ | rowApp b _ | fold _ b | unfold b
    | tupleGet b _ | instFields b _ | getField b _ | getFieldDirect b _
    | rowColCount b | tableEmpty1 b _ | tableEmptyFromRow b | tableLen b | tableColCount b | tableEmpty b
    | allocRef _ b | deref b | rawArrayLen b | isAdt _ b | isVariant _ _ b | sub b _ | raise b =>
      dsimp only; exact hChild 0 _ _ _ _ _ _ b st hst
    | let_ _ val body =>
      dsimp only
      exact hChild 1 _ _ _ _ _ _ body _ (hChild 0 _ _ _ _ _ _ val st hst)
    | if_ c t eb =>
      dsimp only
      exact hChild 2 _ _ _ _ _ _ eb _ (hChild 1 _ _ _ _ _ _ t _ (hChild 0 _ _ _ _ _ _ c st hst))
    | refineCast castTy _ valExpr condExpr =>
      dsimp only
      cases castTy with
      | refine rId _ _ unfolded =>
        dsimp only
        cases (R[rId]?).bind (·.predDefIdx) with
        | some _ =>
          dsimp only
          refine hChild 0 _ _ _ _ _ _ valExpr _ ?_
          intro raw hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · intro _; exact ⟨rfl, rfl, rfl⟩
          · exact hst raw hrest
        | none =>
          dsimp only
          exact hChild 1 _ _ _ _ _ _ condExpr _ (hChild 0 _ _ _ _ _ _ valExpr st hst)
      | _ =>
        dsimp only
        exact hChild 1 _ _ _ _ _ _ condExpr _ (hChild 0 _ _ _ _ _ _ valExpr st hst)
    | cases_ _ _ _ scrut branches elseBr =>
      dsimp only
      cases elseBr with
      | none =>
        dsimp only
        exact foldl_inv_local RootMainClosedSt _ (enumList branches) _
          (hChild 0 _ _ _ _ _ _ scrut st hst)
          (fun cur p _ hcur => by
            rcases p with ⟨bi, _, brBody⟩
            exact hChild (bi + 1) _ _ _ _ _ _ brBody cur hcur)
      | some eb =>
        dsimp only
        refine hChild (branches.length + 1) _ _ _ _ _ _ eb _ ?_
        exact foldl_inv_local RootMainClosedSt _ (enumList branches) _
          (hChild 0 _ _ _ _ _ _ scrut st hst)
          (fun cur p _ hcur => by
            rcases p with ⟨bi, _, brBody⟩
            exact hChild (bi + 1) _ _ _ _ _ _ brBody cur hcur)
    | letrec _ bodies body =>
      dsimp only
      refine hChild bodies.length _ _ _ _ _ _ body _ ?_
      exact foldl_inv_local RootMainClosedSt _ (enumList bodies) _ hst
        (fun cur p _ hcur => by
          rcases p with ⟨bi, bExpr⟩
          exact hChild bi _ _ _ _ _ _ bExpr cur hcur)
    | recLam _ bodies _ _ =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList bodies) _ hst
        (fun cur p _ hcur => by
          rcases p with ⟨bi, bExpr⟩
          exact hChild bi _ _ _ _ _ _ bExpr cur hcur)
    | tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList es) _ hst
        (fun cur p _ hcur => by
          rcases p with ⟨i, x⟩
          exact hChild i _ _ _ _ _ _ x cur hcur)
    | record _ fs | rowLit _ fs =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList fs) _ hst
        (fun cur p _ hcur => by
          rcases p with ⟨i, _, x⟩
          exact hChild i _ _ _ _ _ _ x cur hcur)
    | recExtend base updates =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList updates) _
        (hChild 0 _ _ _ _ _ _ base st hst)
        (fun cur p _ hcur => by
          rcases p with ⟨i, _, x⟩
          exact hChild (i + 1) _ _ _ _ _ _ x cur hcur)
    | tableRow tbl args | tableSelect tbl args | app tbl args =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList args) _
        (hChild 0 _ _ _ _ _ _ tbl st hst)
        (fun cur p _ hcur => by
          rcases p with ⟨i, x⟩
          exact hChild (i + 1) _ _ _ _ _ _ x cur hcur)
    | tableLit _ _ _ rows =>
      dsimp only
      exact foldl_inv_local RootMainClosedSt _ (enumList rows) _ hst
        (fun stR pR _ hstR => by
          rcases pR with ⟨r, row⟩
          exact foldl_inv_local RootMainClosedSt _ (enumList row) _ hstR
            (fun stC pC _ hstC => by
              rcases pC with ⟨c, cell⟩
              exact collectRawVcsInExprFuel_notSingleton2 Δ R D defPure d
                0 [] [] [] [] [] cell stC [2, r, c] (fun rest hc => by cases hc) hstC))
    | rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
    | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
    | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
    | asTag _ a b | seq a b | tryCatch a b | refineCheck _ _ a b =>
      dsimp only
      exact hChild 1 _ _ _ _ _ _ b _ (hChild 0 _ _ _ _ _ _ a st hst)
    | tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c | rawArraySet a b c =>
      dsimp only
      exact hChild 2 _ _ _ _ _ _ c _ (hChild 1 _ _ _ _ _ _ b _ (hChild 0 _ _ _ _ _ _ a st hst))

private theorem collectRawVcsInModule_root_main_closed
    {depUnits : List ModuleUnit} {leafUnit : ModuleUnit} {raw : RawVc}
    (hMem : raw ∈ collectRawVcsInModule depUnits leafUnit)
    (hPath : raw.castPath = [2]) :
    raw.tyVarCount = 0 ∧ raw.rawEnv = [] ∧ raw.rawPathFacts = [] := by
  unfold collectRawVcsInModule at hMem
  dsimp only at hMem
  let env := collectDagEnv depUnits leafUnit
  have hInit : RootMainClosedSt (0, []) := fun _ h => by cases h
  have hDecls : RootMainClosedSt ((enumList leafUnit.decls).foldl
      (fun st (dIdx, decl) => collectRawVcsInTopDecl env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) st dIdx decl)
      (0, [])) := by
    refine foldl_inv_local RootMainClosedSt _ (enumList leafUnit.decls) _ hInit (fun cur p _ hcur => ?_)
    rcases p with ⟨dIdx, decl⟩
    unfold collectRawVcsInTopDecl
    cases decl with
    | funGroup fds =>
      refine foldl_inv_local RootMainClosedSt _ (enumList fds) _ hcur (fun cur2 p2 _ hcur2 => ?_)
      rcases p2 with ⟨fIdx, fd⟩
      unfold collectRawVcsInExpr
      by_cases h0 : (!exprHasRefineCast fd.body) = true
      · simp [h0]; exact hcur2
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact collectRawVcsInExprFuel_notSingleton2 _ _ _ _ _ 0 [] [] [] [] [] fd.body cur2
          [0, dIdx, fIdx] (fun rest hc => by cases hc) hcur2
    | valDecl _ init =>
      unfold collectRawVcsInExpr
      by_cases h0 : (!exprHasRefineCast init) = true
      · simp [h0]; exact hcur
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact collectRawVcsInExprFuel_notSingleton2 _ _ _ _ _ 0 [] [] [] [] [] init cur
          [1, dIdx] (fun rest hc => by cases hc) hcur
  cases hm : leafUnit.main with
  | none =>
    rw [hm] at hMem
    exact hDecls raw (List.mem_reverse.mp hMem) hPath
  | some mt =>
    rcases mt with ⟨mainExpr, _⟩
    rw [hm] at hMem
    exact (collectRawVcsInExpr_root2 env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) mainExpr _ hDecls)
      raw (List.mem_reverse.mp hMem) hPath

private theorem zip_map_snd_eq {α β : Type} :
    ∀ (as : List α) (bs : List β), as.length = bs.length → (as.zip bs).map Prod.snd = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: as, b :: bs, h => congrArg (b :: ·) (zip_map_snd_eq as bs (Nat.succ.inj h))

private theorem enumList_map_snd {α : Type} (xs : List α) :
    (enumList xs).map Prod.snd = xs :=
  zip_map_snd_eq (List.range xs.length) xs List.length_range

private theorem elideApprovedCastsInModule_singleton_main
    (leaf : ModuleUnit) (castTy : Ty) (lbl : PString) (val cond : Expr) (mainTy : Ty)
    (hMain : leaf.main = some (.refineCast castTy lbl val cond, mainTy)) :
    elideApprovedCastsInModule [[2]] leaf = { leaf with main := some (val, mainTy) } := by
  unfold elideApprovedCastsInModule transformModuleAtPaths
  have hne : ([[2]] : List AstPath).isEmpty = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hMain]
  have hs0 : stepAstPaths 0 [[2]] = [] := rfl
  have hs1 : stepAstPaths 1 [[2]] = [] := rfl
  have hs2 : stepAstPaths 2 [[2]] = [[]] := rfl
  have hnilStep : ∀ dIdx, stepAstPaths dIdx ([] : List AstPath) = [] := fun _ => rfl
  have hne2 : ([[]] : List AstPath).isEmpty = false := rfl
  simp only [hs0, hs1, hs2, hnilStep, hne2, Bool.false_eq_true, ↓reduceIte]
  have hDecls : ((enumList leaf.decls).map fun x =>
      match x.2 with
      | .funGroup defs => TopDecl.funGroup defs
      | .valDecl ty init => TopDecl.valDecl ty init) = leaf.decls := by
    have hfn : (fun (x : Nat × TopDecl) =>
        match x.2 with
        | .funGroup defs => TopDecl.funGroup defs
        | .valDecl ty init => TopDecl.valDecl ty init) = Prod.snd := by
      funext ⟨_, d⟩; cases d <;> rfl
    rw [hfn, enumList_map_snd]
  cases leaf
  dsimp only at hMain hDecls ⊢
  simp only [ModuleUnit.mk.injEq, true_and]
  exact ⟨hDecls, rfl⟩

private theorem evalStepsRem_add_fuel {Δ : Adts} {D : Defs} :
    ∀ (f : Nat) (d : Nat) (σ : Store) (a : Nat) (e : Expr),
      (evalStepsRem f Δ D σ a e).1 ≠ .outOfFuel →
      evalStepsRem (f + d) Δ D σ a e =
        let (res, rf, al) := evalStepsRem f Δ D σ a e
        (res, rf + d, al)
  | 0, d, σ, a, e, h => by
    unfold evalStepsRem at h
    cases hv : isVal e with
    | false => simp [hv] at h
    | true =>
      cases d <;> simp [evalStepsRem, hv]
  | f + 1, d, σ, a, e, h => by
    have hadd : f + 1 + d = (f + d) + 1 := by omega
    rw [hadd]
    unfold evalStepsRem at h ⊢
    cases hv : isVal e with
    | true =>
      simp only [↓reduceIte]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only
      omega
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hsf : stepFn Δ D σ a e with
      | none => rfl
      | some trip =>
        rcases trip with ⟨σ', a', out⟩
        cases out with
        | err _ _ => rfl
        | step e' =>
          rw [hsf] at h
          exact evalStepsRem_add_fuel f d σ' a' e' h

private theorem evalSteps_add_fuel {Δ : Adts} {D : Defs} {σ : Store} {a : Nat} {e : Expr}
    (f d : Nat) (h : evalSteps f Δ D σ a e ≠ .outOfFuel) :
    evalSteps (f + d) Δ D σ a e = evalSteps f Δ D σ a e := by
  letI : RefineTypeInv := trivialRefineInv
  letI : RefineSubstInv := trivialRefineSubstInv
  rw [← evalStepsRem_fst, ← evalStepsRem_fst]
  have h' : (evalStepsRem f Δ D σ a e).1 ≠ .outOfFuel := by rw [evalStepsRem_fst]; exact h
  rw [evalStepsRem_add_fuel f d σ a e h']

private theorem evalSteps_det_not_outOfFuel {Δ : Adts} {D : Defs} {σ : Store} {a : Nat} {e : Expr}
    {f1 f2 : Nat}
    (h1 : evalSteps f1 Δ D σ a e ≠ .outOfFuel)
    (h2 : evalSteps f2 Δ D σ a e ≠ .outOfFuel) :
    evalSteps f1 Δ D σ a e = evalSteps f2 Δ D σ a e := by
  rcases Nat.le_total f1 f2 with hle | hle
  · have heq : f2 = f1 + (f2 - f1) := by omega
    rw [heq, evalSteps_add_fuel f1 (f2 - f1) h1]
  · have heq : f1 = f2 + (f1 - f2) := by omega
    rw [heq, evalSteps_add_fuel f2 (f1 - f2) h2]

private theorem evalTopDecls_add_fuel_ok {Δ : Adts}
    (decls : List TopDecl) {f d a al_rt rf : Nat} {D_rt D_out : Defs} {σ σ_rt : Store}
    (h : evalTopDecls f Δ D_rt σ a decls = .ok (D_out, σ_rt, rf, al_rt)) :
    evalTopDecls (f + d) Δ D_rt σ a decls = .ok (D_out, σ_rt, rf + d, al_rt) := by
  induction decls generalizing f a D_rt σ with
  | nil =>
    unfold evalTopDecls at h ⊢
    injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
    rfl
  | cons decl rest ih =>
    cases decl with
    | funGroup fds =>
      unfold evalTopDecls at h ⊢
      exact ih h
    | valDecl ty init =>
      unfold evalTopDecls at h ⊢
      cases hres : evalStepsRem f Δ D_rt σ a (.sub init ty) with
      | mk res pair =>
        rcases pair with ⟨rf1, al1⟩
        rw [hres] at h
        cases res with
        | dynErr _ => cases h
        | outOfFuel => cases h
        | stuck => cases h
        | val σ1 v =>
          have hno : (evalStepsRem f Δ D_rt σ a (.sub init ty)).1 ≠ .outOfFuel := by
            rw [hres]; intro hc; cases hc
          rw [evalStepsRem_add_fuel f d σ a (.sub init ty) hno, hres]
          dsimp only
          exact ih h

private theorem evalTopDecls_add_fuel_err {Δ : Adts}
    (decls : List TopDecl) {f a : Nat} (d : Nat) {D_rt : Defs} {σ : Store} {r : EvalResult}
    (h : evalTopDecls f Δ D_rt σ a decls = .error r)
    (hno : r ≠ .outOfFuel) :
    evalTopDecls (f + d) Δ D_rt σ a decls = .error r := by
  induction decls generalizing f a D_rt σ with
  | nil => cases h
  | cons decl rest ih =>
    cases decl with
    | funGroup fds =>
      unfold evalTopDecls at h ⊢
      exact ih h
    | valDecl ty init =>
      unfold evalTopDecls at h ⊢
      cases hres : evalStepsRem f Δ D_rt σ a (.sub init ty) with
      | mk res pair =>
        rcases pair with ⟨rf1, al1⟩
        rw [hres] at h
        cases res with
        | val σ1 v =>
          have hnoStep : (evalStepsRem f Δ D_rt σ a (.sub init ty)).1 ≠ .outOfFuel := by
            rw [hres]; intro hc; cases hc
          rw [evalStepsRem_add_fuel f d σ a (.sub init ty) hnoStep, hres]
          dsimp only
          exact ih h
        | dynErr err =>
          injection h with hr; subst hr
          have hnoStep : (evalStepsRem f Δ D_rt σ a (.sub init ty)).1 ≠ .outOfFuel := by
            rw [hres]; intro hc; cases hc
          rw [evalStepsRem_add_fuel f d σ a (.sub init ty) hnoStep, hres]
        | stuck =>
          injection h with hr; subst hr
          have hnoStep : (evalStepsRem f Δ D_rt σ a (.sub init ty)).1 ≠ .outOfFuel := by
            rw [hres]; intro hc; cases hc
          rw [evalStepsRem_add_fuel f d σ a (.sub init ty) hnoStep, hres]
        | outOfFuel =>
          injection h with hr; subst hr
          exact False.elim (hno rfl)

private theorem evalTopDecls_ok_err_disjoint {Δ : Adts}
    (decls : List TopDecl) {f1 f2 a al_rt rf : Nat} {D_rt D_out : Defs} {σ σ_rt : Store} {r : EvalResult}
    (hok : evalTopDecls f1 Δ D_rt σ a decls = .ok (D_out, σ_rt, rf, al_rt))
    (herr : evalTopDecls f2 Δ D_rt σ a decls = .error r)
    (hno : r ≠ .outOfFuel) :
    False := by
  have hokMax := evalTopDecls_add_fuel_ok (d := f2) decls hok
  have herrMax := evalTopDecls_add_fuel_err decls f1 herr hno
  rw [Nat.add_comm] at herrMax
  rw [hokMax] at herrMax
  cases herrMax

private theorem evalTopDecls_ok_det_state {Δ : Adts}
    (decls : List TopDecl) {f1 f2 a al1 al2 rf1 rf2 : Nat} {D0 D1 D2 : Defs} {σ0 σ1 σ2 : Store}
    (h1 : evalTopDecls f1 Δ D0 σ0 a decls = .ok (D1, σ1, rf1, al1))
    (h2 : evalTopDecls f2 Δ D0 σ0 a decls = .ok (D2, σ2, rf2, al2)) :
    D1 = D2 ∧ σ1 = σ2 ∧ al1 = al2 := by
  have hm1 := evalTopDecls_add_fuel_ok (d := f2) decls h1
  have hm2 := evalTopDecls_add_fuel_ok (d := f1) decls h2
  rw [Nat.add_comm] at hm2
  rw [hm1] at hm2
  injection hm2 with hp
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
  rcases Prod.mk.inj hp3 with ⟨_, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem evalDAG_main_cast_elide_sound
    {mods : List ModuleUnit} {leaf : ModuleUnit}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hCheck : checkDAG mods leaf = .ok ())
    (hElidedPaths : (runVcGenAndElide mods leaf verifiedHashes).elidedCastPaths = [[2]])
    (hMem : vc ∈ (runVcGenAndElide mods leaf verifiedHashes).vcs)
    (hPath : vc.castPath = [2])
    (hPredPure : vc.isPredicateStoreFree = true)
    (hValPure : vc.isValStoreFree = true)
    (hDenote : vc.Denote) :
    let out := runVcGenAndElide mods leaf verifiedHashes
    (∀ (σ_out : Store) (v_out : Expr),
      (∃ fuel, evalDAG fuel mods leaf = .val σ_out v_out) ↔
      (∃ fuel', evalDAG fuel' mods out.elidedUnit = .val σ_out v_out)) ∧
    (∀ (err : DynErr),
      (∃ fuel, evalDAG fuel mods leaf = .dynErr err) ↔
      (∃ fuel', evalDAG fuel' mods out.elidedUnit = .dynErr err)) := by
  intro out
  obtain ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, _, _, _,
      hBaseTy, hTyVar, hCastPath, hAtPath, _, _⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hRawPath : raw.castPath = [2] := by rw [hCastPath, hPath]
  obtain ⟨hRawMono, hRawEnvNil, hRawPfNil⟩ := collectRawVcsInModule_root_main_closed hRawMem hRawPath
  have hVcMono : vc.tyVarCount = 0 := by rw [← hTyVar]; exact hRawMono
  rw [hPath] at hAtPath
  unfold moduleExprAtAstPath at hAtPath
  cases hMainOpt : leaf.main with
  | none => rw [hMainOpt] at hAtPath; cases hAtPath
  | some mainPair =>
    rcases mainPair with ⟨mainE, mainTy⟩
    rw [hMainOpt] at hAtPath
    simp only [exprAtAstPath, Option.some.injEq] at hAtPath
    subst hAtPath
    have hUnitEq : out.elidedUnit = { leaf with main := some (raw.valExpr, mainTy) } := by
      have hOutUnit : out.elidedUnit = elideApprovedCastsInModule [[2]] leaf := by
        dsimp only [out]
        rw [runVcGenAndElide_elidedUnit_eq]
        dsimp only
        rw [hElidedPaths]
        rfl
      rw [hOutUnit]
      exact elideApprovedCastsInModule_singleton_main leaf
        (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr mainTy hMainOpt
    let Δ_all := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []
    let allDecls := (mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []
    have hFoldAdts : (mods ++ [out.elidedUnit]).foldl (fun acc m => acc ++ m.adts) [] = Δ_all := by
      dsimp only [Δ_all]
      rw [hUnitEq, List.foldl_append, List.foldl_append]
      rfl
    have hFoldDecls : (mods ++ [out.elidedUnit]).foldl (fun acc m => acc ++ m.decls) [] = allDecls := by
      dsimp only [allDecls]
      rw [hUnitEq, List.foldl_append, List.foldl_append]
      rfl
    have hOutMain : out.elidedUnit.main = some (raw.valExpr, mainTy) := by rw [hUnitEq]
    have hCastBridge : ∀ {fTop rf al_rt : Nat} {D_rt : Defs} {σ_rt : Store},
        evalTopDecls fTop Δ_all [] [] 1 allDecls = .ok (D_rt, σ_rt, rf, al_rt) →
        ∃ (v : Expr) (fElided fCast : Nat),
          isVal v = true ∧
          evalSteps fElided Δ_all D_rt σ_rt al_rt raw.valExpr = .val σ_rt v ∧
          evalSteps fCast Δ_all D_rt σ_rt al_rt
            (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
              raw.valExpr raw.condOnBvar0Expr) = .val σ_rt v := by
      intro fTop rf al_rt D_rt σ_rt hTop
      obtain ⟨raw', rId', rArgs', rValArgs', _, origLbl', hRawMem', hCastPath', _, hAtPath', hClosedBr⟩ :=
        runVcGenAndElide_closed_cast_drt_sound hCheck hTop hMem hPredPure hValPure hVcMono hDenote
      have hRawPath' : raw'.castPath = [2] := by rw [hCastPath', hPath]
      obtain ⟨_, hEnv', hPf'⟩ := collectRawVcsInModule_root_main_closed hRawMem' hRawPath'
      obtain ⟨_, _, hStepsAll⟩ := hClosedBr hEnv' hPf'
      obtain ⟨v, fElided, fCast, hv, hEvVal, hEvCast⟩ := hStepsAll al_rt
      have hAdtsEq : (collectDagEnv mods leaf).1 = Δ_all :=
        congrArg Prod.fst (collectDagEnv_eq_folds mods leaf)
      have hEvVal' : evalSteps fElided Δ_all D_rt σ_rt al_rt raw'.valExpr = .val σ_rt v := by
        rw [← hAdtsEq]; exact hEvVal σ_rt
      have hEvCast' : evalSteps fCast Δ_all D_rt σ_rt al_rt
          (.refineCast (.refine rId' rArgs' rValArgs' vc.baseTy) origLbl'
            raw'.valExpr raw'.condOnBvar0Expr) = .val σ_rt v := by
        rw [← hAdtsEq]; exact hEvCast σ_rt
      rw [hPath] at hAtPath'
      unfold moduleExprAtAstPath at hAtPath'
      rw [hMainOpt] at hAtPath'
      simp only [exprAtAstPath, Option.some.injEq] at hAtPath'
      injection hAtPath' with h1 h2 h3 h4
      injection h1 with h1a h1b h1c _
      subst h1a; subst h1b; subst h1c; subst h2
      rw [← h3] at hEvVal' hEvCast'
      rw [← h4] at hEvCast'
      exact ⟨v, fElided, fCast, hv, hEvVal', hEvCast'⟩
    refine ⟨fun σ_out v_out => ⟨?_, ?_⟩, fun err => ⟨?_, ?_⟩⟩
    · rintro ⟨fuel, hEv⟩
      unfold evalDAG at hEv
      dsimp only at hEv
      cases hTop : evalTopDecls fuel Δ_all [] [] 1 allDecls with
      | error r =>
        rw [hTop] at hEv
        exact False.elim (evalTopDecls_error_not_val allDecls hTop σ_out v_out hEv)
      | ok quad =>
        rcases quad with ⟨D_rt, σ_rt, rf, al_rt⟩
        rw [hTop, hMainOpt] at hEv
        dsimp only at hEv
        obtain ⟨v, fElided, fCast, _, hEvVal, hEvCast⟩ := hCastBridge hTop
        have hEq := evalSteps_det_not_outOfFuel
          (by rw [hEv]; intro hc; cases hc)
          (by rw [hEvCast]; intro hc; cases hc)
        rw [hEv, hEvCast] at hEq
        injection hEq with hσEq hvEq
        subst hσEq; subst hvEq
        refine ⟨fuel + fElided, ?_⟩
        unfold evalDAG
        dsimp only
        rw [hFoldAdts, hFoldDecls, evalTopDecls_add_fuel_ok allDecls hTop, hOutMain]
        dsimp only
        have hAdd : rf + fElided = fElided + rf := Nat.add_comm rf fElided
        rw [hAdd, evalSteps_add_fuel fElided rf (by rw [hEvVal]; intro hc; cases hc)]
        exact hEvVal
    · rintro ⟨fuel', hEv⟩
      unfold evalDAG at hEv
      dsimp only at hEv
      rw [hFoldAdts, hFoldDecls] at hEv
      cases hTop : evalTopDecls fuel' Δ_all [] [] 1 allDecls with
      | error r =>
        rw [hTop] at hEv
        exact False.elim (evalTopDecls_error_not_val allDecls hTop σ_out v_out hEv)
      | ok quad =>
        rcases quad with ⟨D_rt, σ_rt, rf, al_rt⟩
        rw [hTop, hOutMain] at hEv
        dsimp only at hEv
        obtain ⟨v, fElided, fCast, _, hEvVal, hEvCast⟩ := hCastBridge hTop
        have hEq := evalSteps_det_not_outOfFuel
          (by rw [hEv]; intro hc; cases hc)
          (by rw [hEvVal]; intro hc; cases hc)
        rw [hEv, hEvVal] at hEq
        injection hEq with hσEq hvEq
        subst hσEq; subst hvEq
        refine ⟨fuel' + fCast, ?_⟩
        unfold evalDAG
        dsimp only
        rw [evalTopDecls_add_fuel_ok allDecls hTop, hMainOpt]
        dsimp only
        have hAdd : rf + fCast = fCast + rf := Nat.add_comm rf fCast
        rw [hAdd, evalSteps_add_fuel fCast rf (by rw [hEvCast]; intro hc; cases hc)]
        exact hEvCast
    · rintro ⟨fuel, hEv⟩
      unfold evalDAG at hEv
      dsimp only at hEv
      cases hTop : evalTopDecls fuel Δ_all [] [] 1 allDecls with
      | error r =>
        rw [hTop] at hEv
        subst hEv
        refine ⟨fuel, ?_⟩
        unfold evalDAG
        dsimp only
        rw [hFoldAdts, hFoldDecls, hTop]
      | ok quad =>
        rcases quad with ⟨D_rt, σ_rt, rf, al_rt⟩
        rw [hTop, hMainOpt] at hEv
        dsimp only at hEv
        obtain ⟨v, _, fCast, _, _, hEvCast⟩ := hCastBridge hTop
        have hEq := evalSteps_det_not_outOfFuel
          (by rw [hEv]; intro hc; cases hc)
          (by rw [hEvCast]; intro hc; cases hc)
        rw [hEv, hEvCast] at hEq
        cases hEq
    · rintro ⟨fuel', hEv⟩
      unfold evalDAG at hEv
      dsimp only at hEv
      rw [hFoldAdts, hFoldDecls] at hEv
      cases hTop : evalTopDecls fuel' Δ_all [] [] 1 allDecls with
      | error r =>
        rw [hTop] at hEv
        subst hEv
        refine ⟨fuel', ?_⟩
        unfold evalDAG
        dsimp only
        rw [hTop]
      | ok quad =>
        rcases quad with ⟨D_rt, σ_rt, rf, al_rt⟩
        rw [hTop, hOutMain] at hEv
        dsimp only at hEv
        obtain ⟨v, fElided, _, _, hEvVal, _⟩ := hCastBridge hTop
        have hEq := evalSteps_det_not_outOfFuel
          (by rw [hEv]; intro hc; cases hc)
          (by rw [hEvVal]; intro hc; cases hc)
        rw [hEv, hEvVal] at hEq
        cases hEq

end StaticPyretVerify
