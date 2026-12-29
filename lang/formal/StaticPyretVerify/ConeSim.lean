import StaticPyretVerify.StoreFree

namespace StaticPyretVerify

open StaticPyret

mutual
theorem exprStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (e : Expr),
      exprStoreFreeParam allowLocVals d1 e = true →
      exprStoreFreeParam allowLocVals d2 e = true
  | .bvar _, _ | .lit _, _ => rfl
  | .gvar idx, h => hd idx h
  | .refVal _, h | .arrVal _, h => h
  | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h
  | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => h
  | .primApp _ args, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprListStoreFreeParam_mono allowLocVals hd args h.2⟩
  | .lam _ b, h | .methVal _ b, h | .tyLam b, h | .keyLam _ b, h | .rowLam _ b, h =>
    exprStoreFreeParam_mono allowLocVals hd b h
  | .tyApp x _, h | .keyApp x _, h | .rowApp x _, h | .fold _ x, h | .unfold x, h
  | .tupleGet x _, h | .instFields x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x _, h | .tableEmptyFromRow x, h
  | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .sub x _, h | .raise x, h =>
    exprStoreFreeParam_mono allowLocVals hd x h
  | .recLam _ bodies _ _, h =>
    exprListStoreFreeParam_mono allowLocVals hd bodies h
  | .letrec _ bodies body, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprListStoreFreeParam_mono allowLocVals hd bodies h.1,
      exprStoreFreeParam_mono allowLocVals hd body h.2⟩
  | .tuple _ es, h | .adtCtor _ _ _ _ es, h =>
    exprListStoreFreeParam_mono allowLocVals hd es h
  | .record _ fs, h | .rowLit _ fs, h =>
    exprFieldsStoreFreeParam_mono allowLocVals hd fs h
  | .recExtend base updates, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd base h.1,
      exprFieldsStoreFreeParam_mono allowLocVals hd updates h.2⟩
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h
  | .refineCast _ _ a b, h | .refineCheck _ _ a b, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd a h.1,
      exprStoreFreeParam_mono allowLocVals hd b h.2⟩
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .if_ a b c, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprStoreFreeParam_mono allowLocVals hd a h.1.1,
      exprStoreFreeParam_mono allowLocVals hd b h.1.2⟩,
      exprStoreFreeParam_mono allowLocVals hd c h.2⟩
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd tbl h.1,
      exprListStoreFreeParam_mono allowLocVals hd args h.2⟩
  | .tableLit _ _ _ rows, h =>
    exprRowsStoreFreeParam_mono allowLocVals hd rows h
  | .cases_ _ _ _ scrut branches elseBr, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprStoreFreeParam_mono allowLocVals hd scrut h.1.1,
      exprBranchesStoreFreeParam_mono allowLocVals hd branches h.1.2⟩,
      exprOptStoreFreeParam_mono allowLocVals hd elseBr h.2⟩

theorem exprListStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals d1 es = true →
      exprListStoreFreeParam allowLocVals d2 es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd x h.1,
      exprListStoreFreeParam_mono allowLocVals hd xs h.2⟩

theorem exprFieldsStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals d1 fs = true →
      exprFieldsStoreFreeParam allowLocVals d2 fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd x h.1,
      exprFieldsStoreFreeParam_mono allowLocVals hd xs h.2⟩

theorem exprRowsStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals d1 rs = true →
      exprRowsStoreFreeParam allowLocVals d2 rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprListStoreFreeParam_mono allowLocVals hd r h.1,
      exprRowsStoreFreeParam_mono allowLocVals hd rs h.2⟩

theorem exprBranchesStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals d1 bs = true →
      exprBranchesStoreFreeParam allowLocVals d2 bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [exprBranchesStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨exprStoreFreeParam_mono allowLocVals hd b h.1,
      exprBranchesStoreFreeParam_mono allowLocVals hd bs h.2⟩

theorem exprOptStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals d1 opt = true →
      exprOptStoreFreeParam allowLocVals d2 opt = true
  | none, _ => rfl
  | some e, h => exprStoreFreeParam_mono allowLocVals hd e h
end

theorem exprStoreFreeGiven_mono {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) {e : Expr}
    (h : exprStoreFreeGiven d1 e = true) :
    exprStoreFreeGiven d2 e = true := by
  rw [← exprStoreFreeParam_false_eq] at h ⊢
  exact exprStoreFreeParam_mono false hd e h

theorem DefsStoreFreeOn_or {D : Defs} {d1 d2 : Nat → Bool}
    (h1 : DefsStoreFreeOn D d1) (h2 : DefsStoreFreeOn D d2) :
    DefsStoreFreeOn D (fun i => d1 i || d2 i) := by
  intro idx h
  simp only [Bool.or_eq_true] at h
  rcases h with hL | hR
  · obtain ⟨d, hd, hbody⟩ := h1 idx hL
    exact ⟨d, hd, exprStoreFreeGiven_mono (fun j hj => by simp [hj]) hbody⟩
  · obtain ⟨d, hd, hbody⟩ := h2 idx hR
    exact ⟨d, hd, exprStoreFreeGiven_mono (fun j hj => by simp [hj]) hbody⟩

mutual
theorem exprStoreFreeParam_remapConeExpr (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (e : Expr),
      exprStoreFreeParam allowLocVals vcDefPure (remapConeExpr cone e) =
      exprStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) e
  | .bvar _ | .lit _ | .gvar _ | .refVal _ | .arrVal _
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp p args => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure args]
  | .lam _ b | .methVal _ b | .tyLam b | .keyLam _ b | .rowLam _ b =>
    exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure x
  | .recLam _ bodies _ _ =>
    exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure bodies
  | .letrec _ bodies body => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure bodies,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure body]
  | .tuple _ es | .adtCtor _ _ _ _ es =>
    exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure es
  | .record _ fs | .rowLit _ fs =>
    exprFieldsStoreFreeParam_remapConeExprFields allowLocVals cone vcDefPure fs
  | .recExtend base updates => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure base,
      exprFieldsStoreFreeParam_remapConeExprFields allowLocVals cone vcDefPure updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ _ a b | .seq a b | .refineCast _ _ a b | .refineCheck _ _ a b => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure a,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure a,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure b,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure tbl,
      exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure args]
  | .tableLit _ _ _ rows =>
    exprRowsStoreFreeParam_remapConeExprRows allowLocVals cone vcDefPure rows
  | .cases_ _ _ _ scrut branches elseBr => by
    simp [remapConeExpr, exprStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure scrut,
      exprBranchesStoreFreeParam_remapConeExprBranches allowLocVals cone vcDefPure branches,
      exprOptStoreFreeParam_remapConeExprOpt allowLocVals cone vcDefPure elseBr]

theorem exprListStoreFreeParam_remapConeExprList (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals vcDefPure (remapConeExprList cone es) =
      exprListStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) es
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, exprListStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure x,
      exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure xs]

theorem exprFieldsStoreFreeParam_remapConeExprFields (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals vcDefPure (remapConeExprFields cone fs) =
      exprFieldsStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure x,
      exprFieldsStoreFreeParam_remapConeExprFields allowLocVals cone vcDefPure xs]

theorem exprRowsStoreFreeParam_remapConeExprRows (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals vcDefPure (remapConeExprRows cone rs) =
      exprRowsStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_remapConeExprList allowLocVals cone vcDefPure r,
      exprRowsStoreFreeParam_remapConeExprRows allowLocVals cone vcDefPure rs]

theorem exprBranchesStoreFreeParam_remapConeExprBranches (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals vcDefPure (remapConeExprBranches cone bs) =
      exprBranchesStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [remapConeExprBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure b,
      exprBranchesStoreFreeParam_remapConeExprBranches allowLocVals cone vcDefPure bs]

theorem exprOptStoreFreeParam_remapConeExprOpt (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals vcDefPure (remapConeExprOpt cone opt) =
      exprOptStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) opt
  | none => rfl
  | some e => exprStoreFreeParam_remapConeExpr allowLocVals cone vcDefPure e
end

theorem exprStoreFreeGiven_remapConeExpr (cone : ReachableCone) (vcDefPure : Nat → Bool) (e : Expr) :
    exprStoreFreeGiven vcDefPure (remapConeExpr cone e) =
    exprStoreFreeGiven (fun i => vcDefPure (coneRemapDef cone i)) e := by
  rw [← exprStoreFreeParam_false_eq, ← exprStoreFreeParam_false_eq]
  exact exprStoreFreeParam_remapConeExpr false cone vcDefPure e

structure ValidClosedCone (allAdts : Adts) (canonDefs : Defs) (cone : ReachableCone) : Prop where
  adt_inj : ∀ a1 a2, coneRemapAdt cone a1 = coneRemapAdt cone a2 → a1 = a2
  def_inj : ∀ i1 i2, coneRemapDef cone i1 = coneRemapDef cone i2 → i1 = i2
  adt_in : ∀ id, coneHasAdt cone id = true →
    ∃ adt, allAdts[id]? = some adt ∧
      (coneVcAdts cone)[coneRemapAdt cone id]? = some (remapConeAdtDecl cone adt)
  adt_out : ∀ id, coneHasAdt cone id = false →
    (coneVcAdts cone)[coneRemapAdt cone id]? = none
  def_in : ∀ id, coneHasDef cone id = true →
    ∃ d, canonDefs[id]? = some d ∧
      (coneVcDefs cone)[coneRemapDef cone id]? = some (remapConeDefEntry cone d) ∧
      coneExprRefsIn allAdts.length canonDefs.length (coneHasAdt cone) (coneHasDef cone) d.body = true
  def_out : ∀ id, coneHasDef cone id = false →
    (coneVcDefs cone)[coneRemapDef cone id]? = none

private theorem buildConeMapAux_spec {α : Type} (keep : Nat → Bool) :
    ∀ (xs : List α) (oldIdx nextNew : Nat),
      let res := buildConeMapAux keep oldIdx nextNew xs
      res.1.length = xs.length ∧
      (∀ k, k < xs.length →
        if keep (oldIdx + k) then
          ∃ newId, res.1[k]? = some (some newId) ∧
            nextNew ≤ newId ∧ newId < nextNew + res.2.length ∧
            res.2[newId - nextNew]? = xs[k]?
        else
          res.1[k]? = some none) ∧
      (∀ (k1 k2 n : Nat),
        res.1[k1]? = some (some n) →
        res.1[k2]? = some (some n) →
        k1 = k2)
  | [], _, _ => by
    refine ⟨rfl, fun _ hk => by simp at hk, fun _ _ _ h1 _ => by simp [buildConeMapAux] at h1⟩
  | x :: xs, oldIdx, nextNew => by
    obtain ⟨hlen, hget, hinj⟩ := buildConeMapAux_spec keep xs (oldIdx + 1) (if keep oldIdx then nextNew + 1 else nextNew)
    by_cases hk0 : keep oldIdx = true
    · simp only [hk0, ↓reduceIte] at hlen hget hinj
      dsimp only [buildConeMapAux]
      simp only [hk0, ↓reduceIte]
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, hk0, ↓reduceIte]
          refine ⟨nextNew, rfl, Nat.le_refl _, ?_, ?_⟩
          · simp
          · simp
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have hsh : oldIdx + (k' + 1) = (oldIdx + 1) + k' := by omega
          rw [hsh]
          have hsub := hget k' hk'
          by_cases hkk : keep ((oldIdx + 1) + k') = true
          · simp only [hkk, ↓reduceIte] at hsub ⊢
            obtain ⟨newId, hm, hlo, hhi, hl⟩ := hsub
            refine ⟨newId, hm, by omega, ?_, ?_⟩
            · simp only [List.length_cons]; omega
            · have hidx : newId - nextNew = (newId - (nextNew + 1)) + 1 := by omega
              rw [hidx]
              exact hl
          · simp only [hkk, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
            exact hsub
      · intro k1 k2 n h1 h2
        cases k1 with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          cases k2 with
          | zero => rfl
          | succ k2' =>
            simp only [List.getElem?_cons_succ] at h2
            have hk2' : k2' < xs.length := by
              have hlt := (List.getElem?_eq_some_iff.mp h2).1
              omega
            have hsub := hget k2' hk2'
            by_cases hkk : keep ((oldIdx + 1) + k2') = true
            · simp only [hkk, ↓reduceIte] at hsub
              obtain ⟨newId, hm, hlo, _, _⟩ := hsub
              rw [hm] at h2
              rcases Option.some.inj (Option.some.inj h2) with rfl
              omega
            · simp only [hkk, Bool.false_eq_true, ↓reduceIte] at hsub
              rw [hsub] at h2; cases h2
        | succ k1' =>
          cases k2 with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
            subst h2
            simp only [List.getElem?_cons_succ] at h1
            have hk1' : k1' < xs.length := by
              have hlt := (List.getElem?_eq_some_iff.mp h1).1
              omega
            have hsub := hget k1' hk1'
            by_cases hkk : keep ((oldIdx + 1) + k1') = true
            · simp only [hkk, ↓reduceIte] at hsub
              obtain ⟨newId, hm, hlo, _, _⟩ := hsub
              rw [hm] at h1
              rcases Option.some.inj (Option.some.inj h1) with rfl
              omega
            · simp only [hkk, Bool.false_eq_true, ↓reduceIte] at hsub
              rw [hsub] at h1; cases h1
          | succ k2' =>
            simp only [List.getElem?_cons_succ] at h1 h2
            exact congrArg Nat.succ (hinj k1' k2' n h1 h2)
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hlen hget hinj
      dsimp only [buildConeMapAux]
      simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp [hk0]
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have hsh : oldIdx + (k' + 1) = (oldIdx + 1) + k' := by omega
          rw [hsh]
          exact hget k' hk'
      · intro k1 k2 n h1 h2
        cases k1 with
        | zero => simp at h1
        | succ k1' =>
          cases k2 with
          | zero => simp at h2
          | succ k2' =>
            simp only [List.getElem?_cons_succ] at h1 h2
            exact congrArg Nat.succ (hinj k1' k2' n h1 h2)

mutual
private theorem coneTyAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (t : Ty), coneTyAdtsIn nA k1 t = coneTyAdtsIn nA k2 t
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [coneTyAdtsIn, coneTyListAdtsIn_congr nA hk ps, coneTyAdtsIn_congr nA hk r]
  | .meth s fn => by simp [coneTyAdtsIn, coneTyAdtsIn_congr nA hk s, coneTyAdtsIn_congr nA hk fn]
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
    coneTyAdtsIn_congr nA hk b
  | .tuple ts => coneTyListAdtsIn_congr nA hk ts
  | .record fs => coneTyFieldsAdtsIn_congr nA hk fs
  | .openRec s | .table s | .row s => coneSchemaAdtsIn_congr nA hk s
  | .data adtId args => by simp [coneTyAdtsIn, hk adtId, coneTyVarsAdtsIn_congr nA hk args]
  | .refine _ args _ u => by simp [coneTyAdtsIn, coneTyVarsAdtsIn_congr nA hk args, coneTyAdtsIn_congr nA hk u]
  | .union a b => by simp [coneTyAdtsIn, coneTyAdtsIn_congr nA hk a, coneTyAdtsIn_congr nA hk b]

private theorem coneRowTailAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (tl : RowTail), coneRowTailAdtsIn nA k1 tl = coneRowTailAdtsIn nA k2 tl
  | .closed | .rvar _ => rfl
  | .slush t => coneTyAdtsIn_congr nA hk t

private theorem coneSchemaAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (s : Schema), coneSchemaAdtsIn nA k1 s = coneSchemaAdtsIn nA k2 s
  | .mk es tl _ => by
    simp [coneSchemaAdtsIn, coneKeyFieldsAdtsIn_congr nA hk es, coneRowTailAdtsIn_congr nA hk tl]

private theorem coneKeyFieldsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (es : List (ColKey × Ty)), coneKeyFieldsAdtsIn nA k1 es = coneKeyFieldsAdtsIn nA k2 es
  | [] => rfl
  | (_, t) :: rest => by
    simp [coneKeyFieldsAdtsIn, coneTyAdtsIn_congr nA hk t, coneKeyFieldsAdtsIn_congr nA hk rest]

private theorem coneTyListAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (ts : List Ty), coneTyListAdtsIn nA k1 ts = coneTyListAdtsIn nA k2 ts
  | [] => rfl
  | t :: ts => by
    simp [coneTyListAdtsIn, coneTyAdtsIn_congr nA hk t, coneTyListAdtsIn_congr nA hk ts]

private theorem coneTyFieldsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (fs : List (PString × Ty)), coneTyFieldsAdtsIn nA k1 fs = coneTyFieldsAdtsIn nA k2 fs
  | [] => rfl
  | (_, t) :: rest => by
    simp [coneTyFieldsAdtsIn, coneTyAdtsIn_congr nA hk t, coneTyFieldsAdtsIn_congr nA hk rest]

private theorem coneTyVarsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (vs : List (Variance × Ty)), coneTyVarsAdtsIn nA k1 vs = coneTyVarsAdtsIn nA k2 vs
  | [] => rfl
  | (_, t) :: rest => by
    simp [coneTyVarsAdtsIn, coneTyAdtsIn_congr nA hk t, coneTyVarsAdtsIn_congr nA hk rest]
end

private theorem conePolyArgsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (pas : List PolyArg), conePolyArgsAdtsIn nA k1 pas = conePolyArgsAdtsIn nA k2 pas
  | [] => rfl
  | .ty t :: rest => by simp [conePolyArgsAdtsIn, coneTyAdtsIn_congr nA hk t, conePolyArgsAdtsIn_congr nA hk rest]
  | .row s :: rest => by simp [conePolyArgsAdtsIn, coneSchemaAdtsIn_congr nA hk s, conePolyArgsAdtsIn_congr nA hk rest]
  | .key _ :: rest => conePolyArgsAdtsIn_congr nA hk rest

private theorem coneFieldInstsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (is_ : List FieldPolyInst), coneFieldInstsAdtsIn nA k1 is_ = coneFieldInstsAdtsIn nA k2 is_
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [coneFieldInstsAdtsIn, conePolyArgsAdtsIn_congr nA hk pas,
      coneTyListAdtsIn_congr nA hk ps, coneFieldInstsAdtsIn_congr nA hk rest]

private theorem coneSigsAdtsIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (sigs : List RecSig), coneSigsAdtsIn nA k1 sigs = coneSigsAdtsIn nA k2 sigs
  | [] => rfl
  | (_, ps, rt) :: rest => by
    simp [coneSigsAdtsIn, coneTyListAdtsIn_congr nA hk ps,
      coneTyAdtsIn_congr nA hk rt, coneSigsAdtsIn_congr nA hk rest]

private theorem coneGroundTagAdtIn_congr (nA : Nat) {k1 k2 : Nat → Bool}
    (hk : ∀ id, (decide (id ≥ nA) || k1 id) = (decide (id ≥ nA) || k2 id)) :
    ∀ (g : GroundTag), coneGroundTagAdtIn nA k1 g = coneGroundTagAdtIn nA k2 g
  | .adt0 adtId => hk adtId
  | .num | .str | .bool | .nothing => rfl

mutual
private theorem coneExprRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (e : Expr), coneExprRefsIn nA nD ka1 kd1 e = coneExprRefsIn nA nD ka2 kd2 e
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ => rfl
  | .gvar idx => hkd idx
  | .lam ps body => by
    simp [coneExprRefsIn, coneTyListAdtsIn_congr nA hka ps, coneExprRefsIn_congr nA nD hka hkd body]
  | .recLam sigs bodies _ pas => by
    simp [coneExprRefsIn, coneSigsAdtsIn_congr nA hka sigs,
      coneExprListRefsIn_congr nA nD hka hkd bodies, conePolyArgsAdtsIn_congr nA hka pas]
  | .letrec sigs bodies body => by
    simp [coneExprRefsIn, coneSigsAdtsIn_congr nA hka sigs,
      coneExprListRefsIn_congr nA nD hka hkd bodies, coneExprRefsIn_congr nA nD hka hkd body]
  | .methVal selfTy fnBody => by
    simp [coneExprRefsIn, coneTyAdtsIn_congr nA hka selfTy, coneExprRefsIn_congr nA nD hka hkd fnBody]
  | .instFields x insts => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd x, coneFieldInstsAdtsIn_congr nA hka insts]
  | .tyLam x | .keyLam _ x | .rowLam _ x | .unfold x | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .deref x | .rawArrayLen x | .raise x | .tupleGet x _ | .keyApp x _ =>
    coneExprRefsIn_congr nA nD hka hkd x
  | .tyApp x t | .fold t x | .sub x t | .tableEmpty1 x t | .allocRef t x => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd x, coneTyAdtsIn_congr nA hka t]
  | .allocUninit t => coneTyAdtsIn_congr nA hka t
  | .rowApp x sch => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd x, coneSchemaAdtsIn_congr nA hka sch]
  | .tuple _ es | .primApp _ es => coneExprListRefsIn_congr nA nD hka hkd es
  | .record _ fs | .rowLit _ fs => coneExprFieldsRefsIn_congr nA nD hka hkd fs
  | .recExtend base updates => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd base,
      coneExprFieldsRefsIn_congr nA nD hka hkd updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayGet a b | .seq a b | .tryCatch a b => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd a, coneExprRefsIn_congr nA nD hka hkd b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd a,
      coneExprRefsIn_congr nA nD hka hkd b, coneExprRefsIn_congr nA nD hka hkd c]
  | .tableLit _ _ ts rows => by
    simp [coneExprRefsIn, coneTyListAdtsIn_congr nA hka ts, coneExprRowsRefsIn_congr nA nD hka hkd rows]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [coneExprRefsIn, coneExprRefsIn_congr nA nD hka hkd tbl,
      coneExprListRefsIn_congr nA nD hka hkd args]
  | .rawArrayLit t es => by
    simp [coneExprRefsIn, coneTyAdtsIn_congr nA hka t, coneExprListRefsIn_congr nA nD hka hkd es]
  | .rawArrayOf t a b => by
    simp [coneExprRefsIn, coneTyAdtsIn_congr nA hka t,
      coneExprRefsIn_congr nA nD hka hkd a, coneExprRefsIn_congr nA nD hka hkd b]
  | .adtCtor adtId _ ts _ args => by
    simp [coneExprRefsIn, hka adtId, coneTyListAdtsIn_congr nA hka ts,
      coneExprListRefsIn_congr nA nD hka hkd args]
  | .cases_ adtId ts rt scrut brs elseBr => by
    simp [coneExprRefsIn, hka adtId, coneTyListAdtsIn_congr nA hka ts,
      coneTyAdtsIn_congr nA hka rt, coneExprRefsIn_congr nA nD hka hkd scrut,
      coneExprBranchesRefsIn_congr nA nD hka hkd brs, coneExprOptRefsIn_congr nA nD hka hkd elseBr]
  | .isAdt adtId x | .isVariant adtId _ x => by
    simp [coneExprRefsIn, hka adtId, coneExprRefsIn_congr nA nD hka hkd x]
  | .asTag tag a b => by
    simp [coneExprRefsIn, coneGroundTagAdtIn_congr nA hka tag,
      coneExprRefsIn_congr nA nD hka hkd a, coneExprRefsIn_congr nA nD hka hkd b]
  | .eqStep sId rId mId args => by
    simp [coneExprRefsIn, hka sId, hka rId, hka mId, coneExprListRefsIn_congr nA nD hka hkd args]
  | .let_ t a b | .refineCast t _ a b | .refineCheck t _ a b => by
    simp [coneExprRefsIn, coneTyAdtsIn_congr nA hka t,
      coneExprRefsIn_congr nA nD hka hkd a, coneExprRefsIn_congr nA nD hka hkd b]

private theorem coneExprListRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (es : List Expr), coneExprListRefsIn nA nD ka1 kd1 es = coneExprListRefsIn nA nD ka2 kd2 es
  | [] => rfl
  | x :: xs => by
    simp [coneExprListRefsIn, coneExprRefsIn_congr nA nD hka hkd x,
      coneExprListRefsIn_congr nA nD hka hkd xs]

private theorem coneExprFieldsRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (fs : List (PString × Expr)), coneExprFieldsRefsIn nA nD ka1 kd1 fs = coneExprFieldsRefsIn nA nD ka2 kd2 fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [coneExprFieldsRefsIn, coneExprRefsIn_congr nA nD hka hkd x,
      coneExprFieldsRefsIn_congr nA nD hka hkd xs]

private theorem coneExprRowsRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (rs : List (List Expr)), coneExprRowsRefsIn nA nD ka1 kd1 rs = coneExprRowsRefsIn nA nD ka2 kd2 rs
  | [] => rfl
  | r :: rs => by
    simp [coneExprRowsRefsIn, coneExprListRefsIn_congr nA nD hka hkd r,
      coneExprRowsRefsIn_congr nA nD hka hkd rs]

private theorem coneExprBranchesRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (bs : List (Nat × Expr)), coneExprBranchesRefsIn nA nD ka1 kd1 bs = coneExprBranchesRefsIn nA nD ka2 kd2 bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [coneExprBranchesRefsIn, coneExprRefsIn_congr nA nD hka hkd b,
      coneExprBranchesRefsIn_congr nA nD hka hkd bs]

private theorem coneExprOptRefsIn_congr (nA nD : Nat) {ka1 ka2 kd1 kd2 : Nat → Bool}
    (hka : ∀ id, (decide (id ≥ nA) || ka1 id) = (decide (id ≥ nA) || ka2 id))
    (hkd : ∀ id, (decide (id ≥ nD) || kd1 id) = (decide (id ≥ nD) || kd2 id)) :
    ∀ (opt : Option Expr), coneExprOptRefsIn nA nD ka1 kd1 opt = coneExprOptRefsIn nA nD ka2 kd2 opt
  | none => rfl
  | some e => coneExprRefsIn_congr nA nD hka hkd e
end

mutual
private theorem coneTyAdtsIn_full (nA : Nat) :
    ∀ (t : Ty), coneTyAdtsIn nA (fun i => decide (i < nA)) t = true
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .arrow ps r => by simp [coneTyAdtsIn, coneTyListAdtsIn_full nA ps, coneTyAdtsIn_full nA r]
  | .meth s fn => by simp [coneTyAdtsIn, coneTyAdtsIn_full nA s, coneTyAdtsIn_full nA fn]
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
    coneTyAdtsIn_full nA b
  | .tuple ts => coneTyListAdtsIn_full nA ts
  | .record fs => coneTyFieldsAdtsIn_full nA fs
  | .openRec s | .table s | .row s => coneSchemaAdtsIn_full nA s
  | .data adtId args => by
    have ha : (decide (adtId ≥ nA) || decide (adtId < nA)) = true := by
      rcases Nat.lt_or_ge adtId nA with h | h <;> simp [h]
    simp [coneTyAdtsIn, ha, coneTyVarsAdtsIn_full nA args]
  | .refine _ args _ u => by simp [coneTyAdtsIn, coneTyVarsAdtsIn_full nA args, coneTyAdtsIn_full nA u]
  | .union a b => by simp [coneTyAdtsIn, coneTyAdtsIn_full nA a, coneTyAdtsIn_full nA b]

private theorem coneRowTailAdtsIn_full (nA : Nat) :
    ∀ (tl : RowTail), coneRowTailAdtsIn nA (fun i => decide (i < nA)) tl = true
  | .closed | .rvar _ => rfl
  | .slush t => coneTyAdtsIn_full nA t

private theorem coneSchemaAdtsIn_full (nA : Nat) :
    ∀ (s : Schema), coneSchemaAdtsIn nA (fun i => decide (i < nA)) s = true
  | .mk es tl _ => by simp [coneSchemaAdtsIn, coneKeyFieldsAdtsIn_full nA es, coneRowTailAdtsIn_full nA tl]

private theorem coneKeyFieldsAdtsIn_full (nA : Nat) :
    ∀ (es : List (ColKey × Ty)), coneKeyFieldsAdtsIn nA (fun i => decide (i < nA)) es = true
  | [] => rfl
  | (_, t) :: rest => by simp [coneKeyFieldsAdtsIn, coneTyAdtsIn_full nA t, coneKeyFieldsAdtsIn_full nA rest]

private theorem coneTyListAdtsIn_full (nA : Nat) :
    ∀ (ts : List Ty), coneTyListAdtsIn nA (fun i => decide (i < nA)) ts = true
  | [] => rfl
  | t :: ts => by simp [coneTyListAdtsIn, coneTyAdtsIn_full nA t, coneTyListAdtsIn_full nA ts]

private theorem coneTyFieldsAdtsIn_full (nA : Nat) :
    ∀ (fs : List (PString × Ty)), coneTyFieldsAdtsIn nA (fun i => decide (i < nA)) fs = true
  | [] => rfl
  | (_, t) :: rest => by simp [coneTyFieldsAdtsIn, coneTyAdtsIn_full nA t, coneTyFieldsAdtsIn_full nA rest]

private theorem coneTyVarsAdtsIn_full (nA : Nat) :
    ∀ (vs : List (Variance × Ty)), coneTyVarsAdtsIn nA (fun i => decide (i < nA)) vs = true
  | [] => rfl
  | (_, t) :: rest => by simp [coneTyVarsAdtsIn, coneTyAdtsIn_full nA t, coneTyVarsAdtsIn_full nA rest]
end

private theorem conePolyArgsAdtsIn_full (nA : Nat) :
    ∀ (pas : List PolyArg), conePolyArgsAdtsIn nA (fun i => decide (i < nA)) pas = true
  | [] => rfl
  | .ty t :: rest => by simp [conePolyArgsAdtsIn, coneTyAdtsIn_full nA t, conePolyArgsAdtsIn_full nA rest]
  | .row s :: rest => by simp [conePolyArgsAdtsIn, coneSchemaAdtsIn_full nA s, conePolyArgsAdtsIn_full nA rest]
  | .key _ :: rest => conePolyArgsAdtsIn_full nA rest

private theorem coneFieldInstsAdtsIn_full (nA : Nat) :
    ∀ (is_ : List FieldPolyInst), coneFieldInstsAdtsIn nA (fun i => decide (i < nA)) is_ = true
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [coneFieldInstsAdtsIn, conePolyArgsAdtsIn_full nA pas,
      coneTyListAdtsIn_full nA ps, coneFieldInstsAdtsIn_full nA rest]

private theorem coneSigsAdtsIn_full (nA : Nat) :
    ∀ (sigs : List RecSig), coneSigsAdtsIn nA (fun i => decide (i < nA)) sigs = true
  | [] => rfl
  | (_, ps, rt) :: rest => by
    simp [coneSigsAdtsIn, coneTyListAdtsIn_full nA ps,
      coneTyAdtsIn_full nA rt, coneSigsAdtsIn_full nA rest]

private theorem coneGroundTagAdtIn_full (nA : Nat) :
    ∀ (g : GroundTag), coneGroundTagAdtIn nA (fun i => decide (i < nA)) g = true
  | .adt0 adtId => by
    dsimp only [coneGroundTagAdtIn]
    rcases Nat.lt_or_ge adtId nA with h | h <;> simp [h]
  | .num | .str | .bool | .nothing => rfl

mutual
private theorem coneExprRefsIn_full (nA nD : Nat) :
    ∀ (e : Expr),
      coneExprRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) e = true
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ => rfl
  | .gvar idx => by
    dsimp only [coneExprRefsIn]
    rcases Nat.lt_or_ge idx nD with h | h <;> simp [h]
  | .lam ps body => by
    simp [coneExprRefsIn, coneTyListAdtsIn_full nA ps, coneExprRefsIn_full nA nD body]
  | .recLam sigs bodies _ pas => by
    simp [coneExprRefsIn, coneSigsAdtsIn_full nA sigs,
      coneExprListRefsIn_full nA nD bodies, conePolyArgsAdtsIn_full nA pas]
  | .letrec sigs bodies body => by
    simp [coneExprRefsIn, coneSigsAdtsIn_full nA sigs,
      coneExprListRefsIn_full nA nD bodies, coneExprRefsIn_full nA nD body]
  | .methVal selfTy fnBody => by
    simp [coneExprRefsIn, coneTyAdtsIn_full nA selfTy, coneExprRefsIn_full nA nD fnBody]
  | .instFields x insts => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD x, coneFieldInstsAdtsIn_full nA insts]
  | .tyLam x | .keyLam _ x | .rowLam _ x | .unfold x | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .deref x | .rawArrayLen x | .raise x | .tupleGet x _ | .keyApp x _ =>
    coneExprRefsIn_full nA nD x
  | .tyApp x t | .fold t x | .sub x t | .tableEmpty1 x t | .allocRef t x => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD x, coneTyAdtsIn_full nA t]
  | .allocUninit t => coneTyAdtsIn_full nA t
  | .rowApp x sch => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD x, coneSchemaAdtsIn_full nA sch]
  | .tuple _ es | .primApp _ es => coneExprListRefsIn_full nA nD es
  | .record _ fs | .rowLit _ fs => coneExprFieldsRefsIn_full nA nD fs
  | .recExtend base updates => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD base, coneExprFieldsRefsIn_full nA nD updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayGet a b | .seq a b | .tryCatch a b => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD a, coneExprRefsIn_full nA nD b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD a, coneExprRefsIn_full nA nD b, coneExprRefsIn_full nA nD c]
  | .tableLit _ _ ts rows => by
    simp [coneExprRefsIn, coneTyListAdtsIn_full nA ts, coneExprRowsRefsIn_full nA nD rows]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [coneExprRefsIn, coneExprRefsIn_full nA nD tbl, coneExprListRefsIn_full nA nD args]
  | .rawArrayLit t es => by
    simp [coneExprRefsIn, coneTyAdtsIn_full nA t, coneExprListRefsIn_full nA nD es]
  | .rawArrayOf t a b => by
    simp [coneExprRefsIn, coneTyAdtsIn_full nA t, coneExprRefsIn_full nA nD a, coneExprRefsIn_full nA nD b]
  | .adtCtor adtId _ ts _ args => by
    have ha : (decide (adtId ≥ nA) || decide (adtId < nA)) = true := by
      rcases Nat.lt_or_ge adtId nA with h | h <;> simp [h]
    simp [coneExprRefsIn, ha, coneTyListAdtsIn_full nA ts, coneExprListRefsIn_full nA nD args]
  | .cases_ adtId ts rt scrut brs elseBr => by
    have ha : (decide (adtId ≥ nA) || decide (adtId < nA)) = true := by
      rcases Nat.lt_or_ge adtId nA with h | h <;> simp [h]
    simp [coneExprRefsIn, ha, coneTyListAdtsIn_full nA ts, coneTyAdtsIn_full nA rt,
      coneExprRefsIn_full nA nD scrut, coneExprBranchesRefsIn_full nA nD brs,
      coneExprOptRefsIn_full nA nD elseBr]
  | .isAdt adtId x | .isVariant adtId _ x => by
    have ha : (decide (adtId ≥ nA) || decide (adtId < nA)) = true := by
      rcases Nat.lt_or_ge adtId nA with h | h <;> simp [h]
    simp [coneExprRefsIn, ha, coneExprRefsIn_full nA nD x]
  | .asTag tag a b => by
    simp [coneExprRefsIn, coneGroundTagAdtIn_full nA tag,
      coneExprRefsIn_full nA nD a, coneExprRefsIn_full nA nD b]
  | .eqStep sId rId mId args => by
    have hs : (decide (sId ≥ nA) || decide (sId < nA)) = true := by
      rcases Nat.lt_or_ge sId nA with h | h <;> simp [h]
    have hr : (decide (rId ≥ nA) || decide (rId < nA)) = true := by
      rcases Nat.lt_or_ge rId nA with h | h <;> simp [h]
    have hm : (decide (mId ≥ nA) || decide (mId < nA)) = true := by
      rcases Nat.lt_or_ge mId nA with h | h <;> simp [h]
    simp [coneExprRefsIn, hs, hr, hm, coneExprListRefsIn_full nA nD args]
  | .let_ t a b | .refineCast t _ a b | .refineCheck t _ a b => by
    simp [coneExprRefsIn, coneTyAdtsIn_full nA t, coneExprRefsIn_full nA nD a, coneExprRefsIn_full nA nD b]

private theorem coneExprListRefsIn_full (nA nD : Nat) :
    ∀ (es : List Expr),
      coneExprListRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) es = true
  | [] => rfl
  | x :: xs => by
    simp [coneExprListRefsIn, coneExprRefsIn_full nA nD x, coneExprListRefsIn_full nA nD xs]

private theorem coneExprFieldsRefsIn_full (nA nD : Nat) :
    ∀ (fs : List (PString × Expr)),
      coneExprFieldsRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) fs = true
  | [] => rfl
  | (_, x) :: xs => by
    simp [coneExprFieldsRefsIn, coneExprRefsIn_full nA nD x, coneExprFieldsRefsIn_full nA nD xs]

private theorem coneExprRowsRefsIn_full (nA nD : Nat) :
    ∀ (rs : List (List Expr)),
      coneExprRowsRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) rs = true
  | [] => rfl
  | r :: rs => by
    simp [coneExprRowsRefsIn, coneExprListRefsIn_full nA nD r, coneExprRowsRefsIn_full nA nD rs]

private theorem coneExprBranchesRefsIn_full (nA nD : Nat) :
    ∀ (bs : List (Nat × Expr)),
      coneExprBranchesRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) bs = true
  | [] => rfl
  | (_, b) :: bs => by
    simp [coneExprBranchesRefsIn, coneExprRefsIn_full nA nD b, coneExprBranchesRefsIn_full nA nD bs]

private theorem coneExprOptRefsIn_full (nA nD : Nat) :
    ∀ (opt : Option Expr),
      coneExprOptRefsIn nA nD (fun i => decide (i < nA)) (fun i => decide (i < nD)) opt = true
  | none => rfl
  | some e => coneExprRefsIn_full nA nD e
end

private theorem getElem?_toArray_eq {α : Type} (l : List α) (i : Nat) :
    (l.toArray)[i]? = l[i]? := by
  simp

private theorem validClosedCone_of_keep
    (allAdts : Adts) (canonDefs : Defs)
    (keepAdt keepDef : Nat → Bool)
    (hDefClosed : ∀ i, i < canonDefs.length → keepDef i = true →
      ∃ d, canonDefs[i]? = some d ∧
        coneExprRefsIn allAdts.length canonDefs.length keepAdt keepDef d.body = true) :
    let (adtMapList, adtList) := buildConeMapAux keepAdt 0 0 allAdts
    let (defMapList, defList) := buildConeMapAux keepDef 0 0 canonDefs
    let cone : ReachableCone := {
      adtOldToNew := adtMapList.toArray
      adtList
      defOldToNew := defMapList.toArray
      defList
    }
    ValidClosedCone allAdts canonDefs cone ∧
    (∀ id, (decide (id ≥ allAdts.length) || coneHasAdt cone id) =
      (decide (id ≥ allAdts.length) || keepAdt id)) ∧
    (∀ id, (decide (id ≥ canonDefs.length) || coneHasDef cone id) =
      (decide (id ≥ canonDefs.length) || keepDef id)) := by
  obtain ⟨hALen, hAGet, hAInj⟩ := buildConeMapAux_spec keepAdt allAdts 0 0
  obtain ⟨hDLen, hDGet, hDInj⟩ := buildConeMapAux_spec keepDef canonDefs 0 0
  rcases hABuild : buildConeMapAux keepAdt 0 0 allAdts with ⟨adtMapList, adtList⟩
  rcases hDBuild : buildConeMapAux keepDef 0 0 canonDefs with ⟨defMapList, defList⟩
  rw [hABuild] at hALen hAGet hAInj
  rw [hDBuild] at hDLen hDGet hDInj
  dsimp only at hALen hAGet hAInj hDLen hDGet hDInj ⊢
  let cone : ReachableCone := {
    adtOldToNew := adtMapList.toArray
    adtList
    defOldToNew := defMapList.toArray
    defList
  }
  have hHasAdt : ∀ id, coneHasAdt cone id = (decide (id < allAdts.length) && keepAdt id) := by
    intro id
    unfold coneHasAdt
    dsimp only [cone]
    rw [getElem?_toArray_eq]
    by_cases hlt : id < allAdts.length
    · have hsub := hAGet id hlt
      simp only [Nat.zero_add] at hsub
      by_cases hk : keepAdt id = true
      · simp only [hk, ↓reduceIte] at hsub
        obtain ⟨newId, hm, _, hhi, _⟩ := hsub
        simp [hlt, hk, hm, hhi]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hsub
        simp [hlt, hk, hsub]
    · have hge : adtMapList.length ≤ id := by omega
      rw [List.getElem?_eq_none hge]
      simp [hlt]
  have hHasDef : ∀ id, coneHasDef cone id = (decide (id < canonDefs.length) && keepDef id) := by
    intro id
    unfold coneHasDef
    dsimp only [cone]
    rw [getElem?_toArray_eq]
    by_cases hlt : id < canonDefs.length
    · have hsub := hDGet id hlt
      simp only [Nat.zero_add] at hsub
      by_cases hk : keepDef id = true
      · simp only [hk, ↓reduceIte] at hsub
        obtain ⟨newId, hm, _, hhi, _⟩ := hsub
        simp [hlt, hk, hm, hhi]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hsub
        simp [hlt, hk, hsub]
    · have hge : defMapList.length ≤ id := by omega
      rw [List.getElem?_eq_none hge]
      simp [hlt]
  have hkaEq : ∀ id, (decide (id ≥ allAdts.length) || coneHasAdt cone id) =
      (decide (id ≥ allAdts.length) || keepAdt id) := by
    intro id
    rw [hHasAdt]
    rcases Nat.lt_or_ge id allAdts.length with h | h
    · have hng : ¬ (id ≥ allAdts.length) := by omega
      simp [h, hng]
    · have hnl : ¬ (id < allAdts.length) := by omega
      simp [h, hnl]
  have hkdEq : ∀ id, (decide (id ≥ canonDefs.length) || coneHasDef cone id) =
      (decide (id ≥ canonDefs.length) || keepDef id) := by
    intro id
    rw [hHasDef]
    rcases Nat.lt_or_ge id canonDefs.length with h | h
    · have hng : ¬ (id ≥ canonDefs.length) := by omega
      simp [h, hng]
    · have hnl : ¬ (id < canonDefs.length) := by omega
      simp [h, hnl]
  have hRemapAdt_in : ∀ id, coneHasAdt cone id = true →
      ∃ newId, adtMapList[id]? = some (some newId) ∧
        newId < adtList.length ∧
        coneRemapAdt cone id = newId ∧
        adtList[newId]? = allAdts[id]? := by
    intro id hIn
    rw [hHasAdt] at hIn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
    have hsub := hAGet id hIn.1
    simp only [Nat.zero_add, hIn.2, ↓reduceIte] at hsub
    obtain ⟨newId, hm, _, hhi, hl⟩ := hsub
    simp only [Nat.sub_zero] at hhi hl
    refine ⟨newId, hm, hhi, ?_, hl⟩
    unfold coneRemapAdt
    dsimp only [cone]
    rw [getElem?_toArray_eq, hm]
    simp [hhi]
  have hRemapAdt_out : ∀ id, coneHasAdt cone id = false →
      coneRemapAdt cone id = adtList.length + id := by
    intro id hOut
    unfold coneHasAdt at hOut
    unfold coneRemapAdt
    cases hm : cone.adtOldToNew[id]? with
    | none => rfl
    | some opt =>
      cases opt with
      | none => rfl
      | some newId =>
        rw [hm] at hOut
        dsimp only at hOut
        simp only [decide_eq_false_iff_not.mp hOut, ↓reduceIte]; rfl
  have hRemapDef_in : ∀ id, coneHasDef cone id = true →
      ∃ newId, defMapList[id]? = some (some newId) ∧
        newId < defList.length ∧
        coneRemapDef cone id = newId ∧
        defList[newId]? = canonDefs[id]? := by
    intro id hIn
    rw [hHasDef] at hIn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
    have hsub := hDGet id hIn.1
    simp only [Nat.zero_add, hIn.2, ↓reduceIte] at hsub
    obtain ⟨newId, hm, _, hhi, hl⟩ := hsub
    simp only [Nat.sub_zero] at hhi hl
    refine ⟨newId, hm, hhi, ?_, hl⟩
    unfold coneRemapDef
    dsimp only [cone]
    rw [getElem?_toArray_eq, hm]
    simp [hhi]
  have hRemapDef_out : ∀ id, coneHasDef cone id = false →
      coneRemapDef cone id = defList.length + id := by
    intro id hOut
    unfold coneHasDef at hOut
    unfold coneRemapDef
    cases hm : cone.defOldToNew[id]? with
    | none => rfl
    | some opt =>
      cases opt with
      | none => rfl
      | some newId =>
        rw [hm] at hOut
        dsimp only at hOut
        simp only [decide_eq_false_iff_not.mp hOut, ↓reduceIte]; rfl
  refine ⟨{
    adt_inj := ?_
    def_inj := ?_
    adt_in := ?_
    adt_out := ?_
    def_in := ?_
    def_out := ?_
  }, hkaEq, hkdEq⟩
  · intro a1 a2 heq
    by_cases h1 : coneHasAdt cone a1 = true
    · obtain ⟨n1, hm1, hlt1, hr1, _⟩ := hRemapAdt_in a1 h1
      by_cases h2 : coneHasAdt cone a2 = true
      · obtain ⟨n2, hm2, _, hr2, _⟩ := hRemapAdt_in a2 h2
        rw [hr1, hr2] at heq
        subst heq
        exact hAInj a1 a2 n1 hm1 hm2
      · have hr2 := hRemapAdt_out a2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq
        omega
    · have hr1 := hRemapAdt_out a1 (Bool.eq_false_iff.mpr h1)
      by_cases h2 : coneHasAdt cone a2 = true
      · obtain ⟨n2, _, hlt2, hr2, _⟩ := hRemapAdt_in a2 h2
        rw [hr1, hr2] at heq
        omega
      · have hr2 := hRemapAdt_out a2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq
        omega
  · intro i1 i2 heq
    by_cases h1 : coneHasDef cone i1 = true
    · obtain ⟨n1, hm1, hlt1, hr1, _⟩ := hRemapDef_in i1 h1
      by_cases h2 : coneHasDef cone i2 = true
      · obtain ⟨n2, hm2, _, hr2, _⟩ := hRemapDef_in i2 h2
        rw [hr1, hr2] at heq
        subst heq
        exact hDInj i1 i2 n1 hm1 hm2
      · have hr2 := hRemapDef_out i2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq
        omega
    · have hr1 := hRemapDef_out i1 (Bool.eq_false_iff.mpr h1)
      by_cases h2 : coneHasDef cone i2 = true
      · obtain ⟨n2, _, hlt2, hr2, _⟩ := hRemapDef_in i2 h2
        rw [hr1, hr2] at heq
        omega
      · have hr2 := hRemapDef_out i2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq
        omega
  · intro id hIn
    obtain ⟨newId, _, _, hr, hl⟩ := hRemapAdt_in id hIn
    have hIdLt : id < allAdts.length := by
      rw [hHasAdt] at hIn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
      exact hIn.1
    cases hgetA : allAdts[id]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hgetA
      omega
    | some adtVal =>
      rw [hgetA] at hl
      refine ⟨adtVal, rfl, ?_⟩
      unfold coneVcAdts
      dsimp only [cone]
      rw [hr, List.getElem?_map, hl]
      rfl
  · intro id hOut
    have hr := hRemapAdt_out id hOut
    unfold coneVcAdts
    dsimp only [cone]
    rw [hr]
    exact List.getElem?_eq_none (by simp)
  · intro id hIn
    obtain ⟨newId, _, _, hr, hl⟩ := hRemapDef_in id hIn
    have hIn' := hIn
    rw [hHasDef] at hIn'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn'
    obtain ⟨d, hd, hbody⟩ := hDefClosed id hIn'.1 hIn'.2
    rw [hd] at hl
    refine ⟨d, hd, ?_, ?_⟩
    · unfold coneVcDefs
      dsimp only [cone]
      rw [hr, List.getElem?_map, hl]
      rfl
    · rw [coneExprRefsIn_congr allAdts.length canonDefs.length hkaEq hkdEq]
      exact hbody
  · intro id hOut
    have hr := hRemapDef_out id hOut
    unfold coneVcDefs
    dsimp only [cone]
    rw [hr]
    exact List.getElem?_eq_none (by simp)

private theorem coneExprListRefsIn_iff_forall (nA nD : Nat) (ka kd : Nat → Bool) :
    ∀ (es : List Expr),
      coneExprListRefsIn nA nD ka kd es = true ↔
      ∀ e ∈ es, coneExprRefsIn nA nD ka kd e = true
  | [] => ⟨fun _ _ hm => (nomatch hm), fun _ => rfl⟩
  | x :: xs => by
    simp only [coneExprListRefsIn, Bool.and_eq_true,
      coneExprListRefsIn_iff_forall nA nD ka kd xs, List.mem_cons]
    exact ⟨fun ⟨hx, hxs⟩ e hm => hm.elim (fun h => h ▸ hx) (hxs e),
      fun hall => ⟨hall x (Or.inl rfl), fun e hm => hall e (Or.inr hm)⟩⟩

private theorem collectReachableCone_branch_closed
    (allAdts : List AdtDecl) (allDefs : List DefEntry)
    (seedAdts seedDefs : List Nat) (seedTys : List Ty) (seedExprs : List Expr)
    (seenAdts seenDefs : Array Bool)
    (hClosed : isClosedConeFlags allAdts allDefs seedAdts seedDefs seedTys seedExprs seenAdts seenDefs = true) :
    let (adtMapList, adtList) := buildConeMapAux (fun i => seenAdts.getD i false) 0 0 allAdts
    let (defMapList, defList) := buildConeMapAux (fun i => seenDefs.getD i false) 0 0 allDefs
    let cone : ReachableCone := {
      adtOldToNew := adtMapList.toArray
      adtList
      defOldToNew := defMapList.toArray
      defList
    }
    ValidClosedCone allAdts allDefs cone ∧
    (∀ e ∈ seedExprs,
      coneExprRefsIn allAdts.length allDefs.length
        (coneHasAdt cone) (coneHasDef cone) e = true) := by
  have hUnf := hClosed
  unfold isClosedConeFlags at hUnf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hUnf
  have hDefsAll := hUnf.2
  have hSeedsE := hUnf.1.1.2
  have hv := validClosedCone_of_keep allAdts allDefs
    (fun j => seenAdts.getD j false) (fun j => seenDefs.getD j false) (by
      intro i hi hkd
      have hRow := hDefsAll i (List.mem_range.mpr hi)
      rw [hkd] at hRow
      simp only [Bool.not_true, Bool.false_or] at hRow
      cases hd : allDefs[i]? with
      | none => rw [hd] at hRow; cases hRow
      | some d =>
        rw [hd] at hRow
        simp only [coneDefEntryRefsIn, Bool.and_eq_true] at hRow
        exact ⟨d, rfl, hRow.2⟩)
  dsimp only at hv
  rcases hv with ⟨hValid, hkaEq, hkdEq⟩
  refine ⟨hValid, fun e he => ?_⟩
  rw [coneExprRefsIn_congr _ _ hkaEq hkdEq]
  exact (coneExprListRefsIn_iff_forall _ _ _ _ seedExprs).mp hSeedsE e he

theorem collectReachableCone_valid_closed
    (allAdtsArr : Array AdtDecl)
    (allDefsArr : Array DefEntry)
    (seedAdts : List Nat)
    (seedDefs : List Nat)
    (seedTys : List Ty)
    (seedExprs : List Expr) :
    let cone := collectReachableCone allAdtsArr allDefsArr seedAdts seedDefs seedTys seedExprs
    ValidClosedCone allAdtsArr.toList allDefsArr.toList cone ∧
    (∀ e ∈ seedExprs,
      coneExprRefsIn allAdtsArr.toList.length allDefsArr.toList.length
        (coneHasAdt cone) (coneHasDef cone) e = true) := by
  unfold collectReachableCone
  dsimp only
  split
  · rename_i hClosed
    exact collectReachableCone_branch_closed _ _ _ _ _ _ _ _ hClosed
  · dsimp only
    have hDefCl : ∀ i, i < allDefsArr.toList.length → decide (i < allDefsArr.toList.length) = true →
        ∃ d, allDefsArr.toList[i]? = some d ∧
          coneExprRefsIn allAdtsArr.toList.length allDefsArr.toList.length
            (fun j => decide (j < allAdtsArr.toList.length))
            (fun j => decide (j < allDefsArr.toList.length)) d.body = true := by
      intro i hi _
      cases hd : allDefsArr.toList[i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hd
        omega
      | some d =>
        exact ⟨d, rfl, coneExprRefsIn_full _ _ d.body⟩
    have hv := validClosedCone_of_keep allAdtsArr.toList allDefsArr.toList
      (fun j => decide (j < allAdtsArr.toList.length))
      (fun j => decide (j < allDefsArr.toList.length)) hDefCl
    dsimp only at hv
    rcases hv with ⟨hValid, hkaEq, hkdEq⟩
    refine ⟨hValid, fun e _ => ?_⟩
    rw [coneExprRefsIn_congr _ _ hkaEq hkdEq]
    exact coneExprRefsIn_full _ _ e

theorem vcDefPure_pullback_eq {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (j : Nat) :
    (coneHasDef cone j && storeFreeDefPred (coneVcDefs cone) (coneRemapDef cone j)) =
      storeFreeDefPred (coneVcDefs cone) (coneRemapDef cone j) := by
  by_cases hIn : coneHasDef cone j = true
  · simp [hIn]
  · have hOut : coneHasDef cone j = false := Bool.eq_false_iff.mpr hIn
    simp only [hOut, Bool.false_and]
    by_cases hP : storeFreeDefPred (coneVcDefs cone) (coneRemapDef cone j) = true
    · obtain ⟨_, hd, _⟩ := storeFreeDefPred_sound (coneVcDefs cone) _ hP
      rw [hCone.def_out j hOut] at hd
      cases hd
    · exact (Bool.eq_false_iff.mpr hP).symm

theorem vcDefPure_pullback_defsStoreFreeOn {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    DefsStoreFreeOn canonDefs (fun j => storeFreeDefPred (coneVcDefs cone) (coneRemapDef cone j)) := by
  intro idx hP
  dsimp only at hP
  have hIn : coneHasDef cone idx = true := by
    have heq := vcDefPure_pullback_eq hCone idx
    rw [hP] at heq
    simp only [Bool.and_true] at heq
    exact heq
  obtain ⟨d, hd, hvcD, _⟩ := hCone.def_in idx hIn
  obtain ⟨d_c, hd_c, hbody_c⟩ := storeFreeDefPred_sound (coneVcDefs cone) (coneRemapDef cone idx) hP
  rw [hvcD] at hd_c
  rcases Option.some.inj hd_c with rfl
  dsimp only [remapConeDefEntry] at hbody_c
  rw [exprStoreFreeGiven_remapConeExpr] at hbody_c
  exact ⟨d, hd, hbody_c⟩

theorem remapConeTyList_eq_map (cone : ReachableCone) :
    ∀ (ts : List Ty), remapConeTyList cone ts = ts.map (remapConeTy cone)
  | [] => rfl
  | t :: ts => congrArg (remapConeTy cone t :: ·) (remapConeTyList_eq_map cone ts)

theorem remapConeExprList_eq_map (cone : ReachableCone) :
    ∀ (es : List Expr), remapConeExprList cone es = es.map (remapConeExpr cone)
  | [] => rfl
  | x :: xs => congrArg (remapConeExpr cone x :: ·) (remapConeExprList_eq_map cone xs)

theorem remapConeExprList_append (cone : ReachableCone) :
    ∀ (xs ys : List Expr),
      remapConeExprList cone (xs ++ ys) = remapConeExprList cone xs ++ remapConeExprList cone ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (remapConeExpr cone x :: ·) (remapConeExprList_append cone xs ys)

theorem remapConeExprFields_append (cone : ReachableCone) :
    ∀ (xs ys : List (PString × Expr)),
      remapConeExprFields cone (xs ++ ys) = remapConeExprFields cone xs ++ remapConeExprFields cone ys
  | [], _ => rfl
  | (k, x) :: xs, ys => congrArg ((k, remapConeExpr cone x) :: ·) (remapConeExprFields_append cone xs ys)

theorem remapConeExprRows_append (cone : ReachableCone) :
    ∀ (xs ys : List (List Expr)),
      remapConeExprRows cone (xs ++ ys) = remapConeExprRows cone xs ++ remapConeExprRows cone ys
  | [], _ => rfl
  | r :: rs, ys => congrArg (remapConeExprList cone r :: ·) (remapConeExprRows_append cone rs ys)

theorem remapConeTyList_append (cone : ReachableCone) :
    ∀ (xs ys : List Ty),
      remapConeTyList cone (xs ++ ys) = remapConeTyList cone xs ++ remapConeTyList cone ys
  | [], _ => rfl
  | t :: ts, ys => congrArg (remapConeTy cone t :: ·) (remapConeTyList_append cone ts ys)

theorem remapConePolyArgs_append (cone : ReachableCone) :
    ∀ (xs ys : List PolyArg),
      remapConePolyArgs cone (xs ++ ys) = remapConePolyArgs cone xs ++ remapConePolyArgs cone ys
  | [], _ => rfl
  | a :: as_, ys => congrArg (remapConePolyArg cone a :: ·) (remapConePolyArgs_append cone as_ ys)

@[simp] theorem remapConeTyList_length (cone : ReachableCone) :
    ∀ (ts : List Ty), (remapConeTyList cone ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (remapConeTyList_length cone ts)

@[simp] theorem remapConeTyFields_length (cone : ReachableCone) :
    ∀ (fs : List (PString × Ty)), (remapConeTyFields cone fs).length = fs.length
  | [] => rfl
  | (_, _) :: fs => congrArg (· + 1) (remapConeTyFields_length cone fs)

@[simp] theorem remapConeExprList_length (cone : ReachableCone) :
    ∀ (es : List Expr), (remapConeExprList cone es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (remapConeExprList_length cone es)

@[simp] theorem remapConeExprFields_length (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)), (remapConeExprFields cone fs).length = fs.length
  | [] => rfl
  | (_, _) :: fs => congrArg (· + 1) (remapConeExprFields_length cone fs)

@[simp] theorem remapConeExprRows_length (cone : ReachableCone) :
    ∀ (rs : List (List Expr)), (remapConeExprRows cone rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg (· + 1) (remapConeExprRows_length cone rs)

@[simp] theorem remapConeRecSigs_length (cone : ReachableCone) :
    ∀ (ss : List RecSig), (remapConeRecSigs cone ss).length = ss.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (remapConeRecSigs_length cone ss)

@[simp] theorem remapConePolyArgs_length (cone : ReachableCone) :
    ∀ (as_ : List PolyArg), (remapConePolyArgs cone as_).length = as_.length
  | [] => rfl
  | _ :: as_ => congrArg (· + 1) (remapConePolyArgs_length cone as_)

mutual
theorem isVal_remapConeExpr (cone : ReachableCone) :
    ∀ (e : Expr), isVal (remapConeExpr cone e) = isVal e
  | .lit _ | .lam _ _ | .recLam _ _ _ _ | .methVal _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ | .refVal _ | .arrVal _ => rfl
  | .fold _ x => isVal_remapConeExpr cone x
  | .tuple opt es => by cases opt <;> simp [remapConeExpr, isVal, isValList_remapConeExprList cone es]
  | .record opt fs => by cases opt <;> simp [remapConeExpr, isVal, isValFields_remapConeExprFields cone fs]
  | .rowLit opt fs => by cases opt <;> simp [remapConeExpr, isVal, isValFields_remapConeExprFields cone fs]
  | .tableLit opt _ _ rs => by cases opt <;> simp [remapConeExpr, isVal, isValRows_remapConeExprRows cone rs]
  | .adtCtor _ _ _ opt es => by cases opt <;> simp [remapConeExpr, isVal, isValList_remapConeExprList cone es]
  | .bvar _ | .gvar _ | .letrec _ _ _ | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _
  | .tupleGet _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _
  | .seq _ _ | .sub _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem isValList_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr), isValList (remapConeExprList cone es) = isValList es
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, isValList, isVal_remapConeExpr cone x, isValList_remapConeExprList cone xs]

theorem isValFields_remapConeExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)), isValFields (remapConeExprFields cone fs) = isValFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, isValFields, isVal_remapConeExpr cone x, isValFields_remapConeExprFields cone xs]

theorem isValRows_remapConeExprRows (cone : ReachableCone) :
    ∀ (rs : List (List Expr)), isValRows (remapConeExprRows cone rs) = isValRows rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, isValRows, isValList_remapConeExprList cone r, isValRows_remapConeExprRows cone rs]
end

theorem wrapperDepth_remapConeExpr (cone : ReachableCone) :
    ∀ (e : Expr), wrapperDepth (remapConeExpr cone e) = wrapperDepth e
  | .fold _ x => congrArg (· + 1) (wrapperDepth_remapConeExpr cone x)
  | .tyLam x => congrArg (· + 1) (wrapperDepth_remapConeExpr cone x)
  | .keyLam _ x => congrArg (· + 1) (wrapperDepth_remapConeExpr cone x)
  | .rowLam _ x => congrArg (· + 1) (wrapperDepth_remapConeExpr cone x)
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _
  | .tuple _ _ | .tupleGet _ _ | .record _ _ | .recExtend _ _ | .instFields _ _
  | .getField _ _ | .getFieldDirect _ _ | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _
  | .rowColCount _ | .rowColNameN _ _ | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _
  | .tableLen _ | .tableColCount _ | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _
  | .tableCellIndex _ _ _ | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _
  | .tableHConcat _ _ | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _ | .arrVal _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _
  | .seq _ _ | .sub _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

private theorem peelWrappers_remapConeExpr_aux (cone : ReachableCone) :
    ∀ (n : Nat) (e : Expr),
      wrapperDepth e ≤ n →
      peelWrappers (remapConeExpr cone e) = remapConeExpr cone (peelWrappers e)
  | 0, e, hle => by
    cases e <;> first | rfl | (simp [wrapperDepth] at hle)
  | n + 1, e, hle => by
    cases e with
    | fold _ x =>
      dsimp only [remapConeExpr, peelWrappers]
      exact peelWrappers_remapConeExpr_aux cone n x (by simp [wrapperDepth] at hle; omega)
    | tyLam x =>
      dsimp only [remapConeExpr, peelWrappers]
      exact peelWrappers_remapConeExpr_aux cone n x (by simp [wrapperDepth] at hle; omega)
    | keyLam _ x =>
      dsimp only [remapConeExpr, peelWrappers]
      exact peelWrappers_remapConeExpr_aux cone n x (by simp [wrapperDepth] at hle; omega)
    | rowLam _ x =>
      dsimp only [remapConeExpr, peelWrappers]
      exact peelWrappers_remapConeExpr_aux cone n x (by simp [wrapperDepth] at hle; omega)
    | _ => rfl

theorem peelWrappers_remapConeExpr (cone : ReachableCone) (e : Expr) :
    peelWrappers (remapConeExpr cone e) = remapConeExpr cone (peelWrappers e) :=
  peelWrappers_remapConeExpr_aux cone (wrapperDepth e) e (Nat.le_refl _)

private theorem peelFold_remapConeExpr_aux (cone : ReachableCone) :
    ∀ (n : Nat) (e : Expr),
      wrapperDepth e ≤ n →
      peelFold (remapConeExpr cone e) = remapConeExpr cone (peelFold e)
  | 0, e, hle => by
    cases e <;> first | rfl | (simp [wrapperDepth] at hle)
  | n + 1, e, hle => by
    cases e with
    | fold _ x =>
      dsimp only [remapConeExpr, peelFold]
      exact peelFold_remapConeExpr_aux cone n x (by simp [wrapperDepth] at hle; omega)
    | _ => rfl

theorem peelFold_remapConeExpr (cone : ReachableCone) (e : Expr) :
    peelFold (remapConeExpr cone e) = remapConeExpr cone (peelFold e) :=
  peelFold_remapConeExpr_aux cone (wrapperDepth e) e (Nat.le_refl _)

theorem isFuncVal_remapConeExpr (cone : ReachableCone) (e : Expr) :
    isFuncVal (remapConeExpr cone e) = isFuncVal e := by
  unfold isFuncVal
  rw [peelWrappers_remapConeExpr]
  generalize peelWrappers e = u
  cases u <;> rfl

theorem isMethVal_remapConeExpr (cone : ReachableCone) (e : Expr) :
    isMethVal (remapConeExpr cone e) = isMethVal e := by
  unfold isMethVal
  rw [peelWrappers_remapConeExpr]
  generalize peelWrappers e = u
  cases u <;> rfl

theorem isEqStructCtor_remapConeExpr (cone : ReachableCone) (e : Expr) :
    isEqStructCtor (remapConeExpr cone e) = isEqStructCtor e := by
  cases e <;> rfl

mutual
theorem valDepth_remapConeExpr (cone : ReachableCone) :
    ∀ (e : Expr), valDepth (remapConeExpr cone e) = valDepth e
  | .fold _ x | .tyLam x | .keyLam _ x | .rowLam _ x => by
    simp [remapConeExpr, valDepth, valDepth_remapConeExpr cone x]
  | .tuple _ es | .adtCtor _ _ _ _ es => by
    simp [remapConeExpr, valDepth, valDepthList_remapConeExprList cone es]
  | .record _ fs | .rowLit _ fs => by
    simp [remapConeExpr, valDepth, valDepthFields_remapConeExprFields cone fs]
  | .tableLit _ _ _ rs => by
    simp [remapConeExpr, valDepth, valDepthRows_remapConeExprRows cone rs]
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _
  | .tupleGet _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _ | .arrVal _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _
  | .seq _ _ | .sub _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem valDepthList_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr), valDepthList (remapConeExprList cone es) = valDepthList es
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, valDepthList, valDepth_remapConeExpr cone x,
      valDepthList_remapConeExprList cone xs]

theorem valDepthFields_remapConeExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)), valDepthFields (remapConeExprFields cone fs) = valDepthFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, valDepthFields, valDepth_remapConeExpr cone x,
      valDepthFields_remapConeExprFields cone xs]

theorem valDepthRows_remapConeExprRows (cone : ReachableCone) :
    ∀ (rs : List (List Expr)), valDepthRows (remapConeExprRows cone rs) = valDepthRows rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, valDepthRows, valDepthList_remapConeExprList cone r,
      valDepthRows_remapConeExprRows cone rs]
end

theorem forall2_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr), List.Forall₂ (fun e1 e2 => e1 = remapConeExpr cone e2) (remapConeExprList cone es) es
  | [] => .nil
  | _ :: xs => .cons rfl (forall2_remapConeExprList cone xs)

theorem forall2_remapConeExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)),
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ p1.2 = remapConeExpr cone p2.2) (remapConeExprFields cone fs) fs
  | [] => .nil
  | (_, _) :: xs => .cons ⟨rfl, rfl⟩ (forall2_remapConeExprFields cone xs)

theorem forall2_remapConeExprRows (cone : ReachableCone) :
    ∀ (rs : List (List Expr)),
      List.Forall₂ (List.Forall₂ (fun e1 e2 => e1 = remapConeExpr cone e2)) (remapConeExprRows cone rs) rs
  | [] => .nil
  | r :: rs => .cons (forall2_remapConeExprList cone r) (forall2_remapConeExprRows cone rs)

theorem remapCone_purePrimRel {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    PurePrimRel (coneRemapAdt cone) (fun e1 e2 => e1 = remapConeExpr cone e2) where
  fAdt_inj := hAdt
  isVal_eq h := by subst h; exact isVal_remapConeExpr cone _
  isFuncVal_eq h := by subst h; exact isFuncVal_remapConeExpr cone _
  isMethVal_eq h := by subst h; exact isMethVal_remapConeExpr cone _
  valDepth_eq h := by subst h; exact valDepth_remapConeExpr cone _
  peel_rel h := by subst h; exact peelWrappers_remapConeExpr cone _
  eqStruct_eq h := by subst h; exact isEqStructCtor_remapConeExpr cone _
  lit_inv h := by subst h; rfl
  refVal_inv h := by subst h; rfl
  arrVal_inv h := by subst h; rfl
  tuple_inv h := ⟨_, h, forall2_remapConeExprList cone _⟩
  record_inv h := ⟨_, h, forall2_remapConeExprFields cone _⟩
  rowLit_inv h := ⟨_, h, forall2_remapConeExprFields cone _⟩
  tableLit_inv h := ⟨_, _, h, forall2_remapConeExprRows cone _⟩
  adtCtor_inv h := ⟨_, _, h, forall2_remapConeExprList cone _⟩

mutual
theorem remapConeTy_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (t1 : Ty), ∀ t2, remapConeTy cone t1 = remapConeTy cone t2 → t1 = t2
  | .num => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .str => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .singStr k1 => fun t2 h => by
    cases t2 with
    | singStr k2 => simp [remapConeTy] at h; rw [h]
    | _ => cases h
  | .bool => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .nothing => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .top => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .bot => fun t2 h => by cases t2 <;> first | rfl | cases h
  | .tvar i1 => fun t2 h => by
    cases t2 with
    | tvar i2 => simp [remapConeTy] at h; rw [h]
    | _ => cases h
  | .arrow ps1 r1 => fun t2 h => by
    cases t2 with
    | arrow ps2 r2 =>
      simp only [remapConeTy, Ty.arrow.injEq] at h
      rw [remapConeTyList_inj hAdt ps1 ps2 h.1, remapConeTy_inj hAdt r1 r2 h.2]
    | _ => cases h
  | .meth s1 fn1 => fun t2 h => by
    cases t2 with
    | meth s2 fn2 =>
      simp only [remapConeTy, Ty.meth.injEq] at h
      rw [remapConeTy_inj hAdt s1 s2 h.1, remapConeTy_inj hAdt fn1 fn2 h.2]
    | _ => cases h
  | .forall_ b1 => fun t2 h => by
    cases t2 with
    | forall_ b2 =>
      simp only [remapConeTy, Ty.forall_.injEq] at h
      rw [remapConeTy_inj hAdt b1 b2 h]
    | _ => cases h
  | .forallKey av1 b1 => fun t2 h => by
    cases t2 with
    | forallKey av2 b2 =>
      simp only [remapConeTy, Ty.forallKey.injEq] at h
      rw [h.1, remapConeTy_inj hAdt b1 b2 h.2]
    | _ => cases h
  | .forallRow av1 b1 => fun t2 h => by
    cases t2 with
    | forallRow av2 b2 =>
      simp only [remapConeTy, Ty.forallRow.injEq] at h
      rw [h.1, remapConeTy_inj hAdt b1 b2 h.2]
    | _ => cases h
  | .mu b1 => fun t2 h => by
    cases t2 with
    | mu b2 =>
      simp only [remapConeTy, Ty.mu.injEq] at h
      rw [remapConeTy_inj hAdt b1 b2 h]
    | _ => cases h
  | .tuple ts1 => fun t2 h => by
    cases t2 with
    | tuple ts2 =>
      simp only [remapConeTy, Ty.tuple.injEq] at h
      rw [remapConeTyList_inj hAdt ts1 ts2 h]
    | _ => cases h
  | .record fs1 => fun t2 h => by
    cases t2 with
    | record fs2 =>
      simp only [remapConeTy, Ty.record.injEq] at h
      rw [remapConeTyFields_inj hAdt fs1 fs2 h]
    | _ => cases h
  | .openRec s1 => fun t2 h => by
    cases t2 with
    | openRec s2 =>
      simp only [remapConeTy, Ty.openRec.injEq] at h
      rw [remapConeSchema_inj hAdt s1 s2 h]
    | _ => cases h
  | .table s1 => fun t2 h => by
    cases t2 with
    | table s2 =>
      simp only [remapConeTy, Ty.table.injEq] at h
      rw [remapConeSchema_inj hAdt s1 s2 h]
    | _ => cases h
  | .row s1 => fun t2 h => by
    cases t2 with
    | row s2 =>
      simp only [remapConeTy, Ty.row.injEq] at h
      rw [remapConeSchema_inj hAdt s1 s2 h]
    | _ => cases h
  | .ref x1 => fun t2 h => by
    cases t2 with
    | ref x2 =>
      simp only [remapConeTy, Ty.ref.injEq] at h
      rw [remapConeTy_inj hAdt x1 x2 h]
    | _ => cases h
  | .rawArray x1 => fun t2 h => by
    cases t2 with
    | rawArray x2 =>
      simp only [remapConeTy, Ty.rawArray.injEq] at h
      rw [remapConeTy_inj hAdt x1 x2 h]
    | _ => cases h
  | .data a1 args1 => fun t2 h => by
    cases t2 with
    | data a2 args2 =>
      simp only [remapConeTy, Ty.data.injEq] at h
      rw [hAdt a1 a2 h.1, remapConeTyVars_inj hAdt args1 args2 h.2]
    | _ => cases h
  | .refine r1 args1 vas1 u1 => fun t2 h => by
    cases t2 with
    | refine r2 args2 vas2 u2 =>
      simp only [remapConeTy, Ty.refine.injEq] at h
      rw [h.1, remapConeTyVars_inj hAdt args1 args2 h.2.1, h.2.2.1, remapConeTy_inj hAdt u1 u2 h.2.2.2]
    | _ => cases h
  | .union a1 b1 => fun t2 h => by
    cases t2 with
    | union a2 b2 =>
      simp only [remapConeTy, Ty.union.injEq] at h
      rw [remapConeTy_inj hAdt a1 a2 h.1, remapConeTy_inj hAdt b1 b2 h.2]
    | _ => cases h

theorem remapConeRowTail_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (tl1 : RowTail), ∀ tl2, remapConeRowTail cone tl1 = remapConeRowTail cone tl2 → tl1 = tl2
  | .closed => fun tl2 h => by cases tl2 <;> first | rfl | cases h
  | .rvar i1 => fun tl2 h => by
    cases tl2 with
    | rvar i2 => simp [remapConeRowTail] at h; rw [h]
    | _ => cases h
  | .slush t1 => fun tl2 h => by
    cases tl2 with
    | slush t2 =>
      simp only [remapConeRowTail, RowTail.slush.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h]
    | _ => cases h

theorem remapConeSchema_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (s1 : Schema), ∀ s2, remapConeSchema cone s1 = remapConeSchema cone s2 → s1 = s2
  | .mk es1 tl1 ord1 => fun s2 h => by
    cases s2 with
    | mk es2 tl2 ord2 =>
      simp only [remapConeSchema, Schema.mk.injEq] at h
      rw [remapConeKeyFields_inj hAdt es1 es2 h.1, remapConeRowTail_inj hAdt tl1 tl2 h.2.1, h.2.2]

theorem remapConeKeyFields_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (es1 : List (ColKey × Ty)), ∀ es2,
      remapConeKeyFields cone es1 = remapConeKeyFields cone es2 → es1 = es2
  | [] => fun es2 h => by cases es2 <;> first | rfl | cases h
  | (k1, t1) :: r1 => fun es2 h => by
    cases es2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p2 with ⟨k2, t2⟩
      simp only [remapConeKeyFields, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeTy_inj hAdt t1 t2 h.1.2, remapConeKeyFields_inj hAdt r1 r2 h.2]

theorem remapConeTyList_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (ts1 : List Ty), ∀ ts2, remapConeTyList cone ts1 = remapConeTyList cone ts2 → ts1 = ts2
  | [] => fun ts2 h => by cases ts2 <;> first | rfl | cases h
  | t1 :: r1 => fun ts2 h => by
    cases ts2 with
    | nil => cases h
    | cons t2 r2 =>
      simp only [remapConeTyList, List.cons.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeTyList_inj hAdt r1 r2 h.2]

theorem remapConeTyFields_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (fs1 : List (PString × Ty)), ∀ fs2,
      remapConeTyFields cone fs1 = remapConeTyFields cone fs2 → fs1 = fs2
  | [] => fun fs2 h => by cases fs2 <;> first | rfl | cases h
  | (k1, t1) :: r1 => fun fs2 h => by
    cases fs2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p2 with ⟨k2, t2⟩
      simp only [remapConeTyFields, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeTy_inj hAdt t1 t2 h.1.2, remapConeTyFields_inj hAdt r1 r2 h.2]

theorem remapConeTyVars_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (vs1 : List (Variance × Ty)), ∀ vs2,
      remapConeTyVars cone vs1 = remapConeTyVars cone vs2 → vs1 = vs2
  | [] => fun vs2 h => by cases vs2 <;> first | rfl | cases h
  | (v1, t1) :: r1 => fun vs2 h => by
    cases vs2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p2 with ⟨v2, t2⟩
      simp only [remapConeTyVars, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeTy_inj hAdt t1 t2 h.1.2, remapConeTyVars_inj hAdt r1 r2 h.2]
end

private theorem remapConePolyArgs_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (as1 : List PolyArg), ∀ as2,
      remapConePolyArgs cone as1 = remapConePolyArgs cone as2 → as1 = as2
  | [] => fun as2 h => by cases as2 <;> first | rfl | cases h
  | a1 :: r1 => fun as2 h => by
    cases as2 with
    | nil => cases h
    | cons a2 r2 =>
      simp only [remapConePolyArgs, List.cons.injEq] at h
      have ha : a1 = a2 := by
        cases a1 <;> cases a2 <;> try cases h.1
        · rename_i t1 t2; simp [remapConePolyArg] at h; exact congrArg PolyArg.ty (remapConeTy_inj hAdt t1 t2 h.1)
        · rfl
        · rename_i s1 s2; simp [remapConePolyArg] at h; exact congrArg PolyArg.row (remapConeSchema_inj hAdt s1 s2 h.1)
      rw [ha, remapConePolyArgs_inj hAdt r1 r2 h.2]

private theorem remapConeFieldInsts_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (is1 : List FieldPolyInst), ∀ is2,
      remapConeFieldInsts cone is1 = remapConeFieldInsts cone is2 → is1 = is2
  | [] => fun is2 h => by cases is2 <;> first | rfl | cases h
  | (k1, pas1, ps1) :: r1 => fun is2 h => by
    cases is2 with
    | nil => cases h
    | cons q2 r2 =>
      rcases q2 with ⟨k2, pas2, ps2⟩
      simp only [remapConeFieldInsts, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConePolyArgs_inj hAdt pas1 pas2 h.1.2.1,
        remapConeTyList_inj hAdt ps1 ps2 h.1.2.2, remapConeFieldInsts_inj hAdt r1 r2 h.2]

private theorem remapConeRecSigs_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (ss1 : List RecSig), ∀ ss2,
      remapConeRecSigs cone ss1 = remapConeRecSigs cone ss2 → ss1 = ss2
  | [] => fun ss2 h => by cases ss2 <;> first | rfl | cases h
  | (pbs1, ps1, rt1) :: r1 => fun ss2 h => by
    cases ss2 with
    | nil => cases h
    | cons q2 r2 =>
      rcases q2 with ⟨pbs2, ps2, rt2⟩
      simp only [remapConeRecSigs, remapConeRecSig, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeTyList_inj hAdt ps1 ps2 h.1.2.1,
        remapConeTy_inj hAdt rt1 rt2 h.1.2.2, remapConeRecSigs_inj hAdt r1 r2 h.2]

private theorem remapConeGroundTag_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (g1 g2 : GroundTag), remapConeGroundTag cone g1 = remapConeGroundTag cone g2 → g1 = g2
  | .num, g2, h => by cases g2 <;> first | rfl | cases h
  | .str, g2, h => by cases g2 <;> first | rfl | cases h
  | .bool, g2, h => by cases g2 <;> first | rfl | cases h
  | .nothing, g2, h => by cases g2 <;> first | rfl | cases h
  | .adt0 a1, g2, h => by
    cases g2 with
    | adt0 a2 => simp [remapConeGroundTag] at h; exact congrArg GroundTag.adt0 (hAdt a1 a2 h)
    | _ => cases h

mutual
theorem remapConeExpr_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (e1 : Expr), ∀ e2, remapConeExpr cone e1 = remapConeExpr cone e2 → e1 = e2
  | .bvar i1 => fun e2 h => by cases e2 with | bvar i2 => simp [remapConeExpr] at h; rw [h] | _ => cases h
  | .gvar i1 => fun e2 h => by cases e2 with | gvar i2 => simp [remapConeExpr] at h; rw [hDef i1 i2 h] | _ => cases h
  | .lit l1 => fun e2 h => by cases e2 with | lit l2 => simp [remapConeExpr] at h; rw [h] | _ => cases h
  | .lam ps1 b1 => fun e2 h => by
    cases e2 with
    | lam ps2 b2 =>
      simp only [remapConeExpr, Expr.lam.injEq] at h
      rw [remapConeTyList_inj hAdt ps1 ps2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .recLam s1 bs1 i1 p1 => fun e2 h => by
    cases e2 with
    | recLam s2 bs2 i2 p2 =>
      simp only [remapConeExpr, Expr.recLam.injEq] at h
      rw [remapConeRecSigs_inj hAdt s1 s2 h.1, remapConeExprList_inj hAdt hDef bs1 bs2 h.2.1,
        h.2.2.1, remapConePolyArgs_inj hAdt p1 p2 h.2.2.2]
    | _ => cases h
  | .letrec s1 bs1 b1 => fun e2 h => by
    cases e2 with
    | letrec s2 bs2 b2 =>
      simp only [remapConeExpr, Expr.letrec.injEq] at h
      rw [remapConeRecSigs_inj hAdt s1 s2 h.1, remapConeExprList_inj hAdt hDef bs1 bs2 h.2.1,
        remapConeExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .methVal st1 b1 => fun e2 h => by
    cases e2 with
    | methVal st2 b2 =>
      simp only [remapConeExpr, Expr.methVal.injEq] at h
      rw [remapConeTy_inj hAdt st1 st2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tyLam b1 => fun e2 h => by
    cases e2 with | tyLam b2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef b1 b2 h] | _ => cases h
  | .tyApp x1 t1 => fun e2 h => by
    cases e2 with
    | tyApp x2 t2 =>
      simp only [remapConeExpr, Expr.tyApp.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeTy_inj hAdt t1 t2 h.2]
    | _ => cases h
  | .keyLam av1 b1 => fun e2 h => by
    cases e2 with
    | keyLam av2 b2 =>
      simp only [remapConeExpr, Expr.keyLam.injEq] at h
      rw [h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .keyApp x1 k1 => fun e2 h => by
    cases e2 with
    | keyApp x2 k2 =>
      simp only [remapConeExpr, Expr.keyApp.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .rowLam av1 b1 => fun e2 h => by
    cases e2 with
    | rowLam av2 b2 =>
      simp only [remapConeExpr, Expr.rowLam.injEq] at h
      rw [h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowApp x1 s1 => fun e2 h => by
    cases e2 with
    | rowApp x2 s2 =>
      simp only [remapConeExpr, Expr.rowApp.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeSchema_inj hAdt s1 s2 h.2]
    | _ => cases h
  | .fold t1 x1 => fun e2 h => by
    cases e2 with
    | fold t2 x2 =>
      simp only [remapConeExpr, Expr.fold.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeExpr_inj hAdt hDef x1 x2 h.2]
    | _ => cases h
  | .unfold x1 => fun e2 h => by
    cases e2 with | unfold x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tuple al1 es1 => fun e2 h => by
    cases e2 with
    | tuple al2 es2 =>
      simp only [remapConeExpr, Expr.tuple.injEq] at h
      rw [h.1, remapConeExprList_inj hAdt hDef es1 es2 h.2]
    | _ => cases h
  | .tupleGet x1 i1 => fun e2 h => by
    cases e2 with
    | tupleGet x2 i2 =>
      simp only [remapConeExpr, Expr.tupleGet.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .record al1 fs1 => fun e2 h => by
    cases e2 with
    | record al2 fs2 =>
      simp only [remapConeExpr, Expr.record.injEq] at h
      rw [h.1, remapConeExprFields_inj hAdt hDef fs1 fs2 h.2]
    | _ => cases h
  | .recExtend b1 u1 => fun e2 h => by
    cases e2 with
    | recExtend b2 u2 =>
      simp only [remapConeExpr, Expr.recExtend.injEq] at h
      rw [remapConeExpr_inj hAdt hDef b1 b2 h.1, remapConeExprFields_inj hAdt hDef u1 u2 h.2]
    | _ => cases h
  | .instFields x1 is1 => fun e2 h => by
    cases e2 with
    | instFields x2 is2 =>
      simp only [remapConeExpr, Expr.instFields.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeFieldInsts_inj hAdt is1 is2 h.2]
    | _ => cases h
  | .getField x1 k1 => fun e2 h => by
    cases e2 with
    | getField x2 k2 =>
      simp only [remapConeExpr, Expr.getField.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .getFieldDirect x1 k1 => fun e2 h => by
    cases e2 with
    | getFieldDirect x2 k2 =>
      simp only [remapConeExpr, Expr.getFieldDirect.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .rowLit al1 fs1 => fun e2 h => by
    cases e2 with
    | rowLit al2 fs2 =>
      simp only [remapConeExpr, Expr.rowLit.injEq] at h
      rw [h.1, remapConeExprFields_inj hAdt hDef fs1 fs2 h.2]
    | _ => cases h
  | .rowLit1 a1 b1 => fun e2 h => by
    cases e2 with
    | rowLit1 a2 b2 =>
      simp only [remapConeExpr, Expr.rowLit1.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowGet a1 b1 => fun e2 h => by
    cases e2 with
    | rowGet a2 b2 =>
      simp only [remapConeExpr, Expr.rowGet.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowHas a1 b1 => fun e2 h => by
    cases e2 with
    | rowHas a2 b2 =>
      simp only [remapConeExpr, Expr.rowHas.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowColCount x1 => fun e2 h => by
    cases e2 with | rowColCount x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .rowColNameN a1 b1 => fun e2 h => by
    cases e2 with
    | rowColNameN a2 b2 =>
      simp only [remapConeExpr, Expr.rowColNameN.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableLit al1 cs1 ts1 rs1 => fun e2 h => by
    cases e2 with
    | tableLit al2 cs2 ts2 rs2 =>
      simp only [remapConeExpr, Expr.tableLit.injEq] at h
      rw [h.1, h.2.1, remapConeTyList_inj hAdt ts1 ts2 h.2.2.1, remapConeExprRows_inj hAdt hDef rs1 rs2 h.2.2.2]
    | _ => cases h
  | .tableEmpty1 x1 t1 => fun e2 h => by
    cases e2 with
    | tableEmpty1 x2 t2 =>
      simp only [remapConeExpr, Expr.tableEmpty1.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeTy_inj hAdt t1 t2 h.2]
    | _ => cases h
  | .tableEmptyFromRow x1 => fun e2 h => by
    cases e2 with | tableEmptyFromRow x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableLen x1 => fun e2 h => by
    cases e2 with | tableLen x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableColCount x1 => fun e2 h => by
    cases e2 with | tableColCount x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableColNameN a1 b1 => fun e2 h => by
    cases e2 with
    | tableColNameN a2 b2 =>
      simp only [remapConeExpr, Expr.tableColNameN.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableRowN a1 b1 => fun e2 h => by
    cases e2 with
    | tableRowN a2 b2 =>
      simp only [remapConeExpr, Expr.tableRowN.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableCell a1 b1 c1 => fun e2 h => by
    cases e2 with
    | tableCell a2 b2 c2 =>
      simp only [remapConeExpr, Expr.tableCell.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableCellIndex a1 b1 c1 => fun e2 h => by
    cases e2 with
    | tableCellIndex a2 b2 c2 =>
      simp only [remapConeExpr, Expr.tableCellIndex.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableRow t1 as1 => fun e2 h => by
    cases e2 with
    | tableRow t2 as2 =>
      simp only [remapConeExpr, Expr.tableRow.injEq] at h
      rw [remapConeExpr_inj hAdt hDef t1 t2 h.1, remapConeExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .tableEmpty x1 => fun e2 h => by
    cases e2 with | tableEmpty x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableAddRow a1 b1 => fun e2 h => by
    cases e2 with
    | tableAddRow a2 b2 =>
      simp only [remapConeExpr, Expr.tableAddRow.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableStack a1 b1 => fun e2 h => by
    cases e2 with
    | tableStack a2 b2 =>
      simp only [remapConeExpr, Expr.tableStack.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableHConcat a1 b1 => fun e2 h => by
    cases e2 with
    | tableHConcat a2 b2 =>
      simp only [remapConeExpr, Expr.tableHConcat.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableReplaceCol a1 b1 c1 => fun e2 h => by
    cases e2 with
    | tableReplaceCol a2 b2 c2 =>
      simp only [remapConeExpr, Expr.tableReplaceCol.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableDrop a1 b1 => fun e2 h => by
    cases e2 with
    | tableDrop a2 b2 =>
      simp only [remapConeExpr, Expr.tableDrop.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableRename a1 b1 c1 => fun e2 h => by
    cases e2 with
    | tableRename a2 b2 c2 =>
      simp only [remapConeExpr, Expr.tableRename.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableSelect t1 cs1 => fun e2 h => by
    cases e2 with
    | tableSelect t2 cs2 =>
      simp only [remapConeExpr, Expr.tableSelect.injEq] at h
      rw [remapConeExpr_inj hAdt hDef t1 t2 h.1, remapConeExprList_inj hAdt hDef cs1 cs2 h.2]
    | _ => cases h
  | .refVal l1 => fun e2 h => by cases e2 with | refVal l2 => simp [remapConeExpr] at h; rw [h] | _ => cases h
  | .allocRef t1 x1 => fun e2 h => by
    cases e2 with
    | allocRef t2 x2 =>
      simp only [remapConeExpr, Expr.allocRef.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeExpr_inj hAdt hDef x1 x2 h.2]
    | _ => cases h
  | .allocUninit t1 => fun e2 h => by
    cases e2 with
    | allocUninit t2 => simp [remapConeExpr] at h; rw [remapConeTy_inj hAdt t1 t2 h]
    | _ => cases h
  | .deref x1 => fun e2 h => by
    cases e2 with | deref x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .setRef a1 b1 => fun e2 h => by
    cases e2 with
    | setRef a2 b2 =>
      simp only [remapConeExpr, Expr.setRef.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .arrVal l1 => fun e2 h => by cases e2 with | arrVal l2 => simp [remapConeExpr] at h; rw [h] | _ => cases h
  | .rawArrayLit t1 es1 => fun e2 h => by
    cases e2 with
    | rawArrayLit t2 es2 =>
      simp only [remapConeExpr, Expr.rawArrayLit.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeExprList_inj hAdt hDef es1 es2 h.2]
    | _ => cases h
  | .rawArrayOf t1 a1 b1 => fun e2 h => by
    cases e2 with
    | rawArrayOf t2 a2 b2 =>
      simp only [remapConeExpr, Expr.rawArrayOf.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeExpr_inj hAdt hDef a1 a2 h.2.1,
        remapConeExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .rawArrayGet a1 b1 => fun e2 h => by
    cases e2 with
    | rawArrayGet a2 b2 =>
      simp only [remapConeExpr, Expr.rawArrayGet.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rawArraySet a1 b1 c1 => fun e2 h => by
    cases e2 with
    | rawArraySet a2 b2 c2 =>
      simp only [remapConeExpr, Expr.rawArraySet.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .rawArrayLen x1 => fun e2 h => by
    cases e2 with | rawArrayLen x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .adtCtor a1 v1 ts1 al1 es1 => fun e2 h => by
    cases e2 with
    | adtCtor a2 v2 ts2 al2 es2 =>
      simp only [remapConeExpr, Expr.adtCtor.injEq] at h
      rw [hAdt a1 a2 h.1, h.2.1, remapConeTyList_inj hAdt ts1 ts2 h.2.2.1,
        h.2.2.2.1, remapConeExprList_inj hAdt hDef es1 es2 h.2.2.2.2]
    | _ => cases h
  | .cases_ a1 ts1 rt1 s1 bs1 eb1 => fun e2 h => by
    cases e2 with
    | cases_ a2 ts2 rt2 s2 bs2 eb2 =>
      simp only [remapConeExpr, Expr.cases_.injEq] at h
      rw [hAdt a1 a2 h.1, remapConeTyList_inj hAdt ts1 ts2 h.2.1, remapConeTy_inj hAdt rt1 rt2 h.2.2.1,
        remapConeExpr_inj hAdt hDef s1 s2 h.2.2.2.1,
        remapConeExprBranches_inj hAdt hDef bs1 bs2 h.2.2.2.2.1,
        remapConeExprOpt_inj hAdt hDef eb1 eb2 h.2.2.2.2.2]
    | _ => cases h
  | .isAdt a1 x1 => fun e2 h => by
    cases e2 with
    | isAdt a2 x2 =>
      simp only [remapConeExpr, Expr.isAdt.injEq] at h
      rw [hAdt a1 a2 h.1, remapConeExpr_inj hAdt hDef x1 x2 h.2]
    | _ => cases h
  | .isVariant a1 v1 x1 => fun e2 h => by
    cases e2 with
    | isVariant a2 v2 x2 =>
      simp only [remapConeExpr, Expr.isVariant.injEq] at h
      rw [hAdt a1 a2 h.1, h.2.1, remapConeExpr_inj hAdt hDef x1 x2 h.2.2]
    | _ => cases h
  | .asTag g1 a1 b1 => fun e2 h => by
    cases e2 with
    | asTag g2 a2 b2 =>
      simp only [remapConeExpr, Expr.asTag.injEq] at h
      rw [remapConeGroundTag_inj hAdt g1 g2 h.1,
        remapConeExpr_inj hAdt hDef a1 a2 h.2.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .app f1 as1 => fun e2 h => by
    cases e2 with
    | app f2 as2 =>
      simp only [remapConeExpr, Expr.app.injEq] at h
      rw [remapConeExpr_inj hAdt hDef f1 f2 h.1, remapConeExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .primApp p1 as1 => fun e2 h => by
    cases e2 with
    | primApp p2 as2 =>
      simp only [remapConeExpr, Expr.primApp.injEq] at h
      rw [h.1, remapConeExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .eqStep s1 r1 m1 as1 => fun e2 h => by
    cases e2 with
    | eqStep s2 r2 m2 as2 =>
      simp only [remapConeExpr, Expr.eqStep.injEq] at h
      rw [hAdt s1 s2 h.1, hAdt r1 r2 h.2.1, hAdt m1 m2 h.2.2.1,
        remapConeExprList_inj hAdt hDef as1 as2 h.2.2.2]
    | _ => cases h
  | .let_ t1 a1 b1 => fun e2 h => by
    cases e2 with
    | let_ t2 a2 b2 =>
      simp only [remapConeExpr, Expr.let_.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, remapConeExpr_inj hAdt hDef a1 a2 h.2.1,
        remapConeExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .if_ a1 b1 c1 => fun e2 h => by
    cases e2 with
    | if_ a2 b2 c2 =>
      simp only [remapConeExpr, Expr.if_.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .seq a1 b1 => fun e2 h => by
    cases e2 with
    | seq a2 b2 =>
      simp only [remapConeExpr, Expr.seq.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .sub x1 t1 => fun e2 h => by
    cases e2 with
    | sub x2 t2 =>
      simp only [remapConeExpr, Expr.sub.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeTy_inj hAdt t1 t2 h.2]
    | _ => cases h
  | .tryCatch a1 b1 => fun e2 h => by
    cases e2 with
    | tryCatch a2 b2 =>
      simp only [remapConeExpr, Expr.tryCatch.injEq] at h
      rw [remapConeExpr_inj hAdt hDef a1 a2 h.1, remapConeExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .raise x1 => fun e2 h => by
    cases e2 with | raise x2 => simp [remapConeExpr] at h; rw [remapConeExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .refineCast t1 l1 a1 b1 => fun e2 h => by
    cases e2 with
    | refineCast t2 l2 a2 b2 =>
      simp only [remapConeExpr, Expr.refineCast.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, h.2.1,
        remapConeExpr_inj hAdt hDef a1 a2 h.2.2.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.2.2]
    | _ => cases h
  | .refineCheck t1 l1 a1 b1 => fun e2 h => by
    cases e2 with
    | refineCheck t2 l2 a2 b2 =>
      simp only [remapConeExpr, Expr.refineCheck.injEq] at h
      rw [remapConeTy_inj hAdt t1 t2 h.1, h.2.1,
        remapConeExpr_inj hAdt hDef a1 a2 h.2.2.1, remapConeExpr_inj hAdt hDef b1 b2 h.2.2.2]
    | _ => cases h

theorem remapConeExprList_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (es1 : List Expr), ∀ es2, remapConeExprList cone es1 = remapConeExprList cone es2 → es1 = es2
  | [] => fun es2 h => by cases es2 <;> first | rfl | cases h
  | x1 :: r1 => fun es2 h => by
    cases es2 with
    | nil => cases h
    | cons x2 r2 =>
      simp only [remapConeExprList, List.cons.injEq] at h
      rw [remapConeExpr_inj hAdt hDef x1 x2 h.1, remapConeExprList_inj hAdt hDef r1 r2 h.2]

theorem remapConeExprFields_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (fs1 : List (PString × Expr)), ∀ fs2,
      remapConeExprFields cone fs1 = remapConeExprFields cone fs2 → fs1 = fs2
  | [] => fun fs2 h => by cases fs2 <;> first | rfl | cases h
  | (k1, x1) :: r1 => fun fs2 h => by
    cases fs2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p2 with ⟨k2, x2⟩
      simp only [remapConeExprFields, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeExpr_inj hAdt hDef x1 x2 h.1.2, remapConeExprFields_inj hAdt hDef r1 r2 h.2]

theorem remapConeExprRows_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (rs1 : List (List Expr)), ∀ rs2,
      remapConeExprRows cone rs1 = remapConeExprRows cone rs2 → rs1 = rs2
  | [] => fun rs2 h => by cases rs2 <;> first | rfl | cases h
  | r1 :: rs1 => fun rs2 h => by
    cases rs2 with
    | nil => cases h
    | cons r2 rs2 =>
      simp only [remapConeExprRows, List.cons.injEq] at h
      rw [remapConeExprList_inj hAdt hDef r1 r2 h.1, remapConeExprRows_inj hAdt hDef rs1 rs2 h.2]

theorem remapConeExprBranches_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (bs1 : List (Nat × Expr)), ∀ bs2,
      remapConeExprBranches cone bs1 = remapConeExprBranches cone bs2 → bs1 = bs2
  | [] => fun bs2 h => by cases bs2 <;> first | rfl | cases h
  | (vi1, b1) :: r1 => fun bs2 h => by
    cases bs2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p2 with ⟨vi2, b2⟩
      simp only [remapConeExprBranches, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, remapConeExpr_inj hAdt hDef b1 b2 h.1.2, remapConeExprBranches_inj hAdt hDef r1 r2 h.2]

theorem remapConeExprOpt_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (o1 o2 : Option Expr), remapConeExprOpt cone o1 = remapConeExprOpt cone o2 → o1 = o2
  | none, none, _ => rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some e1, some e2, h => by
    simp only [remapConeExprOpt, Option.some.injEq] at h
    exact congrArg some (remapConeExpr_inj hAdt hDef e1 e2 h)
end

mutual
def coneSimRefs (numAdts numDefs : Nat) (cone : ReachableCone) : Expr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => true
  | .gvar idx => decide (idx ≥ numDefs) || coneHasDef cone idx
  | .lam _ body | .methVal _ body | .tyLam body | .keyLam _ body | .rowLam _ body =>
    coneSimRefs numAdts numDefs cone body
  | .recLam _ bodies _ _ => coneSimRefsList numAdts numDefs cone bodies
  | .letrec _ bodies body =>
    coneSimRefsList numAdts numDefs cone bodies && coneSimRefs numAdts numDefs cone body
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    coneSimRefs numAdts numDefs cone x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    coneSimRefsList numAdts numDefs cone es
  | .record _ fs | .rowLit _ fs => coneSimRefsFields numAdts numDefs cone fs
  | .recExtend base updates =>
    coneSimRefs numAdts numDefs cone base && coneSimRefsFields numAdts numDefs cone updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    coneSimRefs numAdts numDefs cone a && coneSimRefs numAdts numDefs cone b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    coneSimRefs numAdts numDefs cone a &&
    coneSimRefs numAdts numDefs cone b &&
    coneSimRefs numAdts numDefs cone c
  | .tableLit _ _ _ rows => coneSimRefsRows numAdts numDefs cone rows
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    coneSimRefs numAdts numDefs cone tbl && coneSimRefsList numAdts numDefs cone args
  | .cases_ adtId _ _ scrut brs elseBr =>
    (decide (adtId ≥ numAdts) || coneHasAdt cone adtId) &&
    coneSimRefs numAdts numDefs cone scrut &&
    coneSimRefsBranches numAdts numDefs cone brs &&
    coneSimRefsOpt numAdts numDefs cone elseBr

def coneSimRefsList (numAdts numDefs : Nat) (cone : ReachableCone) : List Expr → Bool
  | [] => true
  | x :: xs => coneSimRefs numAdts numDefs cone x && coneSimRefsList numAdts numDefs cone xs

def coneSimRefsFields (numAdts numDefs : Nat) (cone : ReachableCone) : List (PString × Expr) → Bool
  | [] => true
  | (_, x) :: xs => coneSimRefs numAdts numDefs cone x && coneSimRefsFields numAdts numDefs cone xs

def coneSimRefsRows (numAdts numDefs : Nat) (cone : ReachableCone) : List (List Expr) → Bool
  | [] => true
  | r :: rs => coneSimRefsList numAdts numDefs cone r && coneSimRefsRows numAdts numDefs cone rs

def coneSimRefsBranches (numAdts numDefs : Nat) (cone : ReachableCone) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => coneSimRefs numAdts numDefs cone b && coneSimRefsBranches numAdts numDefs cone bs

def coneSimRefsOpt (numAdts numDefs : Nat) (cone : ReachableCone) : Option Expr → Bool
  | none => true
  | some e => coneSimRefs numAdts numDefs cone e
end

mutual
theorem coneExprRefsIn_implies_coneSimRefs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (e : Expr),
      coneExprRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) e = true →
      coneSimRefs nA nD cone e = true
  | .bvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .gvar _, h => h
  | .lam _ b, h | .methVal _ b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneSimRefs nA nD cone b h.2
  | .tyLam x, h | .keyLam _ x, h | .rowLam _ x, h | .unfold x, h
  | .getField x _, h | .getFieldDirect x _, h | .rowColCount x, h
  | .tableEmptyFromRow x, h | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .deref x, h | .rawArrayLen x, h | .raise x, h | .tupleGet x _, h | .keyApp x _, h =>
    coneExprRefsIn_implies_coneSimRefs nA nD cone x h
  | .instFields x _, h | .tyApp x _, h | .fold _ x, h | .sub x _, h
  | .tableEmpty1 x _, h | .allocRef _ x, h | .rowApp x _, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneSimRefs nA nD cone x h.1
  | .isAdt _ x, h | .isVariant _ _ x, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneSimRefs nA nD cone x h.2
  | .recLam _ bodies _ _, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprListRefsIn_implies_coneSimRefsList nA nD cone bodies h.1.2
  | .letrec _ bodies body, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprListRefsIn_implies_coneSimRefsList nA nD cone bodies h.1.2,
      coneExprRefsIn_implies_coneSimRefs nA nD cone body h.2]
  | .tuple _ es, h | .primApp _ es, h =>
    coneExprListRefsIn_implies_coneSimRefsList nA nD cone es h
  | .rawArrayLit _ es, h | .adtCtor _ _ _ _ es, h | .eqStep _ _ _ es, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprListRefsIn_implies_coneSimRefsList nA nD cone es h.2
  | .record _ fs, h | .rowLit _ fs, h =>
    coneExprFieldsRefsIn_implies_coneSimRefsFields nA nD cone fs h
  | .recExtend base updates, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprRefsIn_implies_coneSimRefs nA nD cone base h.1,
      coneExprFieldsRefsIn_implies_coneSimRefsFields nA nD cone updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .setRef a b, h | .rawArrayGet a b, h | .seq a b, h | .tryCatch a b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprRefsIn_implies_coneSimRefs nA nD cone a h.1,
      coneExprRefsIn_implies_coneSimRefs nA nD cone b h.2]
  | .rawArrayOf _ a b, h | .asTag _ a b, h | .let_ _ a b, h | .refineCast _ _ a b, h | .refineCheck _ _ a b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprRefsIn_implies_coneSimRefs nA nD cone a h.1.2,
      coneExprRefsIn_implies_coneSimRefs nA nD cone b h.2]
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprRefsIn_implies_coneSimRefs nA nD cone a h.1.1,
      coneExprRefsIn_implies_coneSimRefs nA nD cone b h.1.2,
      coneExprRefsIn_implies_coneSimRefs nA nD cone c h.2]
  | .tableLit _ _ _ rows, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRowsRefsIn_implies_coneSimRefsRows nA nD cone rows h.2
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, coneExprRefsIn_implies_coneSimRefs nA nD cone tbl h.1,
      coneExprListRefsIn_implies_coneSimRefsList nA nD cone args h.2]
  | .cases_ adtId _ _ scrut brs elseBr, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefs, h.1.1.1.1.1,
      coneExprRefsIn_implies_coneSimRefs nA nD cone scrut h.1.1.2,
      coneExprBranchesRefsIn_implies_coneSimRefsBranches nA nD cone brs h.1.2,
      coneExprOptRefsIn_implies_coneSimRefsOpt nA nD cone elseBr h.2]

theorem coneExprListRefsIn_implies_coneSimRefsList (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List Expr),
      coneExprListRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) es = true →
      coneSimRefsList nA nD cone es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [coneExprListRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefsList, coneExprRefsIn_implies_coneSimRefs nA nD cone x h.1,
      coneExprListRefsIn_implies_coneSimRefsList nA nD cone xs h.2]

theorem coneExprFieldsRefsIn_implies_coneSimRefsFields (nA nD : Nat) (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)),
      coneExprFieldsRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) fs = true →
      coneSimRefsFields nA nD cone fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [coneExprFieldsRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefsFields, coneExprRefsIn_implies_coneSimRefs nA nD cone x h.1,
      coneExprFieldsRefsIn_implies_coneSimRefsFields nA nD cone xs h.2]

theorem coneExprRowsRefsIn_implies_coneSimRefsRows (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs : List (List Expr)),
      coneExprRowsRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) rs = true →
      coneSimRefsRows nA nD cone rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [coneExprRowsRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefsRows, coneExprListRefsIn_implies_coneSimRefsList nA nD cone r h.1,
      coneExprRowsRefsIn_implies_coneSimRefsRows nA nD cone rs h.2]

theorem coneExprBranchesRefsIn_implies_coneSimRefsBranches (nA nD : Nat) (cone : ReachableCone) :
    ∀ (bs : List (Nat × Expr)),
      coneExprBranchesRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) bs = true →
      coneSimRefsBranches nA nD cone bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [coneExprBranchesRefsIn, Bool.and_eq_true] at h
    simp [coneSimRefsBranches, coneExprRefsIn_implies_coneSimRefs nA nD cone b h.1,
      coneExprBranchesRefsIn_implies_coneSimRefsBranches nA nD cone bs h.2]

theorem coneExprOptRefsIn_implies_coneSimRefsOpt (nA nD : Nat) (cone : ReachableCone) :
    ∀ (opt : Option Expr),
      coneExprOptRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) opt = true →
      coneSimRefsOpt nA nD cone opt = true
  | none, _ => rfl
  | some e, h => coneExprRefsIn_implies_coneSimRefs nA nD cone e h
end

theorem coneSimRefsList_iff_forall (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List Expr),
      coneSimRefsList nA nD cone es = true ↔ ∀ e ∈ es, coneSimRefs nA nD cone e = true
  | [] => ⟨fun _ _ hm => (nomatch hm), fun _ => rfl⟩
  | x :: xs => by
    simp only [coneSimRefsList, Bool.and_eq_true, coneSimRefsList_iff_forall nA nD cone xs, List.mem_cons]
    exact ⟨fun ⟨hx, hxs⟩ e hm => hm.elim (fun h => h ▸ hx) (hxs e),
      fun hall => ⟨hall x (Or.inl rfl), fun e hm => hall e (Or.inr hm)⟩⟩

theorem coneSimRefsList_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List Expr}
    (hx : coneSimRefsList nA nD cone xs = true)
    (hy : coneSimRefsList nA nD cone ys = true) :
    coneSimRefsList nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [coneSimRefsList, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem coneSimRefsFields_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List (PString × Expr)}
    (hx : coneSimRefsFields nA nD cone xs = true)
    (hy : coneSimRefsFields nA nD cone ys = true) :
    coneSimRefsFields nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons p _ ih =>
    rcases p with ⟨_, _⟩
    simp only [coneSimRefsFields, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem coneSimRefsRows_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List (List Expr)}
    (hx : coneSimRefsRows nA nD cone xs = true)
    (hy : coneSimRefsRows nA nD cone ys = true) :
    coneSimRefsRows nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [coneSimRefsRows, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem branchArity_coneVcAdts {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {adtId : Nat}
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true)
    (varIdx : Nat) :
    branchArity (coneVcAdts cone) (coneRemapAdt cone adtId) varIdx =
      branchArity allAdts adtId varIdx := by
  by_cases hIn : coneHasAdt cone adtId = true
  · obtain ⟨adt, hadt, hvcAdt⟩ := hCone.adt_in adtId hIn
    unfold branchArity
    rw [hadt, hvcAdt]
    dsimp only [Option.bind, remapConeAdtDecl]
    rw [List.getElem?_map]
    cases adt.variants[varIdx]? with
    | none => rfl
    | some vd =>
      dsimp only [Option.map, remapConeVariantDecl]
      exact remapConeTyFields_length cone vd.fields
  · have hOut : coneHasAdt cone adtId = false := Bool.eq_false_iff.mpr hIn
    rw [hOut, Bool.or_false, decide_eq_true_eq] at hAdt
    unfold branchArity
    rw [hCone.adt_out adtId hOut, List.getElem?_eq_none hAdt]

mutual
theorem coneSimRefs_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : Expr), coneSimRefs nA nD cone (rename Δ ρ e) = coneSimRefs nA nD cone e
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit _ => rfl
  | ρ, .lam ps body => coneSimRefs_rename nA nD cone Δ (liftRen ps.length ρ) body
  | ρ, .methVal _ body => coneSimRefs_rename nA nD cone Δ (liftRen 1 ρ) body
  | ρ, .tyLam b | ρ, .keyLam _ b | ρ, .rowLam _ b => coneSimRefs_rename nA nD cone Δ ρ b
  | ρ, .recLam sig bodies _ _ => coneSimRefsBodies_rename nA nD cone Δ sig sig.length ρ bodies
  | ρ, .letrec sig bodies body => by
    simp [rename, coneSimRefs, coneSimRefsBodies_rename nA nD cone Δ sig sig.length ρ bodies,
      coneSimRefs_rename nA nD cone Δ (liftRen sig.length ρ) body]
  | ρ, .tyApp x _ | ρ, .keyApp x _ | ρ, .rowApp x _ | ρ, .fold _ x | ρ, .unfold x
  | ρ, .tupleGet x _ | ρ, .instFields x _ | ρ, .getField x _ | ρ, .getFieldDirect x _
  | ρ, .rowColCount x | ρ, .tableEmpty1 x _ | ρ, .tableEmptyFromRow x
  | ρ, .tableLen x | ρ, .tableColCount x | ρ, .tableEmpty x
  | ρ, .allocRef _ x | ρ, .deref x | ρ, .rawArrayLen x
  | ρ, .isAdt _ x | ρ, .isVariant _ _ x | ρ, .sub x _ | ρ, .raise x =>
    coneSimRefs_rename nA nD cone Δ ρ x
  | ρ, .tuple _ es | ρ, .rawArrayLit _ es | ρ, .adtCtor _ _ _ _ es
  | ρ, .primApp _ es | ρ, .eqStep _ _ _ es => coneSimRefsList_rename nA nD cone Δ ρ es
  | ρ, .record _ fs | ρ, .rowLit _ fs => coneSimRefsFields_rename nA nD cone Δ ρ fs
  | ρ, .recExtend base updates => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ base,
      coneSimRefsFields_rename nA nD cone Δ ρ updates]
  | ρ, .rowLit1 a b | ρ, .rowGet a b | ρ, .rowHas a b | ρ, .rowColNameN a b
  | ρ, .tableColNameN a b | ρ, .tableRowN a b | ρ, .tableAddRow a b
  | ρ, .tableStack a b | ρ, .tableHConcat a b
  | ρ, .tableDrop a b | ρ, .setRef a b | ρ, .rawArrayOf _ a b | ρ, .rawArrayGet a b
  | ρ, .asTag _ a b | ρ, .seq a b | ρ, .tryCatch a b | ρ, .refineCheck _ _ a b => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ a,
      coneSimRefs_rename nA nD cone Δ ρ b]
  | ρ, .let_ _ a b | ρ, .refineCast _ _ a b => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ a,
      coneSimRefs_rename nA nD cone Δ (liftRen 1 ρ) b]
  | ρ, .tableCell a b c | ρ, .tableCellIndex a b c | ρ, .tableReplaceCol a b c
  | ρ, .tableRename a b c | ρ, .rawArraySet a b c | ρ, .if_ a b c => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ a,
      coneSimRefs_rename nA nD cone Δ ρ b, coneSimRefs_rename nA nD cone Δ ρ c]
  | ρ, .tableLit _ _ _ rows => coneSimRefsRows_rename nA nD cone Δ ρ rows
  | ρ, .tableRow tbl args | ρ, .tableSelect tbl args | ρ, .app tbl args => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ tbl,
      coneSimRefsList_rename nA nD cone Δ ρ args]
  | ρ, .cases_ adtId _ _ scrut brs elseBr => by
    simp [rename, coneSimRefs, coneSimRefs_rename nA nD cone Δ ρ scrut,
      coneSimRefsBranches_rename nA nD cone Δ adtId ρ brs,
      coneSimRefsOpt_rename nA nD cone Δ ρ elseBr]

theorem coneSimRefsList_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List Expr), coneSimRefsList nA nD cone (renameExprs Δ ρ es) = coneSimRefsList nA nD cone es
  | [] => rfl
  | x :: xs => by
    simp [renameExprs, coneSimRefsList, coneSimRefs_rename nA nD cone Δ ρ x,
      coneSimRefsList_rename nA nD cone Δ ρ xs]

theorem coneSimRefsFields_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields nA nD cone (renameFields Δ ρ fs) = coneSimRefsFields nA nD cone fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [renameFields, coneSimRefsFields, coneSimRefs_rename nA nD cone Δ ρ x,
      coneSimRefsFields_rename nA nD cone Δ ρ xs]

theorem coneSimRefsRows_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows nA nD cone (renameRows Δ ρ rs) = coneSimRefsRows nA nD cone rs
  | [] => rfl
  | r :: rs => by
    simp [renameRows, coneSimRefsRows, coneSimRefsList_rename nA nD cone Δ ρ r,
      coneSimRefsRows_rename nA nD cone Δ ρ rs]

theorem coneSimRefsBranches_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches nA nD cone (renameBranches Δ adtId ρ bs) = coneSimRefsBranches nA nD cone bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [renameBranches, coneSimRefsBranches,
      coneSimRefs_rename nA nD cone Δ (liftRen (branchArity Δ adtId vi) ρ) b,
      coneSimRefsBranches_rename nA nD cone Δ adtId ρ bs]

theorem coneSimRefsOpt_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (opt : Option Expr), coneSimRefsOpt nA nD cone (renameOpt Δ ρ opt) = coneSimRefsOpt nA nD cone opt
  | none => rfl
  | some e => coneSimRefs_rename nA nD cone Δ ρ e

theorem coneSimRefsBodies_rename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) :
    ∀ (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (bs : List Expr),
      coneSimRefsList nA nD cone (renameBodies Δ sig nRec ρ bs) = coneSimRefsList nA nD cone bs
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [renameBodies, coneSimRefsList, coneSimRefs_rename nA nD cone Δ (liftRen nRec ρ) b,
      coneSimRefsBodies_rename nA nD cone Δ [] nRec ρ bs]
  | (_, ps, _) :: ss, nRec, ρ, b :: bs => by
    simp [renameBodies, coneSimRefsList, coneSimRefs_rename nA nD cone Δ (liftRen (ps.length + nRec) ρ) b,
      coneSimRefsBodies_rename nA nD cone Δ ss nRec ρ bs]
end

mutual
theorem coneSimRefs_renameAllExpr (nA nD : Nat) (cone : ReachableCone) :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr),
      coneSimRefs nA nD cone (renameAllExpr ρT ρK ρR e) = coneSimRefs nA nD cone e
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .lit _
  | _, _, _, .refVal _ | _, _, _, .arrVal _ | _, _, _, .allocUninit _ => rfl
  | ρT, ρK, ρR, .lam _ b | ρT, ρK, ρR, .methVal _ b => coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR b
  | ρT, ρK, ρR, .tyLam b => coneSimRefs_renameAllExpr nA nD cone (liftTyRen 1 ρT) ρK ρR b
  | ρT, ρK, ρR, .keyLam _ b => coneSimRefs_renameAllExpr nA nD cone ρT (liftTyRen 1 ρK) ρR b
  | ρT, ρK, ρR, .rowLam _ b => coneSimRefs_renameAllExpr nA nD cone ρT ρK (liftTyRen 1 ρR) b
  | ρT, ρK, ρR, .recLam sig bodies _ _ => coneSimRefsBodies_renameAll nA nD cone sig ρT ρK ρR bodies
  | ρT, ρK, ρR, .letrec sig bodies body => by
    simp [renameAllExpr, coneSimRefs, coneSimRefsBodies_renameAll nA nD cone sig ρT ρK ρR bodies,
      coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR body]
  | ρT, ρK, ρR, .tyApp x _ | ρT, ρK, ρR, .keyApp x _ | ρT, ρK, ρR, .rowApp x _
  | ρT, ρK, ρR, .fold _ x | ρT, ρK, ρR, .unfold x | ρT, ρK, ρR, .tupleGet x _
  | ρT, ρK, ρR, .instFields x _ | ρT, ρK, ρR, .getField x _ | ρT, ρK, ρR, .getFieldDirect x _
  | ρT, ρK, ρR, .rowColCount x | ρT, ρK, ρR, .tableEmpty1 x _ | ρT, ρK, ρR, .tableEmptyFromRow x
  | ρT, ρK, ρR, .tableLen x | ρT, ρK, ρR, .tableColCount x | ρT, ρK, ρR, .tableEmpty x
  | ρT, ρK, ρR, .allocRef _ x | ρT, ρK, ρR, .deref x | ρT, ρK, ρR, .rawArrayLen x
  | ρT, ρK, ρR, .isAdt _ x | ρT, ρK, ρR, .isVariant _ _ x | ρT, ρK, ρR, .sub x _ | ρT, ρK, ρR, .raise x =>
    coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR x
  | ρT, ρK, ρR, .tuple _ es | ρT, ρK, ρR, .rawArrayLit _ es | ρT, ρK, ρR, .adtCtor _ _ _ _ es
  | ρT, ρK, ρR, .primApp _ es | ρT, ρK, ρR, .eqStep _ _ _ es =>
    coneSimRefsList_renameAll nA nD cone ρT ρK ρR es
  | ρT, ρK, ρR, .record _ fs | ρT, ρK, ρR, .rowLit _ fs =>
    coneSimRefsFields_renameAll nA nD cone ρT ρK ρR fs
  | ρT, ρK, ρR, .recExtend base updates => by
    simp [renameAllExpr, coneSimRefs, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR base,
      coneSimRefsFields_renameAll nA nD cone ρT ρK ρR updates]
  | ρT, ρK, ρR, .rowLit1 a b | ρT, ρK, ρR, .rowGet a b | ρT, ρK, ρR, .rowHas a b
  | ρT, ρK, ρR, .rowColNameN a b | ρT, ρK, ρR, .tableColNameN a b | ρT, ρK, ρR, .tableRowN a b
  | ρT, ρK, ρR, .tableAddRow a b | ρT, ρK, ρR, .tableStack a b | ρT, ρK, ρR, .tableHConcat a b
  | ρT, ρK, ρR, .tableDrop a b | ρT, ρK, ρR, .setRef a b | ρT, ρK, ρR, .rawArrayOf _ a b
  | ρT, ρK, ρR, .rawArrayGet a b | ρT, ρK, ρR, .asTag _ a b | ρT, ρK, ρR, .let_ _ a b
  | ρT, ρK, ρR, .seq a b | ρT, ρK, ρR, .tryCatch a b
  | ρT, ρK, ρR, .refineCast _ _ a b | ρT, ρK, ρR, .refineCheck _ _ a b => by
    simp [renameAllExpr, coneSimRefs, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR a,
      coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR b]
  | ρT, ρK, ρR, .tableCell a b c | ρT, ρK, ρR, .tableCellIndex a b c
  | ρT, ρK, ρR, .tableReplaceCol a b c | ρT, ρK, ρR, .tableRename a b c
  | ρT, ρK, ρR, .rawArraySet a b c | ρT, ρK, ρR, .if_ a b c => by
    simp [renameAllExpr, coneSimRefs, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR a,
      coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR b, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR c]
  | ρT, ρK, ρR, .tableLit _ _ _ rows => coneSimRefsRows_renameAll nA nD cone ρT ρK ρR rows
  | ρT, ρK, ρR, .tableRow tbl args | ρT, ρK, ρR, .tableSelect tbl args | ρT, ρK, ρR, .app tbl args => by
    simp [renameAllExpr, coneSimRefs, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR tbl,
      coneSimRefsList_renameAll nA nD cone ρT ρK ρR args]
  | ρT, ρK, ρR, .cases_ _ _ _ scrut brs elseBr => by
    simp [renameAllExpr, coneSimRefs, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR scrut,
      coneSimRefsBranches_renameAll nA nD cone ρT ρK ρR brs,
      coneSimRefsOpt_renameAll nA nD cone ρT ρK ρR elseBr]

theorem coneSimRefsList_renameAll (nA nD : Nat) (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List Expr), coneSimRefsList nA nD cone (renameAllExprList ρT ρK ρR es) = coneSimRefsList nA nD cone es
  | [] => rfl
  | x :: xs => by
    simp [renameAllExprList, coneSimRefsList, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR x,
      coneSimRefsList_renameAll nA nD cone ρT ρK ρR xs]

theorem coneSimRefsFields_renameAll (nA nD : Nat) (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields nA nD cone (renameAllExprFields ρT ρK ρR fs) = coneSimRefsFields nA nD cone fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [renameAllExprFields, coneSimRefsFields, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR x,
      coneSimRefsFields_renameAll nA nD cone ρT ρK ρR xs]

theorem coneSimRefsRows_renameAll (nA nD : Nat) (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows nA nD cone (renameAllExprRows ρT ρK ρR rs) = coneSimRefsRows nA nD cone rs
  | [] => rfl
  | r :: rs => by
    simp [renameAllExprRows, coneSimRefsRows, coneSimRefsList_renameAll nA nD cone ρT ρK ρR r,
      coneSimRefsRows_renameAll nA nD cone ρT ρK ρR rs]

theorem coneSimRefsBranches_renameAll (nA nD : Nat) (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches nA nD cone (renameAllExprBranches ρT ρK ρR bs) = coneSimRefsBranches nA nD cone bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [renameAllExprBranches, coneSimRefsBranches, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR b,
      coneSimRefsBranches_renameAll nA nD cone ρT ρK ρR bs]

theorem coneSimRefsOpt_renameAll (nA nD : Nat) (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (opt : Option Expr), coneSimRefsOpt nA nD cone (renameAllExprOpt ρT ρK ρR opt) = coneSimRefsOpt nA nD cone opt
  | none => rfl
  | some e => coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR e

theorem coneSimRefsBodies_renameAll (nA nD : Nat) (cone : ReachableCone) :
    ∀ (sig : List RecSig) (ρT ρK ρR : Nat → Nat) (bs : List Expr),
      coneSimRefsList nA nD cone (renameAllBodies sig ρT ρK ρR bs) = coneSimRefsList nA nD cone bs
  | _, _, _, _, [] => rfl
  | [], ρT, ρK, ρR, b :: bs => by
    simp [renameAllBodies, coneSimRefsList, coneSimRefs_renameAllExpr nA nD cone ρT ρK ρR b,
      coneSimRefsBodies_renameAll nA nD cone [] ρT ρK ρR bs]
  | (pbs, _, _) :: ss, ρT, ρK, ρR, b :: bs => by
    rcases hlift : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [renameAllBodies, hlift, coneSimRefsList, coneSimRefs_renameAllExpr nA nD cone ρT' ρK' ρR' b,
      coneSimRefsBodies_renameAll nA nD cone ss ρT ρK ρR bs]
end

mutual
theorem coneSimRefs_substAllExpr (nA nD : Nat) (cone : ReachableCone) :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e : Expr),
      coneSimRefs nA nD cone (substAllExpr σT σK σR e) = coneSimRefs nA nD cone e
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .lit _
  | _, _, _, .refVal _ | _, _, _, .arrVal _ | _, _, _, .allocUninit _ => rfl
  | σT, σK, σR, .lam _ b | σT, σK, σR, .methVal _ b => coneSimRefs_substAllExpr nA nD cone σT σK σR b
  | σT, σK, σR, .tyLam b =>
    coneSimRefs_substAllExpr nA nD cone (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) b
  | σT, σK, σR, .keyLam _ b =>
    coneSimRefs_substAllExpr nA nD cone (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) b
  | σT, σK, σR, .rowLam _ b =>
    coneSimRefs_substAllExpr nA nD cone (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) b
  | σT, σK, σR, .recLam sig bodies _ _ => coneSimRefsBodies_substAll nA nD cone sig σT σK σR bodies
  | σT, σK, σR, .letrec sig bodies body => by
    simp [substAllExpr, coneSimRefs, coneSimRefsBodies_substAll nA nD cone sig σT σK σR bodies,
      coneSimRefs_substAllExpr nA nD cone σT σK σR body]
  | σT, σK, σR, .tyApp x _ | σT, σK, σR, .keyApp x _ | σT, σK, σR, .rowApp x _
  | σT, σK, σR, .fold _ x | σT, σK, σR, .unfold x | σT, σK, σR, .tupleGet x _
  | σT, σK, σR, .instFields x _ | σT, σK, σR, .getField x _ | σT, σK, σR, .getFieldDirect x _
  | σT, σK, σR, .rowColCount x | σT, σK, σR, .tableEmpty1 x _ | σT, σK, σR, .tableEmptyFromRow x
  | σT, σK, σR, .tableLen x | σT, σK, σR, .tableColCount x | σT, σK, σR, .tableEmpty x
  | σT, σK, σR, .allocRef _ x | σT, σK, σR, .deref x | σT, σK, σR, .rawArrayLen x
  | σT, σK, σR, .isAdt _ x | σT, σK, σR, .isVariant _ _ x | σT, σK, σR, .sub x _ | σT, σK, σR, .raise x =>
    coneSimRefs_substAllExpr nA nD cone σT σK σR x
  | σT, σK, σR, .tuple _ es | σT, σK, σR, .rawArrayLit _ es | σT, σK, σR, .adtCtor _ _ _ _ es
  | σT, σK, σR, .primApp _ es | σT, σK, σR, .eqStep _ _ _ es =>
    coneSimRefsList_substAll nA nD cone σT σK σR es
  | σT, σK, σR, .record _ fs | σT, σK, σR, .rowLit _ fs =>
    coneSimRefsFields_substAll nA nD cone σT σK σR fs
  | σT, σK, σR, .recExtend base updates => by
    simp [substAllExpr, coneSimRefs, coneSimRefs_substAllExpr nA nD cone σT σK σR base,
      coneSimRefsFields_substAll nA nD cone σT σK σR updates]
  | σT, σK, σR, .rowLit1 a b | σT, σK, σR, .rowGet a b | σT, σK, σR, .rowHas a b
  | σT, σK, σR, .rowColNameN a b | σT, σK, σR, .tableColNameN a b | σT, σK, σR, .tableRowN a b
  | σT, σK, σR, .tableAddRow a b | σT, σK, σR, .tableStack a b | σT, σK, σR, .tableHConcat a b
  | σT, σK, σR, .tableDrop a b | σT, σK, σR, .setRef a b | σT, σK, σR, .rawArrayOf _ a b
  | σT, σK, σR, .rawArrayGet a b | σT, σK, σR, .asTag _ a b | σT, σK, σR, .let_ _ a b
  | σT, σK, σR, .seq a b | σT, σK, σR, .tryCatch a b
  | σT, σK, σR, .refineCast _ _ a b | σT, σK, σR, .refineCheck _ _ a b => by
    simp [substAllExpr, coneSimRefs, coneSimRefs_substAllExpr nA nD cone σT σK σR a,
      coneSimRefs_substAllExpr nA nD cone σT σK σR b]
  | σT, σK, σR, .tableCell a b c | σT, σK, σR, .tableCellIndex a b c
  | σT, σK, σR, .tableReplaceCol a b c | σT, σK, σR, .tableRename a b c
  | σT, σK, σR, .rawArraySet a b c | σT, σK, σR, .if_ a b c => by
    simp [substAllExpr, coneSimRefs, coneSimRefs_substAllExpr nA nD cone σT σK σR a,
      coneSimRefs_substAllExpr nA nD cone σT σK σR b, coneSimRefs_substAllExpr nA nD cone σT σK σR c]
  | σT, σK, σR, .tableLit _ _ _ rows => coneSimRefsRows_substAll nA nD cone σT σK σR rows
  | σT, σK, σR, .tableRow tbl args | σT, σK, σR, .tableSelect tbl args | σT, σK, σR, .app tbl args => by
    simp [substAllExpr, coneSimRefs, coneSimRefs_substAllExpr nA nD cone σT σK σR tbl,
      coneSimRefsList_substAll nA nD cone σT σK σR args]
  | σT, σK, σR, .cases_ _ _ _ scrut brs elseBr => by
    simp [substAllExpr, coneSimRefs, coneSimRefs_substAllExpr nA nD cone σT σK σR scrut,
      coneSimRefsBranches_substAll nA nD cone σT σK σR brs,
      coneSimRefsOpt_substAll nA nD cone σT σK σR elseBr]

theorem coneSimRefsList_substAll (nA nD : Nat) (cone : ReachableCone)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List Expr), coneSimRefsList nA nD cone (substAllExprList σT σK σR es) = coneSimRefsList nA nD cone es
  | [] => rfl
  | x :: xs => by
    simp [substAllExprList, coneSimRefsList, coneSimRefs_substAllExpr nA nD cone σT σK σR x,
      coneSimRefsList_substAll nA nD cone σT σK σR xs]

theorem coneSimRefsFields_substAll (nA nD : Nat) (cone : ReachableCone)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields nA nD cone (substAllExprFields σT σK σR fs) = coneSimRefsFields nA nD cone fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [substAllExprFields, coneSimRefsFields, coneSimRefs_substAllExpr nA nD cone σT σK σR x,
      coneSimRefsFields_substAll nA nD cone σT σK σR xs]

theorem coneSimRefsRows_substAll (nA nD : Nat) (cone : ReachableCone)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows nA nD cone (substAllExprRows σT σK σR rs) = coneSimRefsRows nA nD cone rs
  | [] => rfl
  | r :: rs => by
    simp [substAllExprRows, coneSimRefsRows, coneSimRefsList_substAll nA nD cone σT σK σR r,
      coneSimRefsRows_substAll nA nD cone σT σK σR rs]

theorem coneSimRefsBranches_substAll (nA nD : Nat) (cone : ReachableCone)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches nA nD cone (substAllExprBranches σT σK σR bs) = coneSimRefsBranches nA nD cone bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [substAllExprBranches, coneSimRefsBranches, coneSimRefs_substAllExpr nA nD cone σT σK σR b,
      coneSimRefsBranches_substAll nA nD cone σT σK σR bs]

theorem coneSimRefsOpt_substAll (nA nD : Nat) (cone : ReachableCone)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (opt : Option Expr), coneSimRefsOpt nA nD cone (substAllExprOpt σT σK σR opt) = coneSimRefsOpt nA nD cone opt
  | none => rfl
  | some e => coneSimRefs_substAllExpr nA nD cone σT σK σR e

theorem coneSimRefsBodies_substAll (nA nD : Nat) (cone : ReachableCone) :
    ∀ (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (bs : List Expr),
      coneSimRefsList nA nD cone (substAllBodies sig σT σK σR bs) = coneSimRefsList nA nD cone bs
  | _, _, _, _, [] => rfl
  | [], σT, σK, σR, b :: bs => by
    simp [substAllBodies, coneSimRefsList, coneSimRefs_substAllExpr nA nD cone σT σK σR b,
      coneSimRefsBodies_substAll nA nD cone [] σT σK σR bs]
  | (pbs, _, _) :: ss, σT, σK, σR, b :: bs => by
    rcases hlift : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    simp [substAllBodies, hlift, coneSimRefsList, coneSimRefs_substAllExpr nA nD cone σT' σK' σR' b,
      coneSimRefsBodies_substAll nA nD cone ss σT σK σR bs]
end

theorem coneSimRefs_applyPolyArgsExpr (nA nD : Nat) (cone : ReachableCone) :
    ∀ (pArgs : List PolyArg) (pbs : List PolyBinder) (e : Expr),
      coneSimRefs nA nD cone (applyPolyArgsExpr pbs pArgs e) = coneSimRefs nA nD cone e
  | [], pbs, e => by cases pbs <;> simp [applyPolyArgsExpr]
  | a :: args, [], e => by simp [applyPolyArgsExpr]
  | .ty a0 :: args, .ty :: bs, e => by
    rcases hlift : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT', σK', σR'⟩
    simp [applyPolyArgsExpr, hlift, coneSimRefs_applyPolyArgsExpr nA nD cone args,
      coneSimRefs_substAllExpr nA nD cone σT' σK' σR' e]
  | .key k0 :: args, .key _ :: bs, e => by
    rcases hlift : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT', σK', σR'⟩
    simp [applyPolyArgsExpr, hlift, coneSimRefs_applyPolyArgsExpr nA nD cone args,
      coneSimRefs_substAllExpr nA nD cone σT' σK' σR' e]
  | .row s0 :: args, .row _ :: bs, e => by
    rcases hlift : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT', σK', σR'⟩
    simp [applyPolyArgsExpr, hlift, coneSimRefs_applyPolyArgsExpr nA nD cone args,
      coneSimRefs_substAllExpr nA nD cone σT' σK' σR' e]
  | .ty _ :: _, .key _ :: _, _ | .ty _ :: _, .row _ :: _, _
  | .key _ :: _, .ty :: _, _ | .key _ :: _, .row _ :: _, _
  | .row _ :: _, .ty :: _, _ | .row _ :: _, .key _ :: _, _ => by simp [applyPolyArgsExpr]

mutual
theorem coneSimRefs_vcInstExpr (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) :
    ∀ (tyDepth : Nat) (e : Expr),
      coneSimRefs nA nD cone (vcInstExpr τs tyDepth e) = coneSimRefs nA nD cone e
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit _ => rfl
  | d, .lam _ b | d, .methVal _ b | d, .keyLam _ b | d, .rowLam _ b =>
    coneSimRefs_vcInstExpr nA nD cone τs d b
  | d, .tyLam b => coneSimRefs_vcInstExpr nA nD cone τs (d + 1) b
  | d, .recLam sigs bodies _ _ => coneSimRefsRecBodies_vcInst nA nD cone τs d sigs bodies
  | d, .letrec sigs bodies body => by
    simp [vcInstExpr, coneSimRefs, coneSimRefsRecBodies_vcInst nA nD cone τs d sigs bodies,
      coneSimRefs_vcInstExpr nA nD cone τs d body]
  | d, .tyApp x _ | d, .keyApp x _ | d, .rowApp x _ | d, .fold _ x | d, .unfold x
  | d, .tupleGet x _ | d, .instFields x _ | d, .getField x _ | d, .getFieldDirect x _
  | d, .rowColCount x | d, .tableEmpty1 x _ | d, .tableEmptyFromRow x
  | d, .tableLen x | d, .tableColCount x | d, .tableEmpty x
  | d, .allocRef _ x | d, .deref x | d, .rawArrayLen x
  | d, .isAdt _ x | d, .isVariant _ _ x | d, .sub x _ | d, .raise x =>
    coneSimRefs_vcInstExpr nA nD cone τs d x
  | d, .tuple _ es | d, .rawArrayLit _ es | d, .adtCtor _ _ _ _ es
  | d, .primApp _ es | d, .eqStep _ _ _ es => coneSimRefsList_vcInst nA nD cone τs d es
  | d, .record _ fs | d, .rowLit _ fs => coneSimRefsFields_vcInst nA nD cone τs d fs
  | d, .recExtend base updates => by
    simp [vcInstExpr, coneSimRefs, coneSimRefs_vcInstExpr nA nD cone τs d base,
      coneSimRefsFields_vcInst nA nD cone τs d updates]
  | d, .rowLit1 a b | d, .rowGet a b | d, .rowHas a b | d, .rowColNameN a b
  | d, .tableColNameN a b | d, .tableRowN a b | d, .tableAddRow a b
  | d, .tableStack a b | d, .tableHConcat a b
  | d, .tableDrop a b | d, .setRef a b | d, .rawArrayOf _ a b | d, .rawArrayGet a b
  | d, .asTag _ a b | d, .let_ _ a b | d, .seq a b | d, .tryCatch a b
  | d, .refineCast _ _ a b | d, .refineCheck _ _ a b => by
    simp [vcInstExpr, coneSimRefs, coneSimRefs_vcInstExpr nA nD cone τs d a,
      coneSimRefs_vcInstExpr nA nD cone τs d b]
  | d, .tableCell a b c | d, .tableCellIndex a b c | d, .tableReplaceCol a b c
  | d, .tableRename a b c | d, .rawArraySet a b c | d, .if_ a b c => by
    simp [vcInstExpr, coneSimRefs, coneSimRefs_vcInstExpr nA nD cone τs d a,
      coneSimRefs_vcInstExpr nA nD cone τs d b, coneSimRefs_vcInstExpr nA nD cone τs d c]
  | d, .tableLit _ _ _ rows => coneSimRefsRows_vcInst nA nD cone τs d rows
  | d, .tableRow tbl args | d, .tableSelect tbl args | d, .app tbl args => by
    simp [vcInstExpr, coneSimRefs, coneSimRefs_vcInstExpr nA nD cone τs d tbl,
      coneSimRefsList_vcInst nA nD cone τs d args]
  | d, .cases_ _ _ _ scrut brs elseBr => by
    simp [vcInstExpr, coneSimRefs, coneSimRefs_vcInstExpr nA nD cone τs d scrut,
      coneSimRefsBranches_vcInst nA nD cone τs d brs, coneSimRefsOpt_vcInst nA nD cone τs d elseBr]

theorem coneSimRefsList_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (es : List Expr), coneSimRefsList nA nD cone (vcInstExprList τs d es) = coneSimRefsList nA nD cone es
  | [] => rfl
  | x :: xs => by
    simp [vcInstExprList, coneSimRefsList, coneSimRefs_vcInstExpr nA nD cone τs d x,
      coneSimRefsList_vcInst nA nD cone τs d xs]

theorem coneSimRefsFields_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields nA nD cone (vcInstExprFields τs d fs) = coneSimRefsFields nA nD cone fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [vcInstExprFields, coneSimRefsFields, coneSimRefs_vcInstExpr nA nD cone τs d x,
      coneSimRefsFields_vcInst nA nD cone τs d xs]

theorem coneSimRefsRows_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows nA nD cone (vcInstExprRows τs d rs) = coneSimRefsRows nA nD cone rs
  | [] => rfl
  | r :: rs => by
    simp [vcInstExprRows, coneSimRefsRows, coneSimRefsList_vcInst nA nD cone τs d r,
      coneSimRefsRows_vcInst nA nD cone τs d rs]

theorem coneSimRefsBranches_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches nA nD cone (vcInstExprBranches τs d bs) = coneSimRefsBranches nA nD cone bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [vcInstExprBranches, coneSimRefsBranches, coneSimRefs_vcInstExpr nA nD cone τs d b,
      coneSimRefsBranches_vcInst nA nD cone τs d bs]

theorem coneSimRefsOpt_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (opt : Option Expr), coneSimRefsOpt nA nD cone (vcInstExprOpt τs d opt) = coneSimRefsOpt nA nD cone opt
  | none => rfl
  | some e => coneSimRefs_vcInstExpr nA nD cone τs d e

theorem coneSimRefsRecBodies_vcInst (nA nD : Nat) (cone : ReachableCone) (τs : List Ty) :
    ∀ (d : Nat) (sigs : List RecSig) (bs : List Expr),
      coneSimRefsList nA nD cone (vcInstRecBodies τs d sigs bs) = coneSimRefsList nA nD cone bs
  | _, _, [] => rfl
  | d, [], b :: bs => by
    simp [vcInstRecBodies, coneSimRefsList, coneSimRefs_vcInstExpr nA nD cone τs d b,
      coneSimRefsRecBodies_vcInst nA nD cone τs d [] bs]
  | d, (pbs, _, _) :: ss, b :: bs => by
    simp [vcInstRecBodies, coneSimRefsList,
      coneSimRefs_vcInstExpr nA nD cone τs (d + (countPolyBinders pbs).1) b,
      coneSimRefsRecBodies_vcInst nA nD cone τs d ss bs]
end

mutual
theorem remapConeTy_renameAll (cone : ReachableCone) :
    ∀ (ρT ρK ρR : Nat → Nat) (t : Ty),
      renameAll ρT ρK ρR (remapConeTy cone t) = remapConeTy cone (renameAll ρT ρK ρR t)
  | _, _, _, .num | _, _, _, .str | _, _, _, .singStr _ | _, _, _, .bool
  | _, _, _, .nothing | _, _, _, .top | _, _, _, .bot | _, _, _, .tvar _ => rfl
  | ρT, ρK, ρR, .arrow ps r => by
    simp [remapConeTy, renameAll, remapConeTyList_renameAll cone ρT ρK ρR ps,
      remapConeTy_renameAll cone ρT ρK ρR r]
  | ρT, ρK, ρR, .meth s fn => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone ρT ρK ρR s,
      remapConeTy_renameAll cone ρT ρK ρR fn]
  | ρT, ρK, ρR, .forall_ b => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone (liftTyRen 1 ρT) ρK ρR b]
  | ρT, ρK, ρR, .forallKey _ b => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone ρT (liftTyRen 1 ρK) ρR b]
  | ρT, ρK, ρR, .forallRow _ b => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone ρT ρK (liftTyRen 1 ρR) b]
  | ρT, ρK, ρR, .mu b => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone (liftTyRen 1 ρT) ρK ρR b]
  | ρT, ρK, ρR, .tuple ts => by
    simp [remapConeTy, renameAll, remapConeTyList_renameAll cone ρT ρK ρR ts]
  | ρT, ρK, ρR, .record fs => by
    simp [remapConeTy, renameAll, remapConeTyFields_renameAll cone ρT ρK ρR fs]
  | ρT, ρK, ρR, .openRec s | ρT, ρK, ρR, .table s | ρT, ρK, ρR, .row s => by
    simp [remapConeTy, renameAll, remapConeSchema_renameAll cone ρT ρK ρR s]
  | ρT, ρK, ρR, .ref x | ρT, ρK, ρR, .rawArray x => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone ρT ρK ρR x]
  | ρT, ρK, ρR, .data _ args => by
    simp [remapConeTy, renameAll, remapConeTyVars_renameAll cone ρT ρK ρR args]
  | ρT, ρK, ρR, .refine _ args _ u => by
    simp [remapConeTy, renameAll, remapConeTyVars_renameAll cone ρT ρK ρR args,
      remapConeTy_renameAll cone ρT ρK ρR u]
  | ρT, ρK, ρR, .union a b => by
    simp [remapConeTy, renameAll, remapConeTy_renameAll cone ρT ρK ρR a,
      remapConeTy_renameAll cone ρT ρK ρR b]

theorem remapConeRowTail_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (tl : RowTail),
      renameAllRowTail ρT ρK ρR (remapConeRowTail cone tl) = remapConeRowTail cone (renameAllRowTail ρT ρK ρR tl)
  | .closed | .rvar _ => rfl
  | .slush t => by simp [remapConeRowTail, renameAllRowTail, remapConeTy_renameAll cone ρT ρK ρR t]

theorem remapConeSchema_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (s : Schema),
      renameAllSchema ρT ρK ρR (remapConeSchema cone s) = remapConeSchema cone (renameAllSchema ρT ρK ρR s)
  | .mk es tl _ => by
    simp [remapConeSchema, renameAllSchema, remapConeKeyFields_renameAll cone ρT ρK ρR es,
      remapConeRowTail_renameAll cone ρT ρK ρR tl]

theorem remapConeKeyFields_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)),
      renameAllKeyFields ρT ρK ρR (remapConeKeyFields cone es) =
      remapConeKeyFields cone (renameAllKeyFields ρT ρK ρR es)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeKeyFields, renameAllKeyFields, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeKeyFields_renameAll cone ρT ρK ρR rest]

theorem remapConeTyList_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (ts : List Ty),
      renameAllList ρT ρK ρR (remapConeTyList cone ts) = remapConeTyList cone (renameAllList ρT ρK ρR ts)
  | [] => rfl
  | t :: rest => by
    simp [remapConeTyList, renameAllList, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeTyList_renameAll cone ρT ρK ρR rest]

theorem remapConeTyFields_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)),
      renameAllFields ρT ρK ρR (remapConeTyFields cone fs) = remapConeTyFields cone (renameAllFields ρT ρK ρR fs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyFields, renameAllFields, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeTyFields_renameAll cone ρT ρK ρR rest]

theorem remapConeTyVars_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (vs : List (Variance × Ty)),
      renameAllVarList ρT ρK ρR (remapConeTyVars cone vs) = remapConeTyVars cone (renameAllVarList ρT ρK ρR vs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyVars, renameAllVarList, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeTyVars_renameAll cone ρT ρK ρR rest]
end

private theorem remapConePolyArgs_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (pas : List PolyArg),
      renamePolyArgs ρT ρK ρR (remapConePolyArgs cone pas) = remapConePolyArgs cone (renamePolyArgs ρT ρK ρR pas)
  | [] => rfl
  | .ty t :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, renamePolyArgs,
      remapConeTy_renameAll cone ρT ρK ρR t, remapConePolyArgs_renameAll cone ρT ρK ρR rest]
  | .key _ :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, renamePolyArgs,
      remapConePolyArgs_renameAll cone ρT ρK ρR rest]
  | .row s :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, renamePolyArgs,
      remapConeSchema_renameAll cone ρT ρK ρR s, remapConePolyArgs_renameAll cone ρT ρK ρR rest]

private theorem remapConeFieldInsts_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (is_ : List FieldPolyInst),
      renameFieldInsts ρT ρK ρR (remapConeFieldInsts cone is_) =
      remapConeFieldInsts cone (renameFieldInsts ρT ρK ρR is_)
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [remapConeFieldInsts, renameFieldInsts,
      remapConePolyArgs_renameAll cone ρT ρK ρR pas,
      remapConeTyList_renameAll cone ρT ρK ρR ps,
      remapConeFieldInsts_renameAll cone ρT ρK ρR rest]

private theorem remapConeRecSigs_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (sigs : List RecSig),
      renameAllSig ρT ρK ρR (remapConeRecSigs cone sigs) = remapConeRecSigs cone (renameAllSig ρT ρK ρR sigs)
  | [] => rfl
  | (pbs, ps, rt) :: rest => by
    rcases hlift : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [remapConeRecSigs, remapConeRecSig, renameAllSig, hlift,
      remapConeTyList_renameAll cone ρT' ρK' ρR' ps,
      remapConeTy_renameAll cone ρT' ρK' ρR' rt,
      remapConeRecSigs_renameAll cone ρT ρK ρR rest]

mutual
theorem remapConeExpr_renameAllExpr (cone : ReachableCone) :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr),
      renameAllExpr ρT ρK ρR (remapConeExpr cone e) = remapConeExpr cone (renameAllExpr ρT ρK ρR e)
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .lit _ | _, _, _, .refVal _ | _, _, _, .arrVal _ => rfl
  | ρT, ρK, ρR, .lam ps body => by
    simp [remapConeExpr, renameAllExpr, remapConeTyList_renameAll cone ρT ρK ρR ps,
      remapConeExpr_renameAllExpr cone ρT ρK ρR body]
  | ρT, ρK, ρR, .recLam sigs bodies idx pArgs => by
    simp [remapConeExpr, renameAllExpr, remapConeRecSigs_renameAll cone ρT ρK ρR sigs,
      remapConeBodies_renameAll cone sigs ρT ρK ρR bodies,
      remapConePolyArgs_renameAll cone ρT ρK ρR pArgs]
  | ρT, ρK, ρR, .letrec sigs bodies body => by
    simp [remapConeExpr, renameAllExpr, remapConeRecSigs_renameAll cone ρT ρK ρR sigs,
      remapConeBodies_renameAll cone sigs ρT ρK ρR bodies,
      remapConeExpr_renameAllExpr cone ρT ρK ρR body]
  | ρT, ρK, ρR, .methVal selfTy fnBody => by
    simp [remapConeExpr, renameAllExpr, remapConeTy_renameAll cone ρT ρK ρR selfTy,
      remapConeExpr_renameAllExpr cone ρT ρK ρR fnBody]
  | ρT, ρK, ρR, .tyLam body => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone (liftTyRen 1 ρT) ρK ρR body]
  | ρT, ρK, ρR, .tyApp x t => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeTy_renameAll cone ρT ρK ρR t]
  | ρT, ρK, ρR, .keyLam _ body => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT (liftTyRen 1 ρK) ρR body]
  | ρT, ρK, ρR, .keyApp x _ => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x]
  | ρT, ρK, ρR, .rowLam _ body => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK (liftTyRen 1 ρR) body]
  | ρT, ρK, ρR, .rowApp x s => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeSchema_renameAll cone ρT ρK ρR s]
  | ρT, ρK, ρR, .fold t x => by
    simp [remapConeExpr, renameAllExpr, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeExpr_renameAllExpr cone ρT ρK ρR x]
  | ρT, ρK, ρR, .unfold x => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x]
  | ρT, ρK, ρR, .tuple _ es => by
    simp [remapConeExpr, renameAllExpr, remapConeExprList_renameAll cone ρT ρK ρR es]
  | ρT, ρK, ρR, .tupleGet x _ => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x]
  | ρT, ρK, ρR, .record _ fs | ρT, ρK, ρR, .rowLit _ fs => by
    simp [remapConeExpr, renameAllExpr, remapConeExprFields_renameAll cone ρT ρK ρR fs]
  | ρT, ρK, ρR, .recExtend base updates => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR base,
      remapConeExprFields_renameAll cone ρT ρK ρR updates]
  | ρT, ρK, ρR, .instFields x insts => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeFieldInsts_renameAll cone ρT ρK ρR insts]
  | ρT, ρK, ρR, .getField x _ | ρT, ρK, ρR, .getFieldDirect x _
  | ρT, ρK, ρR, .rowColCount x | ρT, ρK, ρR, .tableEmptyFromRow x
  | ρT, ρK, ρR, .tableLen x | ρT, ρK, ρR, .tableColCount x | ρT, ρK, ρR, .tableEmpty x
  | ρT, ρK, ρR, .deref x | ρT, ρK, ρR, .rawArrayLen x
  | ρT, ρK, ρR, .isAdt _ x | ρT, ρK, ρR, .isVariant _ _ x | ρT, ρK, ρR, .raise x => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x]
  | ρT, ρK, ρR, .tableEmpty1 x t | ρT, ρK, ρR, .allocRef t x | ρT, ρK, ρR, .sub x t => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeTy_renameAll cone ρT ρK ρR t]
  | ρT, ρK, ρR, .allocUninit t => by
    simp [remapConeExpr, renameAllExpr, remapConeTy_renameAll cone ρT ρK ρR t]
  | ρT, ρK, ρR, .rowLit1 a b | ρT, ρK, ρR, .rowGet a b | ρT, ρK, ρR, .rowHas a b
  | ρT, ρK, ρR, .rowColNameN a b | ρT, ρK, ρR, .tableColNameN a b | ρT, ρK, ρR, .tableRowN a b
  | ρT, ρK, ρR, .tableAddRow a b | ρT, ρK, ρR, .tableStack a b | ρT, ρK, ρR, .tableHConcat a b
  | ρT, ρK, ρR, .tableDrop a b | ρT, ρK, ρR, .setRef a b | ρT, ρK, ρR, .rawArrayGet a b
  | ρT, ρK, ρR, .asTag _ a b | ρT, ρK, ρR, .seq a b | ρT, ρK, ρR, .tryCatch a b => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR a,
      remapConeExpr_renameAllExpr cone ρT ρK ρR b]
  | ρT, ρK, ρR, .let_ t a b | ρT, ρK, ρR, .rawArrayOf t a b
  | ρT, ρK, ρR, .refineCast t _ a b | ρT, ρK, ρR, .refineCheck t _ a b => by
    simp [remapConeExpr, renameAllExpr, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeExpr_renameAllExpr cone ρT ρK ρR a, remapConeExpr_renameAllExpr cone ρT ρK ρR b]
  | ρT, ρK, ρR, .tableCell a b c | ρT, ρK, ρR, .tableCellIndex a b c
  | ρT, ρK, ρR, .tableReplaceCol a b c | ρT, ρK, ρR, .tableRename a b c
  | ρT, ρK, ρR, .rawArraySet a b c | ρT, ρK, ρR, .if_ a b c => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR a,
      remapConeExpr_renameAllExpr cone ρT ρK ρR b, remapConeExpr_renameAllExpr cone ρT ρK ρR c]
  | ρT, ρK, ρR, .tableLit _ _ ts rows => by
    simp [remapConeExpr, renameAllExpr, remapConeTyList_renameAll cone ρT ρK ρR ts,
      remapConeExprRows_renameAll cone ρT ρK ρR rows]
  | ρT, ρK, ρR, .tableRow tbl args | ρT, ρK, ρR, .tableSelect tbl args | ρT, ρK, ρR, .app tbl args => by
    simp [remapConeExpr, renameAllExpr, remapConeExpr_renameAllExpr cone ρT ρK ρR tbl,
      remapConeExprList_renameAll cone ρT ρK ρR args]
  | ρT, ρK, ρR, .rawArrayLit t es => by
    simp [remapConeExpr, renameAllExpr, remapConeTy_renameAll cone ρT ρK ρR t,
      remapConeExprList_renameAll cone ρT ρK ρR es]
  | ρT, ρK, ρR, .adtCtor _ _ ts _ es => by
    simp [remapConeExpr, renameAllExpr, remapConeTyList_renameAll cone ρT ρK ρR ts,
      remapConeExprList_renameAll cone ρT ρK ρR es]
  | ρT, ρK, ρR, .primApp _ es | ρT, ρK, ρR, .eqStep _ _ _ es => by
    simp [remapConeExpr, renameAllExpr, remapConeExprList_renameAll cone ρT ρK ρR es]
  | ρT, ρK, ρR, .cases_ _ ts rt scrut brs elseBr => by
    simp [remapConeExpr, renameAllExpr, remapConeTyList_renameAll cone ρT ρK ρR ts,
      remapConeTy_renameAll cone ρT ρK ρR rt, remapConeExpr_renameAllExpr cone ρT ρK ρR scrut,
      remapConeExprBranches_renameAll cone ρT ρK ρR brs,
      remapConeExprOpt_renameAll cone ρT ρK ρR elseBr]

theorem remapConeExprList_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List Expr),
      renameAllExprList ρT ρK ρR (remapConeExprList cone es) =
      remapConeExprList cone (renameAllExprList ρT ρK ρR es)
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, renameAllExprList, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeExprList_renameAll cone ρT ρK ρR xs]

theorem remapConeExprFields_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      renameAllExprFields ρT ρK ρR (remapConeExprFields cone fs) =
      remapConeExprFields cone (renameAllExprFields ρT ρK ρR fs)
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, renameAllExprFields, remapConeExpr_renameAllExpr cone ρT ρK ρR x,
      remapConeExprFields_renameAll cone ρT ρK ρR xs]

theorem remapConeExprRows_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      renameAllExprRows ρT ρK ρR (remapConeExprRows cone rs) =
      remapConeExprRows cone (renameAllExprRows ρT ρK ρR rs)
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, renameAllExprRows, remapConeExprList_renameAll cone ρT ρK ρR r,
      remapConeExprRows_renameAll cone ρT ρK ρR rs]

theorem remapConeExprBranches_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      renameAllExprBranches ρT ρK ρR (remapConeExprBranches cone bs) =
      remapConeExprBranches cone (renameAllExprBranches ρT ρK ρR bs)
  | [] => rfl
  | (_, b) :: bs => by
    simp [remapConeExprBranches, renameAllExprBranches, remapConeExpr_renameAllExpr cone ρT ρK ρR b,
      remapConeExprBranches_renameAll cone ρT ρK ρR bs]

theorem remapConeExprOpt_renameAll (cone : ReachableCone) (ρT ρK ρR : Nat → Nat) :
    ∀ (opt : Option Expr),
      renameAllExprOpt ρT ρK ρR (remapConeExprOpt cone opt) =
      remapConeExprOpt cone (renameAllExprOpt ρT ρK ρR opt)
  | none => rfl
  | some e => by simp [remapConeExprOpt, renameAllExprOpt, remapConeExpr_renameAllExpr cone ρT ρK ρR e]

theorem remapConeBodies_renameAll (cone : ReachableCone) :
    ∀ (sigs : List RecSig) (ρT ρK ρR : Nat → Nat) (bs : List Expr),
      renameAllBodies (remapConeRecSigs cone sigs) ρT ρK ρR (remapConeExprList cone bs) =
      remapConeExprList cone (renameAllBodies sigs ρT ρK ρR bs)
  | _, _, _, _, [] => rfl
  | [], ρT, ρK, ρR, b :: bs => by
    have ih := remapConeBodies_renameAll cone [] ρT ρK ρR bs
    dsimp only [remapConeRecSigs] at ih
    simp [remapConeRecSigs, remapConeExprList, renameAllBodies,
      remapConeExpr_renameAllExpr cone ρT ρK ρR b, ih]
  | (pbs, _, _) :: ss, ρT, ρK, ρR, b :: bs => by
    rcases hlift : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [remapConeRecSigs, remapConeRecSig, remapConeExprList, renameAllBodies, hlift,
      remapConeExpr_renameAllExpr cone ρT' ρK' ρR' b, remapConeBodies_renameAll cone ss ρT ρK ρR bs]
end

private def ConeTySubstRel (cone : ReachableCone)
    (σTc σT : Nat → Ty) (σRc σR : Nat → Schema) : Prop :=
  (∀ i, σTc i = remapConeTy cone (σT i)) ∧
  (∀ i, σRc i = remapConeSchema cone (σR i))

private theorem coneTySubstRel_lift (cone : ReachableCone) (dt dk dr : Nat)
    {σTc σT : Nat → Ty} {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ConeTySubstRel cone
      (liftTySubstAll dt dk dr σTc) (liftTySubstAll dt dk dr σT)
      (liftRowSubstAll dt dk dr σRc) (liftRowSubstAll dt dk dr σR) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold liftTySubstAll
    split
    · rfl
    · rw [h.1]; exact remapConeTy_renameAll cone _ _ _ _
  · unfold liftRowSubstAll
    split
    · rfl
    · rw [h.2]; exact remapConeSchema_renameAll cone _ _ _ _

private theorem coneTySubstRel_liftBinders (cone : ReachableCone)
    (pbs : List PolyBinder) {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    (liftAllSubstBinders σTc σK σRc pbs).2.1 = (liftAllSubstBinders σT σK σR pbs).2.1 ∧
    ConeTySubstRel cone
      (liftAllSubstBinders σTc σK σRc pbs).1 (liftAllSubstBinders σT σK σR pbs).1
      (liftAllSubstBinders σTc σK σRc pbs).2.2 (liftAllSubstBinders σT σK σR pbs).2.2 := by
  induction pbs generalizing σTc σT σK σRc σR with
  | nil => exact ⟨rfl, h⟩
  | cons b bs ih =>
    cases b with
    | ty => exact ih σK (coneTySubstRel_lift cone 1 0 0 h)
    | key _ => exact ih (liftKeySubstAll 1 σK) (coneTySubstRel_lift cone 0 1 0 h)
    | row _ => exact ih σK (coneTySubstRel_lift cone 0 0 1 h)

mutual
theorem remapConeTy_substAll (cone : ReachableCone) :
    ∀ {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema},
      ConeTySubstRel cone σTc σT σRc σR →
      ∀ (t : Ty), substAll σTc σK σRc (remapConeTy cone t) = remapConeTy cone (substAll σT σK σR t)
  | _, _, _, _, _, _, .num | _, _, _, _, _, _, .str | _, _, _, _, _, _, .singStr _
  | _, _, _, _, _, _, .bool | _, _, _, _, _, _, .nothing | _, _, _, _, _, _, .top
  | _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, h, .tvar i => h.1 i
  | _, _, σK, _, _, h, .arrow ps r => by
    simp [remapConeTy, substAll, remapConeTyList_substAll cone σK h ps, remapConeTy_substAll cone σK h r]
  | _, _, σK, _, _, h, .meth s fn => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK h s, remapConeTy_substAll cone σK h fn]
  | _, _, σK, _, _, h, .forall_ b => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK (coneTySubstRel_lift cone 1 0 0 h) b]
  | _, _, σK, _, _, h, .forallKey _ b => by
    simp [remapConeTy, substAll,
      remapConeTy_substAll cone (liftKeySubstAll 1 σK) (coneTySubstRel_lift cone 0 1 0 h) b]
  | _, _, σK, _, _, h, .forallRow _ b => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK (coneTySubstRel_lift cone 0 0 1 h) b]
  | _, _, σK, _, _, h, .mu b => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK (coneTySubstRel_lift cone 1 0 0 h) b]
  | _, _, σK, _, _, h, .tuple ts => by
    simp [remapConeTy, substAll, remapConeTyList_substAll cone σK h ts]
  | _, _, σK, _, _, h, .record fs => by
    simp [remapConeTy, substAll, remapConeTyFields_substAll cone σK h fs]
  | _, _, σK, _, _, h, .openRec s | _, _, σK, _, _, h, .table s | _, _, σK, _, _, h, .row s => by
    simp [remapConeTy, substAll, remapConeSchema_substAll cone σK h s]
  | _, _, σK, _, _, h, .ref x | _, _, σK, _, _, h, .rawArray x => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK h x]
  | _, _, σK, _, _, h, .data _ args => by
    simp [remapConeTy, substAll, remapConeTyVars_substAll cone σK h args]
  | _, _, σK, _, _, h, .refine _ args _ u => by
    simp [remapConeTy, substAll, remapConeTyVars_substAll cone σK h args,
      remapConeTy_substAll cone σK h u]
  | _, _, σK, _, _, h, .union a b => by
    simp [remapConeTy, substAll, remapConeTy_substAll cone σK h a, remapConeTy_substAll cone σK h b]

theorem remapConeSchema_substAll (cone : ReachableCone) :
    ∀ {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema},
      ConeTySubstRel cone σTc σT σRc σR →
      ∀ (s : Schema), substAllSchema σTc σK σRc (remapConeSchema cone s) = remapConeSchema cone (substAllSchema σT σK σR s)
  | _, _, σK, _, _, h, .mk es .closed ord => by
    simp [remapConeSchema, remapConeRowTail, substAllSchema, remapConeKeyFields_substAll cone σK h es]
  | _, _, σK, _, _, h, .mk es (.slush t) ord => by
    simp [remapConeSchema, remapConeRowTail, substAllSchema,
      remapConeKeyFields_substAll cone σK h es, remapConeTy_substAll cone σK h t]
  | _, _, σK, _, σR, h, .mk es (.rvar i) ord => by
    dsimp only [remapConeSchema, remapConeRowTail, substAllSchema]
    rw [h.2 i, remapConeKeyFields_substAll cone σK h es]
    cases σR i with
    | mk res rtl _ =>
      dsimp only [remapConeSchema]
      have happ : ∀ (xs ys : List (ColKey × Ty)),
          remapConeKeyFields cone (xs ++ ys) = remapConeKeyFields cone xs ++ remapConeKeyFields cone ys := by
        intro xs ys
        induction xs with
        | nil => rfl
        | cons p rest ih => rcases p with ⟨k, t⟩; exact congrArg ((k, remapConeTy cone t) :: ·) ih
      rw [happ]

theorem remapConeKeyFields_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (es : List (ColKey × Ty)),
      substAllKeyFields σTc σK σRc (remapConeKeyFields cone es) =
      remapConeKeyFields cone (substAllKeyFields σT σK σR es)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeKeyFields, substAllKeyFields, remapConeTy_substAll cone σK h t,
      remapConeKeyFields_substAll cone σK h rest]

theorem remapConeTyList_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (ts : List Ty),
      substAllList σTc σK σRc (remapConeTyList cone ts) = remapConeTyList cone (substAllList σT σK σR ts)
  | [] => rfl
  | t :: rest => by
    simp [remapConeTyList, substAllList, remapConeTy_substAll cone σK h t,
      remapConeTyList_substAll cone σK h rest]

theorem remapConeTyFields_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (fs : List (PString × Ty)),
      substAllFields σTc σK σRc (remapConeTyFields cone fs) = remapConeTyFields cone (substAllFields σT σK σR fs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyFields, substAllFields, remapConeTy_substAll cone σK h t,
      remapConeTyFields_substAll cone σK h rest]

theorem remapConeTyVars_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (vs : List (Variance × Ty)),
      substAllVarList σTc σK σRc (remapConeTyVars cone vs) = remapConeTyVars cone (substAllVarList σT σK σR vs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyVars, substAllVarList, remapConeTy_substAll cone σK h t,
      remapConeTyVars_substAll cone σK h rest]
end

private theorem remapConePolyArgs_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (pas : List PolyArg),
      substPolyArgs σTc σK σRc (remapConePolyArgs cone pas) = remapConePolyArgs cone (substPolyArgs σT σK σR pas)
  | [] => rfl
  | .ty t :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, substPolyArgs,
      remapConeTy_substAll cone σK h t, remapConePolyArgs_substAll cone σK h rest]
  | .key _ :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, substPolyArgs,
      remapConePolyArgs_substAll cone σK h rest]
  | .row s :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, substPolyArgs,
      remapConeSchema_substAll cone σK h s, remapConePolyArgs_substAll cone σK h rest]

private theorem remapConeFieldInsts_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (is_ : List FieldPolyInst),
      substFieldInsts σTc σK σRc (remapConeFieldInsts cone is_) =
      remapConeFieldInsts cone (substFieldInsts σT σK σR is_)
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [remapConeFieldInsts, substFieldInsts,
      remapConePolyArgs_substAll cone σK h pas,
      remapConeTyList_substAll cone σK h ps,
      remapConeFieldInsts_substAll cone σK h rest]

private theorem remapConeRecSigs_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (sigs : List RecSig),
      substAllSig σTc σK σRc (remapConeRecSigs cone sigs) = remapConeRecSigs cone (substAllSig σT σK σR sigs)
  | [] => rfl
  | (pbs, ps, rt) :: rest => by
    obtain ⟨hkeq, hliftRel⟩ := coneTySubstRel_liftBinders cone pbs σK h
    rcases hlc : liftAllSubstBinders σTc σK σRc pbs with ⟨σTc', σKc', σRc'⟩
    rcases hlf : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlc, hlf] at hkeq hliftRel
    dsimp only at hkeq
    subst hkeq
    simp [remapConeRecSigs, remapConeRecSig, substAllSig, hlc, hlf,
      remapConeTyList_substAll cone σKc' hliftRel ps,
      remapConeTy_substAll cone σKc' hliftRel rt,
      remapConeRecSigs_substAll cone σK h rest]

mutual
theorem remapConeExpr_substAllExpr (cone : ReachableCone) :
    ∀ {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema},
      ConeTySubstRel cone σTc σT σRc σR →
      ∀ (e : Expr),
        substAllExpr σTc σK σRc (remapConeExpr cone e) = remapConeExpr cone (substAllExpr σT σK σR e)
  | _, _, _, _, _, _, .bvar _ | _, _, _, _, _, _, .gvar _ | _, _, _, _, _, _, .lit _
  | _, _, _, _, _, _, .refVal _ | _, _, _, _, _, _, .arrVal _ => rfl
  | _, _, σK, _, _, h, .lam ps body => by
    simp [remapConeExpr, substAllExpr, remapConeTyList_substAll cone σK h ps,
      remapConeExpr_substAllExpr cone σK h body]
  | _, _, σK, _, _, h, .recLam sigs bodies _ pArgs => by
    simp [remapConeExpr, substAllExpr, remapConeRecSigs_substAll cone σK h sigs,
      remapConeBodies_substAll cone sigs σK h bodies,
      remapConePolyArgs_substAll cone σK h pArgs]
  | _, _, σK, _, _, h, .letrec sigs bodies body => by
    simp [remapConeExpr, substAllExpr, remapConeRecSigs_substAll cone σK h sigs,
      remapConeBodies_substAll cone sigs σK h bodies,
      remapConeExpr_substAllExpr cone σK h body]
  | _, _, σK, _, _, h, .methVal selfTy fnBody => by
    simp [remapConeExpr, substAllExpr, remapConeTy_substAll cone σK h selfTy,
      remapConeExpr_substAllExpr cone σK h fnBody]
  | _, _, σK, _, _, h, .tyLam body => by
    simp [remapConeExpr, substAllExpr,
      remapConeExpr_substAllExpr cone σK (coneTySubstRel_lift cone 1 0 0 h) body]
  | _, _, σK, _, _, h, .tyApp x t => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x,
      remapConeTy_substAll cone σK h t]
  | _, _, σK, _, _, h, .keyLam _ body => by
    simp [remapConeExpr, substAllExpr,
      remapConeExpr_substAllExpr cone (liftKeySubstAll 1 σK) (coneTySubstRel_lift cone 0 1 0 h) body]
  | _, _, σK, _, _, h, .keyApp x _ => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x]
  | _, _, σK, _, _, h, .rowLam _ body => by
    simp [remapConeExpr, substAllExpr,
      remapConeExpr_substAllExpr cone σK (coneTySubstRel_lift cone 0 0 1 h) body]
  | _, _, σK, _, _, h, .rowApp x s => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x,
      remapConeSchema_substAll cone σK h s]
  | _, _, σK, _, _, h, .fold t x => by
    simp [remapConeExpr, substAllExpr, remapConeTy_substAll cone σK h t,
      remapConeExpr_substAllExpr cone σK h x]
  | _, _, σK, _, _, h, .unfold x => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x]
  | _, _, σK, _, _, h, .tuple _ es => by
    simp [remapConeExpr, substAllExpr, remapConeExprList_substAll cone σK h es]
  | _, _, σK, _, _, h, .tupleGet x _ => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x]
  | _, _, σK, _, _, h, .record _ fs | _, _, σK, _, _, h, .rowLit _ fs => by
    simp [remapConeExpr, substAllExpr, remapConeExprFields_substAll cone σK h fs]
  | _, _, σK, _, _, h, .recExtend base updates => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h base,
      remapConeExprFields_substAll cone σK h updates]
  | _, _, σK, _, _, h, .instFields x insts => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x,
      remapConeFieldInsts_substAll cone σK h insts]
  | _, _, σK, _, _, h, .getField x _ | _, _, σK, _, _, h, .getFieldDirect x _
  | _, _, σK, _, _, h, .rowColCount x | _, _, σK, _, _, h, .tableEmptyFromRow x
  | _, _, σK, _, _, h, .tableLen x | _, _, σK, _, _, h, .tableColCount x | _, _, σK, _, _, h, .tableEmpty x
  | _, _, σK, _, _, h, .deref x | _, _, σK, _, _, h, .rawArrayLen x
  | _, _, σK, _, _, h, .isAdt _ x | _, _, σK, _, _, h, .isVariant _ _ x | _, _, σK, _, _, h, .raise x => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x]
  | _, _, σK, _, _, h, .tableEmpty1 x t | _, _, σK, _, _, h, .allocRef t x | _, _, σK, _, _, h, .sub x t => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h x,
      remapConeTy_substAll cone σK h t]
  | _, _, σK, _, _, h, .allocUninit t => by
    simp [remapConeExpr, substAllExpr, remapConeTy_substAll cone σK h t]
  | _, _, σK, _, _, h, .rowLit1 a b | _, _, σK, _, _, h, .rowGet a b | _, _, σK, _, _, h, .rowHas a b
  | _, _, σK, _, _, h, .rowColNameN a b | _, _, σK, _, _, h, .tableColNameN a b | _, _, σK, _, _, h, .tableRowN a b
  | _, _, σK, _, _, h, .tableAddRow a b | _, _, σK, _, _, h, .tableStack a b | _, _, σK, _, _, h, .tableHConcat a b
  | _, _, σK, _, _, h, .tableDrop a b | _, _, σK, _, _, h, .setRef a b | _, _, σK, _, _, h, .rawArrayGet a b
  | _, _, σK, _, _, h, .asTag _ a b | _, _, σK, _, _, h, .seq a b | _, _, σK, _, _, h, .tryCatch a b => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h a,
      remapConeExpr_substAllExpr cone σK h b]
  | _, _, σK, _, _, h, .let_ t a b | _, _, σK, _, _, h, .rawArrayOf t a b
  | _, _, σK, _, _, h, .refineCast t _ a b | _, _, σK, _, _, h, .refineCheck t _ a b => by
    simp [remapConeExpr, substAllExpr, remapConeTy_substAll cone σK h t,
      remapConeExpr_substAllExpr cone σK h a, remapConeExpr_substAllExpr cone σK h b]
  | _, _, σK, _, _, h, .tableCell a b c | _, _, σK, _, _, h, .tableCellIndex a b c
  | _, _, σK, _, _, h, .tableReplaceCol a b c | _, _, σK, _, _, h, .tableRename a b c
  | _, _, σK, _, _, h, .rawArraySet a b c | _, _, σK, _, _, h, .if_ a b c => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h a,
      remapConeExpr_substAllExpr cone σK h b, remapConeExpr_substAllExpr cone σK h c]
  | _, _, σK, _, _, h, .tableLit _ _ ts rows => by
    simp [remapConeExpr, substAllExpr, remapConeTyList_substAll cone σK h ts,
      remapConeExprRows_substAll cone σK h rows]
  | _, _, σK, _, _, h, .tableRow tbl args | _, _, σK, _, _, h, .tableSelect tbl args
  | _, _, σK, _, _, h, .app tbl args => by
    simp [remapConeExpr, substAllExpr, remapConeExpr_substAllExpr cone σK h tbl,
      remapConeExprList_substAll cone σK h args]
  | _, _, σK, _, _, h, .rawArrayLit t es => by
    simp [remapConeExpr, substAllExpr, remapConeTy_substAll cone σK h t,
      remapConeExprList_substAll cone σK h es]
  | _, _, σK, _, _, h, .adtCtor _ _ ts _ es => by
    simp [remapConeExpr, substAllExpr, remapConeTyList_substAll cone σK h ts,
      remapConeExprList_substAll cone σK h es]
  | _, _, σK, _, _, h, .primApp _ es | _, _, σK, _, _, h, .eqStep _ _ _ es => by
    simp [remapConeExpr, substAllExpr, remapConeExprList_substAll cone σK h es]
  | _, _, σK, _, _, h, .cases_ _ ts rt scrut brs elseBr => by
    simp [remapConeExpr, substAllExpr, remapConeTyList_substAll cone σK h ts,
      remapConeTy_substAll cone σK h rt, remapConeExpr_substAllExpr cone σK h scrut,
      remapConeExprBranches_substAll cone σK h brs,
      remapConeExprOpt_substAll cone σK h elseBr]

theorem remapConeExprList_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (es : List Expr),
      substAllExprList σTc σK σRc (remapConeExprList cone es) =
      remapConeExprList cone (substAllExprList σT σK σR es)
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, substAllExprList, remapConeExpr_substAllExpr cone σK h x,
      remapConeExprList_substAll cone σK h xs]

theorem remapConeExprFields_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (fs : List (PString × Expr)),
      substAllExprFields σTc σK σRc (remapConeExprFields cone fs) =
      remapConeExprFields cone (substAllExprFields σT σK σR fs)
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, substAllExprFields, remapConeExpr_substAllExpr cone σK h x,
      remapConeExprFields_substAll cone σK h xs]

theorem remapConeExprRows_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (rs : List (List Expr)),
      substAllExprRows σTc σK σRc (remapConeExprRows cone rs) =
      remapConeExprRows cone (substAllExprRows σT σK σR rs)
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, substAllExprRows, remapConeExprList_substAll cone σK h r,
      remapConeExprRows_substAll cone σK h rs]

theorem remapConeExprBranches_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (bs : List (Nat × Expr)),
      substAllExprBranches σTc σK σRc (remapConeExprBranches cone bs) =
      remapConeExprBranches cone (substAllExprBranches σT σK σR bs)
  | [] => rfl
  | (_, b) :: bs => by
    simp [remapConeExprBranches, substAllExprBranches, remapConeExpr_substAllExpr cone σK h b,
      remapConeExprBranches_substAll cone σK h bs]

theorem remapConeExprOpt_substAll (cone : ReachableCone)
    {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema}
    (h : ConeTySubstRel cone σTc σT σRc σR) :
    ∀ (opt : Option Expr),
      substAllExprOpt σTc σK σRc (remapConeExprOpt cone opt) =
      remapConeExprOpt cone (substAllExprOpt σT σK σR opt)
  | none => rfl
  | some e => by simp [remapConeExprOpt, substAllExprOpt, remapConeExpr_substAllExpr cone σK h e]

theorem remapConeBodies_substAll (cone : ReachableCone) :
    ∀ (sigs : List RecSig) {σTc σT : Nat → Ty} (σK : Nat → ColKey) {σRc σR : Nat → Schema},
      ConeTySubstRel cone σTc σT σRc σR →
      ∀ (bs : List Expr),
        substAllBodies (remapConeRecSigs cone sigs) σTc σK σRc (remapConeExprList cone bs) =
        remapConeExprList cone (substAllBodies sigs σT σK σR bs)
  | _, _, _, _, _, _, _, [] => rfl
  | [], _, _, σK, _, _, h, b :: bs => by
    have ih := remapConeBodies_substAll cone [] σK h bs
    dsimp only [remapConeRecSigs] at ih
    simp [remapConeRecSigs, remapConeExprList, substAllBodies,
      remapConeExpr_substAllExpr cone σK h b, ih]
  | (pbs, _, _) :: ss, σTc, σT, σK, σRc, σR, h, b :: bs => by
    obtain ⟨hkeq, hliftRel⟩ := coneTySubstRel_liftBinders cone pbs σK h
    rcases hlc : liftAllSubstBinders σTc σK σRc pbs with ⟨σTc', σKc', σRc'⟩
    rcases hlf : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlc, hlf] at hkeq hliftRel
    dsimp only at hkeq
    subst hkeq
    simp [remapConeRecSigs, remapConeRecSig, remapConeExprList, substAllBodies, hlc, hlf,
      remapConeExpr_substAllExpr cone σKc' hliftRel b, remapConeBodies_substAll cone ss σK h bs]
end

theorem remapConeExpr_substTyExpr0 (cone : ReachableCone) (u : Ty) (e : Expr) :
    substTyExpr0 (remapConeTy cone u) (remapConeExpr cone e) =
      remapConeExpr cone (substTyExpr0 u e) := by
  unfold substTyExpr0
  refine remapConeExpr_substAllExpr cone
    (σTc := substTyEnv0 (remapConeTy cone u)) (σT := substTyEnv0 u)
    ColKey.kvar (σRc := idRowSubst) (σR := idRowSubst) ⟨fun i => ?_, fun _ => rfl⟩ e
  cases i <;> rfl

theorem remapConeExpr_substKeyExpr0 (cone : ReachableCone) (k : ColKey) (e : Expr) :
    substKeyExpr0 k (remapConeExpr cone e) = remapConeExpr cone (substKeyExpr0 k e) := by
  unfold substKeyExpr0
  exact remapConeExpr_substAllExpr cone
    (σTc := Ty.tvar) (σT := Ty.tvar) (substKeyEnv0 k)
    (σRc := idRowSubst) (σR := idRowSubst) ⟨fun _ => rfl, fun _ => rfl⟩ e

theorem remapConeExpr_substRowExpr0 (cone : ReachableCone) (s : Schema) (e : Expr) :
    substRowExpr0 (remapConeSchema cone s) (remapConeExpr cone e) =
      remapConeExpr cone (substRowExpr0 s e) := by
  unfold substRowExpr0
  refine remapConeExpr_substAllExpr cone
    (σTc := Ty.tvar) (σT := Ty.tvar) ColKey.kvar
    (σRc := substRowEnv0 (remapConeSchema cone s)) (σR := substRowEnv0 s)
    ⟨fun _ => rfl, fun i => ?_⟩ e
  cases i with
  | zero => cases s; rfl
  | succ _ => rfl

theorem remapConeExpr_applyPolyArgsExpr (cone : ReachableCone) :
    ∀ (pArgs : List PolyArg) (pbs : List PolyBinder) (e : Expr),
      applyPolyArgsExpr pbs (remapConePolyArgs cone pArgs) (remapConeExpr cone e) =
        remapConeExpr cone (applyPolyArgsExpr pbs pArgs e)
  | [], pbs, e => by cases pbs <;> simp [remapConePolyArgs, applyPolyArgsExpr]
  | a :: args, [], e => by simp [remapConePolyArgs, applyPolyArgsExpr]
  | .ty a0 :: args, .ty :: bs, e => by
    have h0 : ConeTySubstRel cone (substTyEnv0 (remapConeTy cone a0)) (substTyEnv0 a0) idRowSubst idRowSubst :=
      ⟨fun i => by cases i <;> rfl, fun _ => rfl⟩
    obtain ⟨hkeq, hliftRel⟩ := coneTySubstRel_liftBinders cone bs ColKey.kvar h0
    rcases hlc : liftAllSubstBinders (substTyEnv0 (remapConeTy cone a0)) ColKey.kvar idRowSubst bs with ⟨σTc', σKc', σRc'⟩
    rcases hlf : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT', σK', σR'⟩
    rw [hlc, hlf] at hkeq hliftRel
    dsimp only at hkeq
    subst hkeq
    simp [remapConePolyArgs, remapConePolyArg, applyPolyArgsExpr, hlc, hlf,
      remapConeExpr_substAllExpr cone σKc' hliftRel e,
      remapConeExpr_applyPolyArgsExpr cone args]
  | .key k0 :: args, .key _ :: bs, e => by
    have h0 : ConeTySubstRel cone Ty.tvar Ty.tvar idRowSubst idRowSubst := ⟨fun _ => rfl, fun _ => rfl⟩
    obtain ⟨hkeq, hliftRel⟩ := coneTySubstRel_liftBinders cone bs (substKeyEnv0 k0) h0
    rcases hlc : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σTc', σKc', σRc'⟩
    simp [remapConePolyArgs, remapConePolyArg, applyPolyArgsExpr, hlc]
    rw [hlc] at hliftRel
    rw [remapConeExpr_substAllExpr cone σKc' hliftRel e, remapConeExpr_applyPolyArgsExpr cone args]
  | .row s0 :: args, .row _ :: bs, e => by
    have h0 : ConeTySubstRel cone Ty.tvar Ty.tvar (substRowEnv0 (remapConeSchema cone s0)) (substRowEnv0 s0) :=
      ⟨fun _ => rfl, fun i => by cases i with | zero => cases s0; rfl | succ _ => rfl⟩
    obtain ⟨hkeq, hliftRel⟩ := coneTySubstRel_liftBinders cone bs ColKey.kvar h0
    rcases hlc : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 (remapConeSchema cone s0)) bs with ⟨σTc', σKc', σRc'⟩
    rcases hlf : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT', σK', σR'⟩
    rw [hlc, hlf] at hkeq hliftRel
    dsimp only at hkeq
    subst hkeq
    simp [remapConePolyArgs, remapConePolyArg, applyPolyArgsExpr, hlc, hlf,
      remapConeExpr_substAllExpr cone σKc' hliftRel e,
      remapConeExpr_applyPolyArgsExpr cone args]
  | .ty _ :: _, .key _ :: _, _ | .ty _ :: _, .row _ :: _, _
  | .key _ :: _, .ty :: _, _ | .key _ :: _, .row _ :: _, _
  | .row _ :: _, .ty :: _, _ | .row _ :: _, .key _ :: _, _ => by
    simp [remapConePolyArgs, remapConePolyArg, applyPolyArgsExpr]

mutual
theorem vcInstTy_remapConeTy (cone : ReachableCone) (τs : List Ty) :
    ∀ (tyDepth : Nat) (t : Ty),
      vcInstTy (τs.map (remapConeTy cone)) tyDepth (remapConeTy cone t) =
      remapConeTy cone (vcInstTy τs tyDepth t)
  | _, .num | _, .str | _, .singStr _ | _, .bool | _, .nothing | _, .top | _, .bot => rfl
  | d, .tvar idx => by
    dsimp only [remapConeTy, vcInstTy]
    by_cases hd : idx < d
    · simp [hd, remapConeTy]
    · simp only [hd, ↓reduceIte, List.length_map]
      by_cases hp : idx - d < τs.length
      · simp [hp]
      · simp [hp, remapConeTy]
  | d, .arrow ps r => by
    simp [remapConeTy, vcInstTy, vcInstTyList_remapConeTyList cone τs d ps,
      vcInstTy_remapConeTy cone τs d r]
  | d, .meth s fn => by
    simp [remapConeTy, vcInstTy, vcInstTy_remapConeTy cone τs d s, vcInstTy_remapConeTy cone τs d fn]
  | d, .forall_ b | d, .mu b => by
    simp [remapConeTy, vcInstTy, vcInstTy_remapConeTy cone τs (d + 1) b]
  | d, .forallKey _ b | d, .forallRow _ b | d, .ref b | d, .rawArray b => by
    simp [remapConeTy, vcInstTy, vcInstTy_remapConeTy cone τs d b]
  | d, .tuple ts => by simp [remapConeTy, vcInstTy, vcInstTyList_remapConeTyList cone τs d ts]
  | d, .record fs => by simp [remapConeTy, vcInstTy, vcInstTyFields_remapConeTyFields cone τs d fs]
  | d, .openRec s | d, .table s | d, .row s => by
    simp [remapConeTy, vcInstTy, vcInstSchema_remapConeSchema cone τs d s]
  | d, .data _ args => by
    simp [remapConeTy, vcInstTy, vcInstTyVars_remapConeTyVars cone τs d args]
  | d, .refine _ args _ u => by
    simp [remapConeTy, vcInstTy, vcInstTyVars_remapConeTyVars cone τs d args,
      vcInstTy_remapConeTy cone τs d u]
  | d, .union a b => by
    simp [remapConeTy, vcInstTy, vcInstTy_remapConeTy cone τs d a, vcInstTy_remapConeTy cone τs d b]

theorem vcInstRowTail_remapConeRowTail (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (tl : RowTail),
      vcInstRowTail (τs.map (remapConeTy cone)) d (remapConeRowTail cone tl) =
      remapConeRowTail cone (vcInstRowTail τs d tl)
  | .closed | .rvar _ => rfl
  | .slush t => by simp [remapConeRowTail, vcInstRowTail, vcInstTy_remapConeTy cone τs d t]

theorem vcInstSchema_remapConeSchema (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (s : Schema),
      vcInstSchema (τs.map (remapConeTy cone)) d (remapConeSchema cone s) =
      remapConeSchema cone (vcInstSchema τs d s)
  | .mk es tl _ => by
    simp [remapConeSchema, vcInstSchema, vcInstKeyFields_remapConeKeyFields cone τs d es,
      vcInstRowTail_remapConeRowTail cone τs d tl]

theorem vcInstKeyFields_remapConeKeyFields (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (es : List (ColKey × Ty)),
      vcInstKeyFields (τs.map (remapConeTy cone)) d (remapConeKeyFields cone es) =
      remapConeKeyFields cone (vcInstKeyFields τs d es)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeKeyFields, vcInstKeyFields, vcInstTy_remapConeTy cone τs d t,
      vcInstKeyFields_remapConeKeyFields cone τs d rest]

theorem vcInstTyList_remapConeTyList (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (ts : List Ty),
      vcInstTyList (τs.map (remapConeTy cone)) d (remapConeTyList cone ts) =
      remapConeTyList cone (vcInstTyList τs d ts)
  | [] => rfl
  | t :: rest => by
    simp [remapConeTyList, vcInstTyList, vcInstTy_remapConeTy cone τs d t,
      vcInstTyList_remapConeTyList cone τs d rest]

theorem vcInstTyFields_remapConeTyFields (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (fs : List (PString × Ty)),
      vcInstTyFields (τs.map (remapConeTy cone)) d (remapConeTyFields cone fs) =
      remapConeTyFields cone (vcInstTyFields τs d fs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyFields, vcInstTyFields, vcInstTy_remapConeTy cone τs d t,
      vcInstTyFields_remapConeTyFields cone τs d rest]

theorem vcInstTyVars_remapConeTyVars (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (vs : List (Variance × Ty)),
      vcInstTyVars (τs.map (remapConeTy cone)) d (remapConeTyVars cone vs) =
      remapConeTyVars cone (vcInstTyVars τs d vs)
  | [] => rfl
  | (_, t) :: rest => by
    simp [remapConeTyVars, vcInstTyVars, vcInstTy_remapConeTy cone τs d t,
      vcInstTyVars_remapConeTyVars cone τs d rest]
end

private theorem vcInstPolyArgs_remapConePolyArgs (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (pas : List PolyArg),
      vcInstPolyArgs (τs.map (remapConeTy cone)) d (remapConePolyArgs cone pas) =
      remapConePolyArgs cone (vcInstPolyArgs τs d pas)
  | [] => rfl
  | .ty t :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, vcInstPolyArgs, vcInstPolyArg,
      vcInstTy_remapConeTy cone τs d t, vcInstPolyArgs_remapConePolyArgs cone τs d rest]
  | .key _ :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, vcInstPolyArgs, vcInstPolyArg,
      vcInstPolyArgs_remapConePolyArgs cone τs d rest]
  | .row s :: rest => by
    simp [remapConePolyArgs, remapConePolyArg, vcInstPolyArgs, vcInstPolyArg,
      vcInstSchema_remapConeSchema cone τs d s, vcInstPolyArgs_remapConePolyArgs cone τs d rest]

private theorem vcInstFieldInsts_remapConeFieldInsts (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (is_ : List FieldPolyInst),
      vcInstFieldInsts (τs.map (remapConeTy cone)) d (remapConeFieldInsts cone is_) =
      remapConeFieldInsts cone (vcInstFieldInsts τs d is_)
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [remapConeFieldInsts, vcInstFieldInsts,
      vcInstPolyArgs_remapConePolyArgs cone τs d pas,
      vcInstTyList_remapConeTyList cone τs d ps,
      vcInstFieldInsts_remapConeFieldInsts cone τs d rest]

private theorem vcInstRecSigs_remapConeRecSigs (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (sigs : List RecSig),
      vcInstRecSigs (τs.map (remapConeTy cone)) d (remapConeRecSigs cone sigs) =
      remapConeRecSigs cone (vcInstRecSigs τs d sigs)
  | [] => rfl
  | (pbs, ps, rt) :: rest => by
    simp [remapConeRecSigs, remapConeRecSig, vcInstRecSigs, vcInstRecSig,
      vcInstTyList_remapConeTyList cone τs (d + (countPolyBinders pbs).1) ps,
      vcInstTy_remapConeTy cone τs (d + (countPolyBinders pbs).1) rt,
      vcInstRecSigs_remapConeRecSigs cone τs d rest]

mutual
theorem vcInstExpr_remapConeExpr (cone : ReachableCone) (τs : List Ty) :
    ∀ (d : Nat) (e : Expr),
      vcInstExpr (τs.map (remapConeTy cone)) d (remapConeExpr cone e) =
      remapConeExpr cone (vcInstExpr τs d e)
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ => rfl
  | d, .lam ps body => by
    simp [remapConeExpr, vcInstExpr, vcInstTyList_remapConeTyList cone τs d ps,
      vcInstExpr_remapConeExpr cone τs d body]
  | d, .recLam sigs bodies _ pArgs => by
    simp [remapConeExpr, vcInstExpr, vcInstRecSigs_remapConeRecSigs cone τs d sigs,
      vcInstRecBodies_remapCone cone τs d sigs bodies,
      vcInstPolyArgs_remapConePolyArgs cone τs d pArgs]
  | d, .letrec sigs bodies body => by
    simp [remapConeExpr, vcInstExpr, vcInstRecSigs_remapConeRecSigs cone τs d sigs,
      vcInstRecBodies_remapCone cone τs d sigs bodies,
      vcInstExpr_remapConeExpr cone τs d body]
  | d, .methVal selfTy fnBody => by
    simp [remapConeExpr, vcInstExpr, vcInstTy_remapConeTy cone τs d selfTy,
      vcInstExpr_remapConeExpr cone τs d fnBody]
  | d, .tyLam body => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs (d + 1) body]
  | d, .tyApp x t | d, .fold t x | d, .tableEmpty1 x t | d, .allocRef t x | d, .sub x t => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d x,
      vcInstTy_remapConeTy cone τs d t]
  | d, .allocUninit t => by simp [remapConeExpr, vcInstExpr, vcInstTy_remapConeTy cone τs d t]
  | d, .rowApp x s => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d x,
      vcInstSchema_remapConeSchema cone τs d s]
  | d, .keyLam _ x | d, .keyApp x _ | d, .rowLam _ x | d, .unfold x | d, .tupleGet x _
  | d, .getField x _ | d, .getFieldDirect x _ | d, .rowColCount x | d, .tableEmptyFromRow x
  | d, .tableLen x | d, .tableColCount x | d, .tableEmpty x | d, .deref x | d, .rawArrayLen x
  | d, .isAdt _ x | d, .isVariant _ _ x | d, .raise x => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d x]
  | d, .instFields x insts => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d x,
      vcInstFieldInsts_remapConeFieldInsts cone τs d insts]
  | d, .tuple _ es | d, .primApp _ es | d, .eqStep _ _ _ es => by
    simp [remapConeExpr, vcInstExpr, vcInstExprList_remapConeExprList cone τs d es]
  | d, .rawArrayLit t es => by
    simp [remapConeExpr, vcInstExpr, vcInstTy_remapConeTy cone τs d t,
      vcInstExprList_remapConeExprList cone τs d es]
  | d, .adtCtor _ _ ts _ es => by
    simp [remapConeExpr, vcInstExpr, vcInstTyList_remapConeTyList cone τs d ts,
      vcInstExprList_remapConeExprList cone τs d es]
  | d, .record _ fs | d, .rowLit _ fs => by
    simp [remapConeExpr, vcInstExpr, vcInstExprFields_remapConeExprFields cone τs d fs]
  | d, .recExtend base updates => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d base,
      vcInstExprFields_remapConeExprFields cone τs d updates]
  | d, .rowLit1 a b | d, .rowGet a b | d, .rowHas a b | d, .rowColNameN a b
  | d, .tableColNameN a b | d, .tableRowN a b | d, .tableAddRow a b
  | d, .tableStack a b | d, .tableHConcat a b | d, .tableDrop a b
  | d, .setRef a b | d, .rawArrayGet a b | d, .asTag _ a b | d, .seq a b | d, .tryCatch a b => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d a,
      vcInstExpr_remapConeExpr cone τs d b]
  | d, .let_ t a b | d, .rawArrayOf t a b | d, .refineCast t _ a b | d, .refineCheck t _ a b => by
    simp [remapConeExpr, vcInstExpr, vcInstTy_remapConeTy cone τs d t,
      vcInstExpr_remapConeExpr cone τs d a, vcInstExpr_remapConeExpr cone τs d b]
  | d, .tableCell a b c | d, .tableCellIndex a b c | d, .tableReplaceCol a b c
  | d, .tableRename a b c | d, .rawArraySet a b c | d, .if_ a b c => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d a,
      vcInstExpr_remapConeExpr cone τs d b, vcInstExpr_remapConeExpr cone τs d c]
  | d, .tableLit _ _ ts rows => by
    simp [remapConeExpr, vcInstExpr, vcInstTyList_remapConeTyList cone τs d ts,
      vcInstExprRows_remapConeExprRows cone τs d rows]
  | d, .tableRow tbl args | d, .tableSelect tbl args | d, .app tbl args => by
    simp [remapConeExpr, vcInstExpr, vcInstExpr_remapConeExpr cone τs d tbl,
      vcInstExprList_remapConeExprList cone τs d args]
  | d, .cases_ _ ts rt scrut brs elseBr => by
    simp [remapConeExpr, vcInstExpr, vcInstTyList_remapConeTyList cone τs d ts,
      vcInstTy_remapConeTy cone τs d rt, vcInstExpr_remapConeExpr cone τs d scrut,
      vcInstExprBranches_remapConeExprBranches cone τs d brs,
      vcInstExprOpt_remapConeExprOpt cone τs d elseBr]

theorem vcInstExprList_remapConeExprList (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (es : List Expr),
      vcInstExprList (τs.map (remapConeTy cone)) d (remapConeExprList cone es) =
      remapConeExprList cone (vcInstExprList τs d es)
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, vcInstExprList, vcInstExpr_remapConeExpr cone τs d x,
      vcInstExprList_remapConeExprList cone τs d xs]

theorem vcInstExprFields_remapConeExprFields (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (fs : List (PString × Expr)),
      vcInstExprFields (τs.map (remapConeTy cone)) d (remapConeExprFields cone fs) =
      remapConeExprFields cone (vcInstExprFields τs d fs)
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, vcInstExprFields, vcInstExpr_remapConeExpr cone τs d x,
      vcInstExprFields_remapConeExprFields cone τs d xs]

theorem vcInstExprRows_remapConeExprRows (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (rs : List (List Expr)),
      vcInstExprRows (τs.map (remapConeTy cone)) d (remapConeExprRows cone rs) =
      remapConeExprRows cone (vcInstExprRows τs d rs)
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, vcInstExprRows, vcInstExprList_remapConeExprList cone τs d r,
      vcInstExprRows_remapConeExprRows cone τs d rs]

theorem vcInstExprBranches_remapConeExprBranches (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (bs : List (Nat × Expr)),
      vcInstExprBranches (τs.map (remapConeTy cone)) d (remapConeExprBranches cone bs) =
      remapConeExprBranches cone (vcInstExprBranches τs d bs)
  | [] => rfl
  | (_, b) :: bs => by
    simp [remapConeExprBranches, vcInstExprBranches, vcInstExpr_remapConeExpr cone τs d b,
      vcInstExprBranches_remapConeExprBranches cone τs d bs]

theorem vcInstExprOpt_remapConeExprOpt (cone : ReachableCone) (τs : List Ty) (d : Nat) :
    ∀ (opt : Option Expr),
      vcInstExprOpt (τs.map (remapConeTy cone)) d (remapConeExprOpt cone opt) =
      remapConeExprOpt cone (vcInstExprOpt τs d opt)
  | none => rfl
  | some e => by simp [remapConeExprOpt, vcInstExprOpt, vcInstExpr_remapConeExpr cone τs d e]

theorem vcInstRecBodies_remapCone (cone : ReachableCone) (τs : List Ty) :
    ∀ (d : Nat) (sigs : List RecSig) (bs : List Expr),
      vcInstRecBodies (τs.map (remapConeTy cone)) d (remapConeRecSigs cone sigs) (remapConeExprList cone bs) =
      remapConeExprList cone (vcInstRecBodies τs d sigs bs)
  | _, _, [] => rfl
  | d, [], b :: bs => by
    have ih := vcInstRecBodies_remapCone cone τs d [] bs
    dsimp only [remapConeRecSigs] at ih
    simp [remapConeRecSigs, remapConeExprList, vcInstRecBodies,
      vcInstExpr_remapConeExpr cone τs d b, ih]
  | d, (pbs, _, _) :: ss, b :: bs => by
    simp [remapConeRecSigs, remapConeRecSig, remapConeExprList, vcInstRecBodies,
      vcInstExpr_remapConeExpr cone τs (d + (countPolyBinders pbs).1) b,
      vcInstRecBodies_remapCone cone τs d ss bs]
end

mutual
theorem remapConeExpr_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (ρ : Nat → Nat) (e : Expr),
      coneSimRefs allAdts.length canonDefs.length cone e = true →
      rename (coneVcAdts cone) ρ (remapConeExpr cone e) = remapConeExpr cone (rename allAdts ρ e)
  | _, .bvar _, _ | _, .gvar _, _ | _, .lit _, _ | _, .refVal _, _
  | _, .arrVal _, _ | _, .allocUninit _, _ => rfl
  | ρ, .lam ps body, h => by
    simp [remapConeExpr, rename, remapConeExpr_rename hCone (liftRen ps.length ρ) body h]
  | ρ, .methVal _ body, h => by
    simp [remapConeExpr, rename, remapConeExpr_rename hCone (liftRen 1 ρ) body h]
  | ρ, .tyLam b, h | ρ, .keyLam _ b, h | ρ, .rowLam _ b, h => by
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ b h]
  | ρ, .recLam sig bodies _ _, h => by
    simp [remapConeExpr, rename, remapConeBodies_rename hCone sig sig.length ρ bodies h]
  | ρ, .letrec sig bodies body, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeBodies_rename hCone sig sig.length ρ bodies h.1,
      remapConeExpr_rename hCone (liftRen sig.length ρ) body h.2]
  | ρ, .tyApp x _, h | ρ, .keyApp x _, h | ρ, .rowApp x _, h | ρ, .fold _ x, h | ρ, .unfold x, h
  | ρ, .tupleGet x _, h | ρ, .instFields x _, h | ρ, .getField x _, h | ρ, .getFieldDirect x _, h
  | ρ, .rowColCount x, h | ρ, .tableEmpty1 x _, h | ρ, .tableEmptyFromRow x, h
  | ρ, .tableLen x, h | ρ, .tableColCount x, h | ρ, .tableEmpty x, h
  | ρ, .allocRef _ x, h | ρ, .deref x, h | ρ, .rawArrayLen x, h
  | ρ, .isAdt _ x, h | ρ, .isVariant _ _ x, h | ρ, .sub x _, h | ρ, .raise x, h => by
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ x h]
  | ρ, .tuple _ es, h | ρ, .rawArrayLit _ es, h | ρ, .adtCtor _ _ _ _ es, h
  | ρ, .primApp _ es, h | ρ, .eqStep _ _ _ es, h => by
    simp [remapConeExpr, rename, remapConeExprList_rename hCone ρ es h]
  | ρ, .record _ fs, h | ρ, .rowLit _ fs, h => by
    simp [remapConeExpr, rename, remapConeExprFields_rename hCone ρ fs h]
  | ρ, .recExtend base updates, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ base h.1,
      remapConeExprFields_rename hCone ρ updates h.2]
  | ρ, .rowLit1 a b, h | ρ, .rowGet a b, h | ρ, .rowHas a b, h | ρ, .rowColNameN a b, h
  | ρ, .tableColNameN a b, h | ρ, .tableRowN a b, h | ρ, .tableAddRow a b, h
  | ρ, .tableStack a b, h | ρ, .tableHConcat a b, h
  | ρ, .tableDrop a b, h | ρ, .setRef a b, h | ρ, .rawArrayOf _ a b, h | ρ, .rawArrayGet a b, h
  | ρ, .asTag _ a b, h | ρ, .seq a b, h | ρ, .tryCatch a b, h | ρ, .refineCheck _ _ a b, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ a h.1,
      remapConeExpr_rename hCone ρ b h.2]
  | ρ, .let_ _ a b, h | ρ, .refineCast _ _ a b, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ a h.1,
      remapConeExpr_rename hCone (liftRen 1 ρ) b h.2]
  | ρ, .tableCell a b c, h | ρ, .tableCellIndex a b c, h | ρ, .tableReplaceCol a b c, h
  | ρ, .tableRename a b c, h | ρ, .rawArraySet a b c, h | ρ, .if_ a b c, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ a h.1.1,
      remapConeExpr_rename hCone ρ b h.1.2, remapConeExpr_rename hCone ρ c h.2]
  | ρ, .tableLit _ _ _ rows, h => by
    simp [remapConeExpr, rename, remapConeExprRows_rename hCone ρ rows h]
  | ρ, .tableRow tbl args, h | ρ, .tableSelect tbl args, h | ρ, .app tbl args, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ tbl h.1,
      remapConeExprList_rename hCone ρ args h.2]
  | ρ, .cases_ adtId _ _ scrut brs elseBr, h => by
    simp only [coneSimRefs, Bool.and_eq_true] at h
    simp [remapConeExpr, rename, remapConeExpr_rename hCone ρ scrut h.1.1.2,
      remapConeExprBranches_rename hCone adtId h.1.1.1 ρ brs h.1.2,
      remapConeExprOpt_rename hCone ρ elseBr h.2]

theorem remapConeExprList_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (es : List Expr),
      coneSimRefsList allAdts.length canonDefs.length cone es = true →
      renameExprs (coneVcAdts cone) ρ (remapConeExprList cone es) = remapConeExprList cone (renameExprs allAdts ρ es)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [coneSimRefsList, Bool.and_eq_true] at h
    simp [remapConeExprList, renameExprs, remapConeExpr_rename hCone ρ x h.1,
      remapConeExprList_rename hCone ρ xs h.2]

theorem remapConeExprFields_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields allAdts.length canonDefs.length cone fs = true →
      renameFields (coneVcAdts cone) ρ (remapConeExprFields cone fs) =
      remapConeExprFields cone (renameFields allAdts ρ fs)
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [coneSimRefsFields, Bool.and_eq_true] at h
    simp [remapConeExprFields, renameFields, remapConeExpr_rename hCone ρ x h.1,
      remapConeExprFields_rename hCone ρ xs h.2]

theorem remapConeExprRows_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows allAdts.length canonDefs.length cone rs = true →
      renameRows (coneVcAdts cone) ρ (remapConeExprRows cone rs) = remapConeExprRows cone (renameRows allAdts ρ rs)
  | [], _ => rfl
  | r :: rs, h => by
    simp only [coneSimRefsRows, Bool.and_eq_true] at h
    simp [remapConeExprRows, renameRows, remapConeExprList_rename hCone ρ r h.1,
      remapConeExprRows_rename hCone ρ rs h.2]

theorem remapConeExprBranches_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (adtId : Nat)
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches allAdts.length canonDefs.length cone bs = true →
      renameBranches (coneVcAdts cone) (coneRemapAdt cone adtId) ρ (remapConeExprBranches cone bs) =
      remapConeExprBranches cone (renameBranches allAdts adtId ρ bs)
  | [], _ => rfl
  | (vi, b) :: bs, h => by
    simp only [coneSimRefsBranches, Bool.and_eq_true] at h
    simp [remapConeExprBranches, renameBranches, branchArity_coneVcAdts hCone hAdt vi,
      remapConeExpr_rename hCone _ b h.1,
      remapConeExprBranches_rename hCone adtId hAdt ρ bs h.2]

theorem remapConeExprOpt_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (opt : Option Expr),
      coneSimRefsOpt allAdts.length canonDefs.length cone opt = true →
      renameOpt (coneVcAdts cone) ρ (remapConeExprOpt cone opt) = remapConeExprOpt cone (renameOpt allAdts ρ opt)
  | none, _ => rfl
  | some e, h => by simp [remapConeExprOpt, renameOpt, remapConeExpr_rename hCone ρ e h]

theorem remapConeBodies_rename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (bs : List Expr),
      coneSimRefsList allAdts.length canonDefs.length cone bs = true →
      renameBodies (coneVcAdts cone) (remapConeRecSigs cone sig) nRec ρ (remapConeExprList cone bs) =
      remapConeExprList cone (renameBodies allAdts sig nRec ρ bs)
  | _, _, _, [], _ => rfl
  | [], nRec, ρ, b :: bs, h => by
    simp only [coneSimRefsList, Bool.and_eq_true] at h
    have ih := remapConeBodies_rename hCone [] nRec ρ bs h.2
    dsimp only [remapConeRecSigs] at ih
    simp [remapConeRecSigs, remapConeExprList, renameBodies,
      remapConeExpr_rename hCone (liftRen nRec ρ) b h.1, ih]
  | (_, ps, _) :: ss, nRec, ρ, b :: bs, h => by
    simp only [coneSimRefsList, Bool.and_eq_true] at h
    simp [remapConeRecSigs, remapConeRecSig, remapConeExprList, renameBodies,
      remapConeExpr_rename hCone (liftRen (ps.length + nRec) ρ) b h.1,
      remapConeBodies_rename hCone ss nRec ρ bs h.2]
end

private def ConeValSubstRel (allAdts : Adts) (canonDefs : Defs) (cone : ReachableCone)
    (σc σ : Nat → Expr) : Prop :=
  (∀ i, σc i = remapConeExpr cone (σ i)) ∧
  (∀ i, coneSimRefs allAdts.length canonDefs.length cone (σ i) = true)

private theorem coneValSubstRel_liftN {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (k : Nat) {σc σ : Nat → Expr}
    (h : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ConeValSubstRel allAdts canonDefs cone (liftN (coneVcAdts cone) k σc) (liftN allAdts k σ) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold liftN
    split
    · rfl
    · rw [h.1]; exact remapConeExpr_rename hCone _ _ (h.2 _)
  · unfold liftN
    split
    · rfl
    · rw [coneSimRefs_rename]; exact h.2 _

private theorem coneValSubstRel_shiftAll (allAdts : Adts) (canonDefs : Defs) (cone : ReachableCone)
    (dt dk dr : Nat) {σc σ : Nat → Expr}
    (h : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ConeValSubstRel allAdts canonDefs cone (shiftAllSubstEnv dt dk dr σc) (shiftAllSubstEnv dt dk dr σ) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold shiftAllSubstEnv shiftAllExpr
    rw [h.1]
    exact remapConeExpr_renameAllExpr cone _ _ _ _
  · unfold shiftAllSubstEnv shiftAllExpr
    rw [coneSimRefs_renameAllExpr]
    exact h.2 _

private theorem coneValSubstRel_shiftBinders (allAdts : Adts) (canonDefs : Defs) (cone : ReachableCone)
    (pbs : List PolyBinder) {σc σ : Nat → Expr}
    (h : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ConeValSubstRel allAdts canonDefs cone (shiftEnvByBinders pbs σc) (shiftEnvByBinders pbs σ) := by
  induction pbs generalizing σc σ with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | ty => exact ih (coneValSubstRel_shiftAll allAdts canonDefs cone 1 0 0 h)
    | key _ => exact ih (coneValSubstRel_shiftAll allAdts canonDefs cone 0 1 0 h)
    | row _ => exact ih (coneValSubstRel_shiftAll allAdts canonDefs cone 0 0 1 h)

mutual
theorem remapConeExpr_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ {σc σ : Nat → Expr},
      ConeValSubstRel allAdts canonDefs cone σc σ →
      ∀ (e : Expr),
        coneSimRefs allAdts.length canonDefs.length cone e = true →
        subst (coneVcAdts cone) σc (remapConeExpr cone e) = remapConeExpr cone (subst allAdts σ e) ∧
        coneSimRefs allAdts.length canonDefs.length cone (subst allAdts σ e) = true
  | _, _, hσ, .bvar i, _ => ⟨hσ.1 i, hσ.2 i⟩
  | _, _, _, .gvar _, he | _, _, _, .lit _, he | _, _, _, .refVal _, he
  | _, _, _, .arrVal _, he | _, _, _, .allocUninit _, he => ⟨rfl, he⟩
  | _, _, hσ, .lam ps body, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone ps.length hσ) body he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .methVal _ body, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone 1 hσ) body he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .tyLam body, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_shiftAll allAdts canonDefs cone 1 0 0 hσ) body he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .keyLam _ body, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_shiftAll allAdts canonDefs cone 0 1 0 hσ) body he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .rowLam _ body, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_shiftAll allAdts canonDefs cone 0 0 1 hσ) body he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .recLam sig bodies _ _, he => by
    have ⟨heq, hr⟩ := remapConeBodies_subst_and_refs hCone sig sig.length hσ bodies he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .letrec sig bodies body, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeBodies_subst_and_refs hCone sig sig.length hσ bodies he.1
    have ⟨heq2, hr2⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone sig.length hσ) body he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2], by simp [subst, coneSimRefs, hr1, hr2]⟩
  | _, _, hσ, .tyApp x _, he | _, _, hσ, .keyApp x _, he | _, _, hσ, .rowApp x _, he
  | _, _, hσ, .fold _ x, he | _, _, hσ, .unfold x, he | _, _, hσ, .tupleGet x _, he
  | _, _, hσ, .instFields x _, he | _, _, hσ, .getField x _, he | _, _, hσ, .getFieldDirect x _, he
  | _, _, hσ, .rowColCount x, he | _, _, hσ, .tableEmpty1 x _, he | _, _, hσ, .tableEmptyFromRow x, he
  | _, _, hσ, .tableLen x, he | _, _, hσ, .tableColCount x, he | _, _, hσ, .tableEmpty x, he
  | _, _, hσ, .allocRef _ x, he | _, _, hσ, .deref x, he | _, _, hσ, .rawArrayLen x, he
  | _, _, hσ, .isAdt _ x, he | _, _, hσ, .isVariant _ _ x, he | _, _, hσ, .sub x _, he | _, _, hσ, .raise x, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone hσ x he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .tuple _ es, he | _, _, hσ, .rawArrayLit _ es, he | _, _, hσ, .adtCtor _ _ _ _ es, he
  | _, _, hσ, .primApp _ es, he | _, _, hσ, .eqStep _ _ _ es, he => by
    have ⟨heq, hr⟩ := remapConeExprList_subst_and_refs hCone hσ es he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .record _ fs, he | _, _, hσ, .rowLit _ fs, he => by
    have ⟨heq, hr⟩ := remapConeExprFields_subst_and_refs hCone hσ fs he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .recExtend base updates, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ base he.1
    have ⟨heq2, hr2⟩ := remapConeExprFields_subst_and_refs hCone hσ updates he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2], by simp [subst, coneSimRefs, hr1, hr2]⟩
  | _, _, hσ, .rowLit1 a b, he | _, _, hσ, .rowGet a b, he | _, _, hσ, .rowHas a b, he
  | _, _, hσ, .rowColNameN a b, he | _, _, hσ, .tableColNameN a b, he | _, _, hσ, .tableRowN a b, he
  | _, _, hσ, .tableAddRow a b, he | _, _, hσ, .tableStack a b, he | _, _, hσ, .tableHConcat a b, he
  | _, _, hσ, .tableDrop a b, he | _, _, hσ, .setRef a b, he | _, _, hσ, .rawArrayOf _ a b, he
  | _, _, hσ, .rawArrayGet a b, he | _, _, hσ, .asTag _ a b, he | _, _, hσ, .seq a b, he
  | _, _, hσ, .tryCatch a b, he | _, _, hσ, .refineCheck _ _ a b, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ a he.1
    have ⟨heq2, hr2⟩ := remapConeExpr_subst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2], by simp [subst, coneSimRefs, hr1, hr2]⟩
  | _, _, hσ, .let_ _ a b, he | _, _, hσ, .refineCast _ _ a b, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ a he.1
    have ⟨heq2, hr2⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone 1 hσ) b he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2], by simp [subst, coneSimRefs, hr1, hr2]⟩
  | _, _, hσ, .tableCell a b c, he | _, _, hσ, .tableCellIndex a b c, he
  | _, _, hσ, .tableReplaceCol a b c, he | _, _, hσ, .tableRename a b c, he
  | _, _, hσ, .rawArraySet a b c, he | _, _, hσ, .if_ a b c, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ a he.1.1
    have ⟨heq2, hr2⟩ := remapConeExpr_subst_and_refs hCone hσ b he.1.2
    have ⟨heq3, hr3⟩ := remapConeExpr_subst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2, heq3], by simp [subst, coneSimRefs, hr1, hr2, hr3]⟩
  | _, _, hσ, .tableLit _ _ _ rows, he => by
    have ⟨heq, hr⟩ := remapConeExprRows_subst_and_refs hCone hσ rows he
    exact ⟨by simp [remapConeExpr, subst, heq], hr⟩
  | _, _, hσ, .tableRow tbl args, he | _, _, hσ, .tableSelect tbl args, he | _, _, hσ, .app tbl args, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ tbl he.1
    have ⟨heq2, hr2⟩ := remapConeExprList_subst_and_refs hCone hσ args he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2], by simp [subst, coneSimRefs, hr1, hr2]⟩
  | _, _, hσ, .cases_ adtId _ _ scrut brs elseBr, he => by
    simp only [coneSimRefs, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ scrut he.1.1.2
    have ⟨heq2, hr2⟩ := remapConeExprBranches_subst_and_refs hCone adtId he.1.1.1 hσ brs he.1.2
    have ⟨heq3, hr3⟩ := remapConeExprOpt_subst_and_refs hCone hσ elseBr he.2
    exact ⟨by simp [remapConeExpr, subst, heq1, heq2, heq3],
      by simp [subst, coneSimRefs, he.1.1.1, hr1, hr2, hr3]⟩

theorem remapConeExprList_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → Expr}
    (hσ : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ∀ (es : List Expr),
      coneSimRefsList allAdts.length canonDefs.length cone es = true →
      substExprs (coneVcAdts cone) σc (remapConeExprList cone es) = remapConeExprList cone (substExprs allAdts σ es) ∧
      coneSimRefsList allAdts.length canonDefs.length cone (substExprs allAdts σ es) = true
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, he => by
    simp only [coneSimRefsList, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ x he.1
    have ⟨heq2, hr2⟩ := remapConeExprList_subst_and_refs hCone hσ xs he.2
    exact ⟨by simp [remapConeExprList, substExprs, heq1, heq2],
      by simp [substExprs, coneSimRefsList, hr1, hr2]⟩

theorem remapConeExprFields_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → Expr}
    (hσ : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ∀ (fs : List (PString × Expr)),
      coneSimRefsFields allAdts.length canonDefs.length cone fs = true →
      substFields (coneVcAdts cone) σc (remapConeExprFields cone fs) = remapConeExprFields cone (substFields allAdts σ fs) ∧
      coneSimRefsFields allAdts.length canonDefs.length cone (substFields allAdts σ fs) = true
  | [], _ => ⟨rfl, rfl⟩
  | (_, x) :: xs, he => by
    simp only [coneSimRefsFields, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone hσ x he.1
    have ⟨heq2, hr2⟩ := remapConeExprFields_subst_and_refs hCone hσ xs he.2
    exact ⟨by simp [remapConeExprFields, substFields, heq1, heq2],
      by simp [substFields, coneSimRefsFields, hr1, hr2]⟩

theorem remapConeExprRows_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → Expr}
    (hσ : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ∀ (rs : List (List Expr)),
      coneSimRefsRows allAdts.length canonDefs.length cone rs = true →
      substRows (coneVcAdts cone) σc (remapConeExprRows cone rs) = remapConeExprRows cone (substRows allAdts σ rs) ∧
      coneSimRefsRows allAdts.length canonDefs.length cone (substRows allAdts σ rs) = true
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, he => by
    simp only [coneSimRefsRows, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExprList_subst_and_refs hCone hσ r he.1
    have ⟨heq2, hr2⟩ := remapConeExprRows_subst_and_refs hCone hσ rs he.2
    exact ⟨by simp [remapConeExprRows, substRows, heq1, heq2],
      by simp [substRows, coneSimRefsRows, hr1, hr2]⟩

theorem remapConeExprBranches_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (adtId : Nat)
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true)
    {σc σ : Nat → Expr} (hσ : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ∀ (bs : List (Nat × Expr)),
      coneSimRefsBranches allAdts.length canonDefs.length cone bs = true →
      substBranches (coneVcAdts cone) (coneRemapAdt cone adtId) σc (remapConeExprBranches cone bs) =
        remapConeExprBranches cone (substBranches allAdts adtId σ bs) ∧
      coneSimRefsBranches allAdts.length canonDefs.length cone (substBranches allAdts adtId σ bs) = true
  | [], _ => ⟨rfl, rfl⟩
  | (vi, b) :: bs, he => by
    simp only [coneSimRefsBranches, Bool.and_eq_true] at he
    have hAr := branchArity_coneVcAdts hCone hAdt vi
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone (branchArity allAdts adtId vi) hσ) b he.1
    have ⟨heq2, hr2⟩ := remapConeExprBranches_subst_and_refs hCone adtId hAdt hσ bs he.2
    exact ⟨by simp [remapConeExprBranches, substBranches, hAr, heq1, heq2],
      by simp [substBranches, coneSimRefsBranches, hr1, hr2]⟩

theorem remapConeExprOpt_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → Expr}
    (hσ : ConeValSubstRel allAdts canonDefs cone σc σ) :
    ∀ (opt : Option Expr),
      coneSimRefsOpt allAdts.length canonDefs.length cone opt = true →
      substOpt (coneVcAdts cone) σc (remapConeExprOpt cone opt) = remapConeExprOpt cone (substOpt allAdts σ opt) ∧
      coneSimRefsOpt allAdts.length canonDefs.length cone (substOpt allAdts σ opt) = true
  | none, _ => ⟨rfl, rfl⟩
  | some e, he => by
    have ⟨heq, hr⟩ := remapConeExpr_subst_and_refs hCone hσ e he
    exact ⟨by simp [remapConeExprOpt, substOpt, heq], hr⟩

theorem remapConeBodies_subst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (sig : List RecSig) (nRec : Nat) {σc σ : Nat → Expr},
      ConeValSubstRel allAdts canonDefs cone σc σ →
      ∀ (bs : List Expr),
        coneSimRefsList allAdts.length canonDefs.length cone bs = true →
        substBodies (coneVcAdts cone) (remapConeRecSigs cone sig) nRec σc (remapConeExprList cone bs) =
          remapConeExprList cone (substBodies allAdts sig nRec σ bs) ∧
        coneSimRefsList allAdts.length canonDefs.length cone (substBodies allAdts sig nRec σ bs) = true
  | _, _, _, _, _, [], _ => ⟨rfl, rfl⟩
  | [], nRec, _, _, hσ, b :: bs, he => by
    simp only [coneSimRefsList, Bool.and_eq_true] at he
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone nRec hσ) b he.1
    have ⟨heq2, hr2⟩ := remapConeBodies_subst_and_refs hCone [] nRec hσ bs he.2
    dsimp only [remapConeRecSigs] at heq2
    exact ⟨by simp [remapConeRecSigs, remapConeExprList, substBodies, heq1, heq2],
      by simp [substBodies, coneSimRefsList, hr1, hr2]⟩
  | (pbs, ps, _) :: ss, nRec, _, _, hσ, b :: bs, he => by
    simp only [coneSimRefsList, Bool.and_eq_true] at he
    have hsh := coneValSubstRel_shiftBinders allAdts canonDefs cone pbs hσ
    have ⟨heq1, hr1⟩ := remapConeExpr_subst_and_refs hCone (coneValSubstRel_liftN hCone (ps.length + nRec) hsh) b he.1
    have ⟨heq2, hr2⟩ := remapConeBodies_subst_and_refs hCone ss nRec hσ bs he.2
    exact ⟨by simp [remapConeRecSigs, remapConeRecSig, remapConeExprList, substBodies, heq1, heq2],
      by simp [substBodies, coneSimRefsList, hr1, hr2]⟩
end

private theorem coneValSubstRel_substEnv {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    {vs : List Expr} (hvs : coneSimRefsList allAdts.length canonDefs.length cone vs = true) :
    ConeValSubstRel allAdts canonDefs cone (substEnv (remapConeExprList cone vs)) (substEnv vs) := by
  rw [remapConeExprList_eq_map]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold substEnv
    simp only [List.length_map]
    by_cases hi : i < vs.length
    · simp [hi]
    · simp [hi, remapConeExpr]
  · unfold substEnv
    by_cases hi : i < vs.length
    · simp only [hi]
      exact (coneSimRefsList_iff_forall _ _ cone vs).mp hvs vs[i] (List.getElem_mem hi)
    · simp [hi, coneSimRefs]

theorem remapConeExpr_substList_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {vs : List Expr} {e : Expr}
    (hvs : coneSimRefsList allAdts.length canonDefs.length cone vs = true)
    (he : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    substList (coneVcAdts cone) (remapConeExprList cone vs) (remapConeExpr cone e) =
      remapConeExpr cone (substList allAdts vs e) ∧
    coneSimRefs allAdts.length canonDefs.length cone (substList allAdts vs e) = true :=
  remapConeExpr_subst_and_refs hCone (coneValSubstRel_substEnv hvs) e he

private theorem mkRecLams_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (sig : List RecSig) (bodies : List Expr)
    (hb : coneSimRefsList nA nD cone bodies = true) :
    mkRecLams (remapConeRecSigs cone sig) (remapConeExprList cone bodies) =
      remapConeExprList cone (mkRecLams sig bodies) ∧
    coneSimRefsList nA nD cone (mkRecLams sig bodies) = true := by
  unfold mkRecLams
  simp only [remapConeRecSigs_length, remapConeExprList_eq_map, List.map_map,
    Function.comp_def, remapConeExpr, remapConePolyArgs]
  refine ⟨trivial, ?_⟩
  rw [coneSimRefsList_iff_forall]
  intro e he
  rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
  exact hb

private theorem lookupFieldExpr_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (k : PString) :
    ∀ (vfs : List (PString × Expr)),
      (lookupFieldExpr (remapConeExprFields cone vfs) k = (lookupFieldExpr vfs k).map (remapConeExpr cone)) ∧
      (∀ fv, coneSimRefsFields nA nD cone vfs = true →
        lookupFieldExpr vfs k = some fv → coneSimRefs nA nD cone fv = true)
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | (k', v) :: rest => by
    have ⟨ih1, ih2⟩ := lookupFieldExpr_remap_and_refs nA nD cone k rest
    dsimp only [remapConeExprFields, lookupFieldExpr]
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte]
      refine ⟨rfl, fun fv hfs hsome => ?_⟩
      rcases Option.some.inj hsome with rfl
      simp only [coneSimRefsFields, Bool.and_eq_true] at hfs
      exact hfs.1
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih1, fun fv hfs hsome => ?_⟩
      simp only [coneSimRefsFields, Bool.and_eq_true] at hfs
      exact ih2 fv hfs.2 hsome

private theorem replaceRecExtendFields_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (uvs : List (PString × Expr)) :
    ∀ (vfs : List (PString × Expr)),
      replaceRecExtendFields (remapConeExprFields cone uvs) (remapConeExprFields cone vfs) =
        remapConeExprFields cone (replaceRecExtendFields uvs vfs) ∧
      (coneSimRefsFields nA nD cone uvs = true →
       coneSimRefsFields nA nD cone vfs = true →
       coneSimRefsFields nA nD cone (replaceRecExtendFields uvs vfs) = true)
  | [] => ⟨rfl, fun _ _ => rfl⟩
  | (k, fv) :: rest => by
    have ⟨ih1, ih2⟩ := replaceRecExtendFields_remap_and_refs nA nD cone uvs rest
    have ⟨hlk, hlkRef⟩ := lookupFieldExpr_remap_and_refs nA nD cone k uvs
    dsimp only [remapConeExprFields, replaceRecExtendFields]
    rw [hlk, ih1]
    cases hlu : lookupFieldExpr uvs k with
    | none =>
      refine ⟨rfl, fun huvs hvfs => ?_⟩
      simp only [coneSimRefsFields, Bool.and_eq_true] at hvfs ⊢
      exact ⟨hvfs.1, ih2 huvs hvfs.2⟩
    | some uv =>
      refine ⟨rfl, fun huvs hvfs => ?_⟩
      simp only [coneSimRefsFields, Bool.and_eq_true] at hvfs ⊢
      exact ⟨hlkRef uv huvs hlu, ih2 huvs hvfs.2⟩

private theorem appendRecExtendFields_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (vfs : List (PString × Expr)) :
    ∀ (uvs : List (PString × Expr)),
      appendRecExtendFields (remapConeExprFields cone vfs) (remapConeExprFields cone uvs) =
        remapConeExprFields cone (appendRecExtendFields vfs uvs) ∧
      (coneSimRefsFields nA nD cone uvs = true →
       coneSimRefsFields nA nD cone (appendRecExtendFields vfs uvs) = true)
  | [] => ⟨rfl, fun _ => rfl⟩
  | (k, uv) :: rest => by
    have ⟨ih1, ih2⟩ := appendRecExtendFields_remap_and_refs nA nD cone vfs rest
    have ⟨hlk, _⟩ := lookupFieldExpr_remap_and_refs nA nD cone k vfs
    dsimp only [remapConeExprFields, appendRecExtendFields]
    rw [hlk]
    cases lookupFieldExpr vfs k with
    | some _ =>
      refine ⟨ih1, fun huvs => ?_⟩
      simp only [coneSimRefsFields, Bool.and_eq_true] at huvs
      exact ih2 huvs.2
    | none =>
      dsimp only [Option.map, remapConeExprFields]
      rw [ih1]
      refine ⟨rfl, fun huvs => ?_⟩
      simp only [coneSimRefsFields, Bool.and_eq_true] at huvs ⊢
      exact ⟨huvs.1, ih2 huvs.2⟩

private theorem mergeRecExtend_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (vfs uvs : List (PString × Expr)) :
    mergeRecExtend (remapConeExprFields cone vfs) (remapConeExprFields cone uvs) =
      remapConeExprFields cone (mergeRecExtend vfs uvs) ∧
    (coneSimRefsFields nA nD cone vfs = true →
     coneSimRefsFields nA nD cone uvs = true →
     coneSimRefsFields nA nD cone (mergeRecExtend vfs uvs) = true) := by
  unfold mergeRecExtend
  have ⟨hr1, hr2⟩ := replaceRecExtendFields_remap_and_refs nA nD cone uvs vfs
  have ⟨ha1, ha2⟩ := appendRecExtendFields_remap_and_refs nA nD cone vfs uvs
  rw [hr1, ha1, ← remapConeExprFields_append]
  exact ⟨rfl, fun hv hu => coneSimRefsFields_append nA nD cone (hr2 hu hv) (ha2 hu)⟩

private theorem wrapPolyApps_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (pArgs : List PolyArg) (e : Expr),
      wrapPolyApps (remapConeExpr cone e) (remapConePolyArgs cone pArgs) =
        remapConeExpr cone (wrapPolyApps e pArgs) ∧
      coneSimRefs nA nD cone (wrapPolyApps e pArgs) = coneSimRefs nA nD cone e
  | [], _ => ⟨rfl, rfl⟩
  | .ty t :: rest, e => wrapPolyApps_remap_and_refs nA nD cone rest (.tyApp e t)
  | .key k :: rest, e => wrapPolyApps_remap_and_refs nA nD cone rest (.keyApp e k)
  | .row s :: rest, e => wrapPolyApps_remap_and_refs nA nD cone rest (.rowApp e s)

private theorem lookupFieldInst_remapConeFieldInsts (cone : ReachableCone) (k : PString) :
    ∀ (insts : List FieldPolyInst),
      lookupFieldInst (remapConeFieldInsts cone insts) k =
        (lookupFieldInst insts k).map (fun (pas, ps) => (remapConePolyArgs cone pas, remapConeTyList cone ps))
  | [] => rfl
  | (k', pas, ps) :: rest => by
    dsimp only [remapConeFieldInsts, lookupFieldInst]
    by_cases hk : (k' == k) = true
    · simp [hk]
    · simp [hk, lookupFieldInst_remapConeFieldInsts cone k rest]

private theorem map_bvar_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (xs : List Nat) :
    xs.map Expr.bvar = remapConeExprList cone (xs.map Expr.bvar) ∧
    coneSimRefsList nA nD cone (xs.map Expr.bvar) = true := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    dsimp only [List.map, remapConeExprList, remapConeExpr, coneSimRefsList, coneSimRefs]
    rw [← ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem applyInstFieldVal_remap_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (pArgs : List PolyArg) (ps : List Ty) (fv : Expr)
    (hfv : coneSimRefs allAdts.length canonDefs.length cone fv = true) :
    applyInstFieldVal (coneVcAdts cone) (remapConePolyArgs cone pArgs) (remapConeTyList cone ps) (remapConeExpr cone fv) =
      remapConeExpr cone (applyInstFieldVal allAdts pArgs ps fv) ∧
    coneSimRefs allAdts.length canonDefs.length cone (applyInstFieldVal allAdts pArgs ps fv) = true := by
  by_cases hmeth : ∃ selfTy fnBody, fv = .methVal selfTy fnBody
  · rcases hmeth with ⟨selfTy, fnBody, rfl⟩
    dsimp only [remapConeExpr, applyInstFieldVal]
    have ⟨hw, hwr⟩ := wrapPolyApps_remap_and_refs allAdts.length canonDefs.length cone pArgs fnBody
    rw [hw]
    dsimp only [coneSimRefs] at hfv ⊢
    rw [hwr]
    exact ⟨rfl, hfv⟩
  · have hnfv : ∀ st b, fv ≠ .methVal st b := fun st b heq => hmeth ⟨st, b, heq⟩
    have hnm : ∀ st b, remapConeExpr cone fv ≠ .methVal st b := by
      intro st b heq
      cases fv with
      | methVal st0 b0 => exact hnfv st0 b0 rfl
      | _ => cases heq
    have hsplit : ∀ (u : Expr) (Δ : Adts) (pa : List PolyArg) (pt : List Ty),
        (∀ st b, u ≠ .methVal st b) →
        applyInstFieldVal Δ pa pt u =
          .lam pt (.app (wrapPolyApps (rename Δ (fun i => i + pt.length) u) pa) ((List.range pt.length).map Expr.bvar)) := by
      intro u Δ pa pt hnu
      cases u with
      | methVal st b => exact False.elim (hnu st b rfl)
      | _ => rfl
    have hren := remapConeExpr_rename hCone (fun i => i + ps.length) fv hfv
    have ⟨hw, hwr⟩ := wrapPolyApps_remap_and_refs allAdts.length canonDefs.length cone pArgs
      (rename allAdts (fun i => i + ps.length) fv)
    have ⟨hbv, hbvr⟩ := map_bvar_remap_and_refs allAdts.length canonDefs.length cone (List.range ps.length)
    rw [hsplit (remapConeExpr cone fv) _ _ _ hnm, hsplit fv _ _ _ hnfv]
    refine ⟨?_, ?_⟩
    · dsimp only [remapConeExpr]
      rw [remapConeTyList_length, hren, hw, ← hbv]
    · dsimp only [coneSimRefs]
      rw [hwr, coneSimRefs_rename, hfv, hbvr]
      rfl

private theorem applyInstFields_remap_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (insts : List FieldPolyInst) :
    ∀ (vfs : List (PString × Expr)),
      coneSimRefsFields allAdts.length canonDefs.length cone vfs = true →
      applyInstFields (coneVcAdts cone) (remapConeFieldInsts cone insts) (remapConeExprFields cone vfs) =
        remapConeExprFields cone (applyInstFields allAdts insts vfs) ∧
      coneSimRefsFields allAdts.length canonDefs.length cone (applyInstFields allAdts insts vfs) = true
  | [], _ => ⟨rfl, rfl⟩
  | (k, fv) :: rest, hvfs => by
    simp only [coneSimRefsFields, Bool.and_eq_true] at hvfs
    have ⟨ih1, ih2⟩ := applyInstFields_remap_and_refs hCone insts rest hvfs.2
    dsimp only [remapConeExprFields, applyInstFields]
    rw [lookupFieldInst_remapConeFieldInsts, ih1]
    cases lookupFieldInst insts k with
    | none =>
      dsimp only [Option.map, coneSimRefsFields]
      rw [hvfs.1, ih2]
      exact ⟨rfl, rfl⟩
    | some pp =>
      rcases pp with ⟨pas, ps⟩
      dsimp only [Option.map, coneSimRefsFields]
      have ⟨ha1, ha2⟩ := applyInstFieldVal_remap_and_refs hCone pas ps fv hvfs.1
      rw [ha1, ha2, ih2]
      exact ⟨rfl, rfl⟩

private theorem bindMethodSelf_remap_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (recVal : Expr) (selfTy : Ty) (fnBody : Expr)
    (hrec : coneSimRefs allAdts.length canonDefs.length cone recVal = true)
    (hbody : coneSimRefs allAdts.length canonDefs.length cone fnBody = true) :
    bindMethodSelf (coneVcAdts cone) (remapConeExpr cone recVal) (remapConeTy cone selfTy) (remapConeExpr cone fnBody) =
      remapConeExpr cone (bindMethodSelf allAdts recVal selfTy fnBody) ∧
    coneSimRefs allAdts.length canonDefs.length cone (bindMethodSelf allAdts recVal selfTy fnBody) = true := by
  by_cases hmu : ∃ b, selfTy = .mu b
  · rcases hmu with ⟨b, rfl⟩
    dsimp only [remapConeTy, bindMethodSelf]
    exact remapConeExpr_substList_and_refs hCone
      (vs := [.fold (.mu b) recVal]) (by simp [coneSimRefsList, coneSimRefs, hrec]) hbody
  · have hns : ∀ (t : Ty) (Δ : Adts) (rv fb : Expr),
        (∀ b, t ≠ .mu b) → bindMethodSelf Δ rv t fb = substList Δ [rv] fb := by
      intro t Δ rv fb hn
      cases t with
      | mu b => exact False.elim (hn b rfl)
      | _ => rfl
    have hn1 : ∀ b, selfTy ≠ .mu b := fun b heq => hmu ⟨b, heq⟩
    have hn2 : ∀ b, remapConeTy cone selfTy ≠ .mu b := by
      intro b heq
      cases selfTy with
      | mu b0 => exact hn1 b0 rfl
      | _ => cases heq
    rw [hns _ _ _ _ hn2, hns _ _ _ _ hn1]
    exact remapConeExpr_substList_and_refs hCone
      (vs := [recVal]) (by simp [coneSimRefsList, hrec]) hbody

private theorem getElem?_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr) (i : Nat),
      (remapConeExprList cone es)[i]? = (es[i]?).map (remapConeExpr cone)
  | es, i => by rw [remapConeExprList_eq_map, List.getElem?_map]

private theorem getElem?_remapConeExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)) (i : Nat),
      (remapConeExprFields cone fs)[i]? = (fs[i]?).map (fun (k, v) => (k, remapConeExpr cone v))
  | [], _ => rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, i + 1 => getElem?_remapConeExprFields cone rest i

private theorem getElem?_remapConeExprRows (cone : ReachableCone) :
    ∀ (rs : List (List Expr)) (i : Nat),
      (remapConeExprRows cone rs)[i]? = (rs[i]?).map (remapConeExprList cone)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => getElem?_remapConeExprRows cone rest i

private theorem getElem?_remapConeRecSigs (cone : ReachableCone) :
    ∀ (ss : List RecSig) (i : Nat),
      (remapConeRecSigs cone ss)[i]? = (ss[i]?).map (remapConeRecSig cone)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => getElem?_remapConeRecSigs cone rest i

private theorem getElem?_remapConeTyList (cone : ReachableCone) :
    ∀ (ts : List Ty) (i : Nat),
      (remapConeTyList cone ts)[i]? = (ts[i]?).map (remapConeTy cone)
  | ts, i => by rw [remapConeTyList_eq_map, List.getElem?_map]

private theorem coneSimRefsRows_getElem? {nA nD : Nat} {cone : ReachableCone}
    {rows : List (List Expr)} {i : Nat} {r : List Expr}
    (hrows : coneSimRefsRows nA nD cone rows = true) (hget : rows[i]? = some r) :
    coneSimRefsList nA nD cone r = true := by
  induction rows generalizing i with
  | nil => cases hget
  | cons hd tl ih =>
    simp only [coneSimRefsRows, Bool.and_eq_true] at hrows
    cases i with
    | zero => cases hget; exact hrows.1
    | succ j => exact ih hrows.2 (by simpa using hget)

private theorem coneSimRefsList_getElem? {nA nD : Nat} {cone : ReachableCone}
    {es : List Expr} {i : Nat} {v : Expr}
    (hes : coneSimRefsList nA nD cone es = true) (hget : es[i]? = some v) :
    coneSimRefs nA nD cone v = true :=
  (coneSimRefsList_iff_forall nA nD cone es).mp hes v (List.mem_of_getElem? hget)

private theorem zip_remapConeExprList_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (cols : List PString) (vs : List Expr),
      cols.zip (remapConeExprList cone vs) = remapConeExprFields cone (cols.zip vs) ∧
      (coneSimRefsList nA nD cone vs = true → coneSimRefsFields nA nD cone (cols.zip vs) = true)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | _ :: _, [] => ⟨rfl, fun _ => rfl⟩
  | c :: cs, v :: vs => by
    have ⟨ih1, ih2⟩ := zip_remapConeExprList_and_refs nA nD cone cs vs
    simp only [remapConeExprList, List.zip_cons_cons, remapConeExprFields]
    rw [ih1]
    refine ⟨rfl, fun hvs => ?_⟩
    simp only [coneSimRefsList, coneSimRefsFields, Bool.and_eq_true] at hvs ⊢
    exact ⟨hvs.1, ih2 hvs.2⟩

private theorem evalRowColNameN_remap (cone : ReachableCone) (vfs : List (PString × Expr)) (nv : NumVal) :
    evalRowColNameN (remapConeExprFields cone vfs) nv = evalRowColNameN vfs nv := by
  unfold evalRowColNameN
  rw [remapConeExprFields_length]
  cases checkExactIndex nv vfs.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_remapConeExprFields]
    cases vfs[i]? with
    | none => rfl
    | some p => cases p; rfl

private theorem evalTableRowN_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List Expr)) (nv : NumVal) :
    evalTableRowN cols (remapConeExprRows cone rows) nv =
      (evalTableRowN cols rows nv).map (remapConeExprFields cone) ∧
    (∀ outFs, coneSimRefsRows nA nD cone rows = true →
      evalTableRowN cols rows nv = .ok outFs → coneSimRefsFields nA nD cone outFs = true) := by
  unfold evalTableRowN
  rw [remapConeExprRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_remapConeExprRows]
    cases hr : rows[i]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r =>
      dsimp only [Option.map, Except.map]
      have ⟨hz1, hz2⟩ := zip_remapConeExprList_and_refs nA nD cone cols r
      rw [hz1]
      refine ⟨rfl, fun outFs hrows hok => ?_⟩
      cases hok
      exact hz2 (coneSimRefsRows_getElem? hrows hr)

private theorem evalTableCell_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List Expr)) (nv : NumVal) (k : PString) :
    evalTableCell cols (remapConeExprRows cone rows) nv k =
      (evalTableCell cols rows nv k).map (remapConeExpr cone) ∧
    (∀ cell, coneSimRefsRows nA nD cone rows = true →
      evalTableCell cols rows nv k = .ok cell → coneSimRefs nA nD cone cell = true) := by
  unfold evalTableCell
  rw [remapConeExprRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_remapConeExprRows]
    cases findColIdx cols k with
    | none =>
      cases rows[i]? <;> exact ⟨rfl, fun _ _ h => by cases h⟩
    | some j =>
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_remapConeExprList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          refine ⟨rfl, fun c hrows hok => ?_⟩
          cases hok
          exact coneSimRefsList_getElem? (coneSimRefsRows_getElem? hrows hr) hcell

private theorem evalTableCellIndex_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List Expr)) (rnv cnv : NumVal) :
    evalTableCellIndex cols (remapConeExprRows cone rows) rnv cnv =
      (evalTableCellIndex cols rows rnv cnv).map (remapConeExpr cone) ∧
    (∀ cell, coneSimRefsRows nA nD cone rows = true →
      evalTableCellIndex cols rows rnv cnv = .ok cell → coneSimRefs nA nD cone cell = true) := by
  unfold evalTableCellIndex
  rw [remapConeExprRows_length]
  cases checkExactIndex rnv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    cases checkExactIndex cnv cols.length with
    | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
    | ok j =>
      dsimp only
      rw [getElem?_remapConeExprRows]
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_remapConeExprList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          refine ⟨rfl, fun c hrows hok => ?_⟩
          cases hok
          exact coneSimRefsList_getElem? (coneSimRefsRows_getElem? hrows hr) hcell

private theorem evalTableRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (vs : List Expr) :
    evalTableRow cols (remapConeExprList cone vs) =
      (evalTableRow cols vs).map (remapConeExprFields cone) ∧
    (∀ outFs, coneSimRefsList nA nD cone vs = true →
      evalTableRow cols vs = .ok outFs → coneSimRefsFields nA nD cone outFs = true) := by
  unfold evalTableRow
  rw [remapConeExprList_length]
  have ⟨hz1, hz2⟩ := zip_remapConeExprList_and_refs nA nD cone cols vs
  by_cases hlen : (cols.length == vs.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    rw [hz1]
    exact ⟨rfl, fun _ hvs hok => by cases hok; exact hz2 hvs⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ h => by cases h⟩

private theorem fields_fst_snd_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (vfs : List (PString × Expr)),
      (remapConeExprFields cone vfs).map Prod.fst = vfs.map Prod.fst ∧
      (remapConeExprFields cone vfs).map Prod.snd = remapConeExprList cone (vfs.map Prod.snd) ∧
      (coneSimRefsFields nA nD cone vfs = true → coneSimRefsList nA nD cone (vfs.map Prod.snd) = true)
  | [] => ⟨rfl, rfl, fun _ => rfl⟩
  | (k, v) :: rest => by
    have ⟨ih1, ih2, ih3⟩ := fields_fst_snd_remap_and_refs nA nD cone rest
    dsimp only [remapConeExprFields, List.map, remapConeExprList]
    rw [ih1, ih2]
    refine ⟨rfl, rfl, fun hfs => ?_⟩
    simp only [coneSimRefsFields, coneSimRefsList, Bool.and_eq_true] at hfs ⊢
    exact ⟨hfs.1, ih3 hfs.2⟩

private theorem evalTableAddRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List Expr)) (vfs : List (PString × Expr)) :
    evalTableAddRow cols (remapConeExprRows cone rows) (remapConeExprFields cone vfs) =
      (evalTableAddRow cols rows vfs).map (remapConeExprRows cone) ∧
    (∀ outRows, coneSimRefsRows nA nD cone rows = true →
      coneSimRefsFields nA nD cone vfs = true →
      evalTableAddRow cols rows vfs = .ok outRows →
      coneSimRefsRows nA nD cone outRows = true) := by
  unfold evalTableAddRow
  have ⟨hfst, hsnd, hrefs⟩ := fields_fst_snd_remap_and_refs nA nD cone vfs
  rw [hfst, hsnd]
  by_cases hcond : (vfs.map Prod.fst == cols) = true
  · simp only [hcond, ↓reduceIte, Except.map]
    rw [remapConeExprRows_append]
    refine ⟨rfl, fun _ hrows hvfs hok => ?_⟩
    cases hok
    exact coneSimRefsRows_append nA nD cone hrows (by simp [coneSimRefsRows, hrefs hvfs])
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩

private theorem projectRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (row : List Expr) :
    ∀ (js : List Nat),
      projectRow (remapConeExprList cone row) js = (projectRow row js).map (remapConeExprList cone) ∧
      (∀ r', coneSimRefsList nA nD cone row = true →
        projectRow row js = some r' → coneSimRefsList nA nD cone r' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | j :: js => by
    have ⟨ih1, ih2⟩ := projectRow_remap_and_refs nA nD cone row js
    dsimp only [projectRow]
    rw [getElem?_remapConeExprList, ih1]
    cases hj : row[j]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some cell =>
      cases hp : projectRow row js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some cells =>
        refine ⟨rfl, fun _ hrow hsome => ?_⟩
        cases hsome
        simp [coneSimRefsList, coneSimRefsList_getElem? hrow hj, ih2 cells hrow hp]

private theorem projectRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (js : List Nat) :
    ∀ (rows : List (List Expr)),
      projectRows (remapConeExprRows cone rows) js = (projectRows rows js).map (remapConeExprRows cone) ∧
      (∀ rs', coneSimRefsRows nA nD cone rows = true →
        projectRows rows js = some rs' → coneSimRefsRows nA nD cone rs' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := projectRow_remap_and_refs nA nD cone r js
    have ⟨ihs1, ihs2⟩ := projectRows_remap_and_refs nA nD cone js rs
    dsimp only [remapConeExprRows, projectRows]
    rw [ihr1, ihs1]
    cases hpr : projectRow r js with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r' =>
      cases hps : projectRows rs js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some rs' =>
        refine ⟨rfl, fun _ hrows hsome => ?_⟩
        cases hsome
        simp only [coneSimRefsRows, Bool.and_eq_true] at hrows ⊢
        exact ⟨ihr2 r' hrows.1 hpr, ihs2 rs' hrows.2 hps⟩

private theorem evalTableStack_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) :
    evalTableStack cols1 (remapConeExprRows cone rows1) cols2 (remapConeExprRows cone rows2) =
      (evalTableStack cols1 rows1 cols2 rows2).map (remapConeExprRows cone) ∧
    (∀ outRows, coneSimRefsRows nA nD cone rows1 = true →
      coneSimRefsRows nA nD cone rows2 = true →
      evalTableStack cols1 rows1 cols2 rows2 = .ok outRows →
      coneSimRefsRows nA nD cone outRows = true) := by
  unfold evalTableStack
  by_cases hlen : (cols1.length != cols2.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases evalTableColIdxs cols2 cols1 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some perm =>
      dsimp only
      have ⟨hp1, hp2⟩ := projectRows_remap_and_refs nA nD cone perm rows2
      rw [hp1]
      cases hpr : projectRows rows2 perm with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rows2' =>
        dsimp only [Option.map, Except.map]
        rw [remapConeExprRows_append]
        refine ⟨rfl, fun _ hr1 hr2 hok => ?_⟩
        cases hok
        exact coneSimRefsRows_append nA nD cone hr1 (hp2 rows2' hr2 hpr)

private theorem hconcatRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs1 rs2 : List (List Expr)),
      hconcatRows (remapConeExprRows cone rs1) (remapConeExprRows cone rs2) =
        (hconcatRows rs1 rs2).map (remapConeExprRows cone) ∧
      (∀ outRows, coneSimRefsRows nA nD cone rs1 = true →
        coneSimRefsRows nA nD cone rs2 = true →
        hconcatRows rs1 rs2 = some outRows →
        coneSimRefsRows nA nD cone outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r1 :: rs1, r2 :: rs2 => by
    have ⟨ih1, ih2⟩ := hconcatRows_remap_and_refs nA nD cone rs1 rs2
    dsimp only [remapConeExprRows, hconcatRows]
    rw [ih1]
    cases hhc : hconcatRows rs1 rs2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some rest =>
      dsimp only [Option.map, remapConeExprRows]
      rw [remapConeExprList_append]
      refine ⟨rfl, fun _ hr1 hr2 hsome => ?_⟩
      cases hsome
      simp only [coneSimRefsRows, Bool.and_eq_true] at hr1 hr2 ⊢
      exact ⟨coneSimRefsList_append nA nD cone hr1.1 hr2.1, ih2 rest hr1.2 hr2.2 hhc⟩

private theorem evalTableHConcat_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) :
    evalTableHConcat cols1 (remapConeExprRows cone rows1) cols2 (remapConeExprRows cone rows2) =
      (evalTableHConcat cols1 rows1 cols2 rows2).map (remapConeExprRows cone) ∧
    (∀ outRows, coneSimRefsRows nA nD cone rows1 = true →
      coneSimRefsRows nA nD cone rows2 = true →
      evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows →
      coneSimRefsRows nA nD cone outRows = true) := by
  unfold evalTableHConcat
  by_cases hdisj : (!(cols2.all (fun c => !(cols1.contains c)))) = true
  · simp only [hdisj, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
    have ⟨hh1, hh2⟩ := hconcatRows_remap_and_refs nA nD cone rows1 rows2
    rw [hh1]
    cases hhc : hconcatRows rows1 rows2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some outRows =>
      exact ⟨rfl, fun _ hr1 hr2 hok => by cases hok; exact hh2 _ hr1 hr2 hhc⟩

private theorem replaceColInRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (j : Nat) (v : Expr) (r : List Expr),
      replaceColInRow j (remapConeExpr cone v) (remapConeExprList cone r) =
        (replaceColInRow j v r).map (remapConeExprList cone) ∧
      (∀ r', coneSimRefs nA nD cone v = true →
        coneSimRefsList nA nD cone r = true →
        replaceColInRow j v r = some r' →
        coneSimRefsList nA nD cone r' = true)
  | j, _, [] => by cases j <;> exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | 0, _, _ :: cs => by
    refine ⟨rfl, fun _ hv hcs hsome => ?_⟩
    cases hsome
    simp only [coneSimRefsList, Bool.and_eq_true] at hcs ⊢
    exact ⟨hv, hcs.2⟩
  | j + 1, v, c :: cs => by
    have ⟨ih1, ih2⟩ := replaceColInRow_remap_and_refs nA nD cone j v cs
    dsimp only [remapConeExprList, replaceColInRow]
    rw [ih1]
    cases hrep : replaceColInRow j v cs with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some cs' =>
      refine ⟨rfl, fun _ hv hcs hsome => ?_⟩
      cases hsome
      simp only [coneSimRefsList, Bool.and_eq_true] at hcs ⊢
      exact ⟨hcs.1, ih2 cs' hv hcs.2 hrep⟩

private theorem replaceColInRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (j : Nat) :
    ∀ (rows vRows : List (List Expr)),
      replaceColInRows j (remapConeExprRows cone rows) (remapConeExprRows cone vRows) =
        (replaceColInRows j rows vRows).map (remapConeExprRows cone) ∧
      (∀ outRows, coneSimRefsRows nA nD cone rows = true →
        coneSimRefsRows nA nD cone vRows = true →
        replaceColInRows j rows vRows = some outRows →
        coneSimRefsRows nA nD cone outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, (_ :: _ :: _) :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r :: rs, [v] :: vrs => by
    have ⟨ihr1, ihr2⟩ := replaceColInRow_remap_and_refs nA nD cone j v r
    have ⟨ihs1, ihs2⟩ := replaceColInRows_remap_and_refs nA nD cone j rs vrs
    dsimp only [remapConeExprRows, remapConeExprList, replaceColInRows]
    rw [ihr1, ihs1]
    cases hpr : replaceColInRow j v r with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some r' =>
      cases hps : replaceColInRows j rs vrs with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rs' =>
        refine ⟨rfl, fun _ hrows hvrows hsome => ?_⟩
        cases hsome
        simp only [coneSimRefsRows, coneSimRefsList, Bool.and_true, Bool.and_eq_true] at hrows hvrows ⊢
        exact ⟨ihr2 r' hvrows.1 hrows.1 hpr, ihs2 rs' hrows.2 hvrows.2 hps⟩

private theorem list_set_remapConeTyList (cone : ReachableCone) :
    ∀ (ts : List Ty) (j : Nat) (t : Ty),
      (remapConeTyList cone ts).set j (remapConeTy cone t) =
        remapConeTyList cone (ts.set j t)
  | ts, j, t => by simp [remapConeTyList_eq_map, List.map_set]

private theorem evalTableReplaceCol_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString)
    (vCols : List PString) (vHints : List Ty) (vRows : List (List Expr)) :
    evalTableReplaceCol cols (remapConeTyList cone hintTys) (remapConeExprRows cone rows) k
      vCols (remapConeTyList cone vHints) (remapConeExprRows cone vRows) =
      (evalTableReplaceCol cols hintTys rows k vCols vHints vRows).map
        (fun (hs, rs) => (remapConeTyList cone hs, remapConeExprRows cone rs)) ∧
    (∀ outH outR, coneSimRefsRows nA nD cone rows = true →
      coneSimRefsRows nA nD cone vRows = true →
      evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outH, outR) →
      coneSimRefsRows nA nD cone outR = true) := by
  unfold evalTableReplaceCol
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some j =>
    by_cases hvc : (vCols.length != 1) = true
    · simp only [hvc, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ⟨hr1, hr2⟩ := replaceColInRows_remap_and_refs nA nD cone j rows vRows
      rw [hr1]
      cases hrep : replaceColInRows j rows vRows with
      | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
      | some outRows =>
        dsimp only [Option.map, Except.map]
        refine ⟨?_, fun _ _ hrows hvrows hok => by cases hok; exact hr2 _ hrows hvrows hrep⟩
        cases vHints with
        | nil =>
          dsimp only [remapConeTyList]
          have hset := list_set_remapConeTyList cone hintTys j .top
          dsimp only [remapConeTy] at hset
          rw [hset]
        | cons vh rest =>
          cases rest with
          | nil =>
            dsimp only [remapConeTyList]
            rw [list_set_remapConeTyList]
          | cons v2 rest2 =>
            dsimp only [remapConeTyList]
            have hset := list_set_remapConeTyList cone hintTys j .top
            dsimp only [remapConeTy] at hset
            rw [hset]

private theorem dropIdxList_remapConeTyList (cone : ReachableCone) :
    ∀ (j : Nat) (ts : List Ty),
      dropIdxList j (remapConeTyList cone ts) = remapConeTyList cone (dropIdxList j ts)
  | j, [] => by cases j <;> rfl
  | 0, _ :: _ => rfl
  | j + 1, t :: ts => congrArg (remapConeTy cone t :: ·) (dropIdxList_remapConeTyList cone j ts)

private theorem dropIdxList_remapConeExprList_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (j : Nat) (es : List Expr),
      dropIdxList j (remapConeExprList cone es) = remapConeExprList cone (dropIdxList j es) ∧
      (coneSimRefsList nA nD cone es = true → coneSimRefsList nA nD cone (dropIdxList j es) = true)
  | j, [] => by cases j <;> exact ⟨rfl, fun _ => rfl⟩
  | 0, _ :: xs => ⟨rfl, fun h => by simp only [coneSimRefsList, Bool.and_eq_true] at h; exact h.2⟩
  | j + 1, x :: xs => by
    have ⟨ih1, ih2⟩ := dropIdxList_remapConeExprList_and_refs nA nD cone j xs
    dsimp only [remapConeExprList, dropIdxList]
    rw [ih1]
    refine ⟨rfl, fun h => ?_⟩
    simp only [coneSimRefsList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih2 h.2⟩

private theorem map_dropIdxList_remapConeExprRows_and_refs (nA nD : Nat) (cone : ReachableCone) (j : Nat) :
    ∀ (rows : List (List Expr)),
      (remapConeExprRows cone rows).map (dropIdxList j) = remapConeExprRows cone (rows.map (dropIdxList j)) ∧
      (coneSimRefsRows nA nD cone rows = true → coneSimRefsRows nA nD cone (rows.map (dropIdxList j)) = true)
  | [] => ⟨rfl, fun _ => rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := dropIdxList_remapConeExprList_and_refs nA nD cone j r
    have ⟨ihs1, ihs2⟩ := map_dropIdxList_remapConeExprRows_and_refs nA nD cone j rs
    dsimp only [remapConeExprRows, List.map]
    rw [ihr1, ihs1]
    refine ⟨rfl, fun h => ?_⟩
    simp only [coneSimRefsRows, Bool.and_eq_true] at h ⊢
    exact ⟨ihr2 h.1, ihs2 h.2⟩

private theorem evalTableDrop_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString) :
    evalTableDrop cols (remapConeTyList cone hintTys) (remapConeExprRows cone rows) k =
      (evalTableDrop cols hintTys rows k).map
        (fun (cs, hs, rs) => (cs, remapConeTyList cone hs, remapConeExprRows cone rs)) ∧
    (∀ outC outH outR, coneSimRefsRows nA nD cone rows = true →
      evalTableDrop cols hintTys rows k = .ok (outC, outH, outR) →
      coneSimRefsRows nA nD cone outR = true) := by
  unfold evalTableDrop
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some j =>
    dsimp only [Except.map]
    have ⟨hm1, hm2⟩ := map_dropIdxList_remapConeExprRows_and_refs nA nD cone j rows
    rw [dropIdxList_remapConeTyList, hm1]
    exact ⟨rfl, fun _ _ _ hrows hok => by cases hok; exact hm2 hrows⟩

private theorem extractStrList_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr),
      extractStrList (remapConeExprList cone es) = extractStrList es
  | [] => rfl
  | x :: xs => by
    cases x with
    | lit l =>
      cases l with
      | str s =>
        dsimp only [remapConeExprList, remapConeExpr, extractStrList]
        rw [extractStrList_remapConeExprList cone xs]
      | _ => rfl
    | _ => rfl

private theorem evalTableSelect_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (vs : List Expr) :
    evalTableSelect cols (remapConeTyList cone hintTys) (remapConeExprRows cone rows) (remapConeExprList cone vs) =
      (evalTableSelect cols hintTys rows vs).map
        (fun (cs, hs, rs) => (cs, remapConeTyList cone hs, remapConeExprRows cone rs)) ∧
    (∀ outC outH outR, coneSimRefsRows nA nD cone rows = true →
      evalTableSelect cols hintTys rows vs = .ok (outC, outH, outR) →
      coneSimRefsRows nA nD cone outR = true) := by
  unfold evalTableSelect
  rw [extractStrList_remapConeExprList]
  cases extractStrList vs with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some cs =>
    by_cases hbad : (cs.isEmpty || !(distinctStrings cs)) = true
    · simp only [hbad, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases evalTableColIdxs cols cs with
      | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
      | some idxs =>
        have ⟨hp1, hp2⟩ := projectRows_remap_and_refs nA nD cone idxs rows
        dsimp only
        rw [hp1]
        cases hpr : projectRows rows idxs with
        | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
        | some outRows =>
          dsimp only [Option.map, Except.map]
          have hhints : idxs.map (fun j => (remapConeTyList cone hintTys)[j]?.getD .top) =
              remapConeTyList cone (idxs.map (fun j => hintTys[j]?.getD .top)) := by
            simp only [remapConeTyList_eq_map, List.map_map]
            refine List.map_congr_left (fun j _ => ?_)
            dsimp only [Function.comp]
            rw [List.getElem?_map]
            cases hintTys[j]? <;> rfl
          rw [hhints]
          exact ⟨rfl, fun _ _ _ hrows hok => by cases hok; exact hp2 _ hrows hpr⟩

private theorem beq_coneRemapAdt {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) (a b : Nat) :
    (coneRemapAdt cone a == coneRemapAdt cone b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : coneRemapAdt cone a ≠ coneRemapAdt cone b := fun heq => h (hAdt a b heq)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem isAdtMatch_remap {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (adtId : Nat) (v : Expr) :
    isAdtMatch (coneRemapAdt cone adtId) (remapConeExpr cone v) = isAdtMatch adtId v := by
  unfold isAdtMatch
  rw [peelWrappers_remapConeExpr]
  generalize peelWrappers v = u
  cases u with
  | adtCtor a _ _ opt _ =>
    cases opt with
    | none => rfl
    | some _ => exact beq_coneRemapAdt hAdt a adtId
  | _ => rfl

private theorem isVariantMatch_remap {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (adtId varIdx : Nat) (v : Expr) :
    isVariantMatch (coneRemapAdt cone adtId) varIdx (remapConeExpr cone v) =
      isVariantMatch adtId varIdx v := by
  unfold isVariantMatch
  rw [peelWrappers_remapConeExpr]
  generalize peelWrappers v = u
  cases u with
  | adtCtor a c _ opt _ =>
    cases opt with
    | none => rfl
    | some _ =>
      dsimp only [remapConeExpr]
      rw [beq_coneRemapAdt hAdt a adtId]
  | _ => rfl

private theorem peelFold_coneSimRefs_aux (nA nD : Nat) (cone : ReachableCone) :
    ∀ (n : Nat) (e : Expr),
      wrapperDepth e ≤ n →
      coneSimRefs nA nD cone e = true →
      coneSimRefs nA nD cone (peelFold e) = true
  | 0, e, hle, h => by
    cases e <;> first | exact h | (simp [wrapperDepth] at hle)
  | n + 1, e, hle, h => by
    cases e with
    | fold _ x =>
      dsimp only [peelFold]
      exact peelFold_coneSimRefs_aux nA nD cone n x (by simp [wrapperDepth] at hle; omega) h
    | _ => exact h

private theorem extractGroundVal_remap_and_refs {cone : ReachableCone}
    (nA nD : Nat)
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (tag : GroundTag) (s : Expr) :
    extractGroundVal (remapConeGroundTag cone tag) (remapConeExpr cone s) =
      (extractGroundVal tag s).map (remapConeExpr cone) ∧
    (∀ w, coneSimRefs nA nD cone s = true →
      extractGroundVal tag s = some w → coneSimRefs nA nD cone w = true) := by
  cases tag with
  | num =>
    dsimp only [remapConeGroundTag, extractGroundVal]
    rw [peelWrappers_remapConeExpr]
    generalize peelWrappers s = u
    cases u with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | str =>
    dsimp only [remapConeGroundTag, extractGroundVal]
    rw [peelWrappers_remapConeExpr]
    generalize peelWrappers s = u
    cases u with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | bool =>
    dsimp only [remapConeGroundTag, extractGroundVal]
    rw [peelWrappers_remapConeExpr]
    generalize peelWrappers s = u
    cases u with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | nothing =>
    dsimp only [remapConeGroundTag, extractGroundVal]
    rw [peelWrappers_remapConeExpr]
    generalize peelWrappers s = u
    cases u with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | adt0 adtId =>
    dsimp only [remapConeGroundTag, extractGroundVal]
    rw [peelFold_remapConeExpr]
    have hpf : coneSimRefs nA nD cone s = true → coneSimRefs nA nD cone (peelFold s) = true :=
      peelFold_coneSimRefs_aux nA nD cone (wrapperDepth s) s (Nat.le_refl _)
    generalize peelFold s = u at hpf ⊢
    cases u with
    | adtCtor a varIdx tyArgs opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some id =>
        dsimp only [remapConeExpr]
        rw [beq_coneRemapAdt hAdt a adtId]
        by_cases hm : (a == adtId) = true
        · simp only [hm, ↓reduceIte]
          dsimp only [Option.map, remapConeExpr]
          exact ⟨rfl, fun _ hs hsome => by cases hsome; exact hpf hs⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, fun _ _ h => by cases h⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩

private theorem findCasesBranch_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (target : Nat) :
    ∀ (brs : List (Nat × Expr)),
      findCasesBranch (remapConeExprBranches cone brs) target =
        (findCasesBranch brs target).map (remapConeExpr cone) ∧
      (∀ body, coneSimRefsBranches nA nD cone brs = true →
        findCasesBranch brs target = some body → coneSimRefs nA nD cone body = true)
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | (vi, b) :: rest => by
    have ⟨ih1, ih2⟩ := findCasesBranch_remap_and_refs nA nD cone target rest
    dsimp only [remapConeExprBranches, findCasesBranch]
    by_cases hvi : (vi == target) = true
    · simp only [hvi, ↓reduceIte]
      dsimp only [Option.map]
      refine ⟨rfl, fun _ hbrs hsome => ?_⟩
      cases hsome
      simp only [coneSimRefsBranches, Bool.and_eq_true] at hbrs
      exact hbrs.1
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih1, fun body hbrs hsome => ?_⟩
      simp only [coneSimRefsBranches, Bool.and_eq_true] at hbrs
      exact ih2 body hbrs.2 hsome

def mapConeStepOut (cone : ReachableCone) :
    Option (Store × Nat × StepOutcome) → Option (Store × Nat × StepOutcome)
  | some (σ', a1, .step e') => some (σ', a1, .step (remapConeExpr cone e'))
  | some (σ', a1, .err err optV) => some (σ', a1, .err err (remapConeExprOpt cone optV))
  | none => none

def mapConeArgStep (cone : ReachableCone) : ArgStepResult → ArgStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vs e' rest =>
    .stepped σ' a1 (remapConeExprList cone vs) (remapConeExpr cone e') (remapConeExprList cone rest)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeExprOpt cone optV)
  | .stuck => .stuck

def mapConeFieldStep (cone : ReachableCone) : FieldStepResult → FieldStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vfs k e' rest =>
    .stepped σ' a1 (remapConeExprFields cone vfs) k (remapConeExpr cone e') (remapConeExprFields cone rest)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeExprOpt cone optV)
  | .stuck => .stuck

def mapConeRowStep (cone : ReachableCone) : RowStepResult → RowStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vrows vs e' restCells restRows =>
    .stepped σ' a1 (remapConeExprRows cone vrows) (remapConeExprList cone vs)
      (remapConeExpr cone e') (remapConeExprList cone restCells) (remapConeExprRows cone restRows)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeExprOpt cone optV)
  | .stuck => .stuck

def ConeStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : Store) (a0 : Nat) (e : Expr) : Prop :=
  rtStoreFree defPure e = true →
  coneSimRefs allAdts.length canonDefs.length cone e = true →
  stepFn (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExpr cone e) =
    mapConeStepOut cone (stepFn allAdts canonDefs σ a0 e) ∧
  ∀ σ' a1 e',
    stepFn allAdts canonDefs σ a0 e = some (σ', a1, .step e') →
    coneSimRefs allAdts.length canonDefs.length cone e' = true

def ConeArgStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : Store) (a0 : Nat) (es : List Expr) : Prop :=
  exprListStoreFreeParam true defPure es = true →
  coneSimRefsList allAdts.length canonDefs.length cone es = true →
  stepArgList (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExprList cone es) =
    mapConeArgStep cone (stepArgList allAdts canonDefs σ a0 es) ∧
  ∀ σ' a1 vs e' rest,
    stepArgList allAdts canonDefs σ a0 es = .stepped σ' a1 vs e' rest →
    coneSimRefsList allAdts.length canonDefs.length cone (vs ++ e' :: rest) = true

def ConeFieldStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : Store) (a0 : Nat) (fs : List (PString × Expr)) : Prop :=
  exprFieldsStoreFreeParam true defPure fs = true →
  coneSimRefsFields allAdts.length canonDefs.length cone fs = true →
  stepFieldList (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExprFields cone fs) =
    mapConeFieldStep cone (stepFieldList allAdts canonDefs σ a0 fs) ∧
  ∀ σ' a1 vfs k e' rest,
    stepFieldList allAdts canonDefs σ a0 fs = .stepped σ' a1 vfs k e' rest →
    coneSimRefsFields allAdts.length canonDefs.length cone (vfs ++ (k, e') :: rest) = true

def ConeRowStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : Store) (a0 : Nat) (rs : List (List Expr)) : Prop :=
  exprRowsStoreFreeParam true defPure rs = true →
  coneSimRefsRows allAdts.length canonDefs.length cone rs = true →
  stepRowList (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExprRows cone rs) =
    mapConeRowStep cone (stepRowList allAdts canonDefs σ a0 rs) ∧
  ∀ σ' a1 vrows vs e' restCells restRows,
    stepRowList allAdts canonDefs σ a0 rs = .stepped σ' a1 vrows vs e' restCells restRows →
    coneSimRefsRows allAdts.length canonDefs.length cone (vrows ++ (vs ++ e' :: restCells) :: restRows) = true

private theorem lift_coneStep_ctx
    {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    {σ : Store} {a0 : Nat} {x : Expr}
    (Fc F : Expr → Expr)
    (hF : ∀ u, Fc (remapConeExpr cone u) = remapConeExpr cone (F u))
    (hrefF : ∀ u, coneSimRefs allAdts.length canonDefs.length cone u = true →
      coneSimRefs allAdts.length canonDefs.length cone (F u) = true)
    (ih : stepFn (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExpr cone x) =
      mapConeStepOut cone (stepFn allAdts canonDefs σ a0 x) ∧
      ∀ σ' a1 x', stepFn allAdts canonDefs σ a0 x = some (σ', a1, .step x') →
        coneSimRefs allAdts.length canonDefs.length cone x' = true) :
    (match stepFn (coneVcAdts cone) (coneVcDefs cone) σ a0 (remapConeExpr cone x) with
     | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (Fc u))
     | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
     | none => none) =
    mapConeStepOut cone
      (match stepFn allAdts canonDefs σ a0 x with
       | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (F u))
       | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
       | none => none) ∧
    ∀ σ' a1 e',
      (match stepFn allAdts canonDefs σ a0 x with
       | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (F u))
       | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
       | none => none) = some (σ', a1, StepOutcome.step e') →
      coneSimRefs allAdts.length canonDefs.length cone e' = true := by
  rw [ih.1]
  cases hs : stepFn allAdts canonDefs σ a0 x with
  | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | some res =>
    rcases res with ⟨σ1, a2, out⟩
    cases out with
    | step u =>
      dsimp only [mapConeStepOut]
      rw [hF u]
      refine ⟨rfl, fun _ _ _ h => ?_⟩
      cases h
      exact hrefF u (ih.2 σ1 a2 u hs)
    | err err optV =>
      exact ⟨rfl, fun _ _ _ h => by cases h⟩

private theorem coneStep_gvar {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (σ : Store) (a0 i : Nat) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.gvar i) := by
  intro _ href
  dsimp only [coneSimRefs] at href
  by_cases hIn : coneHasDef cone i = true
  · obtain ⟨d, hd, hvcD, hbody⟩ := hCone.def_in i hIn
    dsimp only [remapConeExpr, stepFn, remapConeDefEntry] at hvcD ⊢
    rw [hvcD, hd]
    refine ⟨rfl, fun _ _ _ hs => ?_⟩
    cases hs
    exact coneExprRefsIn_implies_coneSimRefs _ _ cone d.body hbody
  · have hOut : coneHasDef cone i = false := Bool.eq_false_iff.mpr hIn
    rw [hOut, Bool.or_false, decide_eq_true_eq] at href
    dsimp only [remapConeExpr, stepFn]
    rw [hCone.def_out i hOut, List.getElem?_eq_none href]
    exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_letrec {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (σ : Store) (a0 : Nat)
    (sig : List RecSig) (bodies : List Expr) (body : Expr) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.letrec sig bodies body) := by
  intro _ href
  simp only [coneSimRefs, Bool.and_eq_true] at href
  dsimp only [remapConeExpr, stepFn]; dsimp only [mapConeStepOut]
  have ⟨hmk, hmkr⟩ := mkRecLams_remap_and_refs allAdts.length canonDefs.length cone sig bodies href.1
  rw [hmk]
  have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs hCone hmkr href.2
  rw [hsub]
  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩

private theorem coneStep_fold {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (muTy : Ty) (x : Expr)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.fold muTy x) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp [hv, mapConeStepOut]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (Expr.fold (remapConeTy cone muTy)) (Expr.fold muTy)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_unfold {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.unfold x) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | fold _ v =>
      dsimp only [remapConeExpr]
      rw [isVal_remapConeExpr]
      by_cases hvv : isVal v = true
      · simp only [hvv, ↓reduceIte]; dsimp only [mapConeStepOut]
        exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
      · simp [hvv, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.unfold Expr.unfold (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_tyApp {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (argTy : Ty)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tyApp x argTy) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | tyLam body =>
      dsimp only [remapConeExpr]; dsimp only [mapConeStepOut]
      rw [remapConeExpr_substTyExpr0]
      refine ⟨rfl, fun _ _ _ hs => ?_⟩
      cases hs
      unfold substTyExpr0; rw [coneSimRefs_substAllExpr]; exact href
    | recLam sig bodies idx pArgs =>
      dsimp only [remapConeExpr]
      rw [getElem?_remapConeRecSigs, remapConePolyArgs_length]
      cases sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, remapConeRecSig]
        by_cases hlt : pArgs.length < pbs.length
        · simp only [hlt, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          rw [remapConePolyArgs_append]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
        · simp [hlt, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tyApp u (remapConeTy cone argTy)) (fun u => .tyApp u argTy)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_keyApp {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (k : ColKey)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.keyApp x k) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | keyLam _ body =>
      dsimp only [remapConeExpr]; dsimp only [mapConeStepOut]
      rw [remapConeExpr_substKeyExpr0]
      refine ⟨rfl, fun _ _ _ hs => ?_⟩
      cases hs
      unfold substKeyExpr0; rw [coneSimRefs_substAllExpr]; exact href
    | recLam sig bodies idx pArgs =>
      dsimp only [remapConeExpr]
      rw [getElem?_remapConeRecSigs, remapConePolyArgs_length]
      cases sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, remapConeRecSig]
        by_cases hlt : pArgs.length < pbs.length
        · simp only [hlt, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          rw [remapConePolyArgs_append]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
        · simp [hlt, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .keyApp u k) (fun u => .keyApp u k)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_rowApp {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (sch : Schema)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowApp x sch) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | rowLam _ body =>
      dsimp only [remapConeExpr]; dsimp only [mapConeStepOut]
      rw [remapConeExpr_substRowExpr0]
      refine ⟨rfl, fun _ _ _ hs => ?_⟩
      cases hs
      unfold substRowExpr0; rw [coneSimRefs_substAllExpr]; exact href
    | recLam sig bodies idx pArgs =>
      dsimp only [remapConeExpr]
      rw [getElem?_remapConeRecSigs, remapConePolyArgs_length]
      cases sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, remapConeRecSig]
        by_cases hlt : pArgs.length < pbs.length
        · simp only [hlt, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          rw [remapConePolyArgs_append]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
        · simp [hlt, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .rowApp u (remapConeSchema cone sch)) (fun u => .rowApp u sch)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_tuple {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (es : List Expr)
    (ih_es : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 es) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tuple optId es) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_es hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases harg : stepArgList allAdts canonDefs σ a0 es with
  | allVals =>
    cases optId with
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vs e' rest =>
    dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_tupleGet {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (idx : Nat)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tupleGet x idx) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | tuple opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValList_remapConeExprList, getElem?_remapConeExprList]
        by_cases hvs : isValList vs = true
        · simp only [hvs, ↓reduceIte]
          cases hget : vs[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some v =>
            refine ⟨rfl, fun _ _ _ hs => ?_⟩
            cases hs
            exact coneSimRefsList_getElem? href hget
        · simp [hvs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tupleGet u idx) (fun u => .tupleGet u idx)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_record {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (fs : List (PString × Expr))
    (ih_fs : ConeFieldStepSpec allAdts canonDefs defPure cone σ a0 fs) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.record optId fs) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_fs hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases hfs : stepFieldList allAdts canonDefs σ a0 fs with
  | allVals =>
    cases optId with
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vfs k e' rest =>
    dsimp only [mapConeFieldStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprFields_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vfs k e' rest hfs⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_recExtend {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (base : Expr) (updates : List (PString × Expr))
    (ih_base : ConeStepSpec allAdts canonDefs defPure cone σ a0 base)
    (ih_upd : ConeFieldStepSpec allAdts canonDefs defPure cone σ a0 updates) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.recExtend base updates) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvb : isVal base = true
  · simp only [hvb, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_upd hsf.2 href.2
    rw [heq]
    cases hupd : stepFieldList allAdts canonDefs σ a0 updates with
    | allVals =>
      dsimp only [mapConeFieldStep]
      cases base with
      | record opt vfs =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeExpr]
          rw [isValFields_remapConeExprFields]
          by_cases hvfs : isValFields vfs = true
          · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
            have ⟨hm1, hm2⟩ := mergeRecExtend_remap_and_refs allAdts.length canonDefs.length cone vfs updates
            rw [hm1]
            exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hm2 href.1 href.2⟩
          · simp [hvfs, mapConeStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 uvs k e' rest =>
      dsimp only [mapConeFieldStep]; dsimp only [mapConeStepOut, remapConeExpr]
      rw [remapConeExprFields_append]
      refine ⟨rfl, fun _ _ _ hs => ?_⟩
      cases hs
      simp [coneSimRefs, href.1, hpr σ' a1 uvs k e' rest hupd]
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .recExtend u (remapConeExprFields cone updates))
      (fun u => .recExtend u updates) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_base hsf.1 href.1)

private theorem coneStep_instFields {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (x : Expr) (insts : List FieldPolyInst)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.instFields x insts) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some id =>
        dsimp only [remapConeExpr]
        rw [isValFields_remapConeExprFields]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          have ⟨ha1, ha2⟩ := applyInstFields_remap_and_refs hCone insts vfs href
          rw [ha1]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact ha2⟩
        · simp [hvfs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .instFields u (remapConeFieldInsts cone insts))
      (fun u => .instFields u insts) (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_getField {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (x : Expr) (k : PString)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.getField x k) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some id =>
        dsimp only [remapConeExpr]
        rw [isValFields_remapConeExprFields]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          have ⟨hlk, hlkRef⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
          rw [hlk]
          cases hlu : lookupFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hfvRef := hlkRef fv href hlu
            cases fv with
            | methVal selfTy fnBody =>
              dsimp only [Option.map, remapConeExpr]; dsimp only [mapConeStepOut]
              have ⟨hbm1, hbm2⟩ := bindMethodSelf_remap_and_refs hCone (.record (some id) vfs) selfTy fnBody href hfvRef
              dsimp only [remapConeExpr] at hbm1
              rw [hbm1]
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hbm2⟩
            | _ =>
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hfvRef⟩
        · simp [hvfs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .getField u k) (fun u => .getField u k)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_getFieldDirect {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (k : PString)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.getFieldDirect x k) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValFields_remapConeExprFields]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          have ⟨hlk, hlkRef⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
          rw [hlk]
          cases hlu : lookupFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hfvRef := hlkRef fv href hlu
            cases fv with
            | methVal _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ =>
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hfvRef⟩
        · simp [hvfs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .getFieldDirect u k) (fun u => .getFieldDirect u k)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_rowLit {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (fs : List (PString × Expr))
    (ih_fs : ConeFieldStepSpec allAdts canonDefs defPure cone σ a0 fs) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowLit optId fs) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_fs hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases hfs : stepFieldList allAdts canonDefs σ a0 fs with
  | allVals =>
    cases optId with
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vfs k e' rest =>
    dsimp only [mapConeFieldStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprFields_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vfs k e' rest hfs⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_rowLit1 {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (col val : Expr)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col)
    (ih_val : ConeStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowLit1 col val) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvc : isVal col = true
  · simp only [hvc, ↓reduceIte]
    by_cases hvv : isVal val = true
    · simp only [hvv, ↓reduceIte]
      cases col with
      | lit l =>
        cases l with
        | str s =>
          exact ⟨rfl, fun _ _ _ hs => by
            cases hs
            simp [coneSimRefs, coneSimRefsFields, href.2]⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.rowLit1 (remapConeExpr cone col)) (Expr.rowLit1 col)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_val hsf.2 href.2)
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .rowLit1 u (remapConeExpr cone val)) (fun u => .rowLit1 u val)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_col hsf.1 href.1)

private theorem coneStep_rowGet {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (row col : Expr)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowGet row col) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases row with
      | rowLit opt vfs =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              dsimp only [remapConeExpr]
              rw [isValFields_remapConeExprFields]
              by_cases hvfs : isValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                have ⟨hlk, hlkRef⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
                rw [hlk]
                cases hlu : lookupFieldExpr vfs k with
                | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | some fv =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hlkRef fv href.1 hlu⟩
              · simp [hvfs, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.rowGet (remapConeExpr cone row)) (Expr.rowGet row)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .rowGet u (remapConeExpr cone col)) (fun u => .rowGet u col)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_rowHas {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (row col : Expr)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowHas row col) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases row with
      | rowLit opt vfs =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              dsimp only [remapConeExpr]
              rw [isValFields_remapConeExprFields]
              by_cases hvfs : isValFields vfs = true
              · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
                have ⟨hlk, _⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
                rw [hlk, Option.isSome_map]
                exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
              · simp [hvfs, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.rowHas (remapConeExpr cone row)) (Expr.rowHas row)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .rowHas u (remapConeExpr cone col)) (fun u => .rowHas u col)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_rowColCount {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (row : Expr)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowColCount row) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValFields_remapConeExprFields, remapConeExprFields_length]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hvfs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.rowColCount Expr.rowColCount (fun _ => rfl) (fun _ h => h) (ih_row hsf href)

private theorem coneStep_rowColNameN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (row idx : Expr)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_idx : ConeStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.rowColNameN row idx) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases row with
      | rowLit opt vfs =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [remapConeExpr]
              rw [isValFields_remapConeExprFields, evalRowColNameN_remap]
              by_cases hvfs : isValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                cases evalRowColNameN vfs nv with
                | ok _ =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hvfs, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.rowColNameN (remapConeExpr cone row)) (Expr.rowColNameN row)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .rowColNameN u (remapConeExpr cone idx)) (fun u => .rowColNameN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_tableLit {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (cols : List PString) (hintTys : List Ty) (rows : List (List Expr))
    (ih_rows : ConeRowStepSpec allAdts canonDefs defPure cone σ a0 rows) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableLit optId cols hintTys rows) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_rows hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases hrows : stepRowList allAdts canonDefs σ a0 rows with
  | allVals =>
    cases optId with
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vrows vs e' restCells restRows =>
    dsimp only [mapConeRowStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprRows_append, remapConeExprRows, remapConeExprList_append, remapConeExprList]
    exact ⟨rfl, fun _ _ _ hs => by
      cases hs
      exact hpr σ' a1 vrows vs e' restCells restRows hrows⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_tableEmpty1 {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (col : Expr) (valTy : Ty)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmpty1 col valTy) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvc : isVal col = true
  · simp only [hvc, ↓reduceIte]
    cases col with
    | lit l =>
      cases l with
      | str _ =>
        exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableEmpty1 u (remapConeTy cone valTy))
      (fun u => .tableEmpty1 u valTy) (fun _ => rfl) (fun _ h => h) (ih_col hsf href)

private theorem coneStep_tableEmptyFromRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (row : Expr)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmptyFromRow row) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValFields_remapConeExprFields, remapConeExprFields_length]
        have ⟨hfst, _, _⟩ := fields_fst_snd_remap_and_refs allAdts.length canonDefs.length cone vfs
        rw [hfst]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr, remapConeExprRows]
          have hrep : ∀ n : Nat, remapConeTyList cone (List.replicate n Ty.bot) = List.replicate n Ty.bot := by
            intro n; induction n with
            | zero => rfl
            | succ m ih => exact congrArg (Ty.bot :: ·) ih
          rw [hrep vfs.length]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hvfs, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.tableEmptyFromRow Expr.tableEmptyFromRow
      (fun _ => rfl) (fun _ h => h) (ih_row hsf href)

private theorem coneStep_tableLen {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableLen tbl) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValRows_remapConeExprRows, remapConeExprRows_length]
        by_cases hrows : isValRows rows = true
        · simp only [hrows, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.tableLen Expr.tableLen (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableColCount {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableColCount tbl) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValRows_remapConeExprRows]
        by_cases hrows : isValRows rows = true
        · simp only [hrows, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.tableColCount Expr.tableColCount
      (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableColNameN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl idx : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_idx : ConeStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableColNameN tbl idx) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit opt cols _ rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                cases evalTableColNameN cols nv with
                | ok _ =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableColNameN (remapConeExpr cone tbl)) (Expr.tableColNameN tbl)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableColNameN u (remapConeExpr cone idx)) (fun u => .tableColNameN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableRowN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl idx : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_idx : ConeStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableRowN tbl idx) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit opt cols _ rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hr1, hr2⟩ := evalTableRowN_remap_and_refs allAdts.length canonDefs.length cone cols rows nv
                rw [hr1]
                cases hev : evalTableRowN cols rows nv with
                | ok outFs =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outFs href.1 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableRowN (remapConeExpr cone tbl)) (Expr.tableRowN tbl)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableRowN u (remapConeExpr cone idx)) (fun u => .tableRowN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableCell {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl rIdx col : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_rIdx : ConeStepSpec allAdts canonDefs defPure cone σ a0 rIdx)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableCell tbl rIdx col) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt cols _ rows =>
          cases opt with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases rIdx with
            | lit lr =>
              cases lr with
              | num nv =>
                cases col with
                | lit lc =>
                  cases lc with
                  | str k =>
                    dsimp only [remapConeExpr]
                    rw [isValRows_remapConeExprRows]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalTableCell_remap_and_refs allAdts.length canonDefs.length cone cols rows nv k
                      rw [hc1]
                      cases hev : evalTableCell cols rows nv k with
                      | ok cell =>
                        exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hc2 cell href.1.1 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneStep_ctx (Expr.tableCell (remapConeExpr cone tbl) (remapConeExpr cone rIdx))
          (Expr.tableCell tbl rIdx) (fun _ => rfl)
          (fun _ h => by simp [coneSimRefs, href.1.1, href.1.2, h]) (ih_col hsf.2 href.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (fun u => .tableCell (remapConeExpr cone tbl) u (remapConeExpr cone col))
        (fun u => .tableCell tbl u col) (fun _ => rfl)
        (fun _ h => by simp [coneSimRefs, href.1.1, h, href.2]) (ih_rIdx hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableCell u (remapConeExpr cone rIdx) (remapConeExpr cone col))
      (fun u => .tableCell u rIdx col) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableCellIndex {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl rIdx cIdx : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_rIdx : ConeStepSpec allAdts canonDefs defPure cone σ a0 rIdx)
    (ih_cIdx : ConeStepSpec allAdts canonDefs defPure cone σ a0 cIdx) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableCellIndex tbl rIdx cIdx) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal cIdx = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt cols _ rows =>
          cases opt with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases rIdx with
            | lit lr =>
              cases lr with
              | num rnv =>
                cases cIdx with
                | lit lc =>
                  cases lc with
                  | num cnv =>
                    dsimp only [remapConeExpr]
                    rw [isValRows_remapConeExprRows]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalTableCellIndex_remap_and_refs allAdts.length canonDefs.length cone cols rows rnv cnv
                      rw [hc1]
                      cases hev : evalTableCellIndex cols rows rnv cnv with
                      | ok cell =>
                        exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hc2 cell href.1.1 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneStep_ctx (Expr.tableCellIndex (remapConeExpr cone tbl) (remapConeExpr cone rIdx))
          (Expr.tableCellIndex tbl rIdx) (fun _ => rfl)
          (fun _ h => by simp [coneSimRefs, href.1.1, href.1.2, h]) (ih_cIdx hsf.2 href.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (fun u => .tableCellIndex (remapConeExpr cone tbl) u (remapConeExpr cone cIdx))
        (fun u => .tableCellIndex tbl u cIdx) (fun _ => rfl)
        (fun _ h => by simp [coneSimRefs, href.1.1, h, href.2]) (ih_rIdx hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableCellIndex u (remapConeExpr cone rIdx) (remapConeExpr cone cIdx))
      (fun u => .tableCellIndex u rIdx cIdx) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl : Expr) (args : List Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_args : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableRow tbl args) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_args hsf.2 href.2
    rw [heq]
    cases harg : stepArgList allAdts canonDefs σ a0 args with
    | allVals =>
      dsimp only [mapConeArgStep]
      cases tbl with
      | tableLit opt cols _ rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeExpr]
          rw [isValRows_remapConeExprRows]
          by_cases hrows : isValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hr1, hr2⟩ := evalTableRow_remap_and_refs allAdts.length canonDefs.length cone cols args
            rw [hr1]
            cases hev : evalTableRow cols args with
            | ok outFs =>
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outFs href.2 hev⟩
            | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · simp [hrows, mapConeStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
      rw [remapConeExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by
        cases hs
        simp [coneSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableRow u (remapConeExprList cone args))
      (fun u => .tableRow u args) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableEmpty {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmpty tbl) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValRows_remapConeExprRows]
        by_cases hrows : isValRows rows = true
        · simp only [hrows, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr, remapConeExprRows]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.tableEmpty Expr.tableEmpty (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableAddRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl row : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_row : ConeStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableAddRow tbl row) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      cases tbl with
      | tableLit opt1 cols hintTys rows =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases row with
          | rowLit opt2 vfs =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows, isValFields_remapConeExprFields]
              by_cases hrf : (isValRows rows && isValFields vfs) = true
              · simp only [hrf, ↓reduceIte]
                have ⟨ha1, ha2⟩ := evalTableAddRow_remap_and_refs allAdts.length canonDefs.length cone cols rows vfs
                rw [ha1]
                cases hev : evalTableAddRow cols rows vfs with
                | ok outRows =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact ha2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrf, mapConeStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableAddRow (remapConeExpr cone tbl)) (Expr.tableAddRow tbl)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_row hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableAddRow u (remapConeExpr cone row)) (fun u => .tableAddRow u row)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableStack {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (t1 t2 : Expr)
    (ih_t1 : ConeStepSpec allAdts canonDefs defPure cone σ a0 t1)
    (ih_t2 : ConeStepSpec allAdts canonDefs defPure cone σ a0 t2) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableStack t1 t2) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hv1 : isVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit opt1 cols1 hint1 rows1 =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit opt2 cols2 _ rows2 =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows, isValRows_remapConeExprRows]
              by_cases hrr : (isValRows rows1 && isValRows rows2) = true
              · simp only [hrr, ↓reduceIte]
                have ⟨hs1, hs2⟩ := evalTableStack_remap_and_refs allAdts.length canonDefs.length cone cols1 rows1 cols2 rows2
                rw [hs1]
                cases hev : evalTableStack cols1 rows1 cols2 rows2 with
                | ok outRows =>
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hs2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrr, mapConeStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableStack (remapConeExpr cone t1)) (Expr.tableStack t1)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_t2 hsf.2 href.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableStack u (remapConeExpr cone t2)) (fun u => .tableStack u t2)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_t1 hsf.1 href.1)

private theorem coneStep_tableHConcat {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (t1 t2 : Expr)
    (ih_t1 : ConeStepSpec allAdts canonDefs defPure cone σ a0 t1)
    (ih_t2 : ConeStepSpec allAdts canonDefs defPure cone σ a0 t2) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableHConcat t1 t2) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hv1 : isVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit opt1 cols1 hint1 rows1 =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit opt2 cols2 hint2 rows2 =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows, isValRows_remapConeExprRows]
              by_cases hrr : (isValRows rows1 && isValRows rows2) = true
              · simp only [hrr, ↓reduceIte]
                have ⟨hh1, hh2⟩ := evalTableHConcat_remap_and_refs allAdts.length canonDefs.length cone cols1 rows1 cols2 rows2
                rw [hh1]
                cases hev : evalTableHConcat cols1 rows1 cols2 rows2 with
                | ok outRows =>
                  dsimp only [Except.map]; dsimp only [mapConeStepOut, remapConeExpr]
                  rw [remapConeTyList_append]
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hh2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrr, mapConeStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableHConcat (remapConeExpr cone t1)) (Expr.tableHConcat t1)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_t2 hsf.2 href.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableHConcat u (remapConeExpr cone t2)) (fun u => .tableHConcat u t2)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_t1 hsf.1 href.1)

private theorem coneStep_tableReplaceCol {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl col valsTbl : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col)
    (ih_vals : ConeStepSpec allAdts canonDefs defPure cone σ a0 valsTbl) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableReplaceCol tbl col valsTbl) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isVal valsTbl = true
      · simp only [hvv, ↓reduceIte]
        cases tbl with
        | tableLit opt1 cols hintTys rows =>
          cases opt1 with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                cases valsTbl with
                | tableLit opt2 vCols vHints vRows =>
                  cases opt2 with
                  | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                  | some _ =>
                    dsimp only [remapConeExpr]
                    rw [isValRows_remapConeExprRows, isValRows_remapConeExprRows]
                    by_cases hrr : (isValRows rows && isValRows vRows) = true
                    · simp only [hrr, ↓reduceIte]
                      have ⟨hr1, hr2⟩ := evalTableReplaceCol_remap_and_refs allAdts.length canonDefs.length cone
                        cols hintTys rows k vCols vHints vRows
                      rw [hr1]
                      cases hev : evalTableReplaceCol cols hintTys rows k vCols vHints vRows with
                      | ok pair =>
                        rcases pair with ⟨outH, outR⟩
                        exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outH outR href.1.1 href.2 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrr, mapConeStepOut]
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneStep_ctx (Expr.tableReplaceCol (remapConeExpr cone tbl) (remapConeExpr cone col))
          (Expr.tableReplaceCol tbl col) (fun _ => rfl)
          (fun _ h => by simp [coneSimRefs, href.1.1, href.1.2, h]) (ih_vals hsf.2 href.2)
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (fun u => .tableReplaceCol (remapConeExpr cone tbl) u (remapConeExpr cone valsTbl))
        (fun u => .tableReplaceCol tbl u valsTbl) (fun _ => rfl)
        (fun _ h => by simp [coneSimRefs, href.1.1, h, href.2]) (ih_col hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableReplaceCol u (remapConeExpr cone col) (remapConeExpr cone valsTbl))
      (fun u => .tableReplaceCol u col valsTbl) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableDrop {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl col : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_col : ConeStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableDrop tbl col) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases tbl with
      | tableLit opt cols hintTys rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              dsimp only [remapConeExpr]
              rw [isValRows_remapConeExprRows]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hd1, hd2⟩ := evalTableDrop_remap_and_refs allAdts.length canonDefs.length cone cols hintTys rows k
                rw [hd1]
                cases hev : evalTableDrop cols hintTys rows k with
                | ok trip =>
                  rcases trip with ⟨outC, outH, outR⟩
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hd2 outC outH outR href.1 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (Expr.tableDrop (remapConeExpr cone tbl)) (Expr.tableDrop tbl)
        (fun _ => rfl) (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableDrop u (remapConeExpr cone col)) (fun u => .tableDrop u col)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableRename {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl oldCol newCol : Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_old : ConeStepSpec allAdts canonDefs defPure cone σ a0 oldCol)
    (ih_new : ConeStepSpec allAdts canonDefs defPure cone σ a0 newCol) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableRename tbl oldCol newCol) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr, isVal_remapConeExpr, isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvo : isVal oldCol = true
    · simp only [hvo, ↓reduceIte]
      by_cases hvn : isVal newCol = true
      · simp only [hvn, ↓reduceIte]
        cases tbl with
        | tableLit opt cols hintTys rows =>
          cases opt with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases oldCol with
            | lit lo =>
              cases lo with
              | str kOld =>
                cases newCol with
                | lit ln =>
                  cases ln with
                  | str kNew =>
                    dsimp only [remapConeExpr]
                    rw [isValRows_remapConeExprRows]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      cases evalTableRename cols kOld kNew with
                      | ok _ =>
                        exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.1.1⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneStep_ctx (Expr.tableRename (remapConeExpr cone tbl) (remapConeExpr cone oldCol))
          (Expr.tableRename tbl oldCol) (fun _ => rfl)
          (fun _ h => by simp [coneSimRefs, href.1.1, href.1.2, h]) (ih_new hsf.2 href.2)
    · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx (fun u => .tableRename (remapConeExpr cone tbl) u (remapConeExpr cone newCol))
        (fun u => .tableRename tbl u newCol) (fun _ => rfl)
        (fun _ h => by simp [coneSimRefs, href.1.1, h, href.2]) (ih_old hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableRename u (remapConeExpr cone oldCol) (remapConeExpr cone newCol))
      (fun u => .tableRename u oldCol newCol) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableSelect {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (tbl : Expr) (colsExprs : List Expr)
    (ih_tbl : ConeStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_cs : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 colsExprs) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.tableSelect tbl colsExprs) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_cs hsf.2 href.2
    rw [heq]
    cases harg : stepArgList allAdts canonDefs σ a0 colsExprs with
    | allVals =>
      dsimp only [mapConeArgStep]
      cases tbl with
      | tableLit opt cols hintTys rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeExpr]
          rw [isValRows_remapConeExprRows]
          by_cases hrows : isValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hs1, hs2⟩ := evalTableSelect_remap_and_refs allAdts.length canonDefs.length cone cols hintTys rows colsExprs
            rw [hs1]
            cases hev : evalTableSelect cols hintTys rows colsExprs with
            | ok trip =>
              rcases trip with ⟨outC, outH, outR⟩
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hs2 outC outH outR href.1 hev⟩
            | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · simp [hrows, mapConeStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
      rw [remapConeExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by
        cases hs
        simp [coneSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .tableSelect u (remapConeExprList cone colsExprs))
      (fun u => .tableSelect u colsExprs) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_adtCtor {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 adtId varIdx : Nat) (tyArgs : List Ty) (optId : Option Nat) (args : List Expr)
    (ih_args : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.adtCtor adtId varIdx tyArgs optId args) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_args hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases harg : stepArgList allAdts canonDefs σ a0 args with
  | allVals =>
    cases optId with
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vs e' rest =>
    dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_cases_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 adtId : Nat) (tyArgs : List Ty) (retTy : Ty)
    (scrut : Expr) (branches : List (Nat × Expr)) (elseBr : Option Expr)
    (ih_scrut : ConeStepSpec allAdts canonDefs defPure cone σ a0 scrut) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.cases_ adtId tyArgs retTy scrut branches elseBr) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvs : isVal scrut = true
  · simp only [hvs, ↓reduceIte]
    cases scrut with
    | adtCtor _ varIdx _ opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeExpr]
        rw [isValList_remapConeExprList]
        by_cases hvl : isValList vs = true
        · simp only [hvl, ↓reduceIte]
          have ⟨hfb1, hfb2⟩ := findCasesBranch_remap_and_refs allAdts.length canonDefs.length cone varIdx branches
          rw [hfb1]
          cases hbr : findCasesBranch branches varIdx with
          | some body =>
            dsimp only [Option.map]; dsimp only [mapConeStepOut]
            have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs hCone href.1.1.2 (hfb2 body href.1.2 hbr)
            rw [hsub]
            exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
          | none =>
            cases elseBr with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some elseE =>
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
        · simp [hvl, mapConeStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx
      (fun u => .cases_ (coneRemapAdt cone adtId) (remapConeTyList cone tyArgs) (remapConeTy cone retTy) u
        (remapConeExprBranches cone branches) (remapConeExprOpt cone elseBr))
      (fun u => .cases_ adtId tyArgs retTy u branches elseBr)
      (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, href.1.1.1, h, href.1.2, href.2])
      (ih_scrut hsf.1.1 href.1.1.2)

private theorem coneStep_isAdt {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 adtId : Nat) (x : Expr)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.isAdt adtId x) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [isAdtMatch_remap hCone.adt_inj]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (Expr.isAdt (coneRemapAdt cone adtId)) (Expr.isAdt adtId)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_isVariant {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 adtId varIdx : Nat) (x : Expr)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.isVariant adtId varIdx x) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [isVariantMatch_remap hCone.adt_inj]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (Expr.isVariant (coneRemapAdt cone adtId) varIdx) (Expr.isVariant adtId varIdx)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_asTag {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (tag : GroundTag) (s elseE : Expr)
    (ih_s : ConeStepSpec allAdts canonDefs defPure cone σ a0 s) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.asTag tag s elseE) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvs : isVal s = true
  · simp only [hvs, ↓reduceIte]
    have ⟨hex1, hex2⟩ := extractGroundVal_remap_and_refs allAdts.length canonDefs.length hCone.adt_inj tag s
    rw [hex1]
    cases hext : extractGroundVal tag s with
    | some w =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hex2 w href.1 hext⟩
    | none =>
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx
      (fun u => .asTag (remapConeGroundTag cone tag) u (remapConeExpr cone elseE))
      (fun u => .asTag tag u elseE) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_s hsf.1 href.1)

private theorem coneStep_app {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (fn : Expr) (args : List Expr)
    (ih_fn : ConeStepSpec allAdts canonDefs defPure cone σ a0 fn)
    (ih_args : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.app fn args) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvf : isVal fn = true
  · simp only [hvf, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_args hsf.2 href.2
    rw [heq]
    cases harg : stepArgList allAdts canonDefs σ a0 args with
    | allVals =>
      dsimp only [mapConeArgStep]
      cases fn with
      | lam ps body =>
        dsimp only [remapConeExpr]
        rw [remapConeExprList_length, remapConeTyList_length]
        by_cases hlen : (args.length == ps.length) = true
        · simp only [hlen, ↓reduceIte]; dsimp only [mapConeStepOut]
          have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs (e := body) hCone href.2 href.1
          rw [hsub]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
        · simp [hlen, mapConeStepOut]
      | recLam sig bodies idx pArgs =>
        dsimp only [remapConeExpr]
        rw [remapConeRecSigs_length, remapConeExprList_length, getElem?_remapConeRecSigs,
          getElem?_remapConeExprList, remapConePolyArgs_length]
        by_cases hsb : (sig.length == bodies.length) = true
        · simp only [hsb, ↓reduceIte]
          cases hsig : sig[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some entry =>
            rcases entry with ⟨pbs, ps, rt⟩
            cases hbod : bodies[idx]? with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some fbody =>
              dsimp only [Option.map, remapConeRecSig]
              rw [remapConeTyList_length, remapConeExprList_length]
              by_cases hcond : (pArgs.length == pbs.length && args.length == ps.length) = true
              · simp only [hcond, ↓reduceIte]; dsimp only [mapConeStepOut]
                have ⟨hmk, hmkr⟩ := mkRecLams_remap_and_refs allAdts.length canonDefs.length cone sig bodies href.1
                rw [hmk, ← remapConeExprList_append, remapConeExpr_applyPolyArgsExpr]
                have hfbody : coneSimRefs allAdts.length canonDefs.length cone (applyPolyArgsExpr pbs pArgs fbody) = true := by
                  rw [coneSimRefs_applyPolyArgsExpr]
                  exact coneSimRefsList_getElem? href.1 hbod
                have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs hCone
                  (coneSimRefsList_append _ _ cone href.2 hmkr) hfbody
                rw [hsub]
                exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
              · simp [hcond, mapConeStepOut]
        · simp [hsb, mapConeStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
      rw [remapConeExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by
        cases hs
        simp [coneSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .app u (remapConeExprList cone args)) (fun u => .app u args)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_fn hsf.1 href.1)

private theorem coneStep_primApp {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (p : Prim) (args : List Expr)
    (ih_args : ConeArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.primApp p args) := by
  intro hsf href
  simp only [exprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at hsf
  have ⟨heq, hpr⟩ := ih_args hsf.2 href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [heq]
  cases harg : stepArgList allAdts canonDefs σ a0 args with
  | allVals =>
    dsimp only [mapConeArgStep]
    have hdsEq := delta_step_congr_pure (remapCone_purePrimRel hCone.adt_inj)
      (coneVcAdts cone) allAdts σ σ p hsf.1 (forall2_remapConeExprList cone args)
    rw [hdsEq]
    cases hds : δ_step allAdts σ p args with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | some r =>
      cases r with
      | ok v' =>
        obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hds
        exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vs e' rest =>
    dsimp only [mapConeArgStep]; dsimp only [mapConeStepOut, remapConeExpr]
    rw [remapConeExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_let_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (ty : Ty) (val body : Expr)
    (ih_val : ConeStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.let_ ty val body) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal val = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut]
    have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs (vs := [val]) (e := body) hCone
      (by simp [coneSimRefsList, href.1]) href.2
    dsimp only [remapConeExprList] at hsub
    rw [hsub]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx
      (fun u => .let_ (remapConeTy cone ty) u (remapConeExpr cone body))
      (fun u => .let_ ty u body) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_val hsf.1 href.1)

private theorem coneStep_if_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (cond tBr eBr : Expr)
    (ih_cond : ConeStepSpec allAdts canonDefs defPure cone σ a0 cond) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.if_ cond tBr eBr) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal cond = true
  · simp only [hv, ↓reduceIte]
    cases cond with
    | lit l =>
      cases l with
      | bool b =>
        cases b
        · exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
        · exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.1.2⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx
      (fun u => .if_ u (remapConeExpr cone tBr) (remapConeExpr cone eBr))
      (fun u => .if_ u tBr eBr) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.1.2, href.2]) (ih_cond hsf.1.1 href.1.1)

private theorem coneStep_seq {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (e1 e2 : Expr)
    (ih_e1 : ConeStepSpec allAdts canonDefs defPure cone σ a0 e1) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.seq e1 e2) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal e1 = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .seq u (remapConeExpr cone e2)) (fun u => .seq u e2)
      (fun _ => rfl) (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_e1 hsf.1 href.1)

private theorem coneStep_sub {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr) (T : Ty)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.sub x T) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx (fun u => .sub u (remapConeTy cone T)) (fun u => .sub u T)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_raise {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (x : Expr)
    (ih_x : ConeStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.raise x) := by
  intro hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExprOpt]
    exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx Expr.raise Expr.raise (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_refineCast {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) (ty : Ty) (lbl : PString) (val cond : Expr)
    (ih_val : ConeStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.refineCast ty lbl val cond) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hv : isVal val = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeStepOut, remapConeExpr]
    have ⟨hsub, hsubr⟩ := remapConeExpr_substList_and_refs (vs := [val]) (e := cond) hCone
      (by simp [coneSimRefsList, href.1]) href.2
    dsimp only [remapConeExprList] at hsub
    rw [hsub]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneSimRefs, href.1, hsubr]⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneStep_ctx
      (fun u => .refineCast (remapConeTy cone ty) lbl u (remapConeExpr cone cond))
      (fun u => .refineCast ty lbl u cond) (fun _ => rfl)
      (fun _ h => by simp [coneSimRefs, h, href.2]) (ih_val hsf.1 href.1)

private theorem coneStep_refineCheck {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : Store) (a0 : Nat) (ty : Ty) (lbl : PString) (v cond : Expr)
    (ih_cond : ConeStepSpec allAdts canonDefs defPure cone σ a0 cond) :
    ConeStepSpec allAdts canonDefs defPure cone σ a0 (.refineCheck ty lbl v cond) := by
  intro hsf href
  simp only [exprStoreFreeParam, coneSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeExpr]
  unfold stepFn
  rw [isVal_remapConeExpr]
  by_cases hvv : isVal v = true
  · simp only [hvv, ↓reduceIte]
    rw [isVal_remapConeExpr]
    by_cases hvc : isVal cond = true
    · simp only [hvc, ↓reduceIte]
      cases cond with
      | lit l =>
        cases l with
        | bool b =>
          cases b
          · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.1⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneStep_ctx
        (fun u => .refineCheck (remapConeTy cone ty) lbl (remapConeExpr cone v) u)
        (fun u => .refineCheck ty lbl v u) (fun _ => rfl)
        (fun _ h => by simp [coneSimRefs, href.1, h]) (ih_cond hsf.2 href.2)
  · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

mutual
theorem stepFn_remapConeExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) :
    ∀ (e : Expr), ConeStepSpec allAdts canonDefs defPure cone σ a0 e
  | .bvar _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .lit _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .lam _ _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .recLam _ _ _ _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .methVal _ _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .tyLam _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .keyLam _ _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .rowLam _ _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .refVal _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .arrVal _ => fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .allocRef _ _ => fun hsf _ => by cases hsf
  | .allocUninit _ => fun hsf _ => by cases hsf
  | .deref _ => fun hsf _ => by cases hsf
  | .setRef _ _ => fun hsf _ => by cases hsf
  | .rawArrayLit _ _ => fun hsf _ => by cases hsf
  | .rawArrayOf _ _ _ => fun hsf _ => by cases hsf
  | .rawArrayGet _ _ => fun hsf _ => by cases hsf
  | .rawArraySet _ _ _ => fun hsf _ => by cases hsf
  | .rawArrayLen _ => fun hsf _ => by cases hsf
  | .eqStep _ _ _ _ => fun hsf _ => by cases hsf
  | .tryCatch _ _ => fun hsf _ => by cases hsf
  | .gvar i => coneStep_gvar hCone σ a0 i
  | .letrec sig bs b => coneStep_letrec hCone σ a0 sig bs b
  | .fold muTy x => coneStep_fold σ a0 muTy x (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .unfold x => coneStep_unfold σ a0 x (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .tyApp x t => coneStep_tyApp σ a0 x t (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .keyApp x k => coneStep_keyApp σ a0 x k (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .rowApp x s => coneStep_rowApp σ a0 x s (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .tuple opt es => coneStep_tuple σ a0 opt es (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 es)
  | .tupleGet x idx => coneStep_tupleGet σ a0 x idx (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .record opt fs => coneStep_record σ a0 opt fs (stepFieldList_remapConeExpr_and_refs defPure hCone σ a0 fs)
  | .recExtend b u => coneStep_recExtend σ a0 b u (stepFn_remapConeExpr_and_refs defPure hCone σ a0 b) (stepFieldList_remapConeExpr_and_refs defPure hCone σ a0 u)
  | .instFields x is_ => coneStep_instFields hCone σ a0 x is_ (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .getField x k => coneStep_getField hCone σ a0 x k (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .getFieldDirect x k => coneStep_getFieldDirect σ a0 x k (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .rowLit opt fs => coneStep_rowLit σ a0 opt fs (stepFieldList_remapConeExpr_and_refs defPure hCone σ a0 fs)
  | .rowLit1 c v => coneStep_rowLit1 σ a0 c v (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 v)
  | .rowGet r c => coneStep_rowGet σ a0 r c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .rowHas r c => coneStep_rowHas σ a0 r c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .rowColCount r => coneStep_rowColCount σ a0 r (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r)
  | .rowColNameN r i => coneStep_rowColNameN σ a0 r i (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 i)
  | .tableLit opt cs ts rs => coneStep_tableLit σ a0 opt cs ts rs (stepRowList_remapConeExpr_and_refs defPure hCone σ a0 rs)
  | .tableEmpty1 c vt => coneStep_tableEmpty1 σ a0 c vt (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .tableEmptyFromRow r => coneStep_tableEmptyFromRow σ a0 r (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r)
  | .tableLen t => coneStep_tableLen σ a0 t (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t)
  | .tableColCount t => coneStep_tableColCount σ a0 t (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t)
  | .tableColNameN t i => coneStep_tableColNameN σ a0 t i (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 i)
  | .tableRowN t i => coneStep_tableRowN σ a0 t i (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 i)
  | .tableCell t r c => coneStep_tableCell σ a0 t r c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .tableCellIndex t r c => coneStep_tableCellIndex σ a0 t r c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .tableRow t as_ => coneStep_tableRow σ a0 t as_ (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 as_)
  | .tableEmpty t => coneStep_tableEmpty σ a0 t (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t)
  | .tableAddRow t r => coneStep_tableAddRow σ a0 t r (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 r)
  | .tableStack t1 t2 => coneStep_tableStack σ a0 t1 t2 (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t1) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t2)
  | .tableHConcat t1 t2 => coneStep_tableHConcat σ a0 t1 t2 (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t1) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t2)
  | .tableReplaceCol t c vt => coneStep_tableReplaceCol σ a0 t c vt (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 vt)
  | .tableDrop t c => coneStep_tableDrop σ a0 t c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .tableRename t o n => coneStep_tableRename σ a0 t o n (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 o) (stepFn_remapConeExpr_and_refs defPure hCone σ a0 n)
  | .tableSelect t cs => coneStep_tableSelect σ a0 t cs (stepFn_remapConeExpr_and_refs defPure hCone σ a0 t) (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 cs)
  | .adtCtor a v ts opt as_ => coneStep_adtCtor σ a0 a v ts opt as_ (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 as_)
  | .cases_ a ts rt s bs eb => coneStep_cases_ hCone σ a0 a ts rt s bs eb (stepFn_remapConeExpr_and_refs defPure hCone σ a0 s)
  | .isAdt a x => coneStep_isAdt hCone σ a0 a x (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .isVariant a v x => coneStep_isVariant hCone σ a0 a v x (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .asTag g s eb => coneStep_asTag hCone σ a0 g s eb (stepFn_remapConeExpr_and_refs defPure hCone σ a0 s)
  | .app f as_ => coneStep_app hCone σ a0 f as_ (stepFn_remapConeExpr_and_refs defPure hCone σ a0 f) (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 as_)
  | .primApp p as_ => coneStep_primApp hCone σ a0 p as_ (stepArgList_remapConeExpr_and_refs defPure hCone σ a0 as_)
  | .let_ t v b => coneStep_let_ hCone σ a0 t v b (stepFn_remapConeExpr_and_refs defPure hCone σ a0 v)
  | .if_ c t eb => coneStep_if_ σ a0 c t eb (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)
  | .seq a b => coneStep_seq σ a0 a b (stepFn_remapConeExpr_and_refs defPure hCone σ a0 a)
  | .sub x T => coneStep_sub σ a0 x T (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .raise x => coneStep_raise σ a0 x (stepFn_remapConeExpr_and_refs defPure hCone σ a0 x)
  | .refineCast t l v c => coneStep_refineCast hCone σ a0 t l v c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 v)
  | .refineCheck t l v c => coneStep_refineCheck σ a0 t l v c (stepFn_remapConeExpr_and_refs defPure hCone σ a0 c)

theorem stepArgList_remapConeExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) :
    ∀ (es : List Expr), ConeArgStepSpec allAdts canonDefs defPure cone σ a0 es
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
  | x :: xs => fun hsf href => by
    simp only [exprListStoreFreeParam, coneSimRefsList, Bool.and_eq_true] at hsf href
    dsimp only [remapConeExprList]
    unfold stepArgList
    rw [isVal_remapConeExpr]
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepArgList_remapConeExpr_and_refs defPure hCone σ a0 xs hsf.2 href.2
      rw [ih1]
      cases hrest : stepArgList allAdts canonDefs σ a0 xs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vs e' rest =>
        refine ⟨rfl, fun _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneSimRefsList, href.1, ih2 σ' a1 vs e' rest hrest]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepFn_remapConeExpr_and_refs defPure hCone σ a0 x hsf.1 href.1
      rw [ih1]
      cases hs : stepFn allAdts canonDefs σ a0 x with
      | none => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | some res =>
        rcases res with ⟨σ', a1, out⟩
        cases out with
        | step x' =>
          refine ⟨rfl, fun _ _ _ _ _ h => ?_⟩
          cases h
          simp [coneSimRefsList, ih2 σ' a1 x' hs, href.2]
        | err _ _ => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩

theorem stepFieldList_remapConeExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) :
    ∀ (fs : List (PString × Expr)), ConeFieldStepSpec allAdts canonDefs defPure cone σ a0 fs
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | (k, x) :: xs => fun hsf href => by
    simp only [exprFieldsStoreFreeParam, coneSimRefsFields, Bool.and_eq_true] at hsf href
    dsimp only [remapConeExprFields]
    unfold stepFieldList
    rw [isVal_remapConeExpr]
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepFieldList_remapConeExpr_and_refs defPure hCone σ a0 xs hsf.2 href.2
      rw [ih1]
      cases hrest : stepFieldList allAdts canonDefs σ a0 xs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vfs fk e' rest =>
        refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneSimRefsFields, href.1, ih2 σ' a1 vfs fk e' rest hrest]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepFn_remapConeExpr_and_refs defPure hCone σ a0 x hsf.1 href.1
      rw [ih1]
      cases hs : stepFn allAdts canonDefs σ a0 x with
      | none => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | some res =>
        rcases res with ⟨σ', a1, out⟩
        cases out with
        | step x' =>
          refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
          cases h
          simp [coneSimRefsFields, ih2 σ' a1 x' hs, href.2]
        | err _ _ => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩

theorem stepRowList_remapConeExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : Store) (a0 : Nat) :
    ∀ (rs : List (List Expr)), ConeRowStepSpec allAdts canonDefs defPure cone σ a0 rs
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
  | r :: rs => fun hsf href => by
    simp only [exprRowsStoreFreeParam, coneSimRefsRows, Bool.and_eq_true] at hsf href
    dsimp only [remapConeExprRows]
    unfold stepRowList
    have ⟨ihr1, ihr2⟩ := stepArgList_remapConeExpr_and_refs defPure hCone σ a0 r hsf.1 href.1
    rw [ihr1]
    cases hsr : stepArgList allAdts canonDefs σ a0 r with
    | allVals =>
      dsimp only [mapConeArgStep]
      have ⟨ihs1, ihs2⟩ := stepRowList_remapConeExpr_and_refs defPure hCone σ a0 rs hsf.2 href.2
      rw [ihs1]
      cases hss : stepRowList allAdts canonDefs σ a0 rs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vrows vs e' restCells restRows =>
        refine ⟨rfl, fun _ _ _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneSimRefsRows, href.1, ihs2 σ' a1 vrows vs e' restCells restRows hss]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
    | stepped σ' a1 vs e' restCells =>
      refine ⟨rfl, fun _ _ _ _ _ _ _ h => ?_⟩
      cases h
      simp [coneSimRefsRows, ihr2 σ' a1 vs e' restCells hsr, href.2]
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
    | stuck => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
end

theorem cone_pureRed_to_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {a0 aN : Nat} {e eN : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true)
    (hRed : PureRed allAdts canonDefs a0 e aN eN) :
    PureRed (coneVcAdts cone) (coneVcDefs cone) a0 (remapConeExpr cone e) aN (remapConeExpr cone eN) := by
  induction hRed with
  | refl alloc e0 => exact .refl alloc (remapConeExpr cone e0)
  | @head alloc alloc1 alloc2 e0 e1 e2 hnv hstep _ ih =>
    have hs0 := hstep []
    have hsf1 : rtStoreFree defPure e1 = true :=
      (rtStoreFree_stepFn_pure hDefs hsf hs0).2.1 e1 rfl
    have href1 : coneSimRefs allAdts.length canonDefs.length cone e1 = true :=
      (stepFn_remapConeExpr_and_refs defPure hCone [] alloc e0 hsf href).2 [] alloc1 e1 hs0
    have hnv_c : isVal (remapConeExpr cone e0) = false := by
      rw [isVal_remapConeExpr]; exact hnv
    refine .head hnv_c (fun σ => ?_) (ih hsf1 href1)
    have hcomm := (stepFn_remapConeExpr_and_refs defPure hCone σ alloc e0 hsf href).1
    rw [hcomm, hstep σ]
    rfl

private theorem cone_pureRed_of_cone_aux
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {a0 aN : Nat} {ec vc : Expr}
    (hRed : PureRed (coneVcAdts cone) (coneVcDefs cone) a0 ec aN vc) :
    ∀ {e : Expr},
      ec = remapConeExpr cone e →
      rtStoreFree defPure e = true →
      coneSimRefs allAdts.length canonDefs.length cone e = true →
      ∃ v, vc = remapConeExpr cone v ∧ PureRed allAdts canonDefs a0 e aN v := by
  induction hRed with
  | refl alloc ec0 =>
    intro e hec _ _
    exact ⟨e, hec, .refl alloc e⟩
  | @head alloc alloc1 alloc2 ec0 ec1 ec2 hnv_c hstep_c _ ih =>
    intro e hec hsf href
    subst hec
    have hnv : isVal e = false := by
      rw [← isVal_remapConeExpr cone e]; exact hnv_c
    have hs_c0 := hstep_c []
    have ⟨hcomm0, hpr0⟩ := stepFn_remapConeExpr_and_refs defPure hCone [] alloc e hsf href
    rw [hcomm0] at hs_c0
    cases hs0 : stepFn allAdts canonDefs [] alloc e with
    | none => rw [hs0] at hs_c0; cases hs_c0
    | some res =>
      rcases res with ⟨σ1, a1, out⟩
      rw [hs0] at hs_c0
      cases out with
      | err _ _ => cases hs_c0
      | step e1 =>
        dsimp only [mapConeStepOut] at hs_c0
        simp only [Option.some.injEq, Prod.mk.injEq, StepOutcome.step.injEq] at hs_c0
        rcases hs_c0 with ⟨rfl, rfl, hec1⟩
        have ⟨_, houtSf, hallStep⟩ := rtStoreFree_stepFn_pure hDefs hsf hs0
        have hsf1 : rtStoreFree defPure e1 = true := houtSf e1 rfl
        have href1 : coneSimRefs allAdts.length canonDefs.length cone e1 = true :=
          hpr0 [] _ e1 hs0
        obtain ⟨v, hvc, hRedRest⟩ := ih hec1.symm hsf1 href1
        exact ⟨v, hvc, .head hnv hallStep hRedRest⟩

theorem cone_pureRed_of_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {a0 aN : Nat} {e vc : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true)
    (hRed : PureRed (coneVcAdts cone) (coneVcDefs cone) a0 (remapConeExpr cone e) aN vc) :
    ∃ v, vc = remapConeExpr cone v ∧ PureRed allAdts canonDefs a0 e aN v :=
  cone_pureRed_of_cone_aux hCone hDefs hRed rfl hsf href

theorem cone_pureRed_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {a0 aN : Nat} {e vc : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    PureRed (coneVcAdts cone) (coneVcDefs cone) a0 (remapConeExpr cone e) aN vc ↔
      ∃ v, vc = remapConeExpr cone v ∧ PureRed allAdts canonDefs a0 e aN v := by
  constructor
  · exact cone_pureRed_of_cone hCone hDefs hsf href
  · rintro ⟨v, rfl, hRed⟩
    exact cone_pureRed_to_cone hCone hDefs hsf href hRed

theorem cone_evalPureTrue_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {e : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureTrue (coneVcAdts cone) (coneVcDefs cone) (remapConeExpr cone e) ↔
      EvalPureTrue allAdts canonDefs e := by
  constructor
  · intro h a0
    obtain ⟨a1, hRed_c⟩ := h a0
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hv : v = .lit (.bool true) :=
      remapConeExpr_inj hCone.adt_inj hCone.def_inj v (.lit (.bool true)) hvEq.symm
    subst hv
    exact ⟨a1, hRed⟩
  · intro h a0
    obtain ⟨a1, hRed⟩ := h a0
    exact ⟨a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

theorem cone_evalPureFalse_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {e : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureFalse (coneVcAdts cone) (coneVcDefs cone) (remapConeExpr cone e) ↔
      EvalPureFalse allAdts canonDefs e := by
  constructor
  · intro h a0
    obtain ⟨a1, hRed_c⟩ := h a0
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hv : v = .lit (.bool false) :=
      remapConeExpr_inj hCone.adt_inj hCone.def_inj v (.lit (.bool false)) hvEq.symm
    subst hv
    exact ⟨a1, hRed⟩
  · intro h a0
    obtain ⟨a1, hRed⟩ := h a0
    exact ⟨a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

theorem cone_evalPureEq_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    {e w : Expr}
    (hsf : rtStoreFree defPure e = true)
    (href : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureEq (coneVcAdts cone) (coneVcDefs cone) (remapConeExpr cone e) (remapConeExpr cone w) ↔
      EvalPureEq allAdts canonDefs e w := by
  unfold EvalPureEq
  rw [isVal_remapConeExpr]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun a0 => ?_⟩
    obtain ⟨a1, hRed_c⟩ := h a0
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hvw : v = w := remapConeExpr_inj hCone.adt_inj hCone.def_inj v w hvEq.symm
    subst hvw
    exact ⟨a1, hRed⟩
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun a0 => ?_⟩
    obtain ⟨a1, hRed⟩ := h a0
    exact ⟨a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

def fullOpenExpr (Δ : Adts) (τs : List Ty) (vs : List Expr) (e : Expr) : Expr :=
  substList Δ vs (vcInstExpr τs 0 e)

theorem fullOpenExpr_eq_substTyListExpr (Δ : Adts) {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) (vs : List Expr) (e : Expr) :
    fullOpenExpr Δ τs vs e = substList Δ vs (substTyListExpr τs e) := by
  unfold fullOpenExpr
  rw [vcInstExpr_eq_substTyListExpr hClosed e]

theorem vcOpenExpr_eq_remap_fullOpenExpr
    {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (τs : List Ty) {vs : List Expr} {e : Expr}
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone vs = true)
    (heRef : coneSimRefs allAdts.length canonDefs.length cone e = true) :
    vcOpenExpr (coneVcAdts cone) cone (τs.map (remapConeTy cone)) (vs.map (remapConeExpr cone)) e =
      remapConeExpr cone (fullOpenExpr allAdts τs vs e) ∧
    coneSimRefs allAdts.length canonDefs.length cone (fullOpenExpr allAdts τs vs e) = true := by
  unfold vcOpenExpr fullOpenExpr
  rw [vcInstExpr_remapConeExpr, ← remapConeExprList_eq_map]
  have heInst : coneSimRefs allAdts.length canonDefs.length cone (vcInstExpr τs 0 e) = true := by
    rw [coneSimRefs_vcInstExpr]; exact heRef
  exact remapConeExpr_substList_and_refs hCone hvsRef heInst

mutual
private theorem exprStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool) (τs : List Ty) :
    ∀ (d : Nat) (e : Expr),
      exprStoreFreeParam allowLocVals defPure (vcInstExpr τs d e) =
      exprStoreFreeParam allowLocVals defPure e
  | _, .bvar _ | _, .lit _ | _, .gvar _ | _, .refVal _ | _, .arrVal _
  | _, .allocRef _ _ | _, .allocUninit _ | _, .deref _ | _, .setRef _ _
  | _, .rawArrayLit _ _ | _, .rawArrayOf _ _ _ | _, .rawArrayGet _ _
  | _, .rawArraySet _ _ _ | _, .rawArrayLen _
  | _, .eqStep _ _ _ _ | _, .tryCatch _ _ => rfl
  | d, .primApp p args => by
    simp [vcInstExpr, exprStoreFreeParam, exprListStoreFreeParam_vcInstExpr allowLocVals defPure τs d args]
  | d, .lam _ b | d, .methVal _ b | d, .keyLam _ b | d, .rowLam _ b =>
    exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d b
  | d, .tyLam b => exprStoreFreeParam_vcInstExpr allowLocVals defPure τs (d + 1) b
  | d, .tyApp x _ | d, .keyApp x _ | d, .rowApp x _ | d, .fold _ x | d, .unfold x
  | d, .tupleGet x _ | d, .instFields x _ | d, .getField x _ | d, .getFieldDirect x _
  | d, .rowColCount x | d, .tableEmpty1 x _ | d, .tableEmptyFromRow x
  | d, .tableLen x | d, .tableColCount x | d, .tableEmpty x
  | d, .isAdt _ x | d, .isVariant _ _ x | d, .sub x _ | d, .raise x =>
    exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d x
  | d, .recLam sigs bodies _ _ =>
    exprListStoreFreeParam_vcInstRecBodies allowLocVals defPure τs d sigs bodies
  | d, .letrec sigs bodies body => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprListStoreFreeParam_vcInstRecBodies allowLocVals defPure τs d sigs bodies,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d body]
  | d, .tuple _ es | d, .adtCtor _ _ _ _ es =>
    exprListStoreFreeParam_vcInstExpr allowLocVals defPure τs d es
  | d, .record _ fs | d, .rowLit _ fs =>
    exprFieldsStoreFreeParam_vcInstExpr allowLocVals defPure τs d fs
  | d, .recExtend base updates => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d base,
      exprFieldsStoreFreeParam_vcInstExpr allowLocVals defPure τs d updates]
  | d, .rowLit1 a b | d, .rowGet a b | d, .rowHas a b | d, .rowColNameN a b
  | d, .tableColNameN a b | d, .tableRowN a b | d, .tableAddRow a b
  | d, .tableStack a b | d, .tableHConcat a b
  | d, .tableDrop a b | d, .asTag _ a b | d, .let_ _ a b | d, .seq a b
  | d, .refineCast _ _ a b | d, .refineCheck _ _ a b => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d a,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d b]
  | d, .tableCell a b c | d, .tableCellIndex a b c | d, .tableReplaceCol a b c
  | d, .tableRename a b c | d, .if_ a b c => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d a,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d b,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d c]
  | d, .tableRow tbl args | d, .tableSelect tbl args | d, .app tbl args => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d tbl,
      exprListStoreFreeParam_vcInstExpr allowLocVals defPure τs d args]
  | d, .tableLit _ _ _ rows =>
    exprRowsStoreFreeParam_vcInstExpr allowLocVals defPure τs d rows
  | d, .cases_ _ _ _ scrut brs elseBr => by
    simp [vcInstExpr, exprStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d scrut,
      exprBranchesStoreFreeParam_vcInstExpr allowLocVals defPure τs d brs,
      exprOptStoreFreeParam_vcInstExpr allowLocVals defPure τs d elseBr]

private theorem exprListStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) (d : Nat) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure (vcInstExprList τs d es) =
      exprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | x :: xs => by
    simp [vcInstExprList, exprListStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d x,
      exprListStoreFreeParam_vcInstExpr allowLocVals defPure τs d xs]

private theorem exprFieldsStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) (d : Nat) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure (vcInstExprFields τs d fs) =
      exprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [vcInstExprFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d x,
      exprFieldsStoreFreeParam_vcInstExpr allowLocVals defPure τs d xs]

private theorem exprRowsStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) (d : Nat) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure (vcInstExprRows τs d rs) =
      exprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [vcInstExprRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_vcInstExpr allowLocVals defPure τs d r,
      exprRowsStoreFreeParam_vcInstExpr allowLocVals defPure τs d rs]

private theorem exprBranchesStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) (d : Nat) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals defPure (vcInstExprBranches τs d bs) =
      exprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [vcInstExprBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d b,
      exprBranchesStoreFreeParam_vcInstExpr allowLocVals defPure τs d bs]

private theorem exprOptStoreFreeParam_vcInstExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) (d : Nat) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals defPure (vcInstExprOpt τs d opt) =
      exprOptStoreFreeParam allowLocVals defPure opt
  | none => rfl
  | some e => exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d e

private theorem exprListStoreFreeParam_vcInstRecBodies (allowLocVals : Bool) (defPure : Nat → Bool)
    (τs : List Ty) :
    ∀ (d : Nat) (sigs : List RecSig) (bs : List Expr),
      exprListStoreFreeParam allowLocVals defPure (vcInstRecBodies τs d sigs bs) =
      exprListStoreFreeParam allowLocVals defPure bs
  | _, _, [] => rfl
  | d, [], b :: bs => by
    simp [vcInstRecBodies, exprListStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs d b,
      exprListStoreFreeParam_vcInstRecBodies allowLocVals defPure τs d [] bs]
  | d, (pbs, _, _) :: ss, b :: bs => by
    simp [vcInstRecBodies, exprListStoreFreeParam,
      exprStoreFreeParam_vcInstExpr allowLocVals defPure τs (d + (countPolyBinders pbs).1) b,
      exprListStoreFreeParam_vcInstRecBodies allowLocVals defPure τs d ss bs]
end

theorem fullOpenExpr_rtStoreFree (Δ : Adts) {defPure : Nat → Bool}
    (τs : List Ty) {vs : List Expr} {e : Expr}
    (hvs : exprListStoreFreeParam true defPure vs = true)
    (he : rtStoreFree defPure e = true) :
    rtStoreFree defPure (fullOpenExpr Δ τs vs e) = true := by
  unfold fullOpenExpr
  refine exprStoreFreeParam_substList true defPure Δ hvs ?_
  rw [exprStoreFreeParam_vcInstExpr]
  exact he

def resolveFullValPredArgs
    (binders : List VcBinderEntry)
    (vs : List Expr) : List ValPredArg → Option (List Expr)
  | [] => some []
  | .localBvar idx :: rest =>
    match binders[idx]?, vs[idx]? with
    | some ent, some v =>
      if ent.isPolyOrRef then none
      else
        match resolveFullValPredArgs binders vs rest with
        | some tail => some (v :: tail)
        | none => none
    | _, _ => none
  | .globalDef defIdx :: rest =>
    match resolveFullValPredArgs binders vs rest with
    | some tail => some (.gvar defIdx :: tail)
    | none => none
  | .unresolvable :: _ => none

mutual
def FullValPredHolds
    (allAdts : Adts)
    (canonDefs : Defs)
    (τs : List Ty)
    (binders : List VcBinderEntry)
    (vs : List Expr) : ValPredSpec → Expr → Prop
  | .num, v => ValNum v
  | .str, v => ValStr v
  | .bool, v => ValBool v
  | .nothing, v => ValNothing v
  | .anyVal, v => isVal v = true
  | .adtOther _ _ _, v => isVal v = true
  | .recordSeedOnly _, v => isVal v = true
  | .list adtId elemTy elemPred, v =>
    ValList adtId (vcInstTy τs 0 elemTy)
      (FullValPredHolds allAdts canonDefs τs binders vs elemPred) v
  | .record [], v => isVal v = true
  | .record (f :: fs), r =>
    isVal r = true ∧
    FullValPredRecordFieldsHold allAdts canonDefs τs binders vs (f :: fs) r
  | .refine base predIdx? tyArgs valArgs, x =>
    match predIdx? with
    | none => FullValPredHolds allAdts canonDefs τs binders vs base x
    | some predDefIdx =>
      FullValPredHolds allAdts canonDefs τs binders vs base x ∧
      (AnyStoreFreeDef canonDefs predDefIdx →
       (∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → AnyStoreFreeDef canonDefs defIdx) →
       match resolveFullValPredArgs binders vs valArgs with
       | none => True
       | some argExprs =>
         let fnExpr := tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) (.gvar predDefIdx)
         EvalPureTrue allAdts canonDefs (.app fnExpr (argExprs ++ [x])))

def FullValPredRecordFieldsHold
    (allAdts : Adts)
    (canonDefs : Defs)
    (τs : List Ty)
    (binders : List VcBinderEntry)
    (vs : List Expr) : List (PString × ValPredSpec) → Expr → Prop
  | [], _ => True
  | [(fnm, fp)], r =>
    HasDirectField fnm (FullValPredHolds allAdts canonDefs τs binders vs fp) r
  | (fnm, fp) :: f2 :: rest, r =>
    HasDirectField fnm (FullValPredHolds allAdts canonDefs τs binders vs fp) r ∧
    FullValPredRecordFieldsHold allAdts canonDefs τs binders vs (f2 :: rest) r
end

theorem FullValPredHolds_isVal
    {allAdts : Adts} {canonDefs : Defs} {τs : List Ty}
    {binders : List VcBinderEntry} {vs : List Expr} :
    ∀ (spec : ValPredSpec) {v : Expr},
      FullValPredHolds allAdts canonDefs τs binders vs spec v →
      isVal v = true
  | .num, _, h => ValNum.isVal h
  | .str, _, h => ValStr.isVal h
  | .bool, _, h => ValBool.isVal h
  | .nothing, _, h => ValNothing.isVal h
  | .anyVal, _, h => h
  | .adtOther _ _ _, _, h => h
  | .recordSeedOnly _, _, h => h
  | .list _ _ ep, _, h => h.isVal (fun _ hx => FullValPredHolds_isVal ep hx)
  | .record [], _, h => h
  | .record (_ :: _), _, h => h.1
  | .refine base none _ _, _, h => FullValPredHolds_isVal base h
  | .refine base (some _) _ _, _, h => FullValPredHolds_isVal base h.1

theorem FullValPredHolds.isVal
    {allAdts : Adts} {canonDefs : Defs} {τs : List Ty}
    {binders : List VcBinderEntry} {vs : List Expr}
    {spec : ValPredSpec} {v : Expr}
    (h : FullValPredHolds allAdts canonDefs τs binders vs spec v) :
    StaticPyret.isVal v = true :=
  FullValPredHolds_isVal spec h

def FullBinderAt
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty)
    (allBinders : List VcBinderEntry) (allVs : List Expr)
    (ent : VcBinderEntry) (v : Expr) : Prop :=
  if ent.isPolyOrRef then
    isVal v = true
  else
    let pProp := FullValPredHolds allAdts canonDefs τs allBinders allVs ent.predSpec v
    match ent.letRhs? with
    | some rhs => pProp ∧ EvalPureEq allAdts canonDefs (fullOpenExpr allAdts τs allVs rhs) v
    | none => pProp

def FullBindersHold
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty)
    (allBinders : List VcBinderEntry) (allVs : List Expr) :
    List VcBinderEntry → List Expr → Prop
  | [], [] => True
  | ent :: bRest, v :: vRest =>
    FullBinderAt allAdts canonDefs τs allBinders allVs ent v ∧
    FullBindersHold allAdts canonDefs τs allBinders allVs bRest vRest
  | _, _ => False

def FullPathFactAt
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty) (allVs : List Expr)
    (pf : VcPathFact) (aid : Nat) : Prop :=
  match pf with
  | .ifCond true c => EvalPureTrue allAdts canonDefs (fullOpenExpr allAdts τs allVs c)
  | .ifCond false c => EvalPureFalse allAdts canonDefs (fullOpenExpr allAdts τs allVs c)
  | .casesMatch s adtId vi ts fIdxs =>
    let scrut := fullOpenExpr allAdts τs allVs s
    let fieldVals := fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)
    let tyArgs := ts.map (vcInstTy τs 0)
    let ctor := Expr.adtCtor adtId vi tyArgs (some aid) fieldVals
    match s with
    | .bvar bIdx =>
      if bIdx < allVs.length then
        scrut = ctor
      else
        ∀ a0 : Nat, ∃ a1 : Nat, PureRed allAdts canonDefs a0 scrut a1 ctor
    | _ =>
      ∀ a0 : Nat, ∃ a1 : Nat, PureRed allAdts canonDefs a0 scrut a1 ctor

def FullPathFactsHold
    (allAdts : Adts) (canonDefs : Defs) (τs : List Ty) (allVs : List Expr) :
    List VcPathFact → Prop
  | [] => True
  | .ifCond pol c :: rest =>
    FullPathFactAt allAdts canonDefs τs allVs (.ifCond pol c) 0 ∧
    FullPathFactsHold allAdts canonDefs τs allVs rest
  | .casesMatch s adtId vi ts fIdxs :: rest =>
    (∃ aid : Nat, FullPathFactAt allAdts canonDefs τs allVs (.casesMatch s adtId vi ts fIdxs) aid) ∧
    FullPathFactsHold allAdts canonDefs τs allVs rest

private theorem lookupFieldExpr_mem_fields {k : PString} {fv : Expr} :
    ∀ {vfs : List (PString × Expr)},
      lookupFieldExpr vfs k = some fv →
      ∃ nm, (nm, fv) ∈ vfs
  | [], h => by cases h
  | (k', v) :: rest, h => by
    unfold lookupFieldExpr at h
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨k', List.mem_cons_self⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨nm, hmem⟩ := lookupFieldExpr_mem_fields h
      exact ⟨nm, List.mem_cons_of_mem _ hmem⟩

private theorem fields_storeFree_and_refs_of_mem {nA nD : Nat} {cone : ReachableCone} {defPure : Nat → Bool}
    {nm : PString} {fv : Expr} :
    ∀ {vfs : List (PString × Expr)},
      (nm, fv) ∈ vfs →
      exprFieldsStoreFreeParam true defPure vfs = true →
      coneSimRefsFields nA nD cone vfs = true →
      rtStoreFree defPure fv = true ∧ coneSimRefs nA nD cone fv = true
  | [], hm, _, _ => by cases hm
  | (_, v) :: rest, hm, hsf, href => by
    simp only [exprFieldsStoreFreeParam, coneSimRefsFields, Bool.and_eq_true] at hsf href
    rcases List.mem_cons.mp hm with heq | htail
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩
      exact ⟨hsf.1, href.1⟩
    · exact fields_storeFree_and_refs_of_mem htail hsf.2 href.2

private theorem resolveValPredArgs_cone_inv
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (binders : List VcBinderEntry) {vs : List Expr}
    (hvsSf : exprListStoreFreeParam true defPure vs = true)
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone vs = true) :
    let vcDefPure := storeFreeDefPred (coneVcDefs cone)
    let dComb := fun j => defPure j || vcDefPure (coneRemapDef cone j)
    ∀ (valArgs : List ValPredArg) {coneArgs : List Expr},
      resolveValPredArgs cone vcDefPure binders (vs.map (remapConeExpr cone)) valArgs = some coneArgs →
      ∃ fullArgs,
        resolveFullValPredArgs binders vs valArgs = some fullArgs ∧
        coneArgs = remapConeExprList cone fullArgs ∧
        exprListStoreFreeParam true dComb fullArgs = true ∧
        coneSimRefsList allAdts.length canonDefs.length cone fullArgs = true ∧
        (∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → AnyStoreFreeDef canonDefs defIdx) := by
  intro vcDefPure dComb valArgs
  induction valArgs with
  | nil =>
    intro coneArgs h
    simp only [resolveValPredArgs, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | cons va rest ih =>
    intro coneArgs h
    cases va with
    | unresolvable => cases h
    | localBvar idx =>
      dsimp only [resolveValPredArgs] at h
      rw [List.getElem?_map] at h
      cases hb : binders[idx]? with
      | none => rw [hb] at h; cases h
      | some ent =>
        cases hv : vs[idx]? with
        | none => rw [hb, hv] at h; cases h
        | some v =>
          rw [hb, hv] at h
          dsimp only [Option.map] at h
          by_cases hipr : ent.isPolyOrRef = true
          · simp [hipr] at h
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at h
            cases htail : resolveValPredArgs cone vcDefPure binders (vs.map (remapConeExpr cone)) rest with
            | none => rw [htail] at h; cases h
            | some cTail =>
              rw [htail] at h
              rcases Option.some.inj h with rfl
              obtain ⟨fTail, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ := ih htail
              have hvMem : v ∈ vs := List.mem_of_getElem? hv
              have hvSf0 : rtStoreFree defPure v = true := by
                clear ih htail hfRes hcEq hvsRef hv
                induction vs with
                | nil => cases hvMem
                | cons x xs ihv =>
                  simp only [exprListStoreFreeParam, Bool.and_eq_true] at hvsSf
                  rcases List.mem_cons.mp hvMem with rfl | hm
                  · exact hvsSf.1
                  · exact ihv hvsSf.2 hm
              have hvSf : rtStoreFree dComb v = true :=
                exprStoreFreeParam_mono true (fun j hj => by simp [dComb, hj]) v hvSf0
              have hvRef : coneSimRefs allAdts.length canonDefs.length cone v = true :=
                (coneSimRefsList_iff_forall _ _ cone vs).mp hvsRef v hvMem
              refine ⟨v :: fTail, ?_, ?_, ?_, ?_, ?_⟩
              · simp [resolveFullValPredArgs, hb, hv, hipr, hfRes]
              · simp [remapConeExprList, hcEq]
              · simp [exprListStoreFreeParam, hvSf, hfSf]
              · simp [coneSimRefsList, hvRef, hfRef]
              · intro defIdx hm
                rcases List.mem_cons.mp hm with heq | hmem
                · cases heq
                · exact hfGlob defIdx hmem
    | globalDef defIdx =>
      dsimp only [resolveValPredArgs] at h
      by_cases hbad : (!coneHasDef cone defIdx || !vcDefPure (coneRemapDef cone defIdx)) = true
      · simp [hbad] at h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
        cases htail : resolveValPredArgs cone vcDefPure binders (vs.map (remapConeExpr cone)) rest with
        | none => rw [htail] at h; cases h
        | some cTail =>
          rw [htail] at h
          rcases Option.some.inj h with rfl
          obtain ⟨fTail, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ := ih htail
          have hPull : DefsStoreFreeOn canonDefs (fun j => vcDefPure (coneRemapDef cone j)) :=
            vcDefPure_pullback_defsStoreFreeOn hCone
          refine ⟨.gvar defIdx :: fTail, ?_, ?_, ?_, ?_, ?_⟩
          · simp [resolveFullValPredArgs, hfRes]
          · simp [remapConeExprList, remapConeExpr, hcEq]
          · simp [exprListStoreFreeParam, exprStoreFreeParam, dComb, hbad.2, hfSf]
          · simp [coneSimRefsList, coneSimRefs, hbad.1, hfRef]
          · intro dIdx hm
            rcases List.mem_cons.mp hm with heq | hmem
            · cases heq
              exact ⟨fun j => vcDefPure (coneRemapDef cone j), hPull, hbad.2⟩
            · exact hfGlob dIdx hmem

private theorem foldl_tyApp_remap_sf_refs (nA nD : Nat) (cone : ReachableCone) (dComb : Nat → Bool)
    (τs : List Ty) :
    ∀ (tyArgs : List Ty) (fn : Expr),
      tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy (τs.map (remapConeTy cone)) 0 (remapConeTy cone ta)))
        (remapConeExpr cone fn) =
        remapConeExpr cone (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) fn) ∧
      rtStoreFree dComb (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) fn) =
        rtStoreFree dComb fn ∧
      coneSimRefs nA nD cone (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) fn) =
        coneSimRefs nA nD cone fn
  | [], _ => ⟨rfl, rfl, rfl⟩
  | ta :: rest, fn => by
    have ⟨ih1, ih2, ih3⟩ := foldl_tyApp_remap_sf_refs nA nD cone dComb τs rest (.tyApp fn (vcInstTy τs 0 ta))
    dsimp only [List.foldl]
    rw [vcInstTy_remapConeTy]
    exact ⟨ih1, ih2, ih3⟩

private theorem exprListStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List Expr}
    (hx : exprListStoreFreeParam allowLocVals defPure xs = true)
    (hy : exprListStoreFreeParam allowLocVals defPure ys = true) :
    exprListStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [exprListStoreFreeParam, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

mutual
theorem fullValPred_to_coneValPred
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    (τs : List Ty) (binders : List VcBinderEntry) {vs : List Expr}
    (hvsSf : exprListStoreFreeParam true defPure vs = true)
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone vs = true) :
    ∀ (spec : ValPredSpec) {v : Expr},
      rtStoreFree defPure v = true →
      coneSimRefs allAdts.length canonDefs.length cone v = true →
      FullValPredHolds allAdts canonDefs τs binders vs spec v →
      denoteValPred (coneVcAdts cone) (coneVcDefs cone) (storeFreeDefPred (coneVcDefs cone))
        cone (τs.map (remapConeTy cone)) binders (vs.map (remapConeExpr cone))
        spec (remapConeExpr cone v)
  | .num, _, _, _, h => by cases h with | mk n => exact .mk n
  | .str, _, _, _, h => by cases h with | mk s => exact .mk s
  | .bool, _, _, _, h => by cases h with | mk b => exact .mk b
  | .nothing, _, _, _, h => by cases h; exact .mk
  | .anyVal, v, _, _, h => by dsimp only [denoteValPred]; rw [isVal_remapConeExpr]; exact h
  | .adtOther _ _ _, v, _, _, h => by dsimp only [denoteValPred]; rw [isVal_remapConeExpr]; exact h
  | .recordSeedOnly _, v, _, _, h => by dsimp only [denoteValPred]; rw [isVal_remapConeExpr]; exact h
  | .list adtId elemTy elemPred, v, hvSf, hvRef, h => by
    dsimp only [FullValPredHolds] at h
    dsimp only [denoteValPred]
    induction h with
    | empty aid =>
      dsimp only [remapConeExpr, remapConeTyList, remapConeExprList]
      rw [← vcInstTy_remapConeTy]
      exact .empty aid
    | @link aid hd tl hhd _ iht =>
      simp only [exprStoreFreeParam, exprListStoreFreeParam, coneSimRefs, coneSimRefsList,
        Bool.and_true, Bool.and_eq_true] at hvSf hvRef
      dsimp only [remapConeExpr, remapConeTyList, remapConeExprList]
      rw [← vcInstTy_remapConeTy]
      exact .link aid
        (fullValPred_to_coneValPred hCone hDefs τs binders hvsSf hvsRef elemPred hvSf.1 hvRef.1 hhd)
        (iht hvSf.2 hvRef.2)
  | .record [], v, _, _, h => by
    dsimp only [denoteValPred]; rw [isVal_remapConeExpr]; exact h
  | .record (f :: fs), r, hrSf, hrRef, h => by
    rcases h with ⟨hrVal, hFields⟩
    dsimp only [denoteValPred]
    rw [isVal_remapConeExpr]
    exact ⟨hrVal, fullValPredRecordFields_to_cone hCone hDefs τs binders hvsSf hvsRef (f :: fs) hrSf hrRef hFields⟩
  | .refine base none tyArgs valArgs, x, hxSf, hxRef, h =>
    fullValPred_to_coneValPred hCone hDefs τs binders hvsSf hvsRef base hxSf hxRef h
  | .refine base (some predDefIdx) tyArgs valArgs, x, hxSf, hxRef, h => by
    rcases h with ⟨hBase, hRefn⟩
    have hBaseCone := fullValPred_to_coneValPred hCone hDefs τs binders hvsSf hvsRef base hxSf hxRef hBase
    dsimp only [denoteValPred]
    by_cases hbad : (!coneHasDef cone predDefIdx || !(storeFreeDefPred (coneVcDefs cone)) (coneRemapDef cone predDefIdx)) = true
    · simp only [hbad, ↓reduceIte]
      exact hBaseCone
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
      cases hres : resolveValPredArgs cone (storeFreeDefPred (coneVcDefs cone)) binders (vs.map (remapConeExpr cone)) valArgs with
      | none => exact hBaseCone
      | some coneArgs =>
        dsimp only
        refine ⟨hBaseCone, ?_⟩
        let vcDefPure := storeFreeDefPred (coneVcDefs cone)
        let dComb := fun j => defPure j || vcDefPure (coneRemapDef cone j)
        have hPull : DefsStoreFreeOn canonDefs (fun j => vcDefPure (coneRemapDef cone j)) :=
          vcDefPure_pullback_defsStoreFreeOn hCone
        have hDefsComb : DefsStoreFreeOn canonDefs dComb := DefsStoreFreeOn_or hDefs hPull
        have hPredPure : AnyStoreFreeDef canonDefs predDefIdx :=
          ⟨fun j => vcDefPure (coneRemapDef cone j), hPull, hbad.2⟩
        obtain ⟨fullArgs, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ :=
          resolveValPredArgs_cone_inv hCone binders hvsSf hvsRef valArgs hres
        have hEvalFull := hRefn hPredPure hfGlob
        rw [hfRes] at hEvalFull
        dsimp only at hEvalFull
        have ⟨hfnEq, hfnSf, hfnRef⟩ :=
          foldl_tyApp_remap_sf_refs allAdts.length canonDefs.length cone dComb τs tyArgs (.gvar predDefIdx)
        dsimp only [remapConeExpr] at hfnEq
        have hxSfComb : rtStoreFree dComb x = true :=
          exprStoreFreeParam_mono true (fun j hj => by simp [dComb, hj]) x hxSf
        have hAppEq : Expr.app
            (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy (τs.map (remapConeTy cone)) 0 (remapConeTy cone ta)))
              (.gvar (coneRemapDef cone predDefIdx)))
            (coneArgs ++ [remapConeExpr cone x]) =
            remapConeExpr cone (.app
              (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) (.gvar predDefIdx))
              (fullArgs ++ [x])) := by
          rw [hfnEq, hcEq]
          dsimp only [remapConeExpr]
          rw [remapConeExprList_append]
          rfl
        rw [hAppEq]
        have hAppSf : rtStoreFree dComb
            (.app (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) (.gvar predDefIdx))
              (fullArgs ++ [x])) = true := by
          unfold rtStoreFree at hfnSf hxSfComb ⊢
          dsimp only [exprStoreFreeParam]
          rw [hfnSf, Bool.and_eq_true]
          exact ⟨by dsimp only [exprStoreFreeParam, dComb]; rw [Bool.or_eq_true]; exact Or.inr hbad.2,
            exprListStoreFreeParam_append hfSf (by simp [exprListStoreFreeParam, hxSfComb])⟩
        have hAppRef : coneSimRefs allAdts.length canonDefs.length cone
            (.app (tyArgs.foldl (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 ta)) (.gvar predDefIdx))
              (fullArgs ++ [x])) = true := by
          dsimp only [coneSimRefs]
          rw [hfnRef, Bool.and_eq_true]
          exact ⟨by simp [coneSimRefs, hbad.1],
            coneSimRefsList_append _ _ cone hfRef (by simp [coneSimRefsList, hxRef])⟩
        exact (cone_evalPureTrue_iff hCone hDefsComb hAppSf hAppRef).mpr hEvalFull

theorem fullValPredRecordFields_to_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    (τs : List Ty) (binders : List VcBinderEntry) {vs : List Expr}
    (hvsSf : exprListStoreFreeParam true defPure vs = true)
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone vs = true) :
    ∀ (fs : List (PString × ValPredSpec)) {r : Expr},
      rtStoreFree defPure r = true →
      coneSimRefs allAdts.length canonDefs.length cone r = true →
      FullValPredRecordFieldsHold allAdts canonDefs τs binders vs fs r →
      denoteValPredRecordFields (coneVcAdts cone) (coneVcDefs cone) (storeFreeDefPred (coneVcDefs cone))
        cone (τs.map (remapConeTy cone)) binders (vs.map (remapConeExpr cone))
        fs (remapConeExpr cone r)
  | [], _, _, _, _ => trivial
  | [(fnm, fp)], r, hrSf, hrRef, h => by
    dsimp only [FullValPredRecordFieldsHold] at h
    dsimp only [denoteValPredRecordFields]
    rcases h with ⟨hrVal, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
    obtain ⟨nm, hmem⟩ := lookupFieldExpr_mem_fields hlk
    have ⟨hfvSf, hfvRef⟩ := fields_storeFree_and_refs_of_mem hmem hrSf hrRef
    have ⟨hlkEq, _⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone fnm vfs
    refine ⟨by rw [isVal_remapConeExpr]; exact hrVal, aid, remapConeExprFields cone vfs,
      remapConeExpr cone fv, rfl, by rw [isValFields_remapConeExprFields]; exact hvfs,
      by rw [hlkEq, hlk]; rfl, ?_,
      fullValPred_to_coneValPred hCone hDefs τs binders hvsSf hvsRef fp hfvSf hfvRef hfp⟩
    by_cases hm : ∃ st b, fv = .methVal st b
    · rcases hm with ⟨st, b, rfl⟩; cases hnm
    · cases fv with
      | methVal st b => exact False.elim (hm ⟨st, b, rfl⟩)
      | _ => rfl
  | (fnm, fp) :: f2 :: rest, r, hrSf, hrRef, h => by
    rcases h with ⟨hHead, hTail⟩
    refine ⟨?_, fullValPredRecordFields_to_cone hCone hDefs τs binders hvsSf hvsRef (f2 :: rest) hrSf hrRef hTail⟩
    rcases hHead with ⟨hrVal, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
    obtain ⟨nm, hmem⟩ := lookupFieldExpr_mem_fields hlk
    have ⟨hfvSf, hfvRef⟩ := fields_storeFree_and_refs_of_mem hmem hrSf hrRef
    have ⟨hlkEq, _⟩ := lookupFieldExpr_remap_and_refs allAdts.length canonDefs.length cone fnm vfs
    refine ⟨by rw [isVal_remapConeExpr]; exact hrVal, aid, remapConeExprFields cone vfs,
      remapConeExpr cone fv, rfl, by rw [isValFields_remapConeExprFields]; exact hvfs,
      by rw [hlkEq, hlk]; rfl, ?_,
      fullValPred_to_coneValPred hCone hDefs τs binders hvsSf hvsRef fp hfvSf hfvRef hfp⟩
    by_cases hm : ∃ st b, fv = .methVal st b
    · rcases hm with ⟨st, b, rfl⟩; cases hnm
    · cases fv with
      | methVal st b => exact False.elim (hm ⟨st, b, rfl⟩)
      | _ => rfl
end

theorem collectBinderConeSeeds_subset :
    ∀ (bs : List VcBinderEntry) (sa sd : List Nat) (st : List Ty) (se : List Expr),
      (∀ e ∈ se, e ∈ (collectBinderConeSeeds bs sa sd st se).2.2.2) ∧
      (∀ ent ∈ bs, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
        rhs ∈ (collectBinderConeSeeds bs sa sd st se).2.2.2)
  | [], _, _, _, _ => ⟨fun _ h => h, fun _ hm => by cases hm⟩
  | ent :: rest, sa, sd, st, se => by
    unfold collectBinderConeSeeds
    by_cases hipr : ent.isPolyOrRef = true
    · simp only [hipr, ↓reduceIte]
      obtain ⟨ihSub, ihB⟩ := collectBinderConeSeeds_subset rest sa sd st se
      refine ⟨ihSub, fun b hb hnp rhs hrhs => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · rw [hipr] at hnp; cases hnp
      · exact ihB b hmem hnp rhs hrhs
    · simp only [hipr, Bool.false_eq_true, ↓reduceIte]
      rcases collectSeedRefsFromValPred ent.predSpec sa sd st with ⟨sa1, sd1, st1⟩
      dsimp only
      cases hr : ent.letRhs? with
      | none =>
        dsimp only
        obtain ⟨ihSub, ihB⟩ := collectBinderConeSeeds_subset rest sa1 sd1 st1 se
        refine ⟨ihSub, fun b hb hnp rhs hrhs => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hmem
        · rw [hr] at hrhs; cases hrhs
        · exact ihB b hmem hnp rhs hrhs
      | some r0 =>
        dsimp only
        obtain ⟨ihSub, ihB⟩ := collectBinderConeSeeds_subset rest sa1 sd1 st1 (r0 :: se)
        refine ⟨fun e he => ihSub e (List.mem_cons_of_mem _ he), fun b hb hnp rhs hrhs => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hmem
        · rw [hr] at hrhs; rcases Option.some.inj hrhs with rfl
          exact ihSub r0 List.mem_cons_self
        · exact ihB b hmem hnp rhs hrhs

theorem collectPathFactConeSeeds_subset :
    ∀ (pfs : List VcPathFact) (sa : List Nat) (st : List Ty) (se : List Expr),
      (∀ e ∈ se, e ∈ (collectPathFactConeSeeds pfs sa st se).2.2) ∧
      (∀ pol c, VcPathFact.ifCond pol c ∈ pfs → c ∈ (collectPathFactConeSeeds pfs sa st se).2.2) ∧
      (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pfs →
        s ∈ (collectPathFactConeSeeds pfs sa st se).2.2)
  | [], _, _, _ => ⟨fun _ h => h, fun _ _ hm => (nomatch hm), fun _ _ _ _ _ hm => (nomatch hm)⟩
  | .ifCond pol0 c0 :: rest, sa, st, se => by
    unfold collectPathFactConeSeeds
    obtain ⟨ihSub, ihIf, ihCases⟩ := collectPathFactConeSeeds_subset rest sa st (c0 :: se)
    refine ⟨fun e he => ihSub e (List.mem_cons_of_mem _ he), fun pol c hm => ?_, fun s aid vi ts fIdxs hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hmem
      · cases heq; exact ihSub c0 List.mem_cons_self
      · exact ihIf pol c hmem
    · rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
      · exact ihCases s aid vi ts fIdxs hmem
  | .casesMatch s0 aid0 vi0 ts0 f0 :: rest, sa, st, se => by
    unfold collectPathFactConeSeeds
    obtain ⟨ihSub, ihIf, ihCases⟩ := collectPathFactConeSeeds_subset rest (aid0 :: sa) (ts0 ++ st) (s0 :: se)
    refine ⟨fun e he => ihSub e (List.mem_cons_of_mem _ he), fun pol c hm => ?_, fun s aid vi ts fIdxs hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
      · exact ihIf pol c hmem
    · rcases List.mem_cons.mp hm with heq | hmem
      · cases heq; exact ihSub s0 List.mem_cons_self
      · exact ihCases s aid vi ts fIdxs hmem

theorem collectVcConeSeeds_exprs_mem
    (isValPure : Bool) (baseTy : Ty) (valExpr condExpr : Expr)
    (env : List VcBinderEntry) (actualPred : ValPredSpec) (purePathFacts : List VcPathFact) :
    let seedExprs := (collectVcConeSeeds isValPure baseTy valExpr condExpr env actualPred purePathFacts).2.2.2
    condExpr ∈ seedExprs ∧
    (isValPure = true → valExpr ∈ seedExprs) ∧
    (∀ ent ∈ env, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs → rhs ∈ seedExprs) ∧
    (∀ pol c, VcPathFact.ifCond pol c ∈ purePathFacts → c ∈ seedExprs) ∧
    (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ purePathFacts → s ∈ seedExprs) := by
  unfold collectVcConeSeeds
  dsimp only
  let se0 : List Expr := if isValPure then [condExpr, valExpr] else [condExpr]
  obtain ⟨hBSub, hBMem⟩ := collectBinderConeSeeds_subset env [] [] [baseTy] se0
  rcases hB : collectBinderConeSeeds env [] [] [baseTy] se0 with ⟨sa1, sd1, st1, se1⟩
  rw [hB] at hBSub hBMem
  dsimp only at hBSub hBMem
  let trip2 := if !isValPure then collectSeedRefsFromValPred actualPred sa1 sd1 st1 else (sa1, sd1, st1)
  obtain ⟨hPSub, hPIf, hPCases⟩ := collectPathFactConeSeeds_subset purePathFacts trip2.1 trip2.2.2 se1
  change condExpr ∈ (collectPathFactConeSeeds purePathFacts trip2.1 trip2.2.2 se1).2.2 ∧
    (isValPure = true → valExpr ∈ (collectPathFactConeSeeds purePathFacts trip2.1 trip2.2.2 se1).2.2) ∧
    (∀ ent ∈ env, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
      rhs ∈ (collectPathFactConeSeeds purePathFacts trip2.1 trip2.2.2 se1).2.2) ∧
    (∀ pol c, VcPathFact.ifCond pol c ∈ purePathFacts →
      c ∈ (collectPathFactConeSeeds purePathFacts trip2.1 trip2.2.2 se1).2.2) ∧
    (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ purePathFacts →
      s ∈ (collectPathFactConeSeeds purePathFacts trip2.1 trip2.2.2 se1).2.2)
  have hSe1Eq : (collectBinderConeSeeds env [] [] [baseTy] se0).2.2.2 = se1 := by rw [hB]
  have hTripEq : (if !isValPure then collectSeedRefsFromValPred actualPred
      (collectBinderConeSeeds env [] [] [baseTy] se0).1
      (collectBinderConeSeeds env [] [] [baseTy] se0).2.1
      (collectBinderConeSeeds env [] [] [baseTy] se0).2.2.1
    else
      ((collectBinderConeSeeds env [] [] [baseTy] se0).1,
       (collectBinderConeSeeds env [] [] [baseTy] se0).2.1,
       (collectBinderConeSeeds env [] [] [baseTy] se0).2.2.1)) = trip2 := by
    dsimp only [trip2]; rw [hB]
  refine ⟨hPSub condExpr (hBSub condExpr ?_), fun hvp => hPSub valExpr (hBSub valExpr ?_),
    fun ent hent hnp rhs hrhs => hPSub rhs (hBMem ent hent hnp rhs hrhs), hPIf, hPCases⟩
  · cases isValPure <;> simp [se0]
  · simp [se0, hvp]

theorem fullBinders_to_coneBinders
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    (τs : List Ty) (allBinders : List VcBinderEntry) {allVs : List Expr}
    (hvsSf : exprListStoreFreeParam true defPure allVs = true)
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone allVs = true) :
    ∀ {bs : List VcBinderEntry} {vs : List Expr},
      (∀ v ∈ vs, rtStoreFree defPure v = true ∧ coneSimRefs allAdts.length canonDefs.length cone v = true) →
      (∀ ent ∈ bs, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
        rtStoreFree defPure rhs = true ∧ coneSimRefs allAdts.length canonDefs.length cone rhs = true) →
      FullBindersHold allAdts canonDefs τs allBinders allVs bs vs →
      ConeBindersHold (coneVcAdts cone) (coneVcDefs cone) (storeFreeDefPred (coneVcDefs cone))
        cone (τs.map (remapConeTy cone)) allBinders (allVs.map (remapConeExpr cone))
        bs (vs.map (remapConeExpr cone))
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h
  | ent :: bRest, v :: vRest, hvSub, hbRhs, hHold => by
    rcases hHold with ⟨hHead, hTail⟩
    have hv0 := hvSub v List.mem_cons_self
    refine ⟨?_, fullBinders_to_coneBinders hCone hDefs τs allBinders hvsSf hvsRef
      (fun u hu => hvSub u (List.mem_cons_of_mem _ hu))
      (fun b hb => hbRhs b (List.mem_cons_of_mem _ hb)) hTail⟩
    unfold FullBinderAt at hHead
    unfold denoteVcBinderAt
    by_cases hipr : ent.isPolyOrRef = true
    · simp only [hipr, ↓reduceIte] at hHead ⊢
      rw [isVal_remapConeExpr]; exact hHead
    · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
      have hiprF : ent.isPolyOrRef = false := Bool.eq_false_iff.mpr hipr
      cases hrhs : ent.letRhs? with
      | none =>
        simp only [hrhs] at hHead ⊢
        exact fullValPred_to_coneValPred hCone hDefs τs allBinders hvsSf hvsRef ent.predSpec hv0.1 hv0.2 hHead
      | some rhs =>
        simp only [hrhs] at hHead ⊢
        obtain ⟨hrhsSf, hrhsRef⟩ := hbRhs ent List.mem_cons_self hiprF rhs hrhs
        have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone τs hvsRef hrhsRef
        have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hvsSf hrhsSf
        refine ⟨fullValPred_to_coneValPred hCone hDefs τs allBinders hvsSf hvsRef ent.predSpec hv0.1 hv0.2 hHead.1, ?_⟩
        rw [hOpenEq]
        exact (cone_evalPureEq_iff hCone hDefs hOpenSf hOpenRef).mpr hHead.2

private theorem map_casesFields_remapCone (cone : ReachableCone) (allVs : List Expr) :
    ∀ (fIdxs : List Nat),
      fIdxs.map (fun idx =>
        if h : idx < (allVs.map (remapConeExpr cone)).length then
          (allVs.map (remapConeExpr cone))[idx]
        else .lit .nothing) =
      remapConeExprList cone (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing))
  | [] => rfl
  | idx :: rest => by
    dsimp only [List.map, remapConeExprList]
    rw [← map_casesFields_remapCone cone allVs rest]
    simp only [List.length_map]
    by_cases hi : idx < allVs.length
    · simp [hi]
    · simp [hi, remapConeExpr]

private theorem map_casesTyArgs_remapCone (cone : ReachableCone) (τs : List Ty) :
    ∀ (ts : List Ty),
      ts.map (fun t => vcInstTy (τs.map (remapConeTy cone)) 0 (remapConeTy cone t)) =
      remapConeTyList cone (ts.map (vcInstTy τs 0))
  | [] => rfl
  | t :: ts => by
    dsimp only [List.map, remapConeTyList]
    rw [vcInstTy_remapConeTy, map_casesTyArgs_remapCone cone τs ts]

theorem fullPathFacts_to_conePathFacts
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DefsStoreFreeOn canonDefs defPure)
    (τs : List Ty) {allVs : List Expr}
    (hvsSf : exprListStoreFreeParam true defPure allVs = true)
    (hvsRef : coneSimRefsList allAdts.length canonDefs.length cone allVs = true) :
    ∀ {pfs : List VcPathFact},
      (∀ pol c, VcPathFact.ifCond pol c ∈ pfs →
        rtStoreFree defPure c = true ∧ coneSimRefs allAdts.length canonDefs.length cone c = true) →
      (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pfs →
        rtStoreFree defPure s = true ∧ coneSimRefs allAdts.length canonDefs.length cone s = true) →
      FullPathFactsHold allAdts canonDefs τs allVs pfs →
      ConePathFactsHold (coneVcAdts cone) (coneVcDefs cone) cone
        (τs.map (remapConeTy cone)) (allVs.map (remapConeExpr cone)) pfs
  | [], _, _, _ => trivial
  | .ifCond pol c :: rest, hIf, hCases, hHold => by
    rcases hHold with ⟨hHead, hTail⟩
    obtain ⟨hcSf, hcRef⟩ := hIf pol c List.mem_cons_self
    have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone τs hvsRef hcRef
    have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hvsSf hcSf
    refine ⟨?_, fullPathFacts_to_conePathFacts hCone hDefs τs hvsSf hvsRef
      (fun p' c' hm => hIf p' c' (List.mem_cons_of_mem _ hm))
      (fun s' a' v' t' f' hm => hCases s' a' v' t' f' (List.mem_cons_of_mem _ hm)) hTail⟩
    cases pol
    · dsimp only [FullPathFactAt] at hHead
      dsimp only [denoteVcPathFactAt]
      rw [hOpenEq]
      exact (cone_evalPureFalse_iff hCone hDefs hOpenSf hOpenRef).mpr hHead
    · dsimp only [FullPathFactAt] at hHead
      dsimp only [denoteVcPathFactAt]
      rw [hOpenEq]
      exact (cone_evalPureTrue_iff hCone hDefs hOpenSf hOpenRef).mpr hHead
  | .casesMatch s adtId vi ts fIdxs :: rest, hIf, hCases, hHold => by
    rcases hHold with ⟨⟨aid, hHead⟩, hTail⟩
    obtain ⟨hsSf, hsRef⟩ := hCases s adtId vi ts fIdxs List.mem_cons_self
    have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone τs hvsRef hsRef
    have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hvsSf hsSf
    refine ⟨⟨aid, ?_⟩, fullPathFacts_to_conePathFacts hCone hDefs τs hvsSf hvsRef
      (fun p' c' hm => hIf p' c' (List.mem_cons_of_mem _ hm))
      (fun s' a' v' t' f' hm => hCases s' a' v' t' f' (List.mem_cons_of_mem _ hm)) hTail⟩
    unfold FullPathFactAt at hHead
    unfold denoteVcPathFactAt
    dsimp only at hHead ⊢
    rw [hOpenEq, map_casesFields_remapCone, map_casesTyArgs_remapCone, List.length_map]
    cases s with
    | bvar bIdx =>
      by_cases hb : bIdx < allVs.length
      · simp only [hb, ↓reduceIte] at hHead ⊢
        exact congrArg (remapConeExpr cone) hHead
      · simp only [hb, ↓reduceIte] at hHead ⊢
        intro a0
        obtain ⟨a1, hRed⟩ := hHead a0
        exact ⟨a1, cone_pureRed_to_cone hCone hDefs hOpenSf hOpenRef hRed⟩
    | _ =>
      intro a0
      obtain ⟨a1, hRed⟩ := hHead a0
      exact ⟨a1, cone_pureRed_to_cone hCone hDefs hOpenSf hOpenRef hRed⟩

end StaticPyretVerify
