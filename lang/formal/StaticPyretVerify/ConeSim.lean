import StaticPyretVerify.StoreFree

namespace StaticPyretVerify

open StaticPyret

mutual
theorem dynExprStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (e : DynExpr),
      dynExprStoreFreeParam allowLocVals d1 e = true →
      dynExprStoreFreeParam allowLocVals d2 e = true
  | .bvar _, _ | .lit _, _ => rfl
  | .gvar idx, h => hd idx h
  | .refVal _, h | .arrVal _, h => h
  | .allocRef _, h | .allocUninit, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _, h | .rawArrayOf _ _, h | .rawArrayGet _ _, h
  | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => h
  | .primApp _ args, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, dynExprListStoreFreeParam_mono allowLocVals hd args h.2⟩
  | .lam _ b, h | .methVal b, h =>
    dynExprStoreFreeParam_mono allowLocVals hd b h
  | .tupleGet x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x, h | .tableEmptyFromRow x, h
  | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .raise x, h =>
    dynExprStoreFreeParam_mono allowLocVals hd x h
  | .recLam _ bodies _, h =>
    dynExprListStoreFreeParam_mono allowLocVals hd bodies h
  | .letrec _ bodies body, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprListStoreFreeParam_mono allowLocVals hd bodies h.1,
      dynExprStoreFreeParam_mono allowLocVals hd body h.2⟩
  | .tuple _ es, h | .adtCtor _ _ _ es, h =>
    dynExprListStoreFreeParam_mono allowLocVals hd es h
  | .record _ fs, h | .rowLit _ fs, h =>
    dynExprFieldsStoreFreeParam_mono allowLocVals hd fs h
  | .recExtend base updates, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd base h.1,
      dynExprFieldsStoreFreeParam_mono allowLocVals hd updates h.2⟩
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .asTag _ a b, h | .let_ a b, h | .seq a b, h
  | .refineCast _ a b, h | .refineCheck _ a b, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd a h.1,
      dynExprStoreFreeParam_mono allowLocVals hd b h.2⟩
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .if_ a b c, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynExprStoreFreeParam_mono allowLocVals hd a h.1.1,
      dynExprStoreFreeParam_mono allowLocVals hd b h.1.2⟩,
      dynExprStoreFreeParam_mono allowLocVals hd c h.2⟩
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd tbl h.1,
      dynExprListStoreFreeParam_mono allowLocVals hd args h.2⟩
  | .tableLit _ _ rows, h =>
    dynExprRowsStoreFreeParam_mono allowLocVals hd rows h
  | .cases_ _ scrut branches elseBr, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨⟨dynExprStoreFreeParam_mono allowLocVals hd scrut h.1.1,
      dynExprBranchesStoreFreeParam_mono allowLocVals hd branches h.1.2⟩,
      dynExprOptStoreFreeParam_mono allowLocVals hd elseBr h.2⟩

theorem dynExprListStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals d1 es = true →
      dynExprListStoreFreeParam allowLocVals d2 es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd x h.1,
      dynExprListStoreFreeParam_mono allowLocVals hd xs h.2⟩

theorem dynExprFieldsStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals d1 fs = true →
      dynExprFieldsStoreFreeParam allowLocVals d2 fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd x h.1,
      dynExprFieldsStoreFreeParam_mono allowLocVals hd xs h.2⟩

theorem dynExprRowsStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals d1 rs = true →
      dynExprRowsStoreFreeParam allowLocVals d2 rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprListStoreFreeParam_mono allowLocVals hd r h.1,
      dynExprRowsStoreFreeParam_mono allowLocVals hd rs h.2⟩

theorem dynExprBranchesStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam allowLocVals d1 bs = true →
      dynExprBranchesStoreFreeParam allowLocVals d2 bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [dynExprBranchesStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨dynExprStoreFreeParam_mono allowLocVals hd b h.1,
      dynExprBranchesStoreFreeParam_mono allowLocVals hd bs h.2⟩

theorem dynExprOptStoreFreeParam_mono (allowLocVals : Bool) {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) :
    ∀ (opt : Option DynExpr),
      dynExprOptStoreFreeParam allowLocVals d1 opt = true →
      dynExprOptStoreFreeParam allowLocVals d2 opt = true
  | none, _ => rfl
  | some e, h => dynExprStoreFreeParam_mono allowLocVals hd e h
end

theorem dynExprStoreFreeGiven_mono {d1 d2 : Nat → Bool}
    (hd : ∀ i, d1 i = true → d2 i = true) {e : DynExpr}
    (h : dynExprStoreFreeGiven d1 e = true) :
    dynExprStoreFreeGiven d2 e = true := by
  rw [← dynExprStoreFreeParam_false_eq] at h ⊢
  exact dynExprStoreFreeParam_mono false hd e h

theorem DynDefsStoreFreeOn_or {D : DynDefs} {d1 d2 : Nat → Bool}
    (h1 : DynDefsStoreFreeOn D d1) (h2 : DynDefsStoreFreeOn D d2) :
    DynDefsStoreFreeOn D (fun i => d1 i || d2 i) := by
  intro idx h
  simp only [Bool.or_eq_true] at h
  rcases h with hL | hR
  · obtain ⟨body, hd, hbody⟩ := h1 idx hL
    exact ⟨body, hd, dynExprStoreFreeGiven_mono (fun j hj => by simp [hj]) hbody⟩
  · obtain ⟨body, hd, hbody⟩ := h2 idx hR
    exact ⟨body, hd, dynExprStoreFreeGiven_mono (fun j hj => by simp [hj]) hbody⟩

mutual
theorem dynExprStoreFreeParam_remapConeDynExpr (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (e : DynExpr),
      dynExprStoreFreeParam allowLocVals vcDefPure (remapConeDynExpr cone e) =
      dynExprStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) e
  | .bvar _ | .lit _ | .gvar _ | .refVal _ | .arrVal _
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp p args => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure args]
  | .lam _ b | .methVal b =>
    dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure b
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .raise x =>
    dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure x
  | .recLam _ bodies _ =>
    dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure bodies
  | .letrec _ bodies body => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure bodies,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure body]
  | .tuple _ es | .adtCtor _ _ _ es =>
    dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure es
  | .record _ fs | .rowLit _ fs =>
    dynExprFieldsStoreFreeParam_remapConeDynExprFields allowLocVals cone vcDefPure fs
  | .recExtend base updates => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure base,
      dynExprFieldsStoreFreeParam_remapConeDynExprFields allowLocVals cone vcDefPure updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ a b | .seq a b | .refineCast _ a b | .refineCheck _ a b => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure a,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure a,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure b,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure tbl,
      dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure args]
  | .tableLit _ _ rows =>
    dynExprRowsStoreFreeParam_remapConeDynExprRows allowLocVals cone vcDefPure rows
  | .cases_ _ scrut branches elseBr => by
    simp [remapConeDynExpr, dynExprStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure scrut,
      dynExprBranchesStoreFreeParam_remapConeDynExprBranches allowLocVals cone vcDefPure branches,
      dynExprOptStoreFreeParam_remapConeDynExprOpt allowLocVals cone vcDefPure elseBr]

theorem dynExprListStoreFreeParam_remapConeDynExprList (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals vcDefPure (remapConeDynExprList cone es) =
      dynExprListStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) es
  | [] => rfl
  | x :: xs => by
    simp [remapConeDynExprList, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure x,
      dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure xs]

theorem dynExprFieldsStoreFreeParam_remapConeDynExprFields (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals vcDefPure (remapConeDynExprFields cone fs) =
      dynExprFieldsStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeDynExprFields, dynExprFieldsStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure x,
      dynExprFieldsStoreFreeParam_remapConeDynExprFields allowLocVals cone vcDefPure xs]

theorem dynExprRowsStoreFreeParam_remapConeDynExprRows (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals vcDefPure (remapConeDynExprRows cone rs) =
      dynExprRowsStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeDynExprRows, dynExprRowsStoreFreeParam,
      dynExprListStoreFreeParam_remapConeDynExprList allowLocVals cone vcDefPure r,
      dynExprRowsStoreFreeParam_remapConeDynExprRows allowLocVals cone vcDefPure rs]

theorem dynExprBranchesStoreFreeParam_remapConeDynExprBranches (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam allowLocVals vcDefPure (remapConeDynExprBranches cone bs) =
      dynExprBranchesStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [remapConeDynExprBranches, dynExprBranchesStoreFreeParam,
      dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure b,
      dynExprBranchesStoreFreeParam_remapConeDynExprBranches allowLocVals cone vcDefPure bs]

theorem dynExprOptStoreFreeParam_remapConeDynExprOpt (allowLocVals : Bool) (cone : ReachableCone)
    (vcDefPure : Nat → Bool) :
    ∀ (opt : Option DynExpr),
      dynExprOptStoreFreeParam allowLocVals vcDefPure (remapConeDynExprOpt cone opt) =
      dynExprOptStoreFreeParam allowLocVals (fun i => vcDefPure (coneRemapDef cone i)) opt
  | none => rfl
  | some e => dynExprStoreFreeParam_remapConeDynExpr allowLocVals cone vcDefPure e
end

theorem dynExprStoreFreeGiven_remapConeDynExpr (cone : ReachableCone) (vcDefPure : Nat → Bool) (e : DynExpr) :
    dynExprStoreFreeGiven vcDefPure (remapConeDynExpr cone e) =
    dynExprStoreFreeGiven (fun i => vcDefPure (coneRemapDef cone i)) e := by
  rw [← dynExprStoreFreeParam_false_eq, ← dynExprStoreFreeParam_false_eq]
  exact dynExprStoreFreeParam_remapConeDynExpr false cone vcDefPure e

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
      (coneVcDynDefs cone)[coneRemapDef cone id]? = some (coneDynExpr cone d.body) ∧
      coneExprRefsIn allAdts.length canonDefs.length (coneHasAdt cone) (coneHasDef cone) d.body = true
  def_out : ∀ id, coneHasDef cone id = false →
    (coneVcDynDefs cone)[coneRemapDef cone id]? = none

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
        | zero => simp [hk0]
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
  | .let_ t a b | .unverifiedCast t _ a b | .verifiedCast t _ a b => by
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
  | .let_ t a b | .unverifiedCast t _ a b | .verifiedCast t _ a b => by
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
        rw [hr1, hr2] at heq; subst heq
        exact hAInj a1 a2 n1 hm1 hm2
      · have hr2 := hRemapAdt_out a2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq; omega
    · have hr1 := hRemapAdt_out a1 (Bool.eq_false_iff.mpr h1)
      by_cases h2 : coneHasAdt cone a2 = true
      · obtain ⟨n2, _, hlt2, hr2, _⟩ := hRemapAdt_in a2 h2
        rw [hr1, hr2] at heq; omega
      · have hr2 := hRemapAdt_out a2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq; omega
  · intro i1 i2 heq
    by_cases h1 : coneHasDef cone i1 = true
    · obtain ⟨n1, hm1, hlt1, hr1, _⟩ := hRemapDef_in i1 h1
      by_cases h2 : coneHasDef cone i2 = true
      · obtain ⟨n2, hm2, _, hr2, _⟩ := hRemapDef_in i2 h2
        rw [hr1, hr2] at heq; subst heq
        exact hDInj i1 i2 n1 hm1 hm2
      · have hr2 := hRemapDef_out i2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq; omega
    · have hr1 := hRemapDef_out i1 (Bool.eq_false_iff.mpr h1)
      by_cases h2 : coneHasDef cone i2 = true
      · obtain ⟨n2, _, hlt2, hr2, _⟩ := hRemapDef_in i2 h2
        rw [hr1, hr2] at heq; omega
      · have hr2 := hRemapDef_out i2 (Bool.eq_false_iff.mpr h2)
        rw [hr1, hr2] at heq; omega
  · intro id hIn
    obtain ⟨newId, _, _, hr, hl⟩ := hRemapAdt_in id hIn
    have hIdLt : id < allAdts.length := by
      rw [hHasAdt] at hIn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
      exact hIn.1
    cases hgetA : allAdts[id]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hgetA; omega
    | some adtVal =>
      rw [hgetA] at hl
      refine ⟨adtVal, rfl, ?_⟩
      unfold coneVcAdts
      dsimp only [cone]
      rw [hr, List.getElem?_map, hl]; rfl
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
    · unfold coneVcDynDefs
      dsimp only [cone]
      rw [hr, List.getElem?_map, hl]; rfl
    · rw [coneExprRefsIn_congr allAdts.length canonDefs.length hkaEq hkdEq]
      exact hbody
  · intro id hOut
    have hr := hRemapDef_out id hOut
    unfold coneVcDynDefs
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
        have := List.getElem?_eq_none_iff.mp hd; omega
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
    (coneHasDef cone j && dynStoreFreeDefPred (coneVcDynDefs cone) (coneRemapDef cone j)) =
      dynStoreFreeDefPred (coneVcDynDefs cone) (coneRemapDef cone j) := by
  by_cases hIn : coneHasDef cone j = true
  · simp [hIn]
  · have hOut : coneHasDef cone j = false := Bool.eq_false_iff.mpr hIn
    simp only [hOut, Bool.false_and]
    by_cases hP : dynStoreFreeDefPred (coneVcDynDefs cone) (coneRemapDef cone j) = true
    · obtain ⟨_, hd, _⟩ := dynStoreFreeDefPred_sound (coneVcDynDefs cone) _ hP
      rw [hCone.def_out j hOut] at hd
      cases hd
    · exact (Bool.eq_false_iff.mpr hP).symm

theorem vcDefPure_pullback_dynDefsStoreFreeOn {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    DynDefsStoreFreeOn (eraseDefs canonDefs)
      (fun j => dynStoreFreeDefPred (coneVcDynDefs cone) (coneRemapDef cone j)) := by
  intro idx hP
  dsimp only at hP
  have hIn : coneHasDef cone idx = true := by
    have heq := vcDefPure_pullback_eq hCone idx
    rw [hP] at heq
    simp only [Bool.and_true] at heq
    exact heq
  obtain ⟨d, hd, hvcD, _⟩ := hCone.def_in idx hIn
  obtain ⟨d_c, hd_c, hbody_c⟩ := dynStoreFreeDefPred_sound (coneVcDynDefs cone) (coneRemapDef cone idx) hP
  rw [hvcD] at hd_c
  rcases Option.some.inj hd_c with rfl
  unfold coneDynExpr at hbody_c
  rw [dynExprStoreFreeGiven_remapConeDynExpr] at hbody_c
  refine ⟨eraseExpr d.body, ?_, hbody_c⟩
  unfold eraseDefs
  rw [List.getElem?_map, hd]; rfl

theorem remapConeDynExprList_eq_map (cone : ReachableCone) :
    ∀ (es : List DynExpr), remapConeDynExprList cone es = es.map (remapConeDynExpr cone)
  | [] => rfl
  | x :: xs => congrArg (remapConeDynExpr cone x :: ·) (remapConeDynExprList_eq_map cone xs)

theorem remapConeDynExprList_append (cone : ReachableCone) :
    ∀ (xs ys : List DynExpr),
      remapConeDynExprList cone (xs ++ ys) = remapConeDynExprList cone xs ++ remapConeDynExprList cone ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (remapConeDynExpr cone x :: ·) (remapConeDynExprList_append cone xs ys)

theorem remapConeDynExprFields_append (cone : ReachableCone) :
    ∀ (xs ys : List (PString × DynExpr)),
      remapConeDynExprFields cone (xs ++ ys) = remapConeDynExprFields cone xs ++ remapConeDynExprFields cone ys
  | [], _ => rfl
  | (k, x) :: xs, ys => congrArg ((k, remapConeDynExpr cone x) :: ·) (remapConeDynExprFields_append cone xs ys)

theorem remapConeDynExprRows_append (cone : ReachableCone) :
    ∀ (xs ys : List (List DynExpr)),
      remapConeDynExprRows cone (xs ++ ys) = remapConeDynExprRows cone xs ++ remapConeDynExprRows cone ys
  | [], _ => rfl
  | r :: rs, ys => congrArg (remapConeDynExprList cone r :: ·) (remapConeDynExprRows_append cone rs ys)

@[simp] theorem remapConeTyFields_length (cone : ReachableCone) :
    ∀ (fs : List (PString × Ty)), (remapConeTyFields cone fs).length = fs.length
  | [] => rfl
  | (_, _) :: fs => congrArg (· + 1) (remapConeTyFields_length cone fs)

@[simp] theorem remapConeDynExprList_length (cone : ReachableCone) :
    ∀ (es : List DynExpr), (remapConeDynExprList cone es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (remapConeDynExprList_length cone es)

@[simp] theorem remapConeDynExprFields_length (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)), (remapConeDynExprFields cone fs).length = fs.length
  | [] => rfl
  | (_, _) :: fs => congrArg (· + 1) (remapConeDynExprFields_length cone fs)

@[simp] theorem remapConeDynExprRows_length (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)), (remapConeDynExprRows cone rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg (· + 1) (remapConeDynExprRows_length cone rs)

mutual
theorem isDynVal_remapConeDynExpr (cone : ReachableCone) :
    ∀ (e : DynExpr), isDynVal (remapConeDynExpr cone e) = isDynVal e
  | .lit _ | .lam _ _ | .recLam _ _ _ | .methVal _ | .refVal _ | .arrVal _ => rfl
  | .tuple opt es => by cases opt <;> simp [remapConeDynExpr, isDynVal, isDynValList_remapConeDynExprList cone es]
  | .record opt fs => by cases opt <;> simp [remapConeDynExpr, isDynVal, isDynValFields_remapConeDynExprFields cone fs]
  | .rowLit opt fs => by cases opt <;> simp [remapConeDynExpr, isDynVal, isDynValFields_remapConeDynExprFields cone fs]
  | .tableLit opt _ rs => by cases opt <;> simp [remapConeDynExpr, isDynVal, isDynValRows_remapConeDynExprRows cone rs]
  | .adtCtor _ _ opt es => by cases opt <;> simp [remapConeDynExpr, isDynVal, isDynValList_remapConeDynExprList cone es]
  | .bvar _ | .gvar _ | .letrec _ _ _
  | .tupleGet _ _ | .recExtend _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ | .if_ _ _ _
  | .seq _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ | .refineCheck _ _ _ => rfl

theorem isDynValList_remapConeDynExprList (cone : ReachableCone) :
    ∀ (es : List DynExpr), isDynValList (remapConeDynExprList cone es) = isDynValList es
  | [] => rfl
  | x :: xs => by
    simp [remapConeDynExprList, isDynValList, isDynVal_remapConeDynExpr cone x,
      isDynValList_remapConeDynExprList cone xs]

theorem isDynValFields_remapConeDynExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)), isDynValFields (remapConeDynExprFields cone fs) = isDynValFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeDynExprFields, isDynValFields, isDynVal_remapConeDynExpr cone x,
      isDynValFields_remapConeDynExprFields cone xs]

theorem isDynValRows_remapConeDynExprRows (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)), isDynValRows (remapConeDynExprRows cone rs) = isDynValRows rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeDynExprRows, isDynValRows, isDynValList_remapConeDynExprList cone r,
      isDynValRows_remapConeDynExprRows cone rs]
end

theorem isDynFuncVal_remapConeDynExpr (cone : ReachableCone) (e : DynExpr) :
    isDynFuncVal (remapConeDynExpr cone e) = isDynFuncVal e := by
  cases e <;> rfl

theorem isDynMethVal_remapConeDynExpr (cone : ReachableCone) (e : DynExpr) :
    isDynMethVal (remapConeDynExpr cone e) = isDynMethVal e := by
  cases e <;> rfl

theorem isDynEqStructCtor_remapConeDynExpr (cone : ReachableCone) (e : DynExpr) :
    isDynEqStructCtor (remapConeDynExpr cone e) = isDynEqStructCtor e := by
  cases e <;> rfl

mutual
theorem valDepth_remapConeDynExpr (cone : ReachableCone) :
    ∀ (e : DynExpr), valDepth (remapConeDynExpr cone e) = valDepth e
  | .tuple _ es | .adtCtor _ _ _ es => by
    simp [remapConeDynExpr, valDepth, valDepthList_remapConeDynExprList cone es]
  | .record _ fs | .rowLit _ fs => by
    simp [remapConeDynExpr, valDepth, valDepthFields_remapConeDynExprFields cone fs]
  | .tableLit _ _ rs => by
    simp [remapConeDynExpr, valDepth, valDepthRows_remapConeDynExprRows cone rs]
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ | .letrec _ _ _ | .methVal _
  | .tupleGet _ _ | .recExtend _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ | .allocUninit | .deref _ | .setRef _ _ | .arrVal _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ | .if_ _ _ _
  | .seq _ _ | .tryCatch _ _ | .raise _
  | .refineCast _ _ _ | .refineCheck _ _ _ => rfl

theorem valDepthList_remapConeDynExprList (cone : ReachableCone) :
    ∀ (es : List DynExpr), valDepthList (remapConeDynExprList cone es) = valDepthList es
  | [] => rfl
  | x :: xs => by
    simp [remapConeDynExprList, valDepthList, valDepth_remapConeDynExpr cone x,
      valDepthList_remapConeDynExprList cone xs]

theorem valDepthFields_remapConeDynExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)), valDepthFields (remapConeDynExprFields cone fs) = valDepthFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeDynExprFields, valDepthFields, valDepth_remapConeDynExpr cone x,
      valDepthFields_remapConeDynExprFields cone xs]

theorem valDepthRows_remapConeDynExprRows (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)), valDepthRows (remapConeDynExprRows cone rs) = valDepthRows rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeDynExprRows, valDepthRows, valDepthList_remapConeDynExprList cone r,
      valDepthRows_remapConeDynExprRows cone rs]
end

theorem forall2_remapConeDynExprList (cone : ReachableCone) :
    ∀ (es : List DynExpr), List.Forall₂ (fun e1 e2 => e1 = remapConeDynExpr cone e2) (remapConeDynExprList cone es) es
  | [] => .nil
  | _ :: xs => .cons rfl (forall2_remapConeDynExprList cone xs)

theorem forall2_remapConeDynExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)),
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ p1.2 = remapConeDynExpr cone p2.2) (remapConeDynExprFields cone fs) fs
  | [] => .nil
  | (_, _) :: xs => .cons ⟨rfl, rfl⟩ (forall2_remapConeDynExprFields cone xs)

theorem forall2_remapConeDynExprRows (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)),
      List.Forall₂ (List.Forall₂ (fun e1 e2 => e1 = remapConeDynExpr cone e2)) (remapConeDynExprRows cone rs) rs
  | [] => .nil
  | r :: rs => .cons (forall2_remapConeDynExprList cone r) (forall2_remapConeDynExprRows cone rs)

theorem remapCone_purePrimRel {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    PurePrimRel (coneRemapAdt cone) (fun e1 e2 => e1 = remapConeDynExpr cone e2) where
  fAdt_inj := hAdt
  isDynVal_eq h := by subst h; exact isDynVal_remapConeDynExpr cone _
  isDynFuncVal_eq h := by subst h; exact isDynFuncVal_remapConeDynExpr cone _
  isDynMethVal_eq h := by subst h; exact isDynMethVal_remapConeDynExpr cone _
  valDepth_eq h := by subst h; exact valDepth_remapConeDynExpr cone _
  eqStruct_eq h := by subst h; exact isDynEqStructCtor_remapConeDynExpr cone _
  lit_inv h := by subst h; rfl
  refVal_inv h := ⟨_, h⟩
  arrVal_inv h := ⟨_, h⟩
  tuple_inv h := ⟨_, _, h, rfl, forall2_remapConeDynExprList cone _⟩
  record_inv h := ⟨_, _, h, rfl, forall2_remapConeDynExprFields cone _⟩
  rowLit_inv h := ⟨_, _, h, rfl, forall2_remapConeDynExprFields cone _⟩
  tableLit_inv h := ⟨_, _, h, rfl, forall2_remapConeDynExprRows cone _⟩
  adtCtor_inv h := ⟨_, _, h, rfl, forall2_remapConeDynExprList cone _⟩

private theorem remapConeGroundTag_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) :
    ∀ (g1 g2 : GroundTag), remapConeGroundTag cone g1 = remapConeGroundTag cone g2 → g1 = g2
  | .num, .num, _ | .str, .str, _ | .bool, .bool, _ | .nothing, .nothing, _ => rfl
  | .adt0 a1, .adt0 a2, h => by
    simp only [remapConeGroundTag, GroundTag.adt0.injEq] at h
    exact congrArg GroundTag.adt0 (hAdt a1 a2 h)
  | .num, .str, h | .num, .bool, h | .num, .nothing, h | .num, .adt0 _, h
  | .str, .num, h | .str, .bool, h | .str, .nothing, h | .str, .adt0 _, h
  | .bool, .num, h | .bool, .str, h | .bool, .nothing, h | .bool, .adt0 _, h
  | .nothing, .num, h | .nothing, .str, h | .nothing, .bool, h | .nothing, .adt0 _, h
  | .adt0 _, .num, h | .adt0 _, .str, h | .adt0 _, .bool, h | .adt0 _, .nothing, h => by cases h

set_option maxHeartbeats 800000 in
mutual
theorem remapConeDynExpr_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (e1 e2 : DynExpr), remapConeDynExpr cone e1 = remapConeDynExpr cone e2 → e1 = e2
  | .bvar i1, e2, h => by cases e2 with | bvar i2 => simp [remapConeDynExpr] at h; rw [h] | _ => cases h
  | .gvar i1, e2, h => by cases e2 with | gvar i2 => simp [remapConeDynExpr] at h; rw [hDef i1 i2 h] | _ => cases h
  | .lit l1, e2, h => by cases e2 with | lit l2 => simp [remapConeDynExpr] at h; rw [h] | _ => cases h
  | .lam ar1 b1, e2, h => by
    cases e2 with
    | lam ar2 b2 =>
      simp only [remapConeDynExpr, DynExpr.lam.injEq] at h
      rw [h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .recLam ars1 bs1 idx1, e2, h => by
    cases e2 with
    | recLam ars2 bs2 idx2 =>
      simp only [remapConeDynExpr, DynExpr.recLam.injEq] at h
      rw [h.1, remapConeDynExprList_inj hAdt hDef bs1 bs2 h.2.1, h.2.2]
    | _ => cases h
  | .letrec ars1 bs1 b1, e2, h => by
    cases e2 with
    | letrec ars2 bs2 b2 =>
      simp only [remapConeDynExpr, DynExpr.letrec.injEq] at h
      rw [h.1, remapConeDynExprList_inj hAdt hDef bs1 bs2 h.2.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .methVal b1, e2, h => by
    cases e2 with | methVal b2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef b1 b2 h] | _ => cases h
  | .tuple al1 es1, e2, h => by
    cases e2 with
    | tuple al2 es2 =>
      simp only [remapConeDynExpr, DynExpr.tuple.injEq] at h
      rw [h.1, remapConeDynExprList_inj hAdt hDef es1 es2 h.2]
    | _ => cases h
  | .tupleGet x1 i1, e2, h => by
    cases e2 with
    | tupleGet x2 i2 =>
      simp only [remapConeDynExpr, DynExpr.tupleGet.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .record al1 fs1, e2, h => by
    cases e2 with
    | record al2 fs2 =>
      simp only [remapConeDynExpr, DynExpr.record.injEq] at h
      rw [h.1, remapConeDynExprFields_inj hAdt hDef fs1 fs2 h.2]
    | _ => cases h
  | .recExtend b1 u1, e2, h => by
    cases e2 with
    | recExtend b2 u2 =>
      simp only [remapConeDynExpr, DynExpr.recExtend.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef b1 b2 h.1, remapConeDynExprFields_inj hAdt hDef u1 u2 h.2]
    | _ => cases h
  | .getField x1 k1, e2, h => by
    cases e2 with
    | getField x2 k2 =>
      simp only [remapConeDynExpr, DynExpr.getField.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .getFieldDirect x1 k1, e2, h => by
    cases e2 with
    | getFieldDirect x2 k2 =>
      simp only [remapConeDynExpr, DynExpr.getFieldDirect.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef x1 x2 h.1, h.2]
    | _ => cases h
  | .rowLit al1 fs1, e2, h => by
    cases e2 with
    | rowLit al2 fs2 =>
      simp only [remapConeDynExpr, DynExpr.rowLit.injEq] at h
      rw [h.1, remapConeDynExprFields_inj hAdt hDef fs1 fs2 h.2]
    | _ => cases h
  | .rowLit1 a1 b1, e2, h => by
    cases e2 with
    | rowLit1 a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rowLit1.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowGet a1 b1, e2, h => by
    cases e2 with
    | rowGet a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rowGet.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowHas a1 b1, e2, h => by
    cases e2 with
    | rowHas a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rowHas.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rowColCount x1, e2, h => by
    cases e2 with | rowColCount x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .rowColNameN a1 b1, e2, h => by
    cases e2 with
    | rowColNameN a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rowColNameN.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableLit al1 cs1 rs1, e2, h => by
    cases e2 with
    | tableLit al2 cs2 rs2 =>
      simp only [remapConeDynExpr, DynExpr.tableLit.injEq] at h
      rw [h.1, h.2.1, remapConeDynExprRows_inj hAdt hDef rs1 rs2 h.2.2]
    | _ => cases h
  | .tableEmpty1 x1, e2, h => by
    cases e2 with | tableEmpty1 x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableEmptyFromRow x1, e2, h => by
    cases e2 with | tableEmptyFromRow x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableLen x1, e2, h => by
    cases e2 with | tableLen x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableColCount x1, e2, h => by
    cases e2 with | tableColCount x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableColNameN a1 b1, e2, h => by
    cases e2 with
    | tableColNameN a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableColNameN.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableRowN a1 b1, e2, h => by
    cases e2 with
    | tableRowN a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableRowN.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableCell a1 b1 c1, e2, h => by
    cases e2 with
    | tableCell a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.tableCell.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableCellIndex a1 b1 c1, e2, h => by
    cases e2 with
    | tableCellIndex a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.tableCellIndex.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableRow t1 as1, e2, h => by
    cases e2 with
    | tableRow t2 as2 =>
      simp only [remapConeDynExpr, DynExpr.tableRow.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef t1 t2 h.1, remapConeDynExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .tableEmpty x1, e2, h => by
    cases e2 with | tableEmpty x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .tableAddRow a1 b1, e2, h => by
    cases e2 with
    | tableAddRow a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableAddRow.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableStack a1 b1, e2, h => by
    cases e2 with
    | tableStack a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableStack.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableHConcat a1 b1, e2, h => by
    cases e2 with
    | tableHConcat a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableHConcat.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableReplaceCol a1 b1 c1, e2, h => by
    cases e2 with
    | tableReplaceCol a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.tableReplaceCol.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableDrop a1 b1, e2, h => by
    cases e2 with
    | tableDrop a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tableDrop.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tableRename a1 b1 c1, e2, h => by
    cases e2 with
    | tableRename a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.tableRename.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .tableSelect t1 cs1, e2, h => by
    cases e2 with
    | tableSelect t2 cs2 =>
      simp only [remapConeDynExpr, DynExpr.tableSelect.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef t1 t2 h.1, remapConeDynExprList_inj hAdt hDef cs1 cs2 h.2]
    | _ => cases h
  | .refVal l1, e2, h => by cases e2 with | refVal l2 => simp [remapConeDynExpr] at h; rw [h] | _ => cases h
  | .allocRef x1, e2, h => by
    cases e2 with | allocRef x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .allocUninit, e2, h => by cases e2 <;> first | rfl | cases h
  | .deref x1, e2, h => by
    cases e2 with | deref x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .setRef a1 b1, e2, h => by
    cases e2 with
    | setRef a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.setRef.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .arrVal l1, e2, h => by cases e2 with | arrVal l2 => simp [remapConeDynExpr] at h; rw [h] | _ => cases h
  | .rawArrayLit es1, e2, h => by
    cases e2 with
    | rawArrayLit es2 =>
      simp only [remapConeDynExpr, DynExpr.rawArrayLit.injEq] at h
      rw [remapConeDynExprList_inj hAdt hDef es1 es2 h]
    | _ => cases h
  | .rawArrayOf a1 b1, e2, h => by
    cases e2 with
    | rawArrayOf a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rawArrayOf.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rawArrayGet a1 b1, e2, h => by
    cases e2 with
    | rawArrayGet a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.rawArrayGet.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .rawArraySet a1 b1 c1, e2, h => by
    cases e2 with
    | rawArraySet a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.rawArraySet.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .rawArrayLen x1, e2, h => by
    cases e2 with | rawArrayLen x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .adtCtor a1 v1 al1 es1, e2, h => by
    cases e2 with
    | adtCtor a2 v2 al2 es2 =>
      simp only [remapConeDynExpr, DynExpr.adtCtor.injEq] at h
      rw [hAdt a1 a2 h.1, h.2.1, h.2.2.1, remapConeDynExprList_inj hAdt hDef es1 es2 h.2.2.2]
    | _ => cases h
  | .cases_ a1 s1 bs1 eb1, e2, h => by
    cases e2 with
    | cases_ a2 s2 bs2 eb2 =>
      simp only [remapConeDynExpr, DynExpr.cases_.injEq] at h
      rw [hAdt a1 a2 h.1, remapConeDynExpr_inj hAdt hDef s1 s2 h.2.1,
        remapConeDynExprBranches_inj hAdt hDef bs1 bs2 h.2.2.1,
        remapConeDynExprOpt_inj hAdt hDef eb1 eb2 h.2.2.2]
    | _ => cases h
  | .isAdt a1 x1, e2, h => by
    cases e2 with
    | isAdt a2 x2 =>
      simp only [remapConeDynExpr, DynExpr.isAdt.injEq] at h
      rw [hAdt a1 a2 h.1, remapConeDynExpr_inj hAdt hDef x1 x2 h.2]
    | _ => cases h
  | .isVariant a1 v1 x1, e2, h => by
    cases e2 with
    | isVariant a2 v2 x2 =>
      simp only [remapConeDynExpr, DynExpr.isVariant.injEq] at h
      rw [hAdt a1 a2 h.1, h.2.1, remapConeDynExpr_inj hAdt hDef x1 x2 h.2.2]
    | _ => cases h
  | .asTag g1 a1 b1, e2, h => by
    cases e2 with
    | asTag g2 a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.asTag.injEq] at h
      rw [remapConeGroundTag_inj hAdt g1 g2 h.1,
        remapConeDynExpr_inj hAdt hDef a1 a2 h.2.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .app f1 as1, e2, h => by
    cases e2 with
    | app f2 as2 =>
      simp only [remapConeDynExpr, DynExpr.app.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef f1 f2 h.1, remapConeDynExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .primApp p1 as1, e2, h => by
    cases e2 with
    | primApp p2 as2 =>
      simp only [remapConeDynExpr, DynExpr.primApp.injEq] at h
      rw [h.1, remapConeDynExprList_inj hAdt hDef as1 as2 h.2]
    | _ => cases h
  | .eqStep s1 r1 m1 as1, e2, h => by
    cases e2 with
    | eqStep s2 r2 m2 as2 =>
      simp only [remapConeDynExpr, DynExpr.eqStep.injEq] at h
      rw [hAdt s1 s2 h.1, hAdt r1 r2 h.2.1, hAdt m1 m2 h.2.2.1,
        remapConeDynExprList_inj hAdt hDef as1 as2 h.2.2.2]
    | _ => cases h
  | .let_ a1 b1, e2, h => by
    cases e2 with
    | let_ a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.let_.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .if_ a1 b1 c1, e2, h => by
    cases e2 with
    | if_ a2 b2 c2 =>
      simp only [remapConeDynExpr, DynExpr.if_.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.1,
        remapConeDynExpr_inj hAdt hDef c1 c2 h.2.2]
    | _ => cases h
  | .seq a1 b1, e2, h => by
    cases e2 with
    | seq a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.seq.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .tryCatch a1 b1, e2, h => by
    cases e2 with
    | tryCatch a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.tryCatch.injEq] at h
      rw [remapConeDynExpr_inj hAdt hDef a1 a2 h.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2]
    | _ => cases h
  | .raise x1, e2, h => by
    cases e2 with | raise x2 => simp [remapConeDynExpr] at h; rw [remapConeDynExpr_inj hAdt hDef x1 x2 h] | _ => cases h
  | .refineCast l1 a1 b1, e2, h => by
    cases e2 with
    | refineCast l2 a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.refineCast.injEq] at h
      rw [h.1, remapConeDynExpr_inj hAdt hDef a1 a2 h.2.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h
  | .refineCheck l1 a1 b1, e2, h => by
    cases e2 with
    | refineCheck l2 a2 b2 =>
      simp only [remapConeDynExpr, DynExpr.refineCheck.injEq] at h
      rw [h.1, remapConeDynExpr_inj hAdt hDef a1 a2 h.2.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.2.2]
    | _ => cases h

theorem remapConeDynExprList_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (es1 es2 : List DynExpr), remapConeDynExprList cone es1 = remapConeDynExprList cone es2 → es1 = es2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x1 :: r1, x2 :: r2, h => by
    simp only [remapConeDynExprList, List.cons.injEq] at h
    rw [remapConeDynExpr_inj hAdt hDef x1 x2 h.1, remapConeDynExprList_inj hAdt hDef r1 r2 h.2]

theorem remapConeDynExprFields_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (fs1 fs2 : List (PString × DynExpr)),
      remapConeDynExprFields cone fs1 = remapConeDynExprFields cone fs2 → fs1 = fs2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | (k1, x1) :: r1, (k2, x2) :: r2, h => by
    simp only [remapConeDynExprFields, List.cons.injEq, Prod.mk.injEq] at h
    rw [h.1.1, remapConeDynExpr_inj hAdt hDef x1 x2 h.1.2, remapConeDynExprFields_inj hAdt hDef r1 r2 h.2]

theorem remapConeDynExprRows_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (rs1 rs2 : List (List DynExpr)),
      remapConeDynExprRows cone rs1 = remapConeDynExprRows cone rs2 → rs1 = rs2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | r1 :: rs1, r2 :: rs2, h => by
    simp only [remapConeDynExprRows, List.cons.injEq] at h
    rw [remapConeDynExprList_inj hAdt hDef r1 r2 h.1, remapConeDynExprRows_inj hAdt hDef rs1 rs2 h.2]

theorem remapConeDynExprBranches_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (bs1 bs2 : List (Nat × DynExpr)),
      remapConeDynExprBranches cone bs1 = remapConeDynExprBranches cone bs2 → bs1 = bs2
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | (vi1, b1) :: r1, (vi2, b2) :: r2, h => by
    simp only [remapConeDynExprBranches, List.cons.injEq, Prod.mk.injEq] at h
    rw [h.1.1, remapConeDynExpr_inj hAdt hDef b1 b2 h.1.2, remapConeDynExprBranches_inj hAdt hDef r1 r2 h.2]

theorem remapConeDynExprOpt_inj {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (hDef : ∀ i j, coneRemapDef cone i = coneRemapDef cone j → i = j) :
    ∀ (o1 o2 : Option DynExpr), remapConeDynExprOpt cone o1 = remapConeDynExprOpt cone o2 → o1 = o2
  | none, none, _ => rfl
  | none, some _, h | some _, none, h => by cases h
  | some e1, some e2, h => by
    simp only [remapConeDynExprOpt, Option.some.injEq] at h
    exact congrArg some (remapConeDynExpr_inj hAdt hDef e1 e2 h)
end

mutual
def coneDynSimRefs (numAdts numDefs : Nat) (cone : ReachableCone) : DynExpr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => true
  | .gvar idx => decide (idx ≥ numDefs) || coneHasDef cone idx
  | .lam _ body | .methVal body => coneDynSimRefs numAdts numDefs cone body
  | .recLam _ bodies _ => coneDynSimRefsList numAdts numDefs cone bodies
  | .letrec _ bodies body =>
    coneDynSimRefsList numAdts numDefs cone bodies && coneDynSimRefs numAdts numDefs cone body
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .raise x =>
    coneDynSimRefs numAdts numDefs cone x
  | .tuple _ es | .rawArrayLit es | .adtCtor _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    coneDynSimRefsList numAdts numDefs cone es
  | .record _ fs | .rowLit _ fs => coneDynSimRefsFields numAdts numDefs cone fs
  | .recExtend base updates =>
    coneDynSimRefs numAdts numDefs cone base && coneDynSimRefsFields numAdts numDefs cone updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b | .refineCast _ a b | .refineCheck _ a b =>
    coneDynSimRefs numAdts numDefs cone a && coneDynSimRefs numAdts numDefs cone b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    coneDynSimRefs numAdts numDefs cone a &&
    coneDynSimRefs numAdts numDefs cone b &&
    coneDynSimRefs numAdts numDefs cone c
  | .tableLit _ _ rows => coneDynSimRefsRows numAdts numDefs cone rows
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    coneDynSimRefs numAdts numDefs cone tbl && coneDynSimRefsList numAdts numDefs cone args
  | .cases_ adtId scrut brs elseBr =>
    (decide (adtId ≥ numAdts) || coneHasAdt cone adtId) &&
    coneDynSimRefs numAdts numDefs cone scrut &&
    coneDynSimRefsBranches numAdts numDefs cone brs &&
    coneDynSimRefsOpt numAdts numDefs cone elseBr

def coneDynSimRefsList (numAdts numDefs : Nat) (cone : ReachableCone) : List DynExpr → Bool
  | [] => true
  | x :: xs => coneDynSimRefs numAdts numDefs cone x && coneDynSimRefsList numAdts numDefs cone xs

def coneDynSimRefsFields (numAdts numDefs : Nat) (cone : ReachableCone) : List (PString × DynExpr) → Bool
  | [] => true
  | (_, x) :: xs => coneDynSimRefs numAdts numDefs cone x && coneDynSimRefsFields numAdts numDefs cone xs

def coneDynSimRefsRows (numAdts numDefs : Nat) (cone : ReachableCone) : List (List DynExpr) → Bool
  | [] => true
  | r :: rs => coneDynSimRefsList numAdts numDefs cone r && coneDynSimRefsRows numAdts numDefs cone rs

def coneDynSimRefsBranches (numAdts numDefs : Nat) (cone : ReachableCone) : List (Nat × DynExpr) → Bool
  | [] => true
  | (_, b) :: bs => coneDynSimRefs numAdts numDefs cone b && coneDynSimRefsBranches numAdts numDefs cone bs

def coneDynSimRefsOpt (numAdts numDefs : Nat) (cone : ReachableCone) : Option DynExpr → Bool
  | none => true
  | some e => coneDynSimRefs numAdts numDefs cone e
end

mutual
theorem coneExprRefsIn_implies_coneDynSimRefs_eraseExpr (nA nD : Nat) (cone : ReachableCone) :
    ∀ (e : Expr),
      coneExprRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) e = true →
      coneDynSimRefs nA nD cone (eraseExpr e) = true
  | .bvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .gvar _, h => h
  | .lam _ b, h | .methVal _ b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone b h.2
  | .tyLam x, h | .keyLam _ x, h | .rowLam _ x, h | .unfold x, h
  | .getField x _, h | .getFieldDirect x _, h | .rowColCount x, h
  | .tableEmptyFromRow x, h | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .deref x, h | .rawArrayLen x, h | .raise x, h | .tupleGet x _, h | .keyApp x _, h =>
    coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone x h
  | .instFields x _, h | .tyApp x _, h | .fold _ x, h | .sub x _, h
  | .tableEmpty1 x _, h | .allocRef _ x, h | .rowApp x _, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone x h.1
  | .isAdt _ x, h | .isVariant _ _ x, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone x h.2
  | .recLam _ bodies _ _, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone bodies h.1.2
  | .letrec _ bodies body, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone bodies h.1.2,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone body h.2]
  | .tuple _ es, h | .primApp _ es, h =>
    coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone es h
  | .rawArrayLit _ es, h | .adtCtor _ _ _ _ es, h | .eqStep _ _ _ es, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone es h.2
  | .record _ fs, h | .rowLit _ fs, h =>
    coneExprFieldsRefsIn_implies_coneDynSimRefsFields_erase nA nD cone fs h
  | .recExtend base updates, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone base h.1,
      coneExprFieldsRefsIn_implies_coneDynSimRefsFields_erase nA nD cone updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h
  | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .setRef a b, h | .rawArrayGet a b, h | .seq a b, h | .tryCatch a b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone a h.1,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone b h.2]
  | .rawArrayOf _ a b, h | .asTag _ a b, h | .let_ _ a b, h | .unverifiedCast _ _ a b, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone a h.1.2,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone b h.2]
  | .verifiedCast _ _ a _, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone a h.1.2
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone a h.1.1,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone b h.1.2,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone c h.2]
  | .tableLit _ _ _ rows, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    exact coneExprRowsRefsIn_implies_coneDynSimRefsRows_erase nA nD cone rows h.2
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone tbl h.1,
      coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone args h.2]
  | .cases_ adtId _ _ scrut brs elseBr, h => by
    simp only [coneExprRefsIn, Bool.and_eq_true] at h
    simp [eraseExpr, coneDynSimRefs, h.1.1.1.1.1,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone scrut h.1.1.2,
      coneExprBranchesRefsIn_implies_coneDynSimRefsBranches_erase nA nD cone brs h.1.2,
      coneExprOptRefsIn_implies_coneDynSimRefsOpt_erase nA nD cone elseBr h.2]

theorem coneExprListRefsIn_implies_coneDynSimRefsList_erase (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List Expr),
      coneExprListRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) es = true →
      coneDynSimRefsList nA nD cone (eraseExprList es) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [coneExprListRefsIn, Bool.and_eq_true] at h
    simp [eraseExprList, coneDynSimRefsList,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone x h.1,
      coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone xs h.2]

theorem coneExprFieldsRefsIn_implies_coneDynSimRefsFields_erase (nA nD : Nat) (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)),
      coneExprFieldsRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) fs = true →
      coneDynSimRefsFields nA nD cone (eraseExprFields fs) = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [coneExprFieldsRefsIn, Bool.and_eq_true] at h
    simp [eraseExprFields, coneDynSimRefsFields,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone x h.1,
      coneExprFieldsRefsIn_implies_coneDynSimRefsFields_erase nA nD cone xs h.2]

theorem coneExprRowsRefsIn_implies_coneDynSimRefsRows_erase (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs : List (List Expr)),
      coneExprRowsRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) rs = true →
      coneDynSimRefsRows nA nD cone (eraseExprRows rs) = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [coneExprRowsRefsIn, Bool.and_eq_true] at h
    simp [eraseExprRows, coneDynSimRefsRows,
      coneExprListRefsIn_implies_coneDynSimRefsList_erase nA nD cone r h.1,
      coneExprRowsRefsIn_implies_coneDynSimRefsRows_erase nA nD cone rs h.2]

theorem coneExprBranchesRefsIn_implies_coneDynSimRefsBranches_erase (nA nD : Nat) (cone : ReachableCone) :
    ∀ (bs : List (Nat × Expr)),
      coneExprBranchesRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) bs = true →
      coneDynSimRefsBranches nA nD cone (eraseExprBranches bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [coneExprBranchesRefsIn, Bool.and_eq_true] at h
    simp [eraseExprBranches, coneDynSimRefsBranches,
      coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone b h.1,
      coneExprBranchesRefsIn_implies_coneDynSimRefsBranches_erase nA nD cone bs h.2]

theorem coneExprOptRefsIn_implies_coneDynSimRefsOpt_erase (nA nD : Nat) (cone : ReachableCone) :
    ∀ (opt : Option Expr),
      coneExprOptRefsIn nA nD (coneHasAdt cone) (coneHasDef cone) opt = true →
      coneDynSimRefsOpt nA nD cone (eraseExprOpt opt) = true
  | none, _ => rfl
  | some e, h => coneExprRefsIn_implies_coneDynSimRefs_eraseExpr nA nD cone e h
end

theorem coneDynSimRefsList_iff_forall (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List DynExpr),
      coneDynSimRefsList nA nD cone es = true ↔ ∀ e ∈ es, coneDynSimRefs nA nD cone e = true
  | [] => ⟨fun _ _ hm => (nomatch hm), fun _ => rfl⟩
  | x :: xs => by
    simp only [coneDynSimRefsList, Bool.and_eq_true, coneDynSimRefsList_iff_forall nA nD cone xs, List.mem_cons]
    exact ⟨fun ⟨hx, hxs⟩ e hm => hm.elim (fun h => h ▸ hx) (hxs e),
      fun hall => ⟨hall x (Or.inl rfl), fun e hm => hall e (Or.inr hm)⟩⟩

theorem coneDynSimRefsList_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List DynExpr}
    (hx : coneDynSimRefsList nA nD cone xs = true)
    (hy : coneDynSimRefsList nA nD cone ys = true) :
    coneDynSimRefsList nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [coneDynSimRefsList, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem coneDynSimRefsFields_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List (PString × DynExpr)}
    (hx : coneDynSimRefsFields nA nD cone xs = true)
    (hy : coneDynSimRefsFields nA nD cone ys = true) :
    coneDynSimRefsFields nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons p _ ih =>
    rcases p with ⟨_, _⟩
    simp only [coneDynSimRefsFields, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem coneDynSimRefsRows_append (nA nD : Nat) (cone : ReachableCone)
    {xs ys : List (List DynExpr)}
    (hx : coneDynSimRefsRows nA nD cone xs = true)
    (hy : coneDynSimRefsRows nA nD cone ys = true) :
    coneDynSimRefsRows nA nD cone (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [coneDynSimRefsRows, List.cons_append, Bool.and_eq_true] at hx ⊢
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
theorem coneDynSimRefs_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : DynExpr), coneDynSimRefs nA nD cone (dynRename Δ ρ e) = coneDynSimRefs nA nD cone e
  | _, .bvar _ | _, .gvar _ | _, .lit _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit => rfl
  | ρ, .lam ar body => coneDynSimRefs_dynRename nA nD cone Δ (liftRen ar ρ) body
  | ρ, .methVal body => coneDynSimRefs_dynRename nA nD cone Δ (liftRen 1 ρ) body
  | ρ, .recLam ars bodies _ => coneDynSimRefsBodies_dynRename nA nD cone Δ ars ars.length ρ bodies
  | ρ, .letrec ars bodies body => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefsBodies_dynRename nA nD cone Δ ars ars.length ρ bodies,
      coneDynSimRefs_dynRename nA nD cone Δ (liftRen ars.length ρ) body]
  | ρ, .tupleGet x _ | ρ, .getField x _ | ρ, .getFieldDirect x _
  | ρ, .rowColCount x | ρ, .tableEmpty1 x | ρ, .tableEmptyFromRow x
  | ρ, .tableLen x | ρ, .tableColCount x | ρ, .tableEmpty x
  | ρ, .allocRef x | ρ, .deref x | ρ, .rawArrayLen x
  | ρ, .isAdt _ x | ρ, .isVariant _ _ x | ρ, .raise x =>
    coneDynSimRefs_dynRename nA nD cone Δ ρ x
  | ρ, .tuple _ es | ρ, .rawArrayLit es | ρ, .adtCtor _ _ _ es
  | ρ, .primApp _ es | ρ, .eqStep _ _ _ es => coneDynSimRefsList_dynRename nA nD cone Δ ρ es
  | ρ, .record _ fs | ρ, .rowLit _ fs => coneDynSimRefsFields_dynRename nA nD cone Δ ρ fs
  | ρ, .recExtend base updates => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ base,
      coneDynSimRefsFields_dynRename nA nD cone Δ ρ updates]
  | ρ, .rowLit1 a b | ρ, .rowGet a b | ρ, .rowHas a b | ρ, .rowColNameN a b
  | ρ, .tableColNameN a b | ρ, .tableRowN a b | ρ, .tableAddRow a b
  | ρ, .tableStack a b | ρ, .tableHConcat a b
  | ρ, .tableDrop a b | ρ, .setRef a b | ρ, .rawArrayOf a b | ρ, .rawArrayGet a b
  | ρ, .asTag _ a b | ρ, .seq a b | ρ, .tryCatch a b | ρ, .refineCheck _ a b => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ a,
      coneDynSimRefs_dynRename nA nD cone Δ ρ b]
  | ρ, .let_ a b | ρ, .refineCast _ a b => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ a,
      coneDynSimRefs_dynRename nA nD cone Δ (liftRen 1 ρ) b]
  | ρ, .tableCell a b c | ρ, .tableCellIndex a b c | ρ, .tableReplaceCol a b c
  | ρ, .tableRename a b c | ρ, .rawArraySet a b c | ρ, .if_ a b c => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ a,
      coneDynSimRefs_dynRename nA nD cone Δ ρ b, coneDynSimRefs_dynRename nA nD cone Δ ρ c]
  | ρ, .tableLit _ _ rows => coneDynSimRefsRows_dynRename nA nD cone Δ ρ rows
  | ρ, .tableRow tbl args | ρ, .tableSelect tbl args | ρ, .app tbl args => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ tbl,
      coneDynSimRefsList_dynRename nA nD cone Δ ρ args]
  | ρ, .cases_ adtId scrut brs elseBr => by
    simp [dynRename, coneDynSimRefs, coneDynSimRefs_dynRename nA nD cone Δ ρ scrut,
      coneDynSimRefsBranches_dynRename nA nD cone Δ adtId ρ brs,
      coneDynSimRefsOpt_dynRename nA nD cone Δ ρ elseBr]

theorem coneDynSimRefsList_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr), coneDynSimRefsList nA nD cone (dynRenameExprs Δ ρ es) = coneDynSimRefsList nA nD cone es
  | [] => rfl
  | x :: xs => by
    simp [dynRenameExprs, coneDynSimRefsList, coneDynSimRefs_dynRename nA nD cone Δ ρ x,
      coneDynSimRefsList_dynRename nA nD cone Δ ρ xs]

theorem coneDynSimRefsFields_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)),
      coneDynSimRefsFields nA nD cone (dynRenameFields Δ ρ fs) = coneDynSimRefsFields nA nD cone fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [dynRenameFields, coneDynSimRefsFields, coneDynSimRefs_dynRename nA nD cone Δ ρ x,
      coneDynSimRefsFields_dynRename nA nD cone Δ ρ xs]

theorem coneDynSimRefsRows_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)),
      coneDynSimRefsRows nA nD cone (dynRenameRows Δ ρ rs) = coneDynSimRefsRows nA nD cone rs
  | [] => rfl
  | r :: rs => by
    simp [dynRenameRows, coneDynSimRefsRows, coneDynSimRefsList_dynRename nA nD cone Δ ρ r,
      coneDynSimRefsRows_dynRename nA nD cone Δ ρ rs]

theorem coneDynSimRefsBranches_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × DynExpr)),
      coneDynSimRefsBranches nA nD cone (dynRenameBranches Δ adtId ρ bs) = coneDynSimRefsBranches nA nD cone bs
  | [] => rfl
  | (vi, b) :: bs => by
    simp [dynRenameBranches, coneDynSimRefsBranches,
      coneDynSimRefs_dynRename nA nD cone Δ (liftRen (branchArity Δ adtId vi) ρ) b,
      coneDynSimRefsBranches_dynRename nA nD cone Δ adtId ρ bs]

theorem coneDynSimRefsOpt_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (opt : Option DynExpr), coneDynSimRefsOpt nA nD cone (dynRenameOpt Δ ρ opt) = coneDynSimRefsOpt nA nD cone opt
  | none => rfl
  | some e => coneDynSimRefs_dynRename nA nD cone Δ ρ e

theorem coneDynSimRefsBodies_dynRename (nA nD : Nat) (cone : ReachableCone) (Δ : Adts) :
    ∀ (ars : List Nat) (nRec : Nat) (ρ : Nat → Nat) (bs : List DynExpr),
      coneDynSimRefsList nA nD cone (dynRenameBodies Δ ars nRec ρ bs) = coneDynSimRefsList nA nD cone bs
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [dynRenameBodies, coneDynSimRefsList, coneDynSimRefs_dynRename nA nD cone Δ (liftRen nRec ρ) b,
      coneDynSimRefsBodies_dynRename nA nD cone Δ [] nRec ρ bs]
  | ar :: ars, nRec, ρ, b :: bs => by
    simp [dynRenameBodies, coneDynSimRefsList, coneDynSimRefs_dynRename nA nD cone Δ (liftRen (ar + nRec) ρ) b,
      coneDynSimRefsBodies_dynRename nA nD cone Δ ars nRec ρ bs]
end

mutual
theorem remapConeDynExpr_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (ρ : Nat → Nat) (e : DynExpr),
      coneDynSimRefs allAdts.length canonDefs.length cone e = true →
      dynRename (coneVcAdts cone) ρ (remapConeDynExpr cone e) = remapConeDynExpr cone (dynRename allAdts ρ e)
  | _, .bvar _, _ | _, .gvar _, _ | _, .lit _, _ | _, .refVal _, _ | _, .arrVal _, _ | _, .allocUninit, _ => rfl
  | ρ, .lam ar body, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExpr_dynRename hCone (liftRen ar ρ) body h]
  | ρ, .methVal body, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExpr_dynRename hCone (liftRen 1 ρ) body h]
  | ρ, .recLam ars bodies idx, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynBodies_dynRename hCone ars ars.length ρ bodies h]
  | ρ, .letrec ars bodies body, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynBodies_dynRename hCone ars ars.length ρ bodies h.1,
      remapConeDynExpr_dynRename hCone (liftRen ars.length ρ) body h.2]
  | ρ, .tuple _ es, h | ρ, .rawArrayLit es, h | ρ, .adtCtor _ _ _ es, h
  | ρ, .primApp _ es, h | ρ, .eqStep _ _ _ es, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExprList_dynRename hCone ρ es h]
  | ρ, .record _ fs, h | ρ, .rowLit _ fs, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExprFields_dynRename hCone ρ fs h]
  | ρ, .recExtend base updates, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ base h.1,
      remapConeDynExprFields_dynRename hCone ρ updates h.2]
  | ρ, .tupleGet x _, h | ρ, .getField x _, h | ρ, .getFieldDirect x _, h
  | ρ, .rowColCount x, h | ρ, .tableEmpty1 x, h | ρ, .tableEmptyFromRow x, h
  | ρ, .tableLen x, h | ρ, .tableColCount x, h | ρ, .tableEmpty x, h
  | ρ, .allocRef x, h | ρ, .deref x, h | ρ, .rawArrayLen x, h
  | ρ, .isAdt _ x, h | ρ, .isVariant _ _ x, h | ρ, .raise x, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExpr_dynRename hCone ρ x h]
  | ρ, .rowLit1 a b, h | ρ, .rowGet a b, h | ρ, .rowHas a b, h | ρ, .rowColNameN a b, h
  | ρ, .tableColNameN a b, h | ρ, .tableRowN a b, h | ρ, .tableAddRow a b, h
  | ρ, .tableStack a b, h | ρ, .tableHConcat a b, h | ρ, .tableDrop a b, h
  | ρ, .setRef a b, h | ρ, .rawArrayOf a b, h | ρ, .rawArrayGet a b, h
  | ρ, .asTag _ a b, h | ρ, .seq a b, h | ρ, .tryCatch a b, h | ρ, .refineCheck _ a b, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ a h.1, remapConeDynExpr_dynRename hCone ρ b h.2]
  | ρ, .let_ a b, h | ρ, .refineCast _ a b, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ a h.1,
      remapConeDynExpr_dynRename hCone (liftRen 1 ρ) b h.2]
  | ρ, .tableCell a b c, h | ρ, .tableCellIndex a b c, h | ρ, .tableReplaceCol a b c, h
  | ρ, .tableRename a b c, h | ρ, .rawArraySet a b c, h | ρ, .if_ a b c, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ a h.1.1,
      remapConeDynExpr_dynRename hCone ρ b h.1.2,
      remapConeDynExpr_dynRename hCone ρ c h.2]
  | ρ, .tableLit _ _ rows, h => by
    simp [remapConeDynExpr, dynRename, remapConeDynExprRows_dynRename hCone ρ rows h]
  | ρ, .tableRow tbl args, h | ρ, .tableSelect tbl args, h | ρ, .app tbl args, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ tbl h.1,
      remapConeDynExprList_dynRename hCone ρ args h.2]
  | ρ, .cases_ adtId scrut brs elseBr, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    simp [remapConeDynExpr, dynRename,
      remapConeDynExpr_dynRename hCone ρ scrut h.1.1.2,
      remapConeDynExprBranches_dynRename hCone adtId h.1.1.1 ρ brs h.1.2,
      remapConeDynExprOpt_dynRename hCone ρ elseBr h.2]

theorem remapConeDynExprList_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr),
      coneDynSimRefsList allAdts.length canonDefs.length cone es = true →
      dynRenameExprs (coneVcAdts cone) ρ (remapConeDynExprList cone es) =
        remapConeDynExprList cone (dynRenameExprs allAdts ρ es)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    simp [remapConeDynExprList, dynRenameExprs,
      remapConeDynExpr_dynRename hCone ρ x h.1,
      remapConeDynExprList_dynRename hCone ρ xs h.2]

theorem remapConeDynExprFields_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)),
      coneDynSimRefsFields allAdts.length canonDefs.length cone fs = true →
      dynRenameFields (coneVcAdts cone) ρ (remapConeDynExprFields cone fs) =
        remapConeDynExprFields cone (dynRenameFields allAdts ρ fs)
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [coneDynSimRefsFields, Bool.and_eq_true] at h
    simp [remapConeDynExprFields, dynRenameFields,
      remapConeDynExpr_dynRename hCone ρ x h.1,
      remapConeDynExprFields_dynRename hCone ρ xs h.2]

theorem remapConeDynExprRows_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)),
      coneDynSimRefsRows allAdts.length canonDefs.length cone rs = true →
      dynRenameRows (coneVcAdts cone) ρ (remapConeDynExprRows cone rs) =
        remapConeDynExprRows cone (dynRenameRows allAdts ρ rs)
  | [], _ => rfl
  | r :: rs, h => by
    simp only [coneDynSimRefsRows, Bool.and_eq_true] at h
    simp [remapConeDynExprRows, dynRenameRows,
      remapConeDynExprList_dynRename hCone ρ r h.1,
      remapConeDynExprRows_dynRename hCone ρ rs h.2]

theorem remapConeDynExprBranches_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (adtId : Nat)
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × DynExpr)),
      coneDynSimRefsBranches allAdts.length canonDefs.length cone bs = true →
      dynRenameBranches (coneVcAdts cone) (coneRemapAdt cone adtId) ρ (remapConeDynExprBranches cone bs) =
        remapConeDynExprBranches cone (dynRenameBranches allAdts adtId ρ bs)
  | [], _ => rfl
  | (vi, b) :: bs, h => by
    simp only [coneDynSimRefsBranches, Bool.and_eq_true] at h
    simp [remapConeDynExprBranches, dynRenameBranches,
      branchArity_coneVcAdts hCone hAdt vi,
      remapConeDynExpr_dynRename hCone (liftRen (branchArity allAdts adtId vi) ρ) b h.1,
      remapConeDynExprBranches_dynRename hCone adtId hAdt ρ bs h.2]

theorem remapConeDynExprOpt_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (ρ : Nat → Nat) :
    ∀ (opt : Option DynExpr),
      coneDynSimRefsOpt allAdts.length canonDefs.length cone opt = true →
      dynRenameOpt (coneVcAdts cone) ρ (remapConeDynExprOpt cone opt) =
        remapConeDynExprOpt cone (dynRenameOpt allAdts ρ opt)
  | none, _ => rfl
  | some e, h => by simp [remapConeDynExprOpt, dynRenameOpt, remapConeDynExpr_dynRename hCone ρ e h]

theorem remapConeDynBodies_dynRename {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (ars : List Nat) (nRec : Nat) (ρ : Nat → Nat) (bs : List DynExpr),
      coneDynSimRefsList allAdts.length canonDefs.length cone bs = true →
      dynRenameBodies (coneVcAdts cone) ars nRec ρ (remapConeDynExprList cone bs) =
        remapConeDynExprList cone (dynRenameBodies allAdts ars nRec ρ bs)
  | _, _, _, [], _ => rfl
  | [], nRec, ρ, b :: bs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    simp [remapConeDynExprList, dynRenameBodies,
      remapConeDynExpr_dynRename hCone (liftRen nRec ρ) b h.1,
      remapConeDynBodies_dynRename hCone [] nRec ρ bs h.2]
  | ar :: ars, nRec, ρ, b :: bs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    simp [remapConeDynExprList, dynRenameBodies,
      remapConeDynExpr_dynRename hCone (liftRen (ar + nRec) ρ) b h.1,
      remapConeDynBodies_dynRename hCone ars nRec ρ bs h.2]
end

private def ConeDynSubstRel (allAdts : Adts) (canonDefs : Defs) (cone : ReachableCone)
    (σc σ : Nat → DynExpr) : Prop :=
  (∀ i, σc i = remapConeDynExpr cone (σ i)) ∧
  (∀ i, coneDynSimRefs allAdts.length canonDefs.length cone (σ i) = true)

private theorem coneDynSubstRel_dynLiftN {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (k : Nat) {σc σ : Nat → DynExpr}
    (h : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ConeDynSubstRel allAdts canonDefs cone (dynLiftN (coneVcAdts cone) k σc) (dynLiftN allAdts k σ) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold dynLiftN
    by_cases hi : i < k
    · simp [hi, remapConeDynExpr]
    · simp only [hi, ↓reduceIte]
      rw [h.1 (i - k), remapConeDynExpr_dynRename hCone _ _ (h.2 (i - k))]
  · unfold dynLiftN
    by_cases hi : i < k
    · simp [hi, coneDynSimRefs]
    · simp only [hi, ↓reduceIte]
      rw [coneDynSimRefs_dynRename]
      exact h.2 (i - k)

mutual
theorem remapConeDynExpr_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ {σc σ : Nat → DynExpr},
      ConeDynSubstRel allAdts canonDefs cone σc σ →
      ∀ (e : DynExpr),
        coneDynSimRefs allAdts.length canonDefs.length cone e = true →
        dynSubst (coneVcAdts cone) σc (remapConeDynExpr cone e) =
          remapConeDynExpr cone (dynSubst allAdts σ e) ∧
        coneDynSimRefs allAdts.length canonDefs.length cone (dynSubst allAdts σ e) = true
  | _, _, hσ, .bvar i, _ => ⟨hσ.1 i, hσ.2 i⟩
  | _, _, _, .gvar _, he => ⟨rfl, he⟩
  | _, _, _, .lit _, _ | _, _, _, .refVal _, _ | _, _, _, .arrVal _, _ | _, _, _, .allocUninit, _ => ⟨rfl, rfl⟩
  | _, _, hσ, .lam ar body, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone ar hσ) body he
    exact ⟨congrArg (DynExpr.lam ar) ih1, ih2⟩
  | _, _, hσ, .methVal body, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone 1 hσ) body he
    exact ⟨congrArg DynExpr.methVal ih1, ih2⟩
  | _, _, hσ, .recLam ars bodies idx, he => by
    have ⟨ih1, ih2⟩ := remapConeDynBodies_dynSubst_and_refs hCone hσ ars ars.length bodies he
    exact ⟨congrArg (fun bs => DynExpr.recLam ars bs idx) ih1, ih2⟩
  | _, _, hσ, .letrec ars bodies body, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨ihb1, ihb2⟩ := remapConeDynBodies_dynSubst_and_refs hCone hσ ars ars.length bodies he.1
    have ⟨ihe1, ihe2⟩ := remapConeDynExpr_dynSubst_and_refs hCone
      (coneDynSubstRel_dynLiftN hCone ars.length hσ) body he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, ihb1, ihe1],
      by simp [dynSubst, coneDynSimRefs, ihb2, ihe2]⟩
  | _, _, hσ, .tuple al es, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ es he
    exact ⟨congrArg (DynExpr.tuple al) ih1, ih2⟩
  | _, _, hσ, .rawArrayLit es, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ es he
    exact ⟨congrArg DynExpr.rawArrayLit ih1, ih2⟩
  | _, _, hσ, .adtCtor a v al es, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ es he
    exact ⟨congrArg (DynExpr.adtCtor (coneRemapAdt cone a) v al) ih1, ih2⟩
  | _, _, hσ, .primApp p es, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ es he
    exact ⟨congrArg (DynExpr.primApp p) ih1, ih2⟩
  | _, _, hσ, .eqStep s r m es, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ es he
    exact ⟨congrArg (DynExpr.eqStep (coneRemapAdt cone s) (coneRemapAdt cone r) (coneRemapAdt cone m)) ih1, ih2⟩
  | _, _, hσ, .record al fs, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprFields_dynSubst_and_refs hCone hσ fs he
    exact ⟨congrArg (DynExpr.record al) ih1, ih2⟩
  | _, _, hσ, .rowLit al fs, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprFields_dynSubst_and_refs hCone hσ fs he
    exact ⟨congrArg (DynExpr.rowLit al) ih1, ih2⟩
  | _, _, hσ, .recExtend base updates, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ base he.1
    have ⟨ihu1, ihu2⟩ := remapConeDynExprFields_dynSubst_and_refs hCone hσ updates he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, ihb1, ihu1],
      by simp [dynSubst, coneDynSimRefs, ihb2, ihu2]⟩
  | _, _, hσ, .tupleGet x i, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg (fun u => DynExpr.tupleGet u i) ih1, ih2⟩
  | _, _, hσ, .getField x k, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg (fun u => DynExpr.getField u k) ih1, ih2⟩
  | _, _, hσ, .getFieldDirect x k, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg (fun u => DynExpr.getFieldDirect u k) ih1, ih2⟩
  | _, _, hσ, .rowColCount x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.rowColCount ih1, ih2⟩
  | _, _, hσ, .tableEmpty1 x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.tableEmpty1 ih1, ih2⟩
  | _, _, hσ, .tableEmptyFromRow x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.tableEmptyFromRow ih1, ih2⟩
  | _, _, hσ, .tableLen x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.tableLen ih1, ih2⟩
  | _, _, hσ, .tableColCount x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.tableColCount ih1, ih2⟩
  | _, _, hσ, .tableEmpty x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.tableEmpty ih1, ih2⟩
  | _, _, hσ, .allocRef x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.allocRef ih1, ih2⟩
  | _, _, hσ, .deref x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.deref ih1, ih2⟩
  | _, _, hσ, .rawArrayLen x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.rawArrayLen ih1, ih2⟩
  | _, _, hσ, .isAdt a x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg (DynExpr.isAdt (coneRemapAdt cone a)) ih1, ih2⟩
  | _, _, hσ, .isVariant a v x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg (DynExpr.isVariant (coneRemapAdt cone a) v) ih1, ih2⟩
  | _, _, hσ, .raise x, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x he
    exact ⟨congrArg DynExpr.raise ih1, ih2⟩
  | _, _, hσ, .rowLit1 a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .rowGet a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .rowHas a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .rowColNameN a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableColNameN a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableRowN a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableAddRow a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableStack a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableHConcat a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableDrop a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .setRef a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .rawArrayOf a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .rawArrayGet a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .asTag g a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .seq a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tryCatch a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .refineCheck l a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .let_ a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone 1 hσ) b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .refineCast l a b, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone 1 hσ) b he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1], by simp [dynSubst, coneDynSimRefs, iha2, ihb2]⟩
  | _, _, hσ, .tableCell a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .tableCellIndex a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .tableReplaceCol a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .tableRename a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .rawArraySet a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .if_ a b c, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iha1, iha2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ a he.1.1
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ b he.1.2
    have ⟨ihc1, ihc2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ c he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iha1, ihb1, ihc1],
      by simp [dynSubst, coneDynSimRefs, iha2, ihb2, ihc2]⟩
  | _, _, hσ, .tableLit al cs rows, he => by
    have ⟨ih1, ih2⟩ := remapConeDynExprRows_dynSubst_and_refs hCone hσ rows he
    exact ⟨congrArg (DynExpr.tableLit al cs) ih1, ih2⟩
  | _, _, hσ, .tableRow tbl args, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iht1, iht2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ tbl he.1
    have ⟨iha1, iha2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ args he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iht1, iha1], by simp [dynSubst, coneDynSimRefs, iht2, iha2]⟩
  | _, _, hσ, .tableSelect tbl args, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iht1, iht2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ tbl he.1
    have ⟨iha1, iha2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ args he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iht1, iha1], by simp [dynSubst, coneDynSimRefs, iht2, iha2]⟩
  | _, _, hσ, .app tbl args, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨iht1, iht2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ tbl he.1
    have ⟨iha1, iha2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ args he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, iht1, iha1], by simp [dynSubst, coneDynSimRefs, iht2, iha2]⟩
  | _, _, hσ, .cases_ adtId scrut brs elseBr, he => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at he
    have ⟨ihs1, ihs2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ scrut he.1.1.2
    have ⟨ihb1, ihb2⟩ := remapConeDynExprBranches_dynSubst_and_refs hCone hσ adtId he.1.1.1 brs he.1.2
    have ⟨ihe1, ihe2⟩ := remapConeDynExprOpt_dynSubst_and_refs hCone hσ elseBr he.2
    exact ⟨by simp [remapConeDynExpr, dynSubst, ihs1, ihb1, ihe1],
      by simp [dynSubst, coneDynSimRefs, he.1.1.1, ihs2, ihb2, ihe2]⟩

theorem remapConeDynExprList_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ∀ (es : List DynExpr),
      coneDynSimRefsList allAdts.length canonDefs.length cone es = true →
      dynSubstExprs (coneVcAdts cone) σc (remapConeDynExprList cone es) =
        remapConeDynExprList cone (dynSubstExprs allAdts σ es) ∧
      coneDynSimRefsList allAdts.length canonDefs.length cone (dynSubstExprs allAdts σ es) = true
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    have ⟨ihx1, ihx2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ xs h.2
    exact ⟨by simp [remapConeDynExprList, dynSubstExprs, ihx1, ihs1],
      by simp [dynSubstExprs, coneDynSimRefsList, ihx2, ihs2]⟩

theorem remapConeDynExprFields_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ∀ (fs : List (PString × DynExpr)),
      coneDynSimRefsFields allAdts.length canonDefs.length cone fs = true →
      dynSubstFields (coneVcAdts cone) σc (remapConeDynExprFields cone fs) =
        remapConeDynExprFields cone (dynSubstFields allAdts σ fs) ∧
      coneDynSimRefsFields allAdts.length canonDefs.length cone (dynSubstFields allAdts σ fs) = true
  | [], _ => ⟨rfl, rfl⟩
  | (k, x) :: xs, h => by
    simp only [coneDynSimRefsFields, Bool.and_eq_true] at h
    have ⟨ihx1, ihx2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ x h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynExprFields_dynSubst_and_refs hCone hσ xs h.2
    exact ⟨by simp [remapConeDynExprFields, dynSubstFields, ihx1, ihs1],
      by simp [dynSubstFields, coneDynSimRefsFields, ihx2, ihs2]⟩

theorem remapConeDynExprRows_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ∀ (rs : List (List DynExpr)),
      coneDynSimRefsRows allAdts.length canonDefs.length cone rs = true →
      dynSubstRows (coneVcAdts cone) σc (remapConeDynExprRows cone rs) =
        remapConeDynExprRows cone (dynSubstRows allAdts σ rs) ∧
      coneDynSimRefsRows allAdts.length canonDefs.length cone (dynSubstRows allAdts σ rs) = true
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, h => by
    simp only [coneDynSimRefsRows, Bool.and_eq_true] at h
    have ⟨ihr1, ihr2⟩ := remapConeDynExprList_dynSubst_and_refs hCone hσ r h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynExprRows_dynSubst_and_refs hCone hσ rs h.2
    exact ⟨by simp [remapConeDynExprRows, dynSubstRows, ihr1, ihs1],
      by simp [dynSubstRows, coneDynSimRefsRows, ihr2, ihs2]⟩

theorem remapConeDynExprBranches_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) (adtId : Nat)
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true) :
    ∀ (bs : List (Nat × DynExpr)),
      coneDynSimRefsBranches allAdts.length canonDefs.length cone bs = true →
      dynSubstBranches (coneVcAdts cone) (coneRemapAdt cone adtId) σc (remapConeDynExprBranches cone bs) =
        remapConeDynExprBranches cone (dynSubstBranches allAdts adtId σ bs) ∧
      coneDynSimRefsBranches allAdts.length canonDefs.length cone (dynSubstBranches allAdts adtId σ bs) = true
  | [], _ => ⟨rfl, rfl⟩
  | (vi, b) :: bs, h => by
    simp only [coneDynSimRefsBranches, Bool.and_eq_true] at h
    have hAr := branchArity_coneVcAdts hCone hAdt vi
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone
      (coneDynSubstRel_dynLiftN hCone (branchArity allAdts adtId vi) hσ) b h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynExprBranches_dynSubst_and_refs hCone hσ adtId hAdt bs h.2
    exact ⟨by simp [remapConeDynExprBranches, dynSubstBranches, hAr, ihb1, ihs1],
      by simp [dynSubstBranches, coneDynSimRefsBranches, ihb2, ihs2]⟩

theorem remapConeDynExprOpt_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ∀ (opt : Option DynExpr),
      coneDynSimRefsOpt allAdts.length canonDefs.length cone opt = true →
      dynSubstOpt (coneVcAdts cone) σc (remapConeDynExprOpt cone opt) =
        remapConeDynExprOpt cone (dynSubstOpt allAdts σ opt) ∧
      coneDynSimRefsOpt allAdts.length canonDefs.length cone (dynSubstOpt allAdts σ opt) = true
  | none, _ => ⟨rfl, rfl⟩
  | some e, h => by
    have ⟨ih1, ih2⟩ := remapConeDynExpr_dynSubst_and_refs hCone hσ e h
    exact ⟨congrArg some ih1, ih2⟩

theorem remapConeDynBodies_dynSubst_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {σc σ : Nat → DynExpr}
    (hσ : ConeDynSubstRel allAdts canonDefs cone σc σ) :
    ∀ (ars : List Nat) (nRec : Nat) (bs : List DynExpr),
      coneDynSimRefsList allAdts.length canonDefs.length cone bs = true →
      dynSubstBodies (coneVcAdts cone) ars nRec σc (remapConeDynExprList cone bs) =
        remapConeDynExprList cone (dynSubstBodies allAdts ars nRec σ bs) ∧
      coneDynSimRefsList allAdts.length canonDefs.length cone (dynSubstBodies allAdts ars nRec σ bs) = true
  | _, _, [], _ => ⟨rfl, rfl⟩
  | [], nRec, b :: bs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone nRec hσ) b h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynBodies_dynSubst_and_refs hCone hσ [] nRec bs h.2
    exact ⟨by simp [remapConeDynExprList, dynSubstBodies, ihb1, ihs1],
      by simp [dynSubstBodies, coneDynSimRefsList, ihb2, ihs2]⟩
  | ar :: ars, nRec, b :: bs, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    have ⟨ihb1, ihb2⟩ := remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynLiftN hCone (ar + nRec) hσ) b h.1
    have ⟨ihs1, ihs2⟩ := remapConeDynBodies_dynSubst_and_refs hCone hσ ars nRec bs h.2
    exact ⟨by simp [remapConeDynExprList, dynSubstBodies, ihb1, ihs1],
      by simp [dynSubstBodies, coneDynSimRefsList, ihb2, ihs2]⟩
end

private theorem coneDynSubstRel_dynSubstEnv {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    {vs : List DynExpr}
    (hvs : coneDynSimRefsList allAdts.length canonDefs.length cone vs = true) :
    ConeDynSubstRel allAdts canonDefs cone (dynSubstEnv (remapConeDynExprList cone vs)) (dynSubstEnv vs) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold dynSubstEnv
    rw [remapConeDynExprList_eq_map]
    simp only [List.length_map]
    by_cases hi : i < vs.length
    · simp [hi]
    · simp [hi, remapConeDynExpr]
  · unfold dynSubstEnv
    by_cases hi : i < vs.length
    · simp only [hi, ↓reduceDIte]
      exact (coneDynSimRefsList_iff_forall _ _ cone vs).mp hvs vs[i] (List.getElem_mem hi)
    · simp [hi, coneDynSimRefs]

theorem remapConeDynExpr_dynSubstList_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) {vs : List DynExpr} {e : DynExpr}
    (hvs : coneDynSimRefsList allAdts.length canonDefs.length cone vs = true)
    (he : coneDynSimRefs allAdts.length canonDefs.length cone e = true) :
    dynSubstList (coneVcAdts cone) (remapConeDynExprList cone vs) (remapConeDynExpr cone e) =
      remapConeDynExpr cone (dynSubstList allAdts vs e) ∧
    coneDynSimRefs allAdts.length canonDefs.length cone (dynSubstList allAdts vs e) = true :=
  remapConeDynExpr_dynSubst_and_refs hCone (coneDynSubstRel_dynSubstEnv hvs) e he

private theorem mkDynRecLams_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (arities : List Nat) (bodies : List DynExpr)
    (hb : coneDynSimRefsList nA nD cone bodies = true) :
    mkDynRecLams arities (remapConeDynExprList cone bodies) =
      remapConeDynExprList cone (mkDynRecLams arities bodies) ∧
    coneDynSimRefsList nA nD cone (mkDynRecLams arities bodies) = true := by
  unfold mkDynRecLams
  simp only [remapConeDynExprList_eq_map, List.map_map, Function.comp_def, remapConeDynExpr]
  refine ⟨trivial, ?_⟩
  rw [coneDynSimRefsList_iff_forall]
  intro e he
  rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
  exact hb

private theorem lookupDynFieldExpr_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (k : PString) :
    ∀ (vfs : List (PString × DynExpr)),
      (lookupDynFieldExpr (remapConeDynExprFields cone vfs) k = (lookupDynFieldExpr vfs k).map (remapConeDynExpr cone)) ∧
      (∀ fv, coneDynSimRefsFields nA nD cone vfs = true →
        lookupDynFieldExpr vfs k = some fv → coneDynSimRefs nA nD cone fv = true)
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | (k', v) :: rest => by
    have ⟨ih1, ih2⟩ := lookupDynFieldExpr_remap_and_refs nA nD cone k rest
    dsimp only [remapConeDynExprFields, lookupDynFieldExpr]
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte]
      refine ⟨rfl, fun fv hfs hsome => ?_⟩
      rcases Option.some.inj hsome with rfl
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at hfs
      exact hfs.1
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih1, fun fv hfs hsome => ?_⟩
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at hfs
      exact ih2 fv hfs.2 hsome

private theorem replaceDynRecExtendFields_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (uvs : List (PString × DynExpr)) :
    ∀ (vfs : List (PString × DynExpr)),
      replaceDynRecExtendFields (remapConeDynExprFields cone uvs) (remapConeDynExprFields cone vfs) =
        remapConeDynExprFields cone (replaceDynRecExtendFields uvs vfs) ∧
      (coneDynSimRefsFields nA nD cone uvs = true →
       coneDynSimRefsFields nA nD cone vfs = true →
       coneDynSimRefsFields nA nD cone (replaceDynRecExtendFields uvs vfs) = true)
  | [] => ⟨rfl, fun _ _ => rfl⟩
  | (k, fv) :: rest => by
    have ⟨ih1, ih2⟩ := replaceDynRecExtendFields_remap_and_refs nA nD cone uvs rest
    have ⟨hlk, hlkRef⟩ := lookupDynFieldExpr_remap_and_refs nA nD cone k uvs
    dsimp only [remapConeDynExprFields, replaceDynRecExtendFields]
    rw [hlk, ih1]
    cases hlu : lookupDynFieldExpr uvs k with
    | none =>
      refine ⟨rfl, fun huvs hvfs => ?_⟩
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at hvfs ⊢
      exact ⟨hvfs.1, ih2 huvs hvfs.2⟩
    | some uv =>
      refine ⟨rfl, fun huvs hvfs => ?_⟩
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at hvfs ⊢
      exact ⟨hlkRef uv huvs hlu, ih2 huvs hvfs.2⟩

private theorem appendDynRecExtendFields_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (vfs : List (PString × DynExpr)) :
    ∀ (uvs : List (PString × DynExpr)),
      appendDynRecExtendFields (remapConeDynExprFields cone vfs) (remapConeDynExprFields cone uvs) =
        remapConeDynExprFields cone (appendDynRecExtendFields vfs uvs) ∧
      (coneDynSimRefsFields nA nD cone uvs = true →
       coneDynSimRefsFields nA nD cone (appendDynRecExtendFields vfs uvs) = true)
  | [] => ⟨rfl, fun _ => rfl⟩
  | (k, uv) :: rest => by
    have ⟨ih1, ih2⟩ := appendDynRecExtendFields_remap_and_refs nA nD cone vfs rest
    have ⟨hlk, _⟩ := lookupDynFieldExpr_remap_and_refs nA nD cone k vfs
    dsimp only [remapConeDynExprFields, appendDynRecExtendFields]
    rw [hlk]
    cases lookupDynFieldExpr vfs k with
    | some _ =>
      refine ⟨ih1, fun huvs => ?_⟩
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at huvs
      exact ih2 huvs.2
    | none =>
      dsimp only [Option.map, remapConeDynExprFields]
      rw [ih1]
      refine ⟨rfl, fun huvs => ?_⟩
      simp only [coneDynSimRefsFields, Bool.and_eq_true] at huvs ⊢
      exact ⟨huvs.1, ih2 huvs.2⟩

private theorem mergeDynRecExtend_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (vfs uvs : List (PString × DynExpr)) :
    mergeDynRecExtend (remapConeDynExprFields cone vfs) (remapConeDynExprFields cone uvs) =
      remapConeDynExprFields cone (mergeDynRecExtend vfs uvs) ∧
    (coneDynSimRefsFields nA nD cone vfs = true →
     coneDynSimRefsFields nA nD cone uvs = true →
     coneDynSimRefsFields nA nD cone (mergeDynRecExtend vfs uvs) = true) := by
  unfold mergeDynRecExtend
  have ⟨hr1, hr2⟩ := replaceDynRecExtendFields_remap_and_refs nA nD cone uvs vfs
  have ⟨ha1, ha2⟩ := appendDynRecExtendFields_remap_and_refs nA nD cone vfs uvs
  rw [hr1, ha1, ← remapConeDynExprFields_append]
  exact ⟨rfl, fun hv hu => coneDynSimRefsFields_append nA nD cone (hr2 hu hv) (ha2 hu)⟩

private theorem bindDynMethodSelf_remap_and_refs {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (recVal fnBody : DynExpr)
    (hrec : coneDynSimRefs allAdts.length canonDefs.length cone recVal = true)
    (hbody : coneDynSimRefs allAdts.length canonDefs.length cone fnBody = true) :
    bindDynMethodSelf (coneVcAdts cone) (remapConeDynExpr cone recVal) (remapConeDynExpr cone fnBody) =
      remapConeDynExpr cone (bindDynMethodSelf allAdts recVal fnBody) ∧
    coneDynSimRefs allAdts.length canonDefs.length cone (bindDynMethodSelf allAdts recVal fnBody) = true :=
  remapConeDynExpr_dynSubstList_and_refs hCone (vs := [recVal]) (by simp [coneDynSimRefsList, hrec]) hbody

private theorem getElem?_remapConeDynExprList (cone : ReachableCone) (es : List DynExpr) (i : Nat) :
    (remapConeDynExprList cone es)[i]? = (es[i]?).map (remapConeDynExpr cone) := by
  rw [remapConeDynExprList_eq_map, List.getElem?_map]

private theorem getElem?_remapConeDynExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)) (i : Nat),
      (remapConeDynExprFields cone fs)[i]? = (fs[i]?).map (fun (k, v) => (k, remapConeDynExpr cone v))
  | [], _ => rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, i + 1 => getElem?_remapConeDynExprFields cone rest i

private theorem getElem?_remapConeDynExprRows (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)) (i : Nat),
      (remapConeDynExprRows cone rs)[i]? = (rs[i]?).map (remapConeDynExprList cone)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => getElem?_remapConeDynExprRows cone rest i

private theorem coneDynSimRefsRows_getElem? {nA nD : Nat} {cone : ReachableCone}
    {rows : List (List DynExpr)} {i : Nat} {r : List DynExpr}
    (hrows : coneDynSimRefsRows nA nD cone rows = true) (hget : rows[i]? = some r) :
    coneDynSimRefsList nA nD cone r = true := by
  induction rows generalizing i with
  | nil => cases hget
  | cons hd tl ih =>
    simp only [coneDynSimRefsRows, Bool.and_eq_true] at hrows
    cases i with
    | zero => cases hget; exact hrows.1
    | succ j => exact ih hrows.2 (by simpa using hget)

private theorem coneDynSimRefsList_getElem? {nA nD : Nat} {cone : ReachableCone}
    {es : List DynExpr} {i : Nat} {v : DynExpr}
    (hes : coneDynSimRefsList nA nD cone es = true) (hget : es[i]? = some v) :
    coneDynSimRefs nA nD cone v = true :=
  (coneDynSimRefsList_iff_forall nA nD cone es).mp hes v (List.mem_of_getElem? hget)

private theorem zip_remapConeDynExprList_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (cols : List PString) (vs : List DynExpr),
      cols.zip (remapConeDynExprList cone vs) = remapConeDynExprFields cone (cols.zip vs) ∧
      (coneDynSimRefsList nA nD cone vs = true → coneDynSimRefsFields nA nD cone (cols.zip vs) = true)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | _ :: _, [] => ⟨rfl, fun _ => rfl⟩
  | c :: cs, v :: vs => by
    have ⟨ih1, ih2⟩ := zip_remapConeDynExprList_and_refs nA nD cone cs vs
    simp only [remapConeDynExprList, List.zip_cons_cons, remapConeDynExprFields]
    rw [ih1]
    refine ⟨rfl, fun hvs => ?_⟩
    simp only [coneDynSimRefsList, coneDynSimRefsFields, Bool.and_eq_true] at hvs ⊢
    exact ⟨hvs.1, ih2 hvs.2⟩

private theorem evalDynRowColNameN_remap (cone : ReachableCone) (vfs : List (PString × DynExpr)) (nv : NumVal) :
    evalDynRowColNameN (remapConeDynExprFields cone vfs) nv = evalDynRowColNameN vfs nv := by
  unfold evalDynRowColNameN
  rw [remapConeDynExprFields_length]
  cases checkExactIndex nv vfs.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_remapConeDynExprFields]
    cases vfs[i]? with
    | none => rfl
    | some p => cases p; rfl

private theorem evalDynTableRowN_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (nv : NumVal) :
    evalDynTableRowN cols (remapConeDynExprRows cone rows) nv =
      (evalDynTableRowN cols rows nv).map (remapConeDynExprFields cone) ∧
    (∀ outFs, coneDynSimRefsRows nA nD cone rows = true →
      evalDynTableRowN cols rows nv = .ok outFs → coneDynSimRefsFields nA nD cone outFs = true) := by
  unfold evalDynTableRowN
  rw [remapConeDynExprRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_remapConeDynExprRows]
    cases hr : rows[i]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r =>
      dsimp only [Option.map, Except.map]
      have ⟨hz1, hz2⟩ := zip_remapConeDynExprList_and_refs nA nD cone cols r
      rw [hz1]
      refine ⟨rfl, fun _ hrows hok => ?_⟩
      cases hok
      exact hz2 (coneDynSimRefsRows_getElem? hrows hr)

private theorem evalDynTableCell_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (nv : NumVal) (k : PString) :
    evalDynTableCell cols (remapConeDynExprRows cone rows) nv k =
      (evalDynTableCell cols rows nv k).map (remapConeDynExpr cone) ∧
    (∀ cell, coneDynSimRefsRows nA nD cone rows = true →
      evalDynTableCell cols rows nv k = .ok cell → coneDynSimRefs nA nD cone cell = true) := by
  unfold evalDynTableCell
  rw [remapConeDynExprRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_remapConeDynExprRows]
    cases findColIdx cols k with
    | none =>
      cases rows[i]? <;> exact ⟨rfl, fun _ _ h => by cases h⟩
    | some j =>
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_remapConeDynExprList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          refine ⟨rfl, fun _ hrows hok => ?_⟩
          cases hok
          exact coneDynSimRefsList_getElem? (coneDynSimRefsRows_getElem? hrows hr) hcell

private theorem evalDynTableCellIndex_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (rnv cnv : NumVal) :
    evalDynTableCellIndex cols (remapConeDynExprRows cone rows) rnv cnv =
      (evalDynTableCellIndex cols rows rnv cnv).map (remapConeDynExpr cone) ∧
    (∀ cell, coneDynSimRefsRows nA nD cone rows = true →
      evalDynTableCellIndex cols rows rnv cnv = .ok cell → coneDynSimRefs nA nD cone cell = true) := by
  unfold evalDynTableCellIndex
  rw [remapConeDynExprRows_length]
  cases checkExactIndex rnv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    cases checkExactIndex cnv cols.length with
    | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
    | ok j =>
      dsimp only
      rw [getElem?_remapConeDynExprRows]
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_remapConeDynExprList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          refine ⟨rfl, fun _ hrows hok => ?_⟩
          cases hok
          exact coneDynSimRefsList_getElem? (coneDynSimRefsRows_getElem? hrows hr) hcell

private theorem evalDynTableRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (vs : List DynExpr) :
    evalDynTableRow cols (remapConeDynExprList cone vs) =
      (evalDynTableRow cols vs).map (remapConeDynExprFields cone) ∧
    (∀ outFs, coneDynSimRefsList nA nD cone vs = true →
      evalDynTableRow cols vs = .ok outFs → coneDynSimRefsFields nA nD cone outFs = true) := by
  unfold evalDynTableRow
  rw [remapConeDynExprList_length]
  have ⟨hz1, hz2⟩ := zip_remapConeDynExprList_and_refs nA nD cone cols vs
  by_cases hlen : (cols.length == vs.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    rw [hz1]
    exact ⟨rfl, fun _ hvs hok => by cases hok; exact hz2 hvs⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ h => by cases h⟩

private theorem dynFields_fst_snd_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (vfs : List (PString × DynExpr)),
      (remapConeDynExprFields cone vfs).map Prod.fst = vfs.map Prod.fst ∧
      (remapConeDynExprFields cone vfs).map Prod.snd = remapConeDynExprList cone (vfs.map Prod.snd) ∧
      (coneDynSimRefsFields nA nD cone vfs = true → coneDynSimRefsList nA nD cone (vfs.map Prod.snd) = true)
  | [] => ⟨rfl, rfl, fun _ => rfl⟩
  | (_, _) :: rest => by
    have ⟨ih1, ih2, ih3⟩ := dynFields_fst_snd_remap_and_refs nA nD cone rest
    dsimp only [remapConeDynExprFields, List.map, remapConeDynExprList]
    rw [ih1, ih2]
    refine ⟨rfl, rfl, fun hfs => ?_⟩
    simp only [coneDynSimRefsFields, coneDynSimRefsList, Bool.and_eq_true] at hfs ⊢
    exact ⟨hfs.1, ih3 hfs.2⟩

private theorem evalDynTableAddRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (vfs : List (PString × DynExpr)) :
    evalDynTableAddRow cols (remapConeDynExprRows cone rows) (remapConeDynExprFields cone vfs) =
      (evalDynTableAddRow cols rows vfs).map (remapConeDynExprRows cone) ∧
    (∀ outRows, coneDynSimRefsRows nA nD cone rows = true →
      coneDynSimRefsFields nA nD cone vfs = true →
      evalDynTableAddRow cols rows vfs = .ok outRows →
      coneDynSimRefsRows nA nD cone outRows = true) := by
  unfold evalDynTableAddRow
  have ⟨hfst, hsnd, hrefs⟩ := dynFields_fst_snd_remap_and_refs nA nD cone vfs
  rw [hfst, hsnd]
  by_cases hcond : (vfs.map Prod.fst == cols) = true
  · simp only [hcond, ↓reduceIte, Except.map]
    rw [remapConeDynExprRows_append]
    refine ⟨rfl, fun _ hrows hvfs hok => ?_⟩
    cases hok
    exact coneDynSimRefsRows_append nA nD cone hrows (by simp [coneDynSimRefsRows, hrefs hvfs])
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩

private theorem projectDynRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (row : List DynExpr) :
    ∀ (js : List Nat),
      projectDynRow (remapConeDynExprList cone row) js = (projectDynRow row js).map (remapConeDynExprList cone) ∧
      (∀ r', coneDynSimRefsList nA nD cone row = true →
        projectDynRow row js = some r' → coneDynSimRefsList nA nD cone r' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | j :: js => by
    have ⟨ih1, ih2⟩ := projectDynRow_remap_and_refs nA nD cone row js
    dsimp only [projectDynRow]
    rw [getElem?_remapConeDynExprList, ih1]
    cases hj : row[j]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some cell =>
      cases hp : projectDynRow row js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some cells =>
        refine ⟨rfl, fun _ hrow hsome => ?_⟩
        cases hsome
        simp [coneDynSimRefsList, coneDynSimRefsList_getElem? hrow hj, ih2 cells hrow hp]

private theorem projectDynRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (js : List Nat) :
    ∀ (rows : List (List DynExpr)),
      projectDynRows (remapConeDynExprRows cone rows) js = (projectDynRows rows js).map (remapConeDynExprRows cone) ∧
      (∀ rs', coneDynSimRefsRows nA nD cone rows = true →
        projectDynRows rows js = some rs' → coneDynSimRefsRows nA nD cone rs' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := projectDynRow_remap_and_refs nA nD cone r js
    have ⟨ihs1, ihs2⟩ := projectDynRows_remap_and_refs nA nD cone js rs
    dsimp only [remapConeDynExprRows, projectDynRows]
    rw [ihr1, ihs1]
    cases hpr : projectDynRow r js with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r' =>
      cases hps : projectDynRows rs js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some rs' =>
        refine ⟨rfl, fun _ hrows hsome => ?_⟩
        cases hsome
        simp only [coneDynSimRefsRows, Bool.and_eq_true] at hrows ⊢
        exact ⟨ihr2 r' hrows.1 hpr, ihs2 rs' hrows.2 hps⟩

private theorem evalDynTableStack_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) :
    evalDynTableStack cols1 (remapConeDynExprRows cone rows1) cols2 (remapConeDynExprRows cone rows2) =
      (evalDynTableStack cols1 rows1 cols2 rows2).map (remapConeDynExprRows cone) ∧
    (∀ outRows, coneDynSimRefsRows nA nD cone rows1 = true →
      coneDynSimRefsRows nA nD cone rows2 = true →
      evalDynTableStack cols1 rows1 cols2 rows2 = .ok outRows →
      coneDynSimRefsRows nA nD cone outRows = true) := by
  unfold evalDynTableStack
  by_cases hlen : (cols1.length != cols2.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases evalTableColIdxs cols2 cols1 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some perm =>
      dsimp only
      have ⟨hp1, hp2⟩ := projectDynRows_remap_and_refs nA nD cone perm rows2
      rw [hp1]
      cases hpr : projectDynRows rows2 perm with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rows2' =>
        dsimp only [Option.map, Except.map]
        rw [remapConeDynExprRows_append]
        refine ⟨rfl, fun _ hr1 hr2 hok => ?_⟩
        cases hok
        exact coneDynSimRefsRows_append nA nD cone hr1 (hp2 rows2' hr2 hpr)

private theorem hconcatDynRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs1 rs2 : List (List DynExpr)),
      hconcatDynRows (remapConeDynExprRows cone rs1) (remapConeDynExprRows cone rs2) =
        (hconcatDynRows rs1 rs2).map (remapConeDynExprRows cone) ∧
      (∀ outRows, coneDynSimRefsRows nA nD cone rs1 = true →
        coneDynSimRefsRows nA nD cone rs2 = true →
        hconcatDynRows rs1 rs2 = some outRows →
        coneDynSimRefsRows nA nD cone outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r1 :: rs1, r2 :: rs2 => by
    have ⟨ih1, ih2⟩ := hconcatDynRows_remap_and_refs nA nD cone rs1 rs2
    dsimp only [remapConeDynExprRows, hconcatDynRows]
    rw [ih1]
    cases hhc : hconcatDynRows rs1 rs2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some rest =>
      dsimp only [Option.map, remapConeDynExprRows]
      rw [remapConeDynExprList_append]
      refine ⟨rfl, fun _ hr1 hr2 hsome => ?_⟩
      cases hsome
      simp only [coneDynSimRefsRows, Bool.and_eq_true] at hr1 hr2 ⊢
      exact ⟨coneDynSimRefsList_append nA nD cone hr1.1 hr2.1, ih2 rest hr1.2 hr2.2 hhc⟩

private theorem evalDynTableHConcat_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) :
    evalDynTableHConcat cols1 (remapConeDynExprRows cone rows1) cols2 (remapConeDynExprRows cone rows2) =
      (evalDynTableHConcat cols1 rows1 cols2 rows2).map (remapConeDynExprRows cone) ∧
    (∀ outRows, coneDynSimRefsRows nA nD cone rows1 = true →
      coneDynSimRefsRows nA nD cone rows2 = true →
      evalDynTableHConcat cols1 rows1 cols2 rows2 = .ok outRows →
      coneDynSimRefsRows nA nD cone outRows = true) := by
  unfold evalDynTableHConcat
  by_cases hdisj : (!(cols2.all (fun c => !(cols1.contains c)))) = true
  · simp only [hdisj, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
    have ⟨hh1, hh2⟩ := hconcatDynRows_remap_and_refs nA nD cone rows1 rows2
    rw [hh1]
    cases hhc : hconcatDynRows rows1 rows2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some outRows =>
      exact ⟨rfl, fun _ hr1 hr2 hok => by cases hok; exact hh2 _ hr1 hr2 hhc⟩

private theorem replaceColInDynRow_remap_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (j : Nat) (v : DynExpr) (r : List DynExpr),
      replaceColInDynRow j (remapConeDynExpr cone v) (remapConeDynExprList cone r) =
        (replaceColInDynRow j v r).map (remapConeDynExprList cone) ∧
      (∀ r', coneDynSimRefs nA nD cone v = true →
        coneDynSimRefsList nA nD cone r = true →
        replaceColInDynRow j v r = some r' →
        coneDynSimRefsList nA nD cone r' = true)
  | j, _, [] => by cases j <;> exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | 0, _, _ :: cs => by
    refine ⟨rfl, fun _ hv hcs hsome => ?_⟩
    cases hsome
    simp only [coneDynSimRefsList, Bool.and_eq_true] at hcs ⊢
    exact ⟨hv, hcs.2⟩
  | j + 1, v, _ :: cs => by
    have ⟨ih1, ih2⟩ := replaceColInDynRow_remap_and_refs nA nD cone j v cs
    dsimp only [remapConeDynExprList, replaceColInDynRow]
    rw [ih1]
    cases hrep : replaceColInDynRow j v cs with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some cs' =>
      refine ⟨rfl, fun _ hv hcs hsome => ?_⟩
      cases hsome
      simp only [coneDynSimRefsList, Bool.and_eq_true] at hcs ⊢
      exact ⟨hcs.1, ih2 cs' hv hcs.2 hrep⟩

private theorem replaceColInDynRows_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (j : Nat) :
    ∀ (rows vRows : List (List DynExpr)),
      replaceColInDynRows j (remapConeDynExprRows cone rows) (remapConeDynExprRows cone vRows) =
        (replaceColInDynRows j rows vRows).map (remapConeDynExprRows cone) ∧
      (∀ outRows, coneDynSimRefsRows nA nD cone rows = true →
        coneDynSimRefsRows nA nD cone vRows = true →
        replaceColInDynRows j rows vRows = some outRows →
        coneDynSimRefsRows nA nD cone outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, (_ :: _ :: _) :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r :: rs, [v] :: vrs => by
    have ⟨ihr1, ihr2⟩ := replaceColInDynRow_remap_and_refs nA nD cone j v r
    have ⟨ihs1, ihs2⟩ := replaceColInDynRows_remap_and_refs nA nD cone j rs vrs
    dsimp only [remapConeDynExprRows, remapConeDynExprList, replaceColInDynRows]
    rw [ihr1, ihs1]
    cases hpr : replaceColInDynRow j v r with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some r' =>
      cases hps : replaceColInDynRows j rs vrs with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rs' =>
        refine ⟨rfl, fun _ hrows hvrows hsome => ?_⟩
        cases hsome
        simp only [coneDynSimRefsRows, coneDynSimRefsList, Bool.and_true, Bool.and_eq_true] at hrows hvrows ⊢
        exact ⟨ihr2 r' hvrows.1 hrows.1 hpr, ihs2 rs' hrows.2 hvrows.2 hps⟩

private theorem evalDynTableReplaceCol_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (k : PString)
    (vCols : List PString) (vRows : List (List DynExpr)) :
    evalDynTableReplaceCol cols (remapConeDynExprRows cone rows) k vCols (remapConeDynExprRows cone vRows) =
      (evalDynTableReplaceCol cols rows k vCols vRows).map (remapConeDynExprRows cone) ∧
    (∀ outR, coneDynSimRefsRows nA nD cone rows = true →
      coneDynSimRefsRows nA nD cone vRows = true →
      evalDynTableReplaceCol cols rows k vCols vRows = .ok outR →
      coneDynSimRefsRows nA nD cone outR = true) := by
  unfold evalDynTableReplaceCol
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | some j =>
    by_cases hvc : (vCols.length != 1) = true
    · simp only [hvc, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ h => by cases h⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ⟨hr1, hr2⟩ := replaceColInDynRows_remap_and_refs nA nD cone j rows vRows
      rw [hr1]
      cases hrep : replaceColInDynRows j rows vRows with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some outRows =>
        exact ⟨rfl, fun _ hrows hvrows hok => by cases hok; exact hr2 _ hrows hvrows hrep⟩

private theorem dropIdxList_remapConeDynExprList_and_refs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (j : Nat) (es : List DynExpr),
      dropIdxList j (remapConeDynExprList cone es) = remapConeDynExprList cone (dropIdxList j es) ∧
      (coneDynSimRefsList nA nD cone es = true → coneDynSimRefsList nA nD cone (dropIdxList j es) = true)
  | j, [] => by cases j <;> exact ⟨rfl, fun _ => rfl⟩
  | 0, _ :: xs => ⟨rfl, fun h => by simp only [coneDynSimRefsList, Bool.and_eq_true] at h; exact h.2⟩
  | j + 1, x :: xs => by
    have ⟨ih1, ih2⟩ := dropIdxList_remapConeDynExprList_and_refs nA nD cone j xs
    dsimp only [remapConeDynExprList, dropIdxList]
    rw [ih1]
    refine ⟨rfl, fun h => ?_⟩
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih2 h.2⟩

private theorem map_dropIdxList_remapConeDynExprRows_and_refs (nA nD : Nat) (cone : ReachableCone) (j : Nat) :
    ∀ (rows : List (List DynExpr)),
      (remapConeDynExprRows cone rows).map (dropIdxList j) = remapConeDynExprRows cone (rows.map (dropIdxList j)) ∧
      (coneDynSimRefsRows nA nD cone rows = true → coneDynSimRefsRows nA nD cone (rows.map (dropIdxList j)) = true)
  | [] => ⟨rfl, fun _ => rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := dropIdxList_remapConeDynExprList_and_refs nA nD cone j r
    have ⟨ihs1, ihs2⟩ := map_dropIdxList_remapConeDynExprRows_and_refs nA nD cone j rs
    dsimp only [remapConeDynExprRows, List.map]
    rw [ihr1, ihs1]
    refine ⟨rfl, fun h => ?_⟩
    simp only [coneDynSimRefsRows, Bool.and_eq_true] at h ⊢
    exact ⟨ihr2 h.1, ihs2 h.2⟩

private theorem evalDynTableDrop_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (k : PString) :
    evalDynTableDrop cols (remapConeDynExprRows cone rows) k =
      (evalDynTableDrop cols rows k).map (fun (cs, rs) => (cs, remapConeDynExprRows cone rs)) ∧
    (∀ outC outR, coneDynSimRefsRows nA nD cone rows = true →
      evalDynTableDrop cols rows k = .ok (outC, outR) →
      coneDynSimRefsRows nA nD cone outR = true) := by
  unfold evalDynTableDrop
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | some j =>
    dsimp only [Except.map]
    have ⟨hm1, hm2⟩ := map_dropIdxList_remapConeDynExprRows_and_refs nA nD cone j rows
    rw [hm1]
    exact ⟨rfl, fun _ _ hrows hok => by cases hok; exact hm2 hrows⟩

private theorem extractDynStrList_remapConeDynExprList (cone : ReachableCone) :
    ∀ (es : List DynExpr),
      extractDynStrList (remapConeDynExprList cone es) = extractDynStrList es
  | [] => rfl
  | x :: xs => by
    cases x with
    | lit l =>
      cases l with
      | str s =>
        dsimp only [remapConeDynExprList, remapConeDynExpr, extractDynStrList]
        rw [extractDynStrList_remapConeDynExprList cone xs]
      | _ => rfl
    | _ => rfl

private theorem evalDynTableSelect_remap_and_refs (nA nD : Nat) (cone : ReachableCone)
    (cols : List PString) (rows : List (List DynExpr)) (vs : List DynExpr) :
    evalDynTableSelect cols (remapConeDynExprRows cone rows) (remapConeDynExprList cone vs) =
      (evalDynTableSelect cols rows vs).map (fun (cs, rs) => (cs, remapConeDynExprRows cone rs)) ∧
    (∀ outC outR, coneDynSimRefsRows nA nD cone rows = true →
      evalDynTableSelect cols rows vs = .ok (outC, outR) →
      coneDynSimRefsRows nA nD cone outR = true) := by
  unfold evalDynTableSelect
  rw [extractDynStrList_remapConeDynExprList]
  cases extractDynStrList vs with
  | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | some cs =>
    by_cases hbad : (cs.isEmpty || !(distinctStrings cs)) = true
    · simp only [hbad, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases evalTableColIdxs cols cs with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some idxs =>
        have ⟨hp1, hp2⟩ := projectDynRows_remap_and_refs nA nD cone idxs rows
        dsimp only
        rw [hp1]
        cases hpr : projectDynRows rows idxs with
        | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
        | some outRows =>
          exact ⟨rfl, fun _ _ hrows hok => by cases hok; exact hp2 _ hrows hpr⟩

private theorem beq_coneRemapAdt {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b) (a b : Nat) :
    (coneRemapAdt cone a == coneRemapAdt cone b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : coneRemapAdt cone a ≠ coneRemapAdt cone b := fun heq => h (hAdt a b heq)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem isDynAdtMatch_remap {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (adtId : Nat) (v : DynExpr) :
    isDynAdtMatch (coneRemapAdt cone adtId) (remapConeDynExpr cone v) = isDynAdtMatch adtId v := by
  cases v with
  | adtCtor a _ opt _ =>
    cases opt with
    | none => rfl
    | some _ => exact beq_coneRemapAdt hAdt a adtId
  | _ => rfl

private theorem isDynVariantMatch_remap {cone : ReachableCone}
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (adtId varIdx : Nat) (v : DynExpr) :
    isDynVariantMatch (coneRemapAdt cone adtId) varIdx (remapConeDynExpr cone v) =
      isDynVariantMatch adtId varIdx v := by
  cases v with
  | adtCtor a c opt _ =>
    cases opt with
    | none => rfl
    | some _ =>
      dsimp only [remapConeDynExpr, isDynVariantMatch]
      rw [beq_coneRemapAdt hAdt a adtId]
  | _ => rfl

private theorem extractDynGroundVal_remap_and_refs {cone : ReachableCone}
    (nA nD : Nat)
    (hAdt : ∀ a b, coneRemapAdt cone a = coneRemapAdt cone b → a = b)
    (tag : GroundTag) (s : DynExpr) :
    extractDynGroundVal (remapConeGroundTag cone tag) (remapConeDynExpr cone s) =
      (extractDynGroundVal tag s).map (remapConeDynExpr cone) ∧
    (∀ w, coneDynSimRefs nA nD cone s = true →
      extractDynGroundVal tag s = some w → coneDynSimRefs nA nD cone w = true) := by
  cases tag with
  | num =>
    cases s with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | str =>
    cases s with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | bool =>
    cases s with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | nothing =>
    cases s with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | adt0 adtId =>
    cases s with
    | adtCtor a varIdx opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some id =>
        dsimp only [remapConeGroundTag, remapConeDynExpr, extractDynGroundVal]
        rw [beq_coneRemapAdt hAdt a adtId]
        by_cases hm : (a == adtId) = true
        · simp only [hm, ↓reduceIte]
          exact ⟨rfl, fun _ hs hsome => by cases hsome; exact hs⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, fun _ _ h => by cases h⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩

private theorem findDynCasesBranch_remap_and_refs (nA nD : Nat) (cone : ReachableCone) (target : Nat) :
    ∀ (brs : List (Nat × DynExpr)),
      findDynCasesBranch (remapConeDynExprBranches cone brs) target =
        (findDynCasesBranch brs target).map (remapConeDynExpr cone) ∧
      (∀ body, coneDynSimRefsBranches nA nD cone brs = true →
        findDynCasesBranch brs target = some body → coneDynSimRefs nA nD cone body = true)
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | (vi, b) :: rest => by
    have ⟨ih1, ih2⟩ := findDynCasesBranch_remap_and_refs nA nD cone target rest
    dsimp only [remapConeDynExprBranches, findDynCasesBranch]
    by_cases hvi : (vi == target) = true
    · simp only [hvi, ↓reduceIte]
      refine ⟨rfl, fun _ hbrs hsome => ?_⟩
      cases hsome
      simp only [coneDynSimRefsBranches, Bool.and_eq_true] at hbrs
      exact hbrs.1
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih1, fun body hbrs hsome => ?_⟩
      simp only [coneDynSimRefsBranches, Bool.and_eq_true] at hbrs
      exact ih2 body hbrs.2 hsome

def mapConeDynStepOut (cone : ReachableCone) :
    Option (DynStore × Nat × DynStepOutcome) → Option (DynStore × Nat × DynStepOutcome)
  | some (σ', a1, .step e') => some (σ', a1, .step (remapConeDynExpr cone e'))
  | some (σ', a1, .err err optV) => some (σ', a1, .err err (remapConeDynExprOpt cone optV))
  | none => none

def mapConeDynArgStep (cone : ReachableCone) : DynArgStepResult → DynArgStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vs e' rest =>
    .stepped σ' a1 (remapConeDynExprList cone vs) (remapConeDynExpr cone e') (remapConeDynExprList cone rest)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeDynExprOpt cone optV)
  | .stuck => .stuck

def mapConeDynFieldStep (cone : ReachableCone) : DynFieldStepResult → DynFieldStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vfs k e' rest =>
    .stepped σ' a1 (remapConeDynExprFields cone vfs) k (remapConeDynExpr cone e') (remapConeDynExprFields cone rest)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeDynExprOpt cone optV)
  | .stuck => .stuck

def mapConeDynRowStep (cone : ReachableCone) : DynRowStepResult → DynRowStepResult
  | .allVals => .allVals
  | .stepped σ' a1 vrows vs e' restCells restRows =>
    .stepped σ' a1 (remapConeDynExprRows cone vrows) (remapConeDynExprList cone vs)
      (remapConeDynExpr cone e') (remapConeDynExprList cone restCells) (remapConeDynExprRows cone restRows)
  | .errored σ' a1 err optV => .errored σ' a1 err (remapConeDynExprOpt cone optV)
  | .stuck => .stuck

def ConeDynStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : DynStore) (a0 : Nat) (e : DynExpr) : Prop :=
  rtDynStoreFree defPure e = true →
  coneDynSimRefs allAdts.length canonDefs.length cone e = true →
  dynStepFn (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExpr cone e) =
    mapConeDynStepOut cone (dynStepFn allAdts (eraseDefs canonDefs) σ a0 e) ∧
  ∀ σ' a1 e',
    dynStepFn allAdts (eraseDefs canonDefs) σ a0 e = some (σ', a1, .step e') →
    coneDynSimRefs allAdts.length canonDefs.length cone e' = true

def ConeDynArgStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : DynStore) (a0 : Nat) (es : List DynExpr) : Prop :=
  dynExprListStoreFreeParam true defPure es = true →
  coneDynSimRefsList allAdts.length canonDefs.length cone es = true →
  dynStepArgList (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExprList cone es) =
    mapConeDynArgStep cone (dynStepArgList allAdts (eraseDefs canonDefs) σ a0 es) ∧
  ∀ σ' a1 vs e' rest,
    dynStepArgList allAdts (eraseDefs canonDefs) σ a0 es = .stepped σ' a1 vs e' rest →
    coneDynSimRefsList allAdts.length canonDefs.length cone (vs ++ e' :: rest) = true

def ConeDynFieldStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : DynStore) (a0 : Nat) (fs : List (PString × DynExpr)) : Prop :=
  dynExprFieldsStoreFreeParam true defPure fs = true →
  coneDynSimRefsFields allAdts.length canonDefs.length cone fs = true →
  dynStepFieldList (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExprFields cone fs) =
    mapConeDynFieldStep cone (dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 fs) ∧
  ∀ σ' a1 vfs k e' rest,
    dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 fs = .stepped σ' a1 vfs k e' rest →
    coneDynSimRefsFields allAdts.length canonDefs.length cone (vfs ++ (k, e') :: rest) = true

def ConeDynRowStepSpec (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone)
    (σ : DynStore) (a0 : Nat) (rs : List (List DynExpr)) : Prop :=
  dynExprRowsStoreFreeParam true defPure rs = true →
  coneDynSimRefsRows allAdts.length canonDefs.length cone rs = true →
  dynStepRowList (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExprRows cone rs) =
    mapConeDynRowStep cone (dynStepRowList allAdts (eraseDefs canonDefs) σ a0 rs) ∧
  ∀ σ' a1 vrows vs e' restCells restRows,
    dynStepRowList allAdts (eraseDefs canonDefs) σ a0 rs = .stepped σ' a1 vrows vs e' restCells restRows →
    coneDynSimRefsRows allAdts.length canonDefs.length cone (vrows ++ (vs ++ e' :: restCells) :: restRows) = true

private theorem lift_coneDynStep_ctx
    {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    {σ : DynStore} {a0 : Nat} {x : DynExpr}
    (Fc F : DynExpr → DynExpr)
    (hF : ∀ u, Fc (remapConeDynExpr cone u) = remapConeDynExpr cone (F u))
    (hrefF : ∀ u, coneDynSimRefs allAdts.length canonDefs.length cone u = true →
      coneDynSimRefs allAdts.length canonDefs.length cone (F u) = true)
    (ih : dynStepFn (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExpr cone x) =
      mapConeDynStepOut cone (dynStepFn allAdts (eraseDefs canonDefs) σ a0 x) ∧
      ∀ σ' a1 x', dynStepFn allAdts (eraseDefs canonDefs) σ a0 x = some (σ', a1, .step x') →
        coneDynSimRefs allAdts.length canonDefs.length cone x' = true) :
    (match dynStepFn (coneVcAdts cone) (coneVcDynDefs cone) σ a0 (remapConeDynExpr cone x) with
     | some (σ', a1, DynStepOutcome.step u) => some (σ', a1, DynStepOutcome.step (Fc u))
     | some (σ', a1, DynStepOutcome.err err optV) => some (σ', a1, DynStepOutcome.err err optV)
     | none => none) =
    mapConeDynStepOut cone
      (match dynStepFn allAdts (eraseDefs canonDefs) σ a0 x with
       | some (σ', a1, DynStepOutcome.step u) => some (σ', a1, DynStepOutcome.step (F u))
       | some (σ', a1, DynStepOutcome.err err optV) => some (σ', a1, DynStepOutcome.err err optV)
       | none => none) ∧
    ∀ σ' a1 e',
      (match dynStepFn allAdts (eraseDefs canonDefs) σ a0 x with
       | some (σ', a1, DynStepOutcome.step u) => some (σ', a1, DynStepOutcome.step (F u))
       | some (σ', a1, DynStepOutcome.err err optV) => some (σ', a1, DynStepOutcome.err err optV)
       | none => none) = some (σ', a1, DynStepOutcome.step e') →
      coneDynSimRefs allAdts.length canonDefs.length cone e' = true := by
  rw [ih.1]
  cases hs : dynStepFn allAdts (eraseDefs canonDefs) σ a0 x with
  | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | some res =>
    rcases res with ⟨σ1, a2, out⟩
    cases out with
    | step u =>
      dsimp only [mapConeDynStepOut]
      rw [hF u]
      refine ⟨rfl, fun _ _ _ h => ?_⟩
      cases h
      exact hrefF u (ih.2 σ1 a2 u hs)
    | err err optV =>
      exact ⟨rfl, fun _ _ _ h => by cases h⟩

private theorem coneStep_gvar {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (σ : DynStore) (a0 i : Nat) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.gvar i) := by
  intro _ href
  dsimp only [coneDynSimRefs] at href
  by_cases hIn : coneHasDef cone i = true
  · obtain ⟨d, hd, hvcD, hbody⟩ := hCone.def_in i hIn
    dsimp only [remapConeDynExpr, dynStepFn] at hvcD ⊢
    have hErased : (eraseDefs canonDefs)[i]? = some (eraseExpr d.body) := by
      unfold eraseDefs; rw [List.getElem?_map, hd]; rfl
    rw [hvcD, hErased]
    refine ⟨rfl, fun _ _ _ hs => ?_⟩
    cases hs
    exact coneExprRefsIn_implies_coneDynSimRefs_eraseExpr _ _ cone d.body hbody
  · have hOut : coneHasDef cone i = false := Bool.eq_false_iff.mpr hIn
    rw [hOut, Bool.or_false, decide_eq_true_eq] at href
    dsimp only [remapConeDynExpr, dynStepFn]
    have hNone : (eraseDefs canonDefs)[i]? = none :=
      List.getElem?_eq_none (by unfold eraseDefs; rw [List.length_map]; exact href)
    rw [hCone.def_out i hOut, hNone]
    exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_letrec {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (σ : DynStore) (a0 : Nat)
    (arities : List Nat) (bodies : List DynExpr) (body : DynExpr) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.letrec arities bodies body) := by
  intro _ href
  simp only [coneDynSimRefs, Bool.and_eq_true] at href
  dsimp only [remapConeDynExpr, dynStepFn, mapConeDynStepOut]
  have ⟨hmk, hmkr⟩ := mkDynRecLams_remap_and_refs allAdts.length canonDefs.length cone arities bodies href.1
  rw [hmk]
  have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs hCone hmkr href.2
  rw [hsub]
  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩

private theorem coneStep_tuple {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (optId : Option Nat) (es : List DynExpr)
    (ih_es : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 es) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tuple optId es) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_es hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 es with
  | allVals =>
    cases optId with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vs e' rest =>
    dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_tupleGet {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (x : DynExpr) (idx : Nat)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tupleGet x idx) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | tuple opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValList_remapConeDynExprList, getElem?_remapConeDynExprList]
        by_cases hvs : isDynValList vs = true
        · simp only [hvs, ↓reduceIte]
          cases hget : vs[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some v =>
            refine ⟨rfl, fun _ _ _ hs => ?_⟩
            cases hs
            exact coneDynSimRefsList_getElem? href hget
        · simp [hvs, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tupleGet u idx) (fun u => .tupleGet u idx)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_record {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (optId : Option Nat) (fs : List (PString × DynExpr))
    (ih_fs : ConeDynFieldStepSpec allAdts canonDefs defPure cone σ a0 fs) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.record optId fs) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_fs hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases hfs : dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 fs with
  | allVals =>
    cases optId with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vfs k e' rest =>
    dsimp only [mapConeDynFieldStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprFields_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vfs k e' rest hfs⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_recExtend {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (base : DynExpr) (updates : List (PString × DynExpr))
    (ih_base : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 base)
    (ih_upd : ConeDynFieldStepSpec allAdts canonDefs defPure cone σ a0 updates) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.recExtend base updates) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvb : isDynVal base = true
  · simp only [hvb, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_upd hsf.2 href.2
    rw [heq]
    cases hupd : dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 updates with
    | allVals =>
      dsimp only [mapConeDynFieldStep]
      cases base with
      | record opt vfs =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeDynExpr]
          rw [isDynValFields_remapConeDynExprFields]
          by_cases hvfs : isDynValFields vfs = true
          · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeDynStepOut, remapConeDynExpr]
            have ⟨hm1, hm2⟩ := mergeDynRecExtend_remap_and_refs allAdts.length canonDefs.length cone vfs updates
            rw [hm1]
            exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hm2 href.1 href.2⟩
          · simp [hvfs, mapConeDynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 uvs k e' rest =>
      dsimp only [mapConeDynFieldStep, mapConeDynStepOut, remapConeDynExpr]
      rw [remapConeDynExprFields_append]
      refine ⟨rfl, fun _ _ _ hs => ?_⟩
      cases hs
      simp [coneDynSimRefs, href.1, hpr σ' a1 uvs k e' rest hupd]
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .recExtend u (remapConeDynExprFields cone updates))
      (fun u => .recExtend u updates) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_base hsf.1 href.1)

private theorem coneStep_getField {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (x : DynExpr) (k : PString)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.getField x k) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some id =>
        dsimp only [remapConeDynExpr]
        rw [isDynValFields_remapConeDynExprFields]
        by_cases hvfs : isDynValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          have ⟨hlk, hlkRef⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
          rw [hlk]
          cases hlu : lookupDynFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hfvRef := hlkRef fv href hlu
            cases fv with
            | methVal fnBody =>
              dsimp only [Option.map, remapConeDynExpr, mapConeDynStepOut]
              have ⟨hbm1, hbm2⟩ := bindDynMethodSelf_remap_and_refs hCone (.record (some id) vfs) fnBody href hfvRef
              dsimp only [remapConeDynExpr] at hbm1
              rw [hbm1]
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hbm2⟩
            | _ =>
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hfvRef⟩
        · simp [hvfs, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .getField u k) (fun u => .getField u k)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_getFieldDirect {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (x : DynExpr) (k : PString)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.getFieldDirect x k) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValFields_remapConeDynExprFields]
        by_cases hvfs : isDynValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          have ⟨hlk, hlkRef⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
          rw [hlk]
          cases hlu : lookupDynFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hfvRef := hlkRef fv href hlu
            cases fv with
            | methVal _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hfvRef⟩
        · simp [hvfs, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .getFieldDirect u k) (fun u => .getFieldDirect u k)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_rowLit {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (optId : Option Nat) (fs : List (PString × DynExpr))
    (ih_fs : ConeDynFieldStepSpec allAdts canonDefs defPure cone σ a0 fs) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowLit optId fs) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_fs hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases hfs : dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 fs with
  | allVals =>
    cases optId with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vfs k e' rest =>
    dsimp only [mapConeDynFieldStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprFields_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vfs k e' rest hfs⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_rowLit1 {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (col val : DynExpr)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col)
    (ih_val : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowLit1 col val) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvc : isDynVal col = true
  · simp only [hvc, ↓reduceIte]
    by_cases hvv : isDynVal val = true
    · simp only [hvv, ↓reduceIte]
      cases col with
      | lit l =>
        cases l with
        | str _ =>
          exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneDynSimRefs, coneDynSimRefsFields, href.2]⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.rowLit1 (remapConeDynExpr cone col)) (DynExpr.rowLit1 col)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_val hsf.2 href.2)
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .rowLit1 u (remapConeDynExpr cone val)) (fun u => .rowLit1 u val)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_col hsf.1 href.1)

private theorem coneStep_rowGet {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (row col : DynExpr)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowGet row col) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvr : isDynVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isDynVal col = true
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
              dsimp only [remapConeDynExpr]
              rw [isDynValFields_remapConeDynExprFields]
              by_cases hvfs : isDynValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                have ⟨hlk, hlkRef⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
                rw [hlk]
                cases hlu : lookupDynFieldExpr vfs k with
                | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | some fv => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hlkRef fv href.1 hlu⟩
              · simp [hvfs, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.rowGet (remapConeDynExpr cone row)) (DynExpr.rowGet row)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .rowGet u (remapConeDynExpr cone col)) (fun u => .rowGet u col)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_rowHas {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (row col : DynExpr)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowHas row col) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvr : isDynVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isDynVal col = true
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
              dsimp only [remapConeDynExpr]
              rw [isDynValFields_remapConeDynExprFields]
              by_cases hvfs : isDynValFields vfs = true
              · simp only [hvfs, ↓reduceIte]; dsimp only [mapConeDynStepOut, remapConeDynExpr]
                have ⟨hlk, _⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone k vfs
                rw [hlk, Option.isSome_map]
                exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
              · simp [hvfs, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.rowHas (remapConeDynExpr cone row)) (DynExpr.rowHas row)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .rowHas u (remapConeDynExpr cone col)) (fun u => .rowHas u col)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_rowColCount {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (row : DynExpr)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowColCount row) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvr : isDynVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValFields_remapConeDynExprFields, remapConeDynExprFields_length]
        by_cases hvfs : isDynValFields vfs = true
        · simp only [hvfs, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hvfs, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.rowColCount DynExpr.rowColCount (fun _ => rfl) (fun _ h => h) (ih_row hsf href)

private theorem coneStep_rowColNameN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (row idx : DynExpr)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row)
    (ih_idx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.rowColNameN row idx) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvr : isDynVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvi : isDynVal idx = true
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
              dsimp only [remapConeDynExpr]
              rw [isDynValFields_remapConeDynExprFields, evalDynRowColNameN_remap]
              by_cases hvfs : isDynValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                cases evalDynRowColNameN vfs nv with
                | ok _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hvfs, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.rowColNameN (remapConeDynExpr cone row)) (DynExpr.rowColNameN row)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .rowColNameN u (remapConeDynExpr cone idx)) (fun u => .rowColNameN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_row hsf.1 href.1)

private theorem coneStep_tableLit {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (optId : Option Nat) (cols : List PString) (rows : List (List DynExpr))
    (ih_rows : ConeDynRowStepSpec allAdts canonDefs defPure cone σ a0 rows) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableLit optId cols rows) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_rows hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases hrows : dynStepRowList allAdts (eraseDefs canonDefs) σ a0 rows with
  | allVals =>
    cases optId with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vrows vs e' restCells restRows =>
    dsimp only [mapConeDynRowStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprRows_append, remapConeDynExprRows, remapConeDynExprList_append, remapConeDynExprList]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vrows vs e' restCells restRows hrows⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_tableEmpty1 {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (col : DynExpr)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmpty1 col) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvc : isDynVal col = true
  · simp only [hvc, ↓reduceIte]
    cases col with
    | lit l =>
      cases l with
      | str _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.tableEmpty1 DynExpr.tableEmpty1 (fun _ => rfl) (fun _ h => h) (ih_col hsf href)

private theorem coneStep_tableEmptyFromRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (row : DynExpr)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmptyFromRow row) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvr : isDynVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit opt vfs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValFields_remapConeDynExprFields]
        have ⟨hfst, _, _⟩ := dynFields_fst_snd_remap_and_refs allAdts.length canonDefs.length cone vfs
        rw [hfst]
        by_cases hvfs : isDynValFields vfs = true
        · simp only [hvfs, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hvfs, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.tableEmptyFromRow DynExpr.tableEmptyFromRow
      (fun _ => rfl) (fun _ h => h) (ih_row hsf href)

private theorem coneStep_tableLen {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableLen tbl) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValRows_remapConeDynExprRows, remapConeDynExprRows_length]
        by_cases hrows : isDynValRows rows = true
        · simp only [hrows, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.tableLen DynExpr.tableLen (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableColCount {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableColCount tbl) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValRows_remapConeDynExprRows]
        by_cases hrows : isDynValRows rows = true
        · simp only [hrows, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.tableColCount DynExpr.tableColCount
      (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableColNameN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl idx : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_idx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableColNameN tbl idx) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isDynVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit opt cols rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows]
              by_cases hrows : isDynValRows rows = true
              · simp only [hrows, ↓reduceIte]
                cases evalTableColNameN cols nv with
                | ok _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableColNameN (remapConeDynExpr cone tbl)) (DynExpr.tableColNameN tbl)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableColNameN u (remapConeDynExpr cone idx)) (fun u => .tableColNameN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableRowN {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl idx : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_idx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 idx) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableRowN tbl idx) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isDynVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit opt cols rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows]
              by_cases hrows : isDynValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hr1, hr2⟩ := evalDynTableRowN_remap_and_refs allAdts.length canonDefs.length cone cols rows nv
                rw [hr1]
                cases hev : evalDynTableRowN cols rows nv with
                | ok outFs => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outFs href.1 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableRowN (remapConeDynExpr cone tbl)) (DynExpr.tableRowN tbl)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_idx hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableRowN u (remapConeDynExpr cone idx)) (fun u => .tableRowN u idx)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableCell {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl rIdx col : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_rIdx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 rIdx)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableCell tbl rIdx col) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isDynVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt cols rows =>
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
                    dsimp only [remapConeDynExpr]
                    rw [isDynValRows_remapConeDynExprRows]
                    by_cases hrows : isDynValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalDynTableCell_remap_and_refs allAdts.length canonDefs.length cone cols rows nv k
                      rw [hc1]
                      cases hev : evalDynTableCell cols rows nv k with
                      | ok cell => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hc2 cell href.1.1 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeDynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneDynStep_ctx (DynExpr.tableCell (remapConeDynExpr cone tbl) (remapConeDynExpr cone rIdx))
          (DynExpr.tableCell tbl rIdx) (fun _ => rfl)
          (fun _ h => by simp [coneDynSimRefs, href.1.1, href.1.2, h]) (ih_col hsf.2 href.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (fun u => .tableCell (remapConeDynExpr cone tbl) u (remapConeDynExpr cone col))
        (fun u => .tableCell tbl u col) (fun _ => rfl)
        (fun _ h => by simp [coneDynSimRefs, href.1.1, h, href.2]) (ih_rIdx hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableCell u (remapConeDynExpr cone rIdx) (remapConeDynExpr cone col))
      (fun u => .tableCell u rIdx col) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableCellIndex {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl rIdx cIdx : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_rIdx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 rIdx)
    (ih_cIdx : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 cIdx) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableCellIndex tbl rIdx cIdx) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isDynVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal cIdx = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt cols rows =>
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
                    dsimp only [remapConeDynExpr]
                    rw [isDynValRows_remapConeDynExprRows]
                    by_cases hrows : isDynValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalDynTableCellIndex_remap_and_refs allAdts.length canonDefs.length cone cols rows rnv cnv
                      rw [hc1]
                      cases hev : evalDynTableCellIndex cols rows rnv cnv with
                      | ok cell => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hc2 cell href.1.1 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeDynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneDynStep_ctx (DynExpr.tableCellIndex (remapConeDynExpr cone tbl) (remapConeDynExpr cone rIdx))
          (DynExpr.tableCellIndex tbl rIdx) (fun _ => rfl)
          (fun _ h => by simp [coneDynSimRefs, href.1.1, href.1.2, h]) (ih_cIdx hsf.2 href.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (fun u => .tableCellIndex (remapConeDynExpr cone tbl) u (remapConeDynExpr cone cIdx))
        (fun u => .tableCellIndex tbl u cIdx) (fun _ => rfl)
        (fun _ h => by simp [coneDynSimRefs, href.1.1, h, href.2]) (ih_rIdx hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableCellIndex u (remapConeDynExpr cone rIdx) (remapConeDynExpr cone cIdx))
      (fun u => .tableCellIndex u rIdx cIdx) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl : DynExpr) (args : List DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_args : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableRow tbl args) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_args hsf.2 href.2
    rw [heq]
    cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 args with
    | allVals =>
      dsimp only [mapConeDynArgStep]
      cases tbl with
      | tableLit opt cols rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeDynExpr]
          rw [isDynValRows_remapConeDynExprRows]
          by_cases hrows : isDynValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hr1, hr2⟩ := evalDynTableRow_remap_and_refs allAdts.length canonDefs.length cone cols args
            rw [hr1]
            cases hev : evalDynTableRow cols args with
            | ok outFs => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outFs href.2 hev⟩
            | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · simp [hrows, mapConeDynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
      rw [remapConeDynExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneDynSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableRow u (remapConeDynExprList cone args))
      (fun u => .tableRow u args) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableEmpty {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableEmpty tbl) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit opt _ rows =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValRows_remapConeDynExprRows]
        by_cases hrows : isDynValRows rows = true
        · simp only [hrows, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
        · simp [hrows, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.tableEmpty DynExpr.tableEmpty (fun _ => rfl) (fun _ h => h) (ih_tbl hsf href)

private theorem coneStep_tableAddRow {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl row : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_row : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 row) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableAddRow tbl row) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      cases tbl with
      | tableLit opt1 cols rows =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases row with
          | rowLit opt2 vfs =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows, isDynValFields_remapConeDynExprFields]
              by_cases hrf : (isDynValRows rows && isDynValFields vfs) = true
              · simp only [hrf, ↓reduceIte]
                have ⟨ha1, ha2⟩ := evalDynTableAddRow_remap_and_refs allAdts.length canonDefs.length cone cols rows vfs
                rw [ha1]
                cases hev : evalDynTableAddRow cols rows vfs with
                | ok outRows => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact ha2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrf, mapConeDynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableAddRow (remapConeDynExpr cone tbl)) (DynExpr.tableAddRow tbl)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_row hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableAddRow u (remapConeDynExpr cone row)) (fun u => .tableAddRow u row)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableStack {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (t1 t2 : DynExpr)
    (ih_t1 : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 t1)
    (ih_t2 : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 t2) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableStack t1 t2) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hv1 : isDynVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isDynVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit opt1 cols1 rows1 =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit opt2 cols2 rows2 =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows, isDynValRows_remapConeDynExprRows]
              by_cases hrr : (isDynValRows rows1 && isDynValRows rows2) = true
              · simp only [hrr, ↓reduceIte]
                have ⟨hs1, hs2⟩ := evalDynTableStack_remap_and_refs allAdts.length canonDefs.length cone cols1 rows1 cols2 rows2
                rw [hs1]
                cases hev : evalDynTableStack cols1 rows1 cols2 rows2 with
                | ok outRows => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hs2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrr, mapConeDynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableStack (remapConeDynExpr cone t1)) (DynExpr.tableStack t1)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_t2 hsf.2 href.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableStack u (remapConeDynExpr cone t2)) (fun u => .tableStack u t2)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_t1 hsf.1 href.1)

private theorem coneStep_tableHConcat {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (t1 t2 : DynExpr)
    (ih_t1 : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 t1)
    (ih_t2 : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 t2) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableHConcat t1 t2) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hv1 : isDynVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isDynVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit opt1 cols1 rows1 =>
        cases opt1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit opt2 cols2 rows2 =>
            cases opt2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows, isDynValRows_remapConeDynExprRows]
              by_cases hrr : (isDynValRows rows1 && isDynValRows rows2) = true
              · simp only [hrr, ↓reduceIte]
                have ⟨hh1, hh2⟩ := evalDynTableHConcat_remap_and_refs allAdts.length canonDefs.length cone cols1 rows1 cols2 rows2
                rw [hh1]
                cases hev : evalDynTableHConcat cols1 rows1 cols2 rows2 with
                | ok outRows => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hh2 outRows href.1 href.2 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrr, mapConeDynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableHConcat (remapConeDynExpr cone t1)) (DynExpr.tableHConcat t1)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_t2 hsf.2 href.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableHConcat u (remapConeDynExpr cone t2)) (fun u => .tableHConcat u t2)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_t1 hsf.1 href.1)

private theorem coneStep_tableReplaceCol {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl col valsTbl : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col)
    (ih_vals : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 valsTbl) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableReplaceCol tbl col valsTbl) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isDynVal valsTbl = true
      · simp only [hvv, ↓reduceIte]
        cases tbl with
        | tableLit opt1 cols rows =>
          cases opt1 with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                cases valsTbl with
                | tableLit opt2 vCols vRows =>
                  cases opt2 with
                  | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                  | some _ =>
                    dsimp only [remapConeDynExpr]
                    rw [isDynValRows_remapConeDynExprRows, isDynValRows_remapConeDynExprRows]
                    by_cases hrr : (isDynValRows rows && isDynValRows vRows) = true
                    · simp only [hrr, ↓reduceIte]
                      have ⟨hr1, hr2⟩ := evalDynTableReplaceCol_remap_and_refs allAdts.length canonDefs.length cone cols rows k vCols vRows
                      rw [hr1]
                      cases hev : evalDynTableReplaceCol cols rows k vCols vRows with
                      | ok outR => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hr2 outR href.1.1 href.2 hev⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrr, mapConeDynStepOut]
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneDynStep_ctx (DynExpr.tableReplaceCol (remapConeDynExpr cone tbl) (remapConeDynExpr cone col))
          (DynExpr.tableReplaceCol tbl col) (fun _ => rfl)
          (fun _ h => by simp [coneDynSimRefs, href.1.1, href.1.2, h]) (ih_vals hsf.2 href.2)
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (fun u => .tableReplaceCol (remapConeDynExpr cone tbl) u (remapConeDynExpr cone valsTbl))
        (fun u => .tableReplaceCol tbl u valsTbl) (fun _ => rfl)
        (fun _ h => by simp [coneDynSimRefs, href.1.1, h, href.2]) (ih_col hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableReplaceCol u (remapConeDynExpr cone col) (remapConeDynExpr cone valsTbl))
      (fun u => .tableReplaceCol u col valsTbl) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableDrop {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl col : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_col : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 col) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableDrop tbl col) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      cases tbl with
      | tableLit opt cols rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              dsimp only [remapConeDynExpr]
              rw [isDynValRows_remapConeDynExprRows]
              by_cases hrows : isDynValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hd1, hd2⟩ := evalDynTableDrop_remap_and_refs allAdts.length canonDefs.length cone cols rows k
                rw [hd1]
                cases hev : evalDynTableDrop cols rows k with
                | ok pair =>
                  rcases pair with ⟨outC, outR⟩
                  exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hd2 outC outR href.1 hev⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, mapConeDynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (DynExpr.tableDrop (remapConeDynExpr cone tbl)) (DynExpr.tableDrop tbl)
        (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_col hsf.2 href.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableDrop u (remapConeDynExpr cone col)) (fun u => .tableDrop u col)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_tableRename {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl oldCol newCol : DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_old : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 oldCol)
    (ih_new : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 newCol) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableRename tbl oldCol newCol) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr, isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvo : isDynVal oldCol = true
    · simp only [hvo, ↓reduceIte]
      by_cases hvn : isDynVal newCol = true
      · simp only [hvn, ↓reduceIte]
        cases tbl with
        | tableLit opt cols rows =>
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
                    dsimp only [remapConeDynExpr]
                    rw [isDynValRows_remapConeDynExprRows]
                    by_cases hrows : isDynValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      cases evalTableRename cols kOld kNew with
                      | ok _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.1.1⟩
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, mapConeDynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
        exact lift_coneDynStep_ctx (DynExpr.tableRename (remapConeDynExpr cone tbl) (remapConeDynExpr cone oldCol))
          (DynExpr.tableRename tbl oldCol) (fun _ => rfl)
          (fun _ h => by simp [coneDynSimRefs, href.1.1, href.1.2, h]) (ih_new hsf.2 href.2)
    · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
      exact lift_coneDynStep_ctx (fun u => .tableRename (remapConeDynExpr cone tbl) u (remapConeDynExpr cone newCol))
        (fun u => .tableRename tbl u newCol) (fun _ => rfl)
        (fun _ h => by simp [coneDynSimRefs, href.1.1, h, href.2]) (ih_old hsf.1.2 href.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableRename u (remapConeDynExpr cone oldCol) (remapConeDynExpr cone newCol))
      (fun u => .tableRename u oldCol newCol) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.1.2, href.2]) (ih_tbl hsf.1.1 href.1.1)

private theorem coneStep_tableSelect {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (tbl : DynExpr) (colsExprs : List DynExpr)
    (ih_tbl : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 tbl)
    (ih_cs : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 colsExprs) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.tableSelect tbl colsExprs) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvt : isDynVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_cs hsf.2 href.2
    rw [heq]
    cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 colsExprs with
    | allVals =>
      dsimp only [mapConeDynArgStep]
      cases tbl with
      | tableLit opt cols rows =>
        cases opt with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [remapConeDynExpr]
          rw [isDynValRows_remapConeDynExprRows]
          by_cases hrows : isDynValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hs1, hs2⟩ := evalDynTableSelect_remap_and_refs allAdts.length canonDefs.length cone cols rows colsExprs
            rw [hs1]
            cases hev : evalDynTableSelect cols rows colsExprs with
            | ok pair =>
              rcases pair with ⟨outC, outR⟩
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hs2 outC outR href.1 hev⟩
            | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · simp [hrows, mapConeDynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
      rw [remapConeDynExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneDynSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .tableSelect u (remapConeDynExprList cone colsExprs))
      (fun u => .tableSelect u colsExprs) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_tbl hsf.1 href.1)

private theorem coneStep_adtCtor {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 adtId varIdx : Nat) (optId : Option Nat) (args : List DynExpr)
    (ih_args : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.adtCtor adtId varIdx optId args) := by
  intro hsf href
  have ⟨heq, hpr⟩ := ih_args hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 args with
  | allVals =>
    cases optId with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href⟩
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stepped σ' a1 vs e' rest =>
    dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_cases_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 adtId : Nat)
    (scrut : DynExpr) (branches : List (Nat × DynExpr)) (elseBr : Option DynExpr)
    (ih_scrut : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 scrut) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.cases_ adtId scrut branches elseBr) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvs : isDynVal scrut = true
  · simp only [hvs, ↓reduceIte]
    cases scrut with
    | adtCtor _ varIdx opt vs =>
      cases opt with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [remapConeDynExpr]
        rw [isDynValList_remapConeDynExprList]
        by_cases hvl : isDynValList vs = true
        · simp only [hvl, ↓reduceIte]
          have ⟨hfb1, hfb2⟩ := findDynCasesBranch_remap_and_refs allAdts.length canonDefs.length cone varIdx branches
          rw [hfb1]
          cases hbr : findDynCasesBranch branches varIdx with
          | some body =>
            dsimp only [Option.map, mapConeDynStepOut]
            have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs hCone href.1.1.2 (hfb2 body href.1.2 hbr)
            rw [hsub]
            exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
          | none =>
            cases elseBr with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
        · simp [hvl, mapConeDynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx
      (fun u => .cases_ (coneRemapAdt cone adtId) u
        (remapConeDynExprBranches cone branches) (remapConeDynExprOpt cone elseBr))
      (fun u => .cases_ adtId u branches elseBr)
      (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, href.1.1.1, h, href.1.2, href.2])
      (ih_scrut hsf.1.1 href.1.1.2)

private theorem coneStep_isAdt {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 adtId : Nat) (x : DynExpr)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.isAdt adtId x) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeDynStepOut, remapConeDynExpr]
    rw [isDynAdtMatch_remap hCone.adt_inj]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (DynExpr.isAdt (coneRemapAdt cone adtId)) (DynExpr.isAdt adtId)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_isVariant {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 adtId varIdx : Nat) (x : DynExpr)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.isVariant adtId varIdx x) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeDynStepOut, remapConeDynExpr]
    rw [isDynVariantMatch_remap hCone.adt_inj]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (DynExpr.isVariant (coneRemapAdt cone adtId) varIdx) (DynExpr.isVariant adtId varIdx)
      (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_asTag {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (tag : GroundTag) (s elseE : DynExpr)
    (ih_s : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 s) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.asTag tag s elseE) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvs : isDynVal s = true
  · simp only [hvs, ↓reduceIte]
    have ⟨hex1, hex2⟩ := extractDynGroundVal_remap_and_refs allAdts.length canonDefs.length hCone.adt_inj tag s
    rw [hex1]
    cases hext : extractDynGroundVal tag s with
    | some w => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hex2 w href.1 hext⟩
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx
      (fun u => .asTag (remapConeGroundTag cone tag) u (remapConeDynExpr cone elseE))
      (fun u => .asTag tag u elseE) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_s hsf.1 href.1)

private theorem coneStep_app {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (fn : DynExpr) (args : List DynExpr)
    (ih_fn : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 fn)
    (ih_args : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.app fn args) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvf : isDynVal fn = true
  · simp only [hvf, ↓reduceIte]
    have ⟨heq, hpr⟩ := ih_args hsf.2 href.2
    rw [heq]
    cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 args with
    | allVals =>
      dsimp only [mapConeDynArgStep]
      cases fn with
      | lam arity body =>
        dsimp only [remapConeDynExpr]
        rw [remapConeDynExprList_length]
        by_cases hlen : (args.length == arity) = true
        · simp only [hlen, ↓reduceIte]; dsimp only [mapConeDynStepOut]
          have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs (e := body) hCone href.2 href.1
          rw [hsub]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
        · simp [hlen, mapConeDynStepOut]
      | recLam arities bodies idx =>
        dsimp only [remapConeDynExpr]
        rw [remapConeDynExprList_length, getElem?_remapConeDynExprList]
        by_cases hsb : (arities.length == bodies.length) = true
        · simp only [hsb, ↓reduceIte]
          cases har : arities[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some arity =>
            cases hbod : bodies[idx]? with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some fbody =>
              dsimp only [Option.map]
              rw [remapConeDynExprList_length]
              by_cases hcond : (args.length == arity) = true
              · simp only [hcond, ↓reduceIte]; dsimp only [mapConeDynStepOut]
                have ⟨hmk, hmkr⟩ := mkDynRecLams_remap_and_refs allAdts.length canonDefs.length cone arities bodies href.1
                rw [hmk, ← remapConeDynExprList_append]
                have hfbody : coneDynSimRefs allAdts.length canonDefs.length cone fbody = true :=
                  coneDynSimRefsList_getElem? href.1 hbod
                have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs hCone
                  (coneDynSimRefsList_append _ _ cone href.2 hmkr) hfbody
                rw [hsub]
                exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
              · simp [hcond, mapConeDynStepOut]
        · simp [hsb, mapConeDynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stepped σ' a1 vs e' rest =>
      dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
      rw [remapConeDynExprList_append]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneDynSimRefs, href.1, hpr σ' a1 vs e' rest harg]⟩
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .app u (remapConeDynExprList cone args)) (fun u => .app u args)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_fn hsf.1 href.1)

private theorem coneStep_primApp {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (p : Prim) (args : List DynExpr)
    (ih_args : ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 args) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.primApp p args) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at hsf
  have ⟨heq, hpr⟩ := ih_args hsf.2 href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [heq]
  cases harg : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 args with
  | allVals =>
    dsimp only [mapConeDynArgStep]
    have hdsEq := delta_step_congr_pure (remapCone_purePrimRel hCone.adt_inj)
      (coneVcAdts cone) allAdts σ σ p hsf.1 (forall2_remapConeDynExprList cone args)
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
    dsimp only [mapConeDynArgStep, mapConeDynStepOut, remapConeDynExpr]
    rw [remapConeDynExprList_append]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hpr σ' a1 vs e' rest harg⟩
  | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | stuck => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem coneStep_let_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (val body : DynExpr)
    (ih_val : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.let_ val body) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal val = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeDynStepOut]
    have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs (vs := [val]) (e := body) hCone
      (by simp [coneDynSimRefsList, href.1]) href.2
    dsimp only [remapConeDynExprList] at hsub
    rw [hsub]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hsubr⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx
      (fun u => .let_ u (remapConeDynExpr cone body))
      (fun u => .let_ u body) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_val hsf.1 href.1)

private theorem coneStep_if_ {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (cond tBr eBr : DynExpr)
    (ih_cond : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 cond) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.if_ cond tBr eBr) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal cond = true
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
    exact lift_coneDynStep_ctx
      (fun u => .if_ u (remapConeDynExpr cone tBr) (remapConeDynExpr cone eBr))
      (fun u => .if_ u tBr eBr) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.1.2, href.2]) (ih_cond hsf.1.1 href.1.1)

private theorem coneStep_seq {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (e1 e2 : DynExpr)
    (ih_e1 : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 e1) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.seq e1 e2) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal e1 = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeDynStepOut]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; exact href.2⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx (fun u => .seq u (remapConeDynExpr cone e2)) (fun u => .seq u e2)
      (fun _ => rfl) (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_e1 hsf.1 href.1)

private theorem coneStep_raise {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (x : DynExpr)
    (ih_x : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 x) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.raise x) := by
  intro hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal x = true
  · simp only [hv, ↓reduceIte]; exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx DynExpr.raise DynExpr.raise (fun _ => rfl) (fun _ h => h) (ih_x hsf href)

private theorem coneStep_refineCast {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) (lbl : PString) (val cond : DynExpr)
    (ih_val : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 val) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.refineCast lbl val cond) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hv : isDynVal val = true
  · simp only [hv, ↓reduceIte]; dsimp only [mapConeDynStepOut, remapConeDynExpr]
    have ⟨hsub, hsubr⟩ := remapConeDynExpr_dynSubstList_and_refs (vs := [val]) (e := cond) hCone
      (by simp [coneDynSimRefsList, href.1]) href.2
    dsimp only [remapConeDynExprList] at hsub
    rw [hsub]
    exact ⟨rfl, fun _ _ _ hs => by cases hs; simp [coneDynSimRefs, href.1, hsubr]⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_coneDynStep_ctx
      (fun u => .refineCast lbl u (remapConeDynExpr cone cond))
      (fun u => .refineCast lbl u cond) (fun _ => rfl)
      (fun _ h => by simp [coneDynSimRefs, h, href.2]) (ih_val hsf.1 href.1)

private theorem coneStep_refineCheck {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (σ : DynStore) (a0 : Nat) (lbl : PString) (v cond : DynExpr)
    (ih_cond : ConeDynStepSpec allAdts canonDefs defPure cone σ a0 cond) :
    ConeDynStepSpec allAdts canonDefs defPure cone σ a0 (.refineCheck lbl v cond) := by
  intro hsf href
  simp only [dynExprStoreFreeParam, coneDynSimRefs, Bool.and_eq_true] at hsf href
  dsimp only [remapConeDynExpr]
  unfold dynStepFn
  rw [isDynVal_remapConeDynExpr]
  by_cases hvv : isDynVal v = true
  · simp only [hvv, ↓reduceIte]
    rw [isDynVal_remapConeDynExpr]
    by_cases hvc : isDynVal cond = true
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
      exact lift_coneDynStep_ctx
        (fun u => .refineCheck lbl (remapConeDynExpr cone v) u)
        (fun u => .refineCheck lbl v u) (fun _ => rfl)
        (fun _ h => by simp [coneDynSimRefs, href.1, h]) (ih_cond hsf.2 href.2)
  · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

mutual
theorem dynStepFn_remapConeDynExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) :
    ∀ (e : DynExpr), ConeDynStepSpec allAdts canonDefs defPure cone σ a0 e
  | .bvar _ | .lit _ | .lam _ _ | .recLam _ _ _ | .methVal _ | .refVal _ | .arrVal _ =>
    fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => fun hsf _ => by cases hsf
  | .gvar i => coneStep_gvar hCone σ a0 i
  | .letrec ars bs b => coneStep_letrec hCone σ a0 ars bs b
  | .tuple opt es => coneStep_tuple σ a0 opt es (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 es)
  | .tupleGet x idx => coneStep_tupleGet σ a0 x idx (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .record opt fs => coneStep_record σ a0 opt fs (dynStepFieldList_remapConeDynExpr_and_refs defPure hCone σ a0 fs)
  | .recExtend b u => coneStep_recExtend σ a0 b u (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 b) (dynStepFieldList_remapConeDynExpr_and_refs defPure hCone σ a0 u)
  | .getField x k => coneStep_getField hCone σ a0 x k (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .getFieldDirect x k => coneStep_getFieldDirect σ a0 x k (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .rowLit opt fs => coneStep_rowLit σ a0 opt fs (dynStepFieldList_remapConeDynExpr_and_refs defPure hCone σ a0 fs)
  | .rowLit1 c v => coneStep_rowLit1 σ a0 c v (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 v)
  | .rowGet r c => coneStep_rowGet σ a0 r c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .rowHas r c => coneStep_rowHas σ a0 r c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .rowColCount r => coneStep_rowColCount σ a0 r (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r)
  | .rowColNameN r i => coneStep_rowColNameN σ a0 r i (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 i)
  | .tableLit opt cs rs => coneStep_tableLit σ a0 opt cs rs (dynStepRowList_remapConeDynExpr_and_refs defPure hCone σ a0 rs)
  | .tableEmpty1 c => coneStep_tableEmpty1 σ a0 c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .tableEmptyFromRow r => coneStep_tableEmptyFromRow σ a0 r (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r)
  | .tableLen t => coneStep_tableLen σ a0 t (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t)
  | .tableColCount t => coneStep_tableColCount σ a0 t (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t)
  | .tableColNameN t i => coneStep_tableColNameN σ a0 t i (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 i)
  | .tableRowN t i => coneStep_tableRowN σ a0 t i (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 i)
  | .tableCell t r c => coneStep_tableCell σ a0 t r c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .tableCellIndex t r c => coneStep_tableCellIndex σ a0 t r c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .tableRow t as_ => coneStep_tableRow σ a0 t as_ (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 as_)
  | .tableEmpty t => coneStep_tableEmpty σ a0 t (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t)
  | .tableAddRow t r => coneStep_tableAddRow σ a0 t r (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 r)
  | .tableStack t1 t2 => coneStep_tableStack σ a0 t1 t2 (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t1) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t2)
  | .tableHConcat t1 t2 => coneStep_tableHConcat σ a0 t1 t2 (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t1) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t2)
  | .tableReplaceCol t c vt => coneStep_tableReplaceCol σ a0 t c vt (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 vt)
  | .tableDrop t c => coneStep_tableDrop σ a0 t c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .tableRename t o n => coneStep_tableRename σ a0 t o n (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 o) (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 n)
  | .tableSelect t cs => coneStep_tableSelect σ a0 t cs (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 t) (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 cs)
  | .adtCtor a v opt as_ => coneStep_adtCtor σ a0 a v opt as_ (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 as_)
  | .cases_ a s bs eb => coneStep_cases_ hCone σ a0 a s bs eb (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 s)
  | .isAdt a x => coneStep_isAdt hCone σ a0 a x (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .isVariant a v x => coneStep_isVariant hCone σ a0 a v x (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .asTag g s eb => coneStep_asTag hCone σ a0 g s eb (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 s)
  | .app f as_ => coneStep_app hCone σ a0 f as_ (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 f) (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 as_)
  | .primApp p as_ => coneStep_primApp hCone σ a0 p as_ (dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 as_)
  | .let_ v b => coneStep_let_ hCone σ a0 v b (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 v)
  | .if_ c t eb => coneStep_if_ σ a0 c t eb (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)
  | .seq a b => coneStep_seq σ a0 a b (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 a)
  | .raise x => coneStep_raise σ a0 x (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x)
  | .refineCast l v c => coneStep_refineCast hCone σ a0 l v c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 v)
  | .refineCheck l v c => coneStep_refineCheck σ a0 l v c (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 c)

theorem dynStepArgList_remapConeDynExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) :
    ∀ (es : List DynExpr), ConeDynArgStepSpec allAdts canonDefs defPure cone σ a0 es
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
  | x :: xs => fun hsf href => by
    simp only [dynExprListStoreFreeParam, coneDynSimRefsList, Bool.and_eq_true] at hsf href
    dsimp only [remapConeDynExprList]
    unfold dynStepArgList
    rw [isDynVal_remapConeDynExpr]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 xs hsf.2 href.2
      rw [ih1]
      cases hrest : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 xs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vs e' rest =>
        refine ⟨rfl, fun _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneDynSimRefsList, href.1, ih2 σ' a1 vs e' rest hrest]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨ih1, ih2⟩ := dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x hsf.1 href.1
      rw [ih1]
      cases hs : dynStepFn allAdts (eraseDefs canonDefs) σ a0 x with
      | none => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩
      | some res =>
        rcases res with ⟨σ', a1, out⟩
        cases out with
        | step x' =>
          refine ⟨rfl, fun _ _ _ _ _ h => ?_⟩
          cases h
          simp [coneDynSimRefsList, ih2 σ' a1 x' hs, href.2]
        | err _ _ => exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩

theorem dynStepFieldList_remapConeDynExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) :
    ∀ (fs : List (PString × DynExpr)), ConeDynFieldStepSpec allAdts canonDefs defPure cone σ a0 fs
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | (k, x) :: xs => fun hsf href => by
    simp only [dynExprFieldsStoreFreeParam, coneDynSimRefsFields, Bool.and_eq_true] at hsf href
    dsimp only [remapConeDynExprFields]
    unfold dynStepFieldList
    rw [isDynVal_remapConeDynExpr]
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := dynStepFieldList_remapConeDynExpr_and_refs defPure hCone σ a0 xs hsf.2 href.2
      rw [ih1]
      cases hrest : dynStepFieldList allAdts (eraseDefs canonDefs) σ a0 xs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vfs fk e' rest =>
        refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneDynSimRefsFields, href.1, ih2 σ' a1 vfs fk e' rest hrest]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨ih1, ih2⟩ := dynStepFn_remapConeDynExpr_and_refs defPure hCone σ a0 x hsf.1 href.1
      rw [ih1]
      cases hs : dynStepFn allAdts (eraseDefs canonDefs) σ a0 x with
      | none => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      | some res =>
        rcases res with ⟨σ', a1, out⟩
        cases out with
        | step x' =>
          refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
          cases h
          simp [coneDynSimRefsFields, ih2 σ' a1 x' hs, href.2]
        | err _ _ => exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩

theorem dynStepRowList_remapConeDynExpr_and_refs
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (σ : DynStore) (a0 : Nat) :
    ∀ (rs : List (List DynExpr)), ConeDynRowStepSpec allAdts canonDefs defPure cone σ a0 rs
  | [] => fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
  | r :: rs => fun hsf href => by
    simp only [dynExprRowsStoreFreeParam, coneDynSimRefsRows, Bool.and_eq_true] at hsf href
    dsimp only [remapConeDynExprRows]
    unfold dynStepRowList
    have ⟨ihr1, ihr2⟩ := dynStepArgList_remapConeDynExpr_and_refs defPure hCone σ a0 r hsf.1 href.1
    rw [ihr1]
    cases hsr : dynStepArgList allAdts (eraseDefs canonDefs) σ a0 r with
    | allVals =>
      dsimp only [mapConeDynArgStep]
      have ⟨ihs1, ihs2⟩ := dynStepRowList_remapConeDynExpr_and_refs defPure hCone σ a0 rs hsf.2 href.2
      rw [ihs1]
      cases hss : dynStepRowList allAdts (eraseDefs canonDefs) σ a0 rs with
      | allVals => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
      | stepped σ' a1 vrows vs e' restCells restRows =>
        refine ⟨rfl, fun _ _ _ _ _ _ _ h => ?_⟩
        cases h
        simp [coneDynSimRefsRows, href.1, ihs2 σ' a1 vrows vs e' restCells restRows hss]
      | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
      | stuck => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
    | stepped σ' a1 vs e' restCells =>
      refine ⟨rfl, fun _ _ _ _ _ _ _ h => ?_⟩
      cases h
      simp [coneDynSimRefsRows, ihr2 σ' a1 vs e' restCells hsr, href.2]
    | errored _ _ _ _ => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
    | stuck => exact ⟨rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
end

theorem cone_pureRed_to_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {a0 aN : Nat} {e eN : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true)
    (hRed : PureRed allAdts (eraseDefs canonDefs) a0 e aN eN) :
    PureRed (coneVcAdts cone) (coneVcDynDefs cone) a0 (remapConeDynExpr cone e) aN (remapConeDynExpr cone eN) := by
  induction hRed with
  | refl alloc e0 => exact .refl alloc (remapConeDynExpr cone e0)
  | @head alloc alloc1 alloc2 e0 e1 e2 hnv hstep _ ih =>
    have hs0 := hstep []
    have hsf1 : rtDynStoreFree defPure e1 = true :=
      (rtDynStoreFree_dynStepFn_pure hDefs hsf hs0).2.1 e1 rfl
    have href1 : coneDynSimRefs allAdts.length canonDefs.length cone e1 = true :=
      (dynStepFn_remapConeDynExpr_and_refs defPure hCone [] alloc e0 hsf href).2 [] alloc1 e1 hs0
    have hnv_c : isDynVal (remapConeDynExpr cone e0) = false := by
      rw [isDynVal_remapConeDynExpr]; exact hnv
    refine .head hnv_c (fun σ => ?_) (ih hsf1 href1)
    have hcomm := (dynStepFn_remapConeDynExpr_and_refs defPure hCone σ alloc e0 hsf href).1
    rw [hcomm, hstep σ]
    rfl

private theorem cone_pureRed_of_cone_aux
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {a0 aN : Nat} {ec vc : DynExpr}
    (hRed : PureRed (coneVcAdts cone) (coneVcDynDefs cone) a0 ec aN vc) :
    ∀ {e : DynExpr},
      ec = remapConeDynExpr cone e →
      rtDynStoreFree defPure e = true →
      coneDynSimRefs allAdts.length canonDefs.length cone e = true →
      ∃ v, vc = remapConeDynExpr cone v ∧ PureRed allAdts (eraseDefs canonDefs) a0 e aN v := by
  induction hRed with
  | refl alloc _ =>
    intro e hec _ _
    exact ⟨e, hec, .refl alloc e⟩
  | @head alloc alloc1 alloc2 ec0 ec1 ec2 hnv_c hstep_c _ ih =>
    intro e hec hsf href
    subst hec
    have hnv : isDynVal e = false := by
      rw [← isDynVal_remapConeDynExpr cone e]; exact hnv_c
    have hs_c0 := hstep_c []
    have ⟨hcomm0, hpr0⟩ := dynStepFn_remapConeDynExpr_and_refs defPure hCone [] alloc e hsf href
    rw [hcomm0] at hs_c0
    cases hs0 : dynStepFn allAdts (eraseDefs canonDefs) [] alloc e with
    | none => rw [hs0] at hs_c0; cases hs_c0
    | some res =>
      rcases res with ⟨σ1, a1, out⟩
      rw [hs0] at hs_c0
      cases out with
      | err _ _ => cases hs_c0
      | step e1 =>
        dsimp only [mapConeDynStepOut] at hs_c0
        simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs_c0
        rcases hs_c0 with ⟨rfl, rfl, hec1⟩
        have ⟨_, houtSf, hallStep⟩ := rtDynStoreFree_dynStepFn_pure hDefs hsf hs0
        have hsf1 : rtDynStoreFree defPure e1 = true := houtSf e1 rfl
        have href1 : coneDynSimRefs allAdts.length canonDefs.length cone e1 = true :=
          hpr0 [] _ e1 hs0
        obtain ⟨v, hvc, hRedRest⟩ := ih hec1.symm hsf1 href1
        exact ⟨v, hvc, .head hnv hallStep hRedRest⟩

theorem cone_pureRed_of_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {a0 aN : Nat} {e vc : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true)
    (hRed : PureRed (coneVcAdts cone) (coneVcDynDefs cone) a0 (remapConeDynExpr cone e) aN vc) :
    ∃ v, vc = remapConeDynExpr cone v ∧ PureRed allAdts (eraseDefs canonDefs) a0 e aN v :=
  cone_pureRed_of_cone_aux hCone hDefs hRed rfl hsf href

theorem cone_pureRed_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {a0 aN : Nat} {e vc : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true) :
    PureRed (coneVcAdts cone) (coneVcDynDefs cone) a0 (remapConeDynExpr cone e) aN vc ↔
      ∃ v, vc = remapConeDynExpr cone v ∧ PureRed allAdts (eraseDefs canonDefs) a0 e aN v := by
  constructor
  · exact cone_pureRed_of_cone hCone hDefs hsf href
  · rintro ⟨v, rfl, hRed⟩
    exact cone_pureRed_to_cone hCone hDefs hsf href hRed

theorem cone_evalPureTrue_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {e : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureTrue (coneVcAdts cone) (coneVcDynDefs cone) (remapConeDynExpr cone e) ↔
      EvalPureTrue allAdts (eraseDefs canonDefs) e := by
  constructor
  · intro h a0
    obtain ⟨a1, hRed_c⟩ := h a0
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hv : v = .lit (.bool true) :=
      remapConeDynExpr_inj hCone.adt_inj hCone.def_inj v (.lit (.bool true)) hvEq.symm
    subst hv
    exact ⟨a1, hRed⟩
  · intro h a0
    obtain ⟨a1, hRed⟩ := h a0
    exact ⟨a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

theorem cone_evalPureFalse_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {e : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureFalse (coneVcAdts cone) (coneVcDynDefs cone) (remapConeDynExpr cone e) ↔
      EvalPureFalse allAdts (eraseDefs canonDefs) e := by
  constructor
  · intro h a0
    obtain ⟨a1, hRed_c⟩ := h a0
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hv : v = .lit (.bool false) :=
      remapConeDynExpr_inj hCone.adt_inj hCone.def_inj v (.lit (.bool false)) hvEq.symm
    subst hv
    exact ⟨a1, hRed⟩
  · intro h a0
    obtain ⟨a1, hRed⟩ := h a0
    exact ⟨a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

theorem cone_evalPureEq_iff
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    {e w : DynExpr}
    (hsf : rtDynStoreFree defPure e = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone e = true) :
    EvalPureEq (coneVcAdts cone) (coneVcDynDefs cone) (remapConeDynExpr cone e) (remapConeDynExpr cone w) ↔
      EvalPureEq allAdts (eraseDefs canonDefs) e w := by
  unfold EvalPureEq
  rw [isDynVal_remapConeDynExpr]
  constructor
  · rintro ⟨hw, a0, a1, hRed_c⟩
    obtain ⟨v, hvEq, hRed⟩ := cone_pureRed_of_cone hCone hDefs hsf href hRed_c
    have hvw : v = w := remapConeDynExpr_inj hCone.adt_inj hCone.def_inj v w hvEq.symm
    subst hvw
    exact ⟨hw, a0, a1, hRed⟩
  · rintro ⟨hw, a0, a1, hRed⟩
    exact ⟨hw, a0, a1, cone_pureRed_to_cone hCone hDefs hsf href hRed⟩

mutual
def noDynCodeRefs : DynExpr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => true
  | .gvar _ | .cases_ _ _ _ _ => false
  | .lam _ body | .methVal body => noDynCodeRefs body
  | .recLam _ bodies _ => noDynCodeRefsList bodies
  | .letrec _ bodies body => noDynCodeRefsList bodies && noDynCodeRefs body
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .raise x => noDynCodeRefs x
  | .tuple _ es | .rawArrayLit es | .adtCtor _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    noDynCodeRefsList es
  | .record _ fs | .rowLit _ fs => noDynCodeRefsFields fs
  | .recExtend base updates => noDynCodeRefs base && noDynCodeRefsFields updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .let_ a b | .seq a b | .tryCatch a b
  | .refineCast _ a b | .refineCheck _ a b => noDynCodeRefs a && noDynCodeRefs b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => noDynCodeRefs a && noDynCodeRefs b && noDynCodeRefs c
  | .tableLit _ _ rows => noDynCodeRefsRows rows
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    noDynCodeRefs tbl && noDynCodeRefsList args

def noDynCodeRefsList : List DynExpr → Bool
  | [] => true
  | x :: xs => noDynCodeRefs x && noDynCodeRefsList xs

def noDynCodeRefsFields : List (PString × DynExpr) → Bool
  | [] => true
  | (_, x) :: xs => noDynCodeRefs x && noDynCodeRefsFields xs

def noDynCodeRefsRows : List (List DynExpr) → Bool
  | [] => true
  | r :: rs => noDynCodeRefsList r && noDynCodeRefsRows rs
end

mutual
theorem noDynCodeRefs_implies_coneDynSimRefs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (e : DynExpr), noDynCodeRefs e = true → coneDynSimRefs nA nD cone e = true
  | .bvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit, _ => rfl
  | .gvar _, h | .cases_ _ _ _ _, h => by cases h
  | .lam _ b, h | .methVal b, h => noDynCodeRefs_implies_coneDynSimRefs nA nD cone b h
  | .recLam _ bodies _, h => noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone bodies h
  | .letrec _ bodies body, h => by
    simp only [noDynCodeRefs, Bool.and_eq_true] at h
    simp [coneDynSimRefs, noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone bodies h.1,
      noDynCodeRefs_implies_coneDynSimRefs nA nD cone body h.2]
  | .tupleGet x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x, h | .tableEmptyFromRow x, h
  | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .allocRef x, h | .deref x, h | .rawArrayLen x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .raise x, h =>
    noDynCodeRefs_implies_coneDynSimRefs nA nD cone x h
  | .tuple _ es, h | .rawArrayLit es, h | .adtCtor _ _ _ es, h | .primApp _ es, h | .eqStep _ _ _ es, h =>
    noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone es h
  | .record _ fs, h | .rowLit _ fs, h =>
    noDynCodeRefsFields_implies_coneDynSimRefsFields nA nD cone fs h
  | .recExtend base updates, h => by
    simp only [noDynCodeRefs, Bool.and_eq_true] at h
    simp [coneDynSimRefs, noDynCodeRefs_implies_coneDynSimRefs nA nD cone base h.1,
      noDynCodeRefsFields_implies_coneDynSimRefsFields nA nD cone updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .setRef a b, h | .rawArrayOf a b, h | .rawArrayGet a b, h
  | .asTag _ a b, h | .let_ a b, h | .seq a b, h | .tryCatch a b, h
  | .refineCast _ a b, h | .refineCheck _ a b, h => by
    simp only [noDynCodeRefs, Bool.and_eq_true] at h
    simp [coneDynSimRefs, noDynCodeRefs_implies_coneDynSimRefs nA nD cone a h.1,
      noDynCodeRefs_implies_coneDynSimRefs nA nD cone b h.2]
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [noDynCodeRefs, Bool.and_eq_true] at h
    simp [coneDynSimRefs, noDynCodeRefs_implies_coneDynSimRefs nA nD cone a h.1.1,
      noDynCodeRefs_implies_coneDynSimRefs nA nD cone b h.1.2,
      noDynCodeRefs_implies_coneDynSimRefs nA nD cone c h.2]
  | .tableLit _ _ rows, h => noDynCodeRefsRows_implies_coneDynSimRefsRows nA nD cone rows h
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [noDynCodeRefs, Bool.and_eq_true] at h
    simp [coneDynSimRefs, noDynCodeRefs_implies_coneDynSimRefs nA nD cone tbl h.1,
      noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone args h.2]

theorem noDynCodeRefsList_implies_coneDynSimRefsList (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List DynExpr), noDynCodeRefsList es = true → coneDynSimRefsList nA nD cone es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noDynCodeRefsList, Bool.and_eq_true] at h
    simp [coneDynSimRefsList, noDynCodeRefs_implies_coneDynSimRefs nA nD cone x h.1,
      noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone xs h.2]

theorem noDynCodeRefsFields_implies_coneDynSimRefsFields (nA nD : Nat) (cone : ReachableCone) :
    ∀ (fs : List (PString × DynExpr)), noDynCodeRefsFields fs = true → coneDynSimRefsFields nA nD cone fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [noDynCodeRefsFields, Bool.and_eq_true] at h
    simp [coneDynSimRefsFields, noDynCodeRefs_implies_coneDynSimRefs nA nD cone x h.1,
      noDynCodeRefsFields_implies_coneDynSimRefsFields nA nD cone xs h.2]

theorem noDynCodeRefsRows_implies_coneDynSimRefsRows (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs : List (List DynExpr)), noDynCodeRefsRows rs = true → coneDynSimRefsRows nA nD cone rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [noDynCodeRefsRows, Bool.and_eq_true] at h
    simp [coneDynSimRefsRows, noDynCodeRefsList_implies_coneDynSimRefsList nA nD cone r h.1,
      noDynCodeRefsRows_implies_coneDynSimRefsRows nA nD cone rs h.2]
end

def resolveFullValPredArgs
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : List ValPredArg → Option (List DynExpr)
  | [] => some []
  | .localBvar idx :: rest =>
    match binders[idx]?, vs[idx]? with
    | some ent, some v =>
      if !isPureVcBinder ent then none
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
    (canonDefs : DynDefs)
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : ValPredSpec → DynExpr → Prop
  | .num, v => ValNum v
  | .str, v => ValStr v
  | .bool, v => ValBool v
  | .nothing, v => ValNothing v
  | .anyVal, v => isDynVal v = true
  | .adtOther _ _ _, v => isDynVal v = true
  | .recordSeedOnly _, v => isDynVal v = true
  | .list adtId _ elemPred, v =>
    ValList adtId (FullValPredHolds allAdts canonDefs binders vs elemPred) v
  | .record [], v => isDynVal v = true
  | .record (f :: fs), r =>
    isDynVal r = true ∧
    FullValPredRecordFieldsHold allAdts canonDefs binders vs (f :: fs) r
  | .refine base predIdx? _ valArgs, x =>
    match predIdx? with
    | none => FullValPredHolds allAdts canonDefs binders vs base x
    | some predDefIdx =>
      if !isPureValPredSpec base then
        FullValPredHolds allAdts canonDefs binders vs base x
      else
        FullValPredHolds allAdts canonDefs binders vs base x ∧
        (AnyDynStoreFreeDef canonDefs predDefIdx →
         (∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → AnyDynStoreFreeDef canonDefs defIdx) →
         match resolveFullValPredArgs binders vs valArgs with
         | none => True
         | some argExprs =>
           EvalPureTrue allAdts canonDefs (.app (.gvar predDefIdx) (argExprs ++ [x])))

def FullValPredRecordFieldsHold
    (allAdts : Adts)
    (canonDefs : DynDefs)
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : List (PString × ValPredSpec) → DynExpr → Prop
  | [], _ => True
  | [(fnm, fp)], r =>
    HasDirectField fnm (FullValPredHolds allAdts canonDefs binders vs fp) r
  | (fnm, fp) :: f2 :: rest, r =>
    HasDirectField fnm (FullValPredHolds allAdts canonDefs binders vs fp) r ∧
    FullValPredRecordFieldsHold allAdts canonDefs binders vs (f2 :: rest) r
end

theorem FullValPredHolds_isDynVal
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr} :
    ∀ (spec : ValPredSpec) {v : DynExpr},
      FullValPredHolds allAdts canonDefs binders vs spec v →
      isDynVal v = true
  | .num, _, h => by cases h; rfl
  | .str, _, h => by cases h; rfl
  | .bool, _, h => by cases h; rfl
  | .nothing, _, h => by cases h; rfl
  | .anyVal, _, h => h
  | .adtOther _ _ _, _, h => h
  | .recordSeedOnly _, _, h => h
  | .list _ _ ep, _, h => by
    dsimp only [FullValPredHolds] at h
    induction h with
    | empty _ => rfl
    | @link _ hd tl hhd _ iht =>
      simp [isDynVal, isDynValList, FullValPredHolds_isDynVal ep hhd, iht]
  | .record [], _, h => h
  | .record (_ :: _), _, h => h.1
  | .refine base none _ _, _, h => FullValPredHolds_isDynVal base h
  | .refine base (some _) _ _, _, h => by
    dsimp only [FullValPredHolds] at h
    split at h
    · exact FullValPredHolds_isDynVal base h
    · exact FullValPredHolds_isDynVal base h.1

theorem FullValPredHolds.isDynVal
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr}
    {spec : ValPredSpec} {v : DynExpr}
    (h : FullValPredHolds allAdts canonDefs binders vs spec v) :
    StaticPyret.isDynVal v = true :=
  FullValPredHolds_isDynVal spec h

theorem FullValPredHolds_pure_wf
    {allAdts : Adts} {canonDefs : DynDefs}
    {binders : List VcBinderEntry} {vs : List DynExpr} :
    ∀ (spec : ValPredSpec) {v : DynExpr},
      isPureValPredSpec spec = true →
      FullValPredHolds allAdts canonDefs binders vs spec v →
      isDynVal v = true ∧
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧
      noDynCodeRefs v = true ∧
      (∀ (Δ : Adts) (ρ : Nat → Nat), dynRename Δ ρ v = v)
  | .num, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | .str, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | .bool, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | .nothing, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | .anyVal, _, hp, _ | .adtOther _ _ _, _, hp, _
  | .record _, _, hp, _ | .recordSeedOnly _, _, hp, _ => by cases hp
  | .list _ _ ep, _, hp, h => by
    dsimp only [isPureValPredSpec] at hp
    dsimp only [FullValPredHolds] at h
    induction h with
    | empty aid =>
      exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
    | @link aid hd tl hhd _ iht =>
      obtain ⟨hVal1, hSf1, hNr1, hRen1⟩ := FullValPredHolds_pure_wf ep hp hhd
      obtain ⟨hVal2, hSf2, hNr2, hRen2⟩ := iht
      refine ⟨by simp [isDynVal, isDynValList, hVal1, hVal2],
        fun d => by simp [rtDynStoreFree, dynExprStoreFreeParam, dynExprListStoreFreeParam, hSf1 d, hSf2 d],
        by simp [noDynCodeRefs, noDynCodeRefsList, hNr1, hNr2],
        fun Δ ρ => by simp [dynRename, dynRenameExprs, hRen1 Δ ρ, hRen2 Δ ρ]⟩
  | .refine base none _ _, _, hp, h =>
    FullValPredHolds_pure_wf base hp h
  | .refine base (some _) _ _, _, hp, h => by
    dsimp only [isPureValPredSpec] at hp
    dsimp only [FullValPredHolds] at h
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    exact FullValPredHolds_pure_wf base hp h.1

def FullBinderAt
    (allAdts : Adts) (canonDefs : DynDefs)
    (allBinders : List VcBinderEntry) (allVs : List DynExpr)
    (ent : VcBinderEntry) (v : DynExpr) : Prop :=
  if ent.isPolyOrRef then
    isDynVal v = true
  else
    let pProp := FullValPredHolds allAdts canonDefs allBinders allVs ent.predSpec v
    match ent.letRhs? with
    | some rhs => pProp ∧ EvalPureEq allAdts canonDefs (dynSubstList allAdts allVs (eraseExpr rhs)) v
    | none => pProp

def FullBindersHold
    (allAdts : Adts) (canonDefs : DynDefs)
    (allBinders : List VcBinderEntry) (allVs : List DynExpr) :
    List VcBinderEntry → List DynExpr → Prop
  | [], [] => True
  | ent :: bRest, v :: vRest =>
    FullBinderAt allAdts canonDefs allBinders allVs ent v ∧
    FullBindersHold allAdts canonDefs allBinders allVs bRest vRest
  | _, _ => False

def FullPathFactAt
    (allAdts : Adts) (canonDefs : DynDefs) (allVs : List DynExpr)
    (pf : VcPathFact) (aid : Nat) : Prop :=
  match pf with
  | .ifCond true c => EvalPureTrue allAdts canonDefs (dynSubstList allAdts allVs (eraseExpr c))
  | .ifCond false c => EvalPureFalse allAdts canonDefs (dynSubstList allAdts allVs (eraseExpr c))
  | .casesMatch s adtId vi _ fIdxs =>
    let sDyn := eraseExpr s
    let scrut := dynSubstList allAdts allVs sDyn
    let fieldVals := fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)
    let ctor := DynExpr.adtCtor adtId vi (some aid) fieldVals
    match sDyn with
    | .bvar bIdx =>
      if bIdx < allVs.length then
        scrut = ctor
      else
        ∃ a0 a1 : Nat, PureRed allAdts canonDefs a0 scrut a1 ctor
    | _ =>
      ∃ a0 a1 : Nat, PureRed allAdts canonDefs a0 scrut a1 ctor

def FullPathFactsHold
    (allAdts : Adts) (canonDefs : DynDefs) (allVs : List DynExpr) :
    List VcPathFact → Prop
  | [] => True
  | .ifCond pol c :: rest =>
    FullPathFactAt allAdts canonDefs allVs (.ifCond pol c) 0 ∧
    FullPathFactsHold allAdts canonDefs allVs rest
  | .casesMatch s adtId vi ts fIdxs :: rest =>
    (∃ aid : Nat, FullPathFactAt allAdts canonDefs allVs (.casesMatch s adtId vi ts fIdxs) aid) ∧
    FullPathFactsHold allAdts canonDefs allVs rest

theorem FullBindersHold_pure_slot
    {allAdts : Adts} {canonDefs : DynDefs}
    {allB : List VcBinderEntry} {allV : List DynExpr} :
    ∀ {bs : List VcBinderEntry} {vs : List DynExpr},
      FullBindersHold allAdts canonDefs allB allV bs vs →
      ∀ (idx : Nat) ent v,
        bs[idx]? = some ent →
        vs[idx]? = some v →
        isPureVcBinder ent = true →
        isDynVal v = true ∧
        (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧
        noDynCodeRefs v = true ∧
        (∀ (Δ : Adts) (ρ : Nat → Nat), dynRename Δ ρ v = v)
  | [], [], _, idx, _, _, hb, _, _ => by simp at hb
  | [], _ :: _, h, _, _, _, _, _, _ => False.elim h
  | _ :: _, [], h, _, _, _, _, _, _ => False.elim h
  | ent0 :: bRest, v0 :: vRest, ⟨hHead, hTail⟩, idx, ent, v, hb, hv, hpure => by
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv
      subst hb; subst hv
      unfold isPureVcBinder at hpure
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpure
      unfold FullBinderAt at hHead
      simp only [hpure.1, Bool.false_eq_true, ↓reduceIte] at hHead
      cases hRhs : ent0.letRhs? with
      | none =>
        rw [hRhs] at hHead
        exact FullValPredHolds_pure_wf ent0.predSpec hpure.2 hHead
      | some rhs =>
        rw [hRhs] at hHead
        exact FullValPredHolds_pure_wf ent0.predSpec hpure.2 hHead.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb hv
      exact FullBindersHold_pure_slot hTail j ent v hb hv hpure

private theorem dynExprListStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List DynExpr}
    (hx : dynExprListStoreFreeParam allowLocVals defPure xs = true)
    (hy : dynExprListStoreFreeParam allowLocVals defPure ys = true) :
    dynExprListStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih =>
    simp only [dynExprListStoreFreeParam, List.cons_append, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

private theorem resolveValPredArgs_cone_inv
    {allAdts : Adts} {canonDefs : Defs} (defPure : Nat → Bool) {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (binders : List VcBinderEntry) {vs : List DynExpr}
    (hPureSlot : ∀ (idx : Nat) ent v, binders[idx]? = some ent → vs[idx]? = some v → isPureVcBinder ent = true →
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true) :
    let vcDefPure := dynStoreFreeDefPred (coneVcDynDefs cone)
    let dComb := fun j => defPure j || vcDefPure (coneRemapDef cone j)
    ∀ (valArgs : List ValPredArg) {coneArgs : List DynExpr},
      resolveValPredArgs cone vcDefPure binders (vs.map (remapConeDynExpr cone)) valArgs = some coneArgs →
      ∃ fullArgs,
        resolveFullValPredArgs binders vs valArgs = some fullArgs ∧
        coneArgs = remapConeDynExprList cone fullArgs ∧
        dynExprListStoreFreeParam true dComb fullArgs = true ∧
        coneDynSimRefsList allAdts.length canonDefs.length cone fullArgs = true ∧
        (∀ defIdx, ValPredArg.globalDef defIdx ∈ valArgs → AnyDynStoreFreeDef (eraseDefs canonDefs) defIdx) := by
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
          by_cases hnp : (!isPureVcBinder ent) = true
          · simp [hnp] at h
          · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h
            have hpure : isPureVcBinder ent = true := by
              revert hnp; cases isPureVcBinder ent <;> simp
            cases htail : resolveValPredArgs cone vcDefPure binders (vs.map (remapConeDynExpr cone)) rest with
            | none => rw [htail] at h; cases h
            | some cTail =>
              rw [htail] at h
              rcases Option.some.inj h with rfl
              obtain ⟨fTail, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ := ih htail
              obtain ⟨hvSfAll, hvNoRefs⟩ := hPureSlot idx ent v hb hv hpure
              have hvRef : coneDynSimRefs allAdts.length canonDefs.length cone v = true :=
                noDynCodeRefs_implies_coneDynSimRefs _ _ cone v hvNoRefs
              refine ⟨v :: fTail, ?_, ?_, ?_, ?_, ?_⟩
              · simp [resolveFullValPredArgs, hb, hv, hpure, hfRes]
              · simp [remapConeDynExprList, hcEq]
              · simp [dynExprListStoreFreeParam, hvSfAll dComb, hfSf]
              · simp [coneDynSimRefsList, hvRef, hfRef]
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
        cases htail : resolveValPredArgs cone vcDefPure binders (vs.map (remapConeDynExpr cone)) rest with
        | none => rw [htail] at h; cases h
        | some cTail =>
          rw [htail] at h
          rcases Option.some.inj h with rfl
          obtain ⟨fTail, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ := ih htail
          have hPull : DynDefsStoreFreeOn (eraseDefs canonDefs) (fun j => vcDefPure (coneRemapDef cone j)) :=
            vcDefPure_pullback_dynDefsStoreFreeOn hCone
          refine ⟨.gvar defIdx :: fTail, ?_, ?_, ?_, ?_, ?_⟩
          · simp [resolveFullValPredArgs, hfRes]
          · simp [remapConeDynExprList, remapConeDynExpr, hcEq]
          · simp [dynExprListStoreFreeParam, dynExprStoreFreeParam, dComb, hbad.2, hfSf]
          · simp [coneDynSimRefsList, coneDynSimRefs, hbad.1, hfRef]
          · intro dIdx hm
            rcases List.mem_cons.mp hm with heq | hmem
            · cases heq
              exact ⟨fun j => vcDefPure (coneRemapDef cone j), hPull, hbad.2⟩
            · exact hfGlob dIdx hmem

mutual
theorem fullValPred_to_coneValPred
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    (binders : List VcBinderEntry) {vs : List DynExpr}
    (hPureSlot : ∀ (idx : Nat) ent v, binders[idx]? = some ent → vs[idx]? = some v → isPureVcBinder ent = true →
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true) :
    ∀ (spec : ValPredSpec) {v : DynExpr},
      FullValPredHolds allAdts (eraseDefs canonDefs) binders vs spec v →
      denoteValPred (coneVcAdts cone) (coneVcDynDefs cone) (dynStoreFreeDefPred (coneVcDynDefs cone))
        cone binders (vs.map (remapConeDynExpr cone))
        spec (remapConeDynExpr cone v)
  | .num, _, h => by cases h with | mk n => exact .mk n
  | .str, _, h => by cases h with | mk s => exact .mk s
  | .bool, _, h => by cases h with | mk b => exact .mk b
  | .nothing, _, h => by cases h; exact .mk
  | .anyVal, v, h => by dsimp only [denoteValPred]; rw [isDynVal_remapConeDynExpr]; exact h
  | .adtOther _ _ _, v, h => by dsimp only [denoteValPred]; rw [isDynVal_remapConeDynExpr]; exact h
  | .recordSeedOnly _, v, h => by dsimp only [denoteValPred]; rw [isDynVal_remapConeDynExpr]; exact h
  | .list _ _ elemPred, _, h => by
    dsimp only [FullValPredHolds] at h
    dsimp only [denoteValPred]
    induction h with
    | empty aid => exact .empty aid
    | @link aid hd tl hhd _ iht =>
      exact .link aid (fullValPred_to_coneValPred hCone hDefs binders hPureSlot elemPred hhd) iht
  | .record [], v, h => by
    dsimp only [denoteValPred]; rw [isDynVal_remapConeDynExpr]; exact h
  | .record (f :: fs), _, h => by
    rcases h with ⟨hrVal, hFields⟩
    dsimp only [denoteValPred]
    rw [isDynVal_remapConeDynExpr]
    exact ⟨hrVal, fullValPredRecordFields_to_cone hCone hDefs binders hPureSlot (f :: fs) hFields⟩
  | .refine base none _ _, _, h =>
    fullValPred_to_coneValPred hCone hDefs binders hPureSlot base h
  | .refine base (some predDefIdx) _ valArgs, x, h => by
    dsimp only [denoteValPred]
    by_cases hbad : (!isPureValPredSpec base || !coneHasDef cone predDefIdx ||
        !(dynStoreFreeDefPred (coneVcDynDefs cone)) (coneRemapDef cone predDefIdx)) = true
    · simp only [hbad, ↓reduceIte]
      dsimp only [FullValPredHolds] at h
      split at h
      · exact fullValPred_to_coneValPred hCone hDefs binders hPureSlot base h
      · exact fullValPred_to_coneValPred hCone hDefs binders hPureSlot base h.1
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_false_iff, Bool.not_eq_true, Bool.not_eq_false'] at hbad
      rcases hbad with ⟨⟨hPureBase, hInCone⟩, hVcPure⟩
      dsimp only [FullValPredHolds] at h
      simp only [hPureBase, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases h with ⟨hBase, hRefn⟩
      have hBaseCone := fullValPred_to_coneValPred hCone hDefs binders hPureSlot base hBase
      cases hres : resolveValPredArgs cone (dynStoreFreeDefPred (coneVcDynDefs cone)) binders
          (vs.map (remapConeDynExpr cone)) valArgs with
      | none => exact hBaseCone
      | some coneArgs =>
        dsimp only
        refine ⟨hBaseCone, ?_⟩
        let vcDefPure := dynStoreFreeDefPred (coneVcDynDefs cone)
        let dComb := fun j => defPure j || vcDefPure (coneRemapDef cone j)
        have hPull : DynDefsStoreFreeOn (eraseDefs canonDefs) (fun j => vcDefPure (coneRemapDef cone j)) :=
          vcDefPure_pullback_dynDefsStoreFreeOn hCone
        have hDefsComb : DynDefsStoreFreeOn (eraseDefs canonDefs) dComb := DynDefsStoreFreeOn_or hDefs hPull
        have hPredPure : AnyDynStoreFreeDef (eraseDefs canonDefs) predDefIdx :=
          ⟨fun j => vcDefPure (coneRemapDef cone j), hPull, hVcPure⟩
        obtain ⟨fullArgs, hfRes, hcEq, hfSf, hfRef, hfGlob⟩ :=
          resolveValPredArgs_cone_inv defPure hCone binders hPureSlot valArgs hres
        have hEvalFull := hRefn hPredPure hfGlob
        rw [hfRes] at hEvalFull
        dsimp only at hEvalFull
        obtain ⟨_, hxSfAll, hxNoRefs, _⟩ := FullValPredHolds_pure_wf base hPureBase hBase
        have hxRef : coneDynSimRefs allAdts.length canonDefs.length cone x = true :=
          noDynCodeRefs_implies_coneDynSimRefs _ _ cone x hxNoRefs
        have hAppEq : DynExpr.app (.gvar (coneRemapDef cone predDefIdx))
            (coneArgs ++ [remapConeDynExpr cone x]) =
            remapConeDynExpr cone (.app (.gvar predDefIdx) (fullArgs ++ [x])) := by
          rw [hcEq]
          dsimp only [remapConeDynExpr]
          rw [remapConeDynExprList_append]
          rfl
        rw [hAppEq]
        have hAppSf : rtDynStoreFree dComb (.app (.gvar predDefIdx) (fullArgs ++ [x])) = true := by
          unfold rtDynStoreFree
          dsimp only [dynExprStoreFreeParam]
          rw [Bool.and_eq_true]
          exact ⟨by dsimp only [dComb]; rw [Bool.or_eq_true]; exact Or.inr hVcPure,
            dynExprListStoreFreeParam_append hfSf (by simp [dynExprListStoreFreeParam, hxSfAll dComb])⟩
        have hAppRef : coneDynSimRefs allAdts.length canonDefs.length cone
            (.app (.gvar predDefIdx) (fullArgs ++ [x])) = true := by
          dsimp only [coneDynSimRefs]
          rw [Bool.and_eq_true]
          exact ⟨by simp [hInCone],
            coneDynSimRefsList_append _ _ cone hfRef (by simp [coneDynSimRefsList, hxRef])⟩
        exact (cone_evalPureTrue_iff hCone hDefsComb hAppSf hAppRef).mpr hEvalFull

theorem fullValPredRecordFields_to_cone
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    (binders : List VcBinderEntry) {vs : List DynExpr}
    (hPureSlot : ∀ (idx : Nat) ent v, binders[idx]? = some ent → vs[idx]? = some v → isPureVcBinder ent = true →
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true) :
    ∀ (fs : List (PString × ValPredSpec)) {r : DynExpr},
      FullValPredRecordFieldsHold allAdts (eraseDefs canonDefs) binders vs fs r →
      denoteValPredRecordFields (coneVcAdts cone) (coneVcDynDefs cone) (dynStoreFreeDefPred (coneVcDynDefs cone))
        cone binders (vs.map (remapConeDynExpr cone))
        fs (remapConeDynExpr cone r)
  | [], _, _ => trivial
  | [(fnm, fp)], _, h => by
    dsimp only [FullValPredRecordFieldsHold] at h
    dsimp only [denoteValPredRecordFields]
    rcases h with ⟨hrVal, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
    have ⟨hlkEq, _⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone fnm vfs
    refine ⟨by rw [isDynVal_remapConeDynExpr]; exact hrVal, aid, remapConeDynExprFields cone vfs,
      remapConeDynExpr cone fv, rfl, by rw [isDynValFields_remapConeDynExprFields]; exact hvfs,
      by rw [hlkEq, hlk]; rfl, ?_,
      fullValPred_to_coneValPred hCone hDefs binders hPureSlot fp hfp⟩
    cases fv with
    | methVal _ => cases hnm
    | _ => rfl
  | (fnm, fp) :: f2 :: rest, _, h => by
    rcases h with ⟨hHead, hTail⟩
    refine ⟨?_, fullValPredRecordFields_to_cone hCone hDefs binders hPureSlot (f2 :: rest) hTail⟩
    rcases hHead with ⟨hrVal, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
    have ⟨hlkEq, _⟩ := lookupDynFieldExpr_remap_and_refs allAdts.length canonDefs.length cone fnm vfs
    refine ⟨by rw [isDynVal_remapConeDynExpr]; exact hrVal, aid, remapConeDynExprFields cone vfs,
      remapConeDynExpr cone fv, rfl, by rw [isDynValFields_remapConeDynExprFields]; exact hvfs,
      by rw [hlkEq, hlk]; rfl, ?_,
      fullValPred_to_coneValPred hCone hDefs binders hPureSlot fp hfp⟩
    cases fv with
    | methVal _ => cases hnm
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
  refine ⟨hPSub condExpr (hBSub condExpr ?_), fun hvp => hPSub valExpr (hBSub valExpr ?_),
    fun ent hent hnp rhs hrhs => hPSub rhs (hBMem ent hent hnp rhs hrhs), hPIf, hPCases⟩
  · cases isValPure <;> simp [se0]
  · simp [se0, hvp]

end StaticPyretVerify
