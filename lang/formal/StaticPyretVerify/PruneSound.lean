import StaticPyretVerify.ConeSim

namespace StaticPyretVerify

open StaticPyret

theorem dynSubstEnv_cons_succ (w : DynExpr) (vs : List DynExpr) (j : Nat) :
    dynSubstEnv (w :: vs) (j + 1) = dynSubstEnv vs j := by
  unfold dynSubstEnv
  by_cases hj : j < vs.length
  · have hj1 : j + 1 < (w :: vs).length := by simp; omega
    simp only [hj, hj1, ↓reduceDIte, List.getElem_cons_succ]
  · have hj1 : ¬ (j + 1 < (w :: vs).length) := by simp; omega
    have hsub : (j + 1) - (w :: vs).length = j - vs.length := by simp
    simp only [hj, hj1, ↓reduceDIte, hsub]

theorem liftRen_zero (ρ : Nat → Nat) : liftRen 0 ρ = ρ := by
  funext i
  simp [liftRen]

theorem liftRen_add (k cutoff : Nat) (ρ : Nat → Nat) :
    liftRen k (liftRen cutoff ρ) = liftRen (cutoff + k) ρ := by
  funext i
  unfold liftRen
  by_cases hik : i < k
  · have hick : i < cutoff + k := by omega
    simp [hik, hick]
  · by_cases hic : i - k < cutoff
    · have hick : i < cutoff + k := by omega
      have hadd : k + (i - k) = i := by omega
      simp [hik, hic, hick, hadd]
    · have hick : ¬ (i < cutoff + k) := by omega
      have hsub : i - k - cutoff = i - (cutoff + k) := by omega
      simp only [hik, hic, hick, ↓reduceIte, hsub]
      omega

private theorem mem_of_list_contains_nat {x : Nat} :
    ∀ {xs : List Nat}, xs.contains x = true → x ∈ xs
  | [], h => by cases h
  | y :: ys, h => by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_list_contains_nat hrest)

mutual
theorem mem_collectDynFreeBvars_acc (Δ : Adts) {x : Nat} :
    ∀ (e : DynExpr) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvars Δ cutoff e acc
  | .bvar i => fun cutoff acc hx => by
    unfold collectDynFreeBvars
    by_cases hge : i ≥ cutoff
    · simp only [hge, ↓reduceIte]
      by_cases hc : acc.contains (i - cutoff) = true
      · simp only [hc, ↓reduceIte]; exact hx
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ hx
    · simp only [hge, ↓reduceIte]; exact hx
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => fun _ _ hx => hx
  | .lam ar body => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ body (cutoff + ar) acc hx
  | .recLam ars bodies _ => fun cutoff acc hx =>
    mem_collectDynFreeBvarsBodies_acc Δ bodies cutoff ars ars.length acc hx
  | .letrec ars bodies body => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ body (cutoff + ars.length) _
      (mem_collectDynFreeBvarsBodies_acc Δ bodies cutoff ars ars.length acc hx)
  | .methVal fnBody => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ fnBody (cutoff + 1) acc hx
  | .tupleGet u _ | .getField u _ | .getFieldDirect u _
  | .rowColCount u | .tableEmpty1 u | .tableEmptyFromRow u | .tableLen u | .tableColCount u | .tableEmpty u
  | .allocRef u | .deref u | .rawArrayLen u | .isAdt _ u | .isVariant _ _ u | .raise u => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ u cutoff acc hx
  | .tuple _ es | .rawArrayLit es | .adtCtor _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun cutoff acc hx =>
    mem_collectDynFreeBvarsList_acc Δ es cutoff acc hx
  | .record _ fs | .rowLit _ fs => fun cutoff acc hx =>
    mem_collectDynFreeBvarsFields_acc Δ fs cutoff acc hx
  | .recExtend base updates => fun cutoff acc hx =>
    mem_collectDynFreeBvarsFields_acc Δ updates cutoff _ (mem_collectDynFreeBvars_acc Δ base cutoff acc hx)
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ a b => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ b cutoff _ (mem_collectDynFreeBvars_acc Δ a cutoff acc hx)
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ c cutoff _
      (mem_collectDynFreeBvars_acc Δ b cutoff _ (mem_collectDynFreeBvars_acc Δ a cutoff acc hx))
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun cutoff acc hx =>
    mem_collectDynFreeBvarsList_acc Δ args cutoff _ (mem_collectDynFreeBvars_acc Δ tbl cutoff acc hx)
  | .tableLit _ _ rows => fun cutoff acc hx =>
    mem_collectDynFreeBvarsRows_acc Δ rows cutoff acc hx
  | .cases_ adtId scrut branches elseBr => fun cutoff acc hx => by
    have h1 := mem_collectDynFreeBvars_acc Δ scrut cutoff acc hx
    have h2 := mem_collectDynFreeBvarsBranches_acc Δ branches cutoff adtId _ h1
    cases elseBr with
    | none => exact h2
    | some eb => exact mem_collectDynFreeBvars_acc Δ eb cutoff _ h2
  | .let_ val body | .refineCast _ val body => fun cutoff acc hx =>
    mem_collectDynFreeBvars_acc Δ body (cutoff + 1) _ (mem_collectDynFreeBvars_acc Δ val cutoff acc hx)

theorem mem_collectDynFreeBvarsList_acc (Δ : Adts) {x : Nat} :
    ∀ (es : List DynExpr) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvarsList Δ cutoff es acc
  | [], _, _, hx => hx
  | u :: us, cutoff, acc, hx =>
    mem_collectDynFreeBvarsList_acc Δ us cutoff _ (mem_collectDynFreeBvars_acc Δ u cutoff acc hx)

theorem mem_collectDynFreeBvarsFields_acc (Δ : Adts) {x : Nat} :
    ∀ (fs : List (PString × DynExpr)) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvarsFields Δ cutoff fs acc
  | [], _, _, hx => hx
  | (_, u) :: us, cutoff, acc, hx =>
    mem_collectDynFreeBvarsFields_acc Δ us cutoff _ (mem_collectDynFreeBvars_acc Δ u cutoff acc hx)

theorem mem_collectDynFreeBvarsRows_acc (Δ : Adts) {x : Nat} :
    ∀ (rs : List (List DynExpr)) (cutoff : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvarsRows Δ cutoff rs acc
  | [], _, _, hx => hx
  | r :: rs, cutoff, acc, hx =>
    mem_collectDynFreeBvarsRows_acc Δ rs cutoff _ (mem_collectDynFreeBvarsList_acc Δ r cutoff acc hx)

theorem mem_collectDynFreeBvarsBranches_acc (Δ : Adts) {x : Nat} :
    ∀ (bs : List (Nat × DynExpr)) (cutoff adtId : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs acc
  | [], _, _, _, hx => hx
  | (vi, b) :: rest, cutoff, adtId, acc, hx =>
    mem_collectDynFreeBvarsBranches_acc Δ rest cutoff adtId _
      (mem_collectDynFreeBvars_acc Δ b (cutoff + vcBranchArity Δ adtId vi) acc hx)

theorem mem_collectDynFreeBvarsBodies_acc (Δ : Adts) {x : Nat} :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec : Nat) (acc : List Nat),
      x ∈ acc → x ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs acc
  | [], _, _, _, _, hx => hx
  | b :: bs, cutoff, [], nRec, acc, hx =>
    mem_collectDynFreeBvarsBodies_acc Δ bs cutoff [] nRec _
      (mem_collectDynFreeBvars_acc Δ b (cutoff + nRec) acc hx)
  | b :: bs, cutoff, m :: ms, nRec, acc, hx =>
    mem_collectDynFreeBvarsBodies_acc Δ bs cutoff ms nRec _
      (mem_collectDynFreeBvars_acc Δ b (cutoff + m + nRec) acc hx)
end

theorem bvar_mem_collectDynFreeBvars (Δ : Adts) (cutoff i : Nat) (acc : List Nat)
    (hi : cutoff ≤ i) :
    (i - cutoff) ∈ collectDynFreeBvars Δ cutoff (.bvar i) acc := by
  unfold collectDynFreeBvars
  have hge : i ≥ cutoff := hi
  simp only [hge, ↓reduceIte]
  by_cases hc : acc.contains (i - cutoff) = true
  · simp only [hc, ↓reduceIte]; exact mem_of_list_contains_nat hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self

mutual
theorem mem_collectDynFreeBvars_iff (Δ : Adts) :
    ∀ (e : DynExpr) (cutoff : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvars Δ cutoff e acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvars Δ cutoff e []
  | .bvar i => fun cutoff acc x => by
    unfold collectDynFreeBvars
    by_cases hge : i ≥ cutoff
    · simp only [hge, ↓reduceIte, List.contains_nil, Bool.false_eq_true, List.mem_singleton]
      by_cases hc : acc.contains (i - cutoff) = true
      · simp only [hc, ↓reduceIte]
        have hmem := mem_of_list_contains_nat hc
        exact ⟨Or.inl, fun h => h.elim id (fun hx => hx ▸ hmem)⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, or_comm]
    · simp [hge]
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => fun _ _ _ => by
    simp [collectDynFreeBvars]
  | .lam ar body => fun cutoff acc x =>
    mem_collectDynFreeBvars_iff Δ body (cutoff + ar) acc x
  | .recLam ars bodies _ => fun cutoff acc x =>
    mem_collectDynFreeBvarsBodies_iff Δ bodies cutoff ars ars.length acc x
  | .letrec ars bodies body => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvars_iff Δ body (cutoff + ars.length),
        mem_collectDynFreeBvarsBodies_iff Δ bodies cutoff ars ars.length acc x,
        mem_collectDynFreeBvars_iff Δ body (cutoff + ars.length)
          (collectDynFreeBvarsBodies Δ cutoff ars ars.length bodies []) x,
        or_assoc]
  | .methVal fnBody => fun cutoff acc x =>
    mem_collectDynFreeBvars_iff Δ fnBody (cutoff + 1) acc x
  | .tupleGet u _ | .getField u _ | .getFieldDirect u _
  | .rowColCount u | .tableEmpty1 u | .tableEmptyFromRow u | .tableLen u | .tableColCount u | .tableEmpty u
  | .allocRef u | .deref u | .rawArrayLen u | .isAdt _ u | .isVariant _ _ u | .raise u => fun cutoff acc x =>
    mem_collectDynFreeBvars_iff Δ u cutoff acc x
  | .tuple _ es | .rawArrayLit es | .adtCtor _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun cutoff acc x =>
    mem_collectDynFreeBvarsList_iff Δ es cutoff acc x
  | .record _ fs | .rowLit _ fs => fun cutoff acc x =>
    mem_collectDynFreeBvarsFields_iff Δ fs cutoff acc x
  | .recExtend base updates => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvarsFields_iff Δ updates cutoff,
        mem_collectDynFreeBvars_iff Δ base cutoff acc x,
        mem_collectDynFreeBvarsFields_iff Δ updates cutoff (collectDynFreeBvars Δ cutoff base []) x,
        or_assoc]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ a b => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvars_iff Δ b cutoff,
        mem_collectDynFreeBvars_iff Δ a cutoff acc x,
        mem_collectDynFreeBvars_iff Δ b cutoff (collectDynFreeBvars Δ cutoff a []) x,
        or_assoc]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvars_iff Δ c cutoff,
        mem_collectDynFreeBvars_iff Δ b cutoff,
        mem_collectDynFreeBvars_iff Δ a cutoff acc x,
        mem_collectDynFreeBvars_iff Δ c cutoff (collectDynFreeBvars Δ cutoff b (collectDynFreeBvars Δ cutoff a [])) x,
        mem_collectDynFreeBvars_iff Δ b cutoff (collectDynFreeBvars Δ cutoff a []) x]
    simp only [or_assoc]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvarsList_iff Δ args cutoff,
        mem_collectDynFreeBvars_iff Δ tbl cutoff acc x,
        mem_collectDynFreeBvarsList_iff Δ args cutoff (collectDynFreeBvars Δ cutoff tbl []) x,
        or_assoc]
  | .tableLit _ _ rows => fun cutoff acc x =>
    mem_collectDynFreeBvarsRows_iff Δ rows cutoff acc x
  | .cases_ adtId scrut branches elseBr => fun cutoff acc x => by
    cases elseBr with
    | none =>
      unfold collectDynFreeBvars
      dsimp only
      rw [mem_collectDynFreeBvarsBranches_iff Δ branches cutoff adtId,
          mem_collectDynFreeBvars_iff Δ scrut cutoff acc x,
          mem_collectDynFreeBvarsBranches_iff Δ branches cutoff adtId (collectDynFreeBvars Δ cutoff scrut []) x,
          or_assoc]
    | some eb =>
      unfold collectDynFreeBvars
      dsimp only
      rw [mem_collectDynFreeBvars_iff Δ eb cutoff,
          mem_collectDynFreeBvarsBranches_iff Δ branches cutoff adtId,
          mem_collectDynFreeBvars_iff Δ scrut cutoff acc x,
          mem_collectDynFreeBvars_iff Δ eb cutoff
            (collectDynFreeBvarsBranches Δ cutoff adtId branches (collectDynFreeBvars Δ cutoff scrut [])) x,
          mem_collectDynFreeBvarsBranches_iff Δ branches cutoff adtId (collectDynFreeBvars Δ cutoff scrut []) x]
      simp only [or_assoc]
  | .let_ val body | .refineCast _ val body => fun cutoff acc x => by
    unfold collectDynFreeBvars
    rw [mem_collectDynFreeBvars_iff Δ body (cutoff + 1),
        mem_collectDynFreeBvars_iff Δ val cutoff acc x,
        mem_collectDynFreeBvars_iff Δ body (cutoff + 1) (collectDynFreeBvars Δ cutoff val []) x,
        or_assoc]

theorem mem_collectDynFreeBvarsList_iff (Δ : Adts) :
    ∀ (es : List DynExpr) (cutoff : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvarsList Δ cutoff es acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvarsList Δ cutoff es []
  | [], _, acc, x => by simp [collectDynFreeBvarsList]
  | u :: us, cutoff, acc, x => by
    unfold collectDynFreeBvarsList
    rw [mem_collectDynFreeBvarsList_iff Δ us cutoff,
        mem_collectDynFreeBvars_iff Δ u cutoff acc x,
        mem_collectDynFreeBvarsList_iff Δ us cutoff (collectDynFreeBvars Δ cutoff u []) x,
        or_assoc]

theorem mem_collectDynFreeBvarsFields_iff (Δ : Adts) :
    ∀ (fs : List (PString × DynExpr)) (cutoff : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvarsFields Δ cutoff fs acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvarsFields Δ cutoff fs []
  | [], _, acc, x => by simp [collectDynFreeBvarsFields]
  | (_, u) :: us, cutoff, acc, x => by
    unfold collectDynFreeBvarsFields
    rw [mem_collectDynFreeBvarsFields_iff Δ us cutoff,
        mem_collectDynFreeBvars_iff Δ u cutoff acc x,
        mem_collectDynFreeBvarsFields_iff Δ us cutoff (collectDynFreeBvars Δ cutoff u []) x,
        or_assoc]

theorem mem_collectDynFreeBvarsRows_iff (Δ : Adts) :
    ∀ (rs : List (List DynExpr)) (cutoff : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvarsRows Δ cutoff rs acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvarsRows Δ cutoff rs []
  | [], _, acc, x => by simp [collectDynFreeBvarsRows]
  | r :: rs, cutoff, acc, x => by
    unfold collectDynFreeBvarsRows
    rw [mem_collectDynFreeBvarsRows_iff Δ rs cutoff,
        mem_collectDynFreeBvarsList_iff Δ r cutoff acc x,
        mem_collectDynFreeBvarsRows_iff Δ rs cutoff (collectDynFreeBvarsList Δ cutoff r []) x,
        or_assoc]

theorem mem_collectDynFreeBvarsBranches_iff (Δ : Adts) :
    ∀ (bs : List (Nat × DynExpr)) (cutoff adtId : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs []
  | [], _, _, acc, x => by simp [collectDynFreeBvarsBranches]
  | (vi, b) :: rest, cutoff, adtId, acc, x => by
    unfold collectDynFreeBvarsBranches
    rw [mem_collectDynFreeBvarsBranches_iff Δ rest cutoff adtId,
        mem_collectDynFreeBvars_iff Δ b (cutoff + vcBranchArity Δ adtId vi) acc x,
        mem_collectDynFreeBvarsBranches_iff Δ rest cutoff adtId
          (collectDynFreeBvars Δ (cutoff + vcBranchArity Δ adtId vi) b []) x,
        or_assoc]

theorem mem_collectDynFreeBvarsBodies_iff (Δ : Adts) :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec : Nat) (acc : List Nat) (x : Nat),
      x ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs acc ↔
        x ∈ acc ∨ x ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs []
  | [], _, _, _, acc, x => by simp [collectDynFreeBvarsBodies]
  | b :: bs, cutoff, [], nRec, acc, x => by
    unfold collectDynFreeBvarsBodies
    rw [mem_collectDynFreeBvarsBodies_iff Δ bs cutoff [] nRec,
        mem_collectDynFreeBvars_iff Δ b (cutoff + nRec) acc x,
        mem_collectDynFreeBvarsBodies_iff Δ bs cutoff [] nRec
          (collectDynFreeBvars Δ (cutoff + nRec) b []) x,
        or_assoc]
  | b :: bs, cutoff, m :: ms, nRec, acc, x => by
    unfold collectDynFreeBvarsBodies
    rw [mem_collectDynFreeBvarsBodies_iff Δ bs cutoff ms nRec,
        mem_collectDynFreeBvars_iff Δ b (cutoff + m + nRec) acc x,
        mem_collectDynFreeBvarsBodies_iff Δ bs cutoff ms nRec
          (collectDynFreeBvars Δ (cutoff + m + nRec) b []) x,
        or_assoc]
end

mutual
theorem mem_collectDynFreeBvars_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (e : DynExpr) (cutoff x : Nat),
      x ∈ collectDynFreeBvars Δ cutoff (dynRename Δ (liftRen cutoff ρ) e) [] →
      ∃ y ∈ collectDynFreeBvars Δ cutoff e [], x = ρ y
  | .bvar i, cutoff, x, hx => by
    dsimp only [dynRename, liftRen] at hx
    by_cases hlt : i < cutoff
    · simp only [hlt, ↓reduceIte] at hx
      unfold collectDynFreeBvars at hx
      have hnge : ¬ (i ≥ cutoff) := by omega
      simp [hnge] at hx
    · simp only [hlt, ↓reduceIte] at hx
      unfold collectDynFreeBvars at hx ⊢
      have hge1 : cutoff + ρ (i - cutoff) ≥ cutoff := by omega
      have hge2 : i ≥ cutoff := by omega
      have hsub : cutoff + ρ (i - cutoff) - cutoff = ρ (i - cutoff) := by omega
      simp only [hge1, hge2, ↓reduceIte, List.contains_nil, Bool.false_eq_true,
        List.mem_singleton, hsub] at hx ⊢
      exact ⟨i - cutoff, rfl, hx⟩
  | .gvar _, _, _, hx | .lit _, _, _, hx | .refVal _, _, _, hx
  | .arrVal _, _, _, hx | .allocUninit, _, _, hx => by
    cases hx
  | .lam ar body, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [liftRen_add] at hx
    exact mem_collectDynFreeBvars_dynRename Δ ρ body (cutoff + ar) x hx
  | .methVal fnBody, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [liftRen_add] at hx
    exact mem_collectDynFreeBvars_dynRename Δ ρ fnBody (cutoff + 1) x hx
  | .recLam ars bodies _, cutoff, x, hx =>
    mem_collectDynFreeBvarsBodies_dynRename Δ ρ bodies cutoff ars ars.length x hx
  | .letrec ars bodies body, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [liftRen_add] at hx
    rw [mem_collectDynFreeBvars_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBodies_dynRename Δ ρ bodies cutoff ars ars.length x h1
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ body (cutoff + ars.length) x h2
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .tupleGet u _, cutoff, x, hx | .getField u _, cutoff, x, hx | .getFieldDirect u _, cutoff, x, hx
  | .rowColCount u, cutoff, x, hx | .tableEmpty1 u, cutoff, x, hx | .tableEmptyFromRow u, cutoff, x, hx
  | .tableLen u, cutoff, x, hx | .tableColCount u, cutoff, x, hx | .tableEmpty u, cutoff, x, hx
  | .allocRef u, cutoff, x, hx | .deref u, cutoff, x, hx | .rawArrayLen u, cutoff, x, hx
  | .isAdt _ u, cutoff, x, hx | .isVariant _ _ u, cutoff, x, hx | .raise u, cutoff, x, hx =>
    mem_collectDynFreeBvars_dynRename Δ ρ u cutoff x hx
  | .tuple _ es, cutoff, x, hx | .rawArrayLit es, cutoff, x, hx | .adtCtor _ _ _ es, cutoff, x, hx
  | .primApp _ es, cutoff, x, hx | .eqStep _ _ _ es, cutoff, x, hx =>
    mem_collectDynFreeBvarsList_dynRename Δ ρ es cutoff x hx
  | .record _ fs, cutoff, x, hx | .rowLit _ fs, cutoff, x, hx =>
    mem_collectDynFreeBvarsFields_dynRename Δ ρ fs cutoff x hx
  | .recExtend base updates, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [mem_collectDynFreeBvarsFields_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ base cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvarsFields_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsFields_dynRename Δ ρ updates cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsFields_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .rowLit1 a b, cutoff, x, hx | .rowGet a b, cutoff, x, hx | .rowHas a b, cutoff, x, hx
  | .rowColNameN a b, cutoff, x, hx | .tableColNameN a b, cutoff, x, hx | .tableRowN a b, cutoff, x, hx
  | .tableAddRow a b, cutoff, x, hx | .tableStack a b, cutoff, x, hx | .tableHConcat a b, cutoff, x, hx
  | .tableDrop a b, cutoff, x, hx | .setRef a b, cutoff, x, hx | .rawArrayOf a b, cutoff, x, hx
  | .rawArrayGet a b, cutoff, x, hx | .asTag _ a b, cutoff, x, hx | .seq a b, cutoff, x, hx
  | .tryCatch a b, cutoff, x, hx | .refineCheck _ a b, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [mem_collectDynFreeBvars_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ a cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ b cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .tableCell a b c, cutoff, x, hx | .tableCellIndex a b c, cutoff, x, hx
  | .tableReplaceCol a b c, cutoff, x, hx | .tableRename a b c, cutoff, x, hx
  | .rawArraySet a b c, cutoff, x, hx | .if_ a b c, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [mem_collectDynFreeBvars_iff, mem_collectDynFreeBvars_iff] at hx
    rcases hx with (h1 | h2) | h3
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ a cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr
        (Or.inl ((mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inl hy))), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ b cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr
        (Or.inl ((mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy))), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ c cutoff x h3
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .tableRow tbl args, cutoff, x, hx | .tableSelect tbl args, cutoff, x, hx | .app tbl args, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [mem_collectDynFreeBvarsList_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ tbl cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvarsList_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsList_dynRename Δ ρ args cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsList_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .tableLit _ _ rows, cutoff, x, hx =>
    mem_collectDynFreeBvarsRows_dynRename Δ ρ rows cutoff x hx
  | .cases_ adtId scrut branches elseBr, cutoff, x, hx => by
    cases elseBr with
    | none =>
      dsimp only [dynRename, dynRenameOpt, collectDynFreeBvars] at hx ⊢
      rw [mem_collectDynFreeBvarsBranches_iff] at hx
      rcases hx with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ scrut cutoff x h1
        exact ⟨y, (mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inl hy), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBranches_dynRename Δ ρ adtId branches cutoff x h2
        exact ⟨y, (mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inr hy), rfl⟩
    | some eb =>
      dsimp only [dynRename, dynRenameOpt, collectDynFreeBvars] at hx ⊢
      rw [mem_collectDynFreeBvars_iff, mem_collectDynFreeBvarsBranches_iff] at hx
      rcases hx with (h1 | h2) | h3
      · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ scrut cutoff x h1
        exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr
          (Or.inl ((mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inl hy))), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBranches_dynRename Δ ρ adtId branches cutoff x h2
        exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr
          (Or.inl ((mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inr hy))), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ eb cutoff x h3
        exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | .let_ val body, cutoff, x, hx | .refineCast _ val body, cutoff, x, hx => by
    dsimp only [dynRename, collectDynFreeBvars] at hx ⊢
    rw [liftRen_add] at hx
    rw [mem_collectDynFreeBvars_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ val cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ body (cutoff + 1) x h2
      exact ⟨y, (mem_collectDynFreeBvars_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩

theorem mem_collectDynFreeBvarsList_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr) (cutoff x : Nat),
      x ∈ collectDynFreeBvarsList Δ cutoff (dynRenameExprs Δ (liftRen cutoff ρ) es) [] →
      ∃ y ∈ collectDynFreeBvarsList Δ cutoff es [], x = ρ y
  | [], _, _, hx => by cases hx
  | u :: us, cutoff, x, hx => by
    dsimp only [dynRenameExprs, collectDynFreeBvarsList] at hx ⊢
    rw [mem_collectDynFreeBvarsList_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ u cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvarsList_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsList_dynRename Δ ρ us cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsList_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩

theorem mem_collectDynFreeBvarsFields_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)) (cutoff x : Nat),
      x ∈ collectDynFreeBvarsFields Δ cutoff (dynRenameFields Δ (liftRen cutoff ρ) fs) [] →
      ∃ y ∈ collectDynFreeBvarsFields Δ cutoff fs [], x = ρ y
  | [], _, _, hx => by cases hx
  | (_, u) :: us, cutoff, x, hx => by
    dsimp only [dynRenameFields, collectDynFreeBvarsFields] at hx ⊢
    rw [mem_collectDynFreeBvarsFields_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ u cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvarsFields_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsFields_dynRename Δ ρ us cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsFields_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩

theorem mem_collectDynFreeBvarsRows_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)) (cutoff x : Nat),
      x ∈ collectDynFreeBvarsRows Δ cutoff (dynRenameRows Δ (liftRen cutoff ρ) rs) [] →
      ∃ y ∈ collectDynFreeBvarsRows Δ cutoff rs [], x = ρ y
  | [], _, _, hx => by cases hx
  | r :: rs, cutoff, x, hx => by
    dsimp only [dynRenameRows, collectDynFreeBvarsRows] at hx ⊢
    rw [mem_collectDynFreeBvarsRows_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsList_dynRename Δ ρ r cutoff x h1
      exact ⟨y, (mem_collectDynFreeBvarsRows_iff _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsRows_dynRename Δ ρ rs cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsRows_iff _ _ _ _ _).mpr (Or.inr hy), rfl⟩

theorem mem_collectDynFreeBvarsBranches_dynRename (Δ : Adts) (ρ : Nat → Nat) (adtId : Nat) :
    ∀ (bs : List (Nat × DynExpr)) (cutoff x : Nat),
      x ∈ collectDynFreeBvarsBranches Δ cutoff adtId (dynRenameBranches Δ adtId (liftRen cutoff ρ) bs) [] →
      ∃ y ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs [], x = ρ y
  | [], _, _, hx => by cases hx
  | (vi, b) :: rest, cutoff, x, hx => by
    dsimp only [dynRenameBranches, collectDynFreeBvarsBranches] at hx ⊢
    rw [liftRen_add] at hx
    rw [mem_collectDynFreeBvarsBranches_iff] at hx
    rcases hx with h1 | h2
    · rw [vcBranchArity_eq_branchArity] at h1
      obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ b (cutoff + branchArity Δ adtId vi) x h1
      exact ⟨y, (mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBranches_dynRename Δ ρ adtId rest cutoff x h2
      exact ⟨y, (mem_collectDynFreeBvarsBranches_iff _ _ _ _ _ _).mpr (Or.inr hy), rfl⟩

theorem mem_collectDynFreeBvarsBodies_dynRename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec x : Nat),
      x ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec (dynRenameBodies Δ ars nRec (liftRen cutoff ρ) bs) [] →
      ∃ y ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs [], x = ρ y
  | [], _, _, _, _, hx => by cases hx
  | b :: bs, cutoff, [], nRec, x, hx => by
    dsimp only [dynRenameBodies, collectDynFreeBvarsBodies] at hx ⊢
    rw [liftRen_add] at hx
    rw [mem_collectDynFreeBvarsBodies_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ b (cutoff + nRec) x h1
      exact ⟨y, (mem_collectDynFreeBvarsBodies_iff _ _ _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBodies_dynRename Δ ρ bs cutoff [] nRec x h2
      exact ⟨y, (mem_collectDynFreeBvarsBodies_iff _ _ _ _ _ _ _).mpr (Or.inr hy), rfl⟩
  | b :: bs, cutoff, m :: ms, nRec, x, hx => by
    dsimp only [dynRenameBodies, collectDynFreeBvarsBodies] at hx ⊢
    rw [liftRen_add, ← Nat.add_assoc] at hx
    rw [mem_collectDynFreeBvarsBodies_iff] at hx
    rcases hx with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename Δ ρ b (cutoff + m + nRec) x h1
      exact ⟨y, (mem_collectDynFreeBvarsBodies_iff _ _ _ _ _ _ _).mpr (Or.inl hy), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvarsBodies_dynRename Δ ρ bs cutoff ms nRec x h2
      exact ⟨y, (mem_collectDynFreeBvarsBodies_iff _ _ _ _ _ _ _).mpr (Or.inr hy), rfl⟩
end

mutual
theorem collectDynFreeBvars_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (e : DynExpr) (cutoff : Nat) (acc : List Nat),
      coneDynSimRefs allAdts.length canonDefs.length cone e = true →
      collectDynFreeBvars (coneVcAdts cone) cutoff (remapConeDynExpr cone e) acc =
        collectDynFreeBvars allAdts cutoff e acc
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lit _, _, _, _
  | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit, _, _, _ => rfl
  | .lam ar body, cutoff, acc, h =>
    collectDynFreeBvars_remapConeDynExpr hCone body (cutoff + ar) acc h
  | .methVal fnBody, cutoff, acc, h =>
    collectDynFreeBvars_remapConeDynExpr hCone fnBody (cutoff + 1) acc h
  | .recLam ars bodies _, cutoff, acc, h =>
    collectDynFreeBvarsBodies_remapConeDynExpr hCone bodies cutoff ars ars.length acc h
  | .letrec ars bodies body, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvarsBodies_remapConeDynExpr hCone bodies cutoff ars ars.length acc h.1,
        collectDynFreeBvars_remapConeDynExpr hCone body (cutoff + ars.length) _ h.2]
  | .tupleGet u _, cutoff, acc, h | .getField u _, cutoff, acc, h | .getFieldDirect u _, cutoff, acc, h
  | .rowColCount u, cutoff, acc, h | .tableEmpty1 u, cutoff, acc, h | .tableEmptyFromRow u, cutoff, acc, h
  | .tableLen u, cutoff, acc, h | .tableColCount u, cutoff, acc, h | .tableEmpty u, cutoff, acc, h
  | .allocRef u, cutoff, acc, h | .deref u, cutoff, acc, h | .rawArrayLen u, cutoff, acc, h
  | .isAdt _ u, cutoff, acc, h | .isVariant _ _ u, cutoff, acc, h | .raise u, cutoff, acc, h =>
    collectDynFreeBvars_remapConeDynExpr hCone u cutoff acc h
  | .tuple _ es, cutoff, acc, h | .rawArrayLit es, cutoff, acc, h | .adtCtor _ _ _ es, cutoff, acc, h
  | .primApp _ es, cutoff, acc, h | .eqStep _ _ _ es, cutoff, acc, h =>
    collectDynFreeBvarsList_remapConeDynExpr hCone es cutoff acc h
  | .record _ fs, cutoff, acc, h | .rowLit _ fs, cutoff, acc, h =>
    collectDynFreeBvarsFields_remapConeDynExpr hCone fs cutoff acc h
  | .recExtend base updates, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvars_remapConeDynExpr hCone base cutoff acc h.1,
        collectDynFreeBvarsFields_remapConeDynExpr hCone updates cutoff _ h.2]
  | .rowLit1 a b, cutoff, acc, h | .rowGet a b, cutoff, acc, h | .rowHas a b, cutoff, acc, h
  | .rowColNameN a b, cutoff, acc, h | .tableColNameN a b, cutoff, acc, h | .tableRowN a b, cutoff, acc, h
  | .tableAddRow a b, cutoff, acc, h | .tableStack a b, cutoff, acc, h | .tableHConcat a b, cutoff, acc, h
  | .tableDrop a b, cutoff, acc, h | .setRef a b, cutoff, acc, h | .rawArrayOf a b, cutoff, acc, h
  | .rawArrayGet a b, cutoff, acc, h | .asTag _ a b, cutoff, acc, h | .seq a b, cutoff, acc, h
  | .tryCatch a b, cutoff, acc, h | .refineCheck _ a b, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvars_remapConeDynExpr hCone a cutoff acc h.1,
        collectDynFreeBvars_remapConeDynExpr hCone b cutoff _ h.2]
  | .tableCell a b c, cutoff, acc, h | .tableCellIndex a b c, cutoff, acc, h
  | .tableReplaceCol a b c, cutoff, acc, h | .tableRename a b c, cutoff, acc, h
  | .rawArraySet a b c, cutoff, acc, h | .if_ a b c, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvars_remapConeDynExpr hCone a cutoff acc h.1.1,
        collectDynFreeBvars_remapConeDynExpr hCone b cutoff _ h.1.2,
        collectDynFreeBvars_remapConeDynExpr hCone c cutoff _ h.2]
  | .tableRow tbl args, cutoff, acc, h | .tableSelect tbl args, cutoff, acc, h | .app tbl args, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvars_remapConeDynExpr hCone tbl cutoff acc h.1,
        collectDynFreeBvarsList_remapConeDynExpr hCone args cutoff _ h.2]
  | .tableLit _ _ rows, cutoff, acc, h =>
    collectDynFreeBvarsRows_remapConeDynExpr hCone rows cutoff acc h
  | .cases_ adtId scrut branches elseBr, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    cases elseBr with
    | none =>
      dsimp only [remapConeDynExpr, remapConeDynExprOpt, collectDynFreeBvars]
      rw [collectDynFreeBvars_remapConeDynExpr hCone scrut cutoff acc h.1.1.2,
          collectDynFreeBvarsBranches_remapConeDynExpr hCone adtId h.1.1.1 branches cutoff _ h.1.2]
    | some eb =>
      dsimp only [remapConeDynExpr, remapConeDynExprOpt, collectDynFreeBvars]
      rw [collectDynFreeBvars_remapConeDynExpr hCone scrut cutoff acc h.1.1.2,
          collectDynFreeBvarsBranches_remapConeDynExpr hCone adtId h.1.1.1 branches cutoff _ h.1.2,
          collectDynFreeBvars_remapConeDynExpr hCone eb cutoff _ h.2]
  | .let_ val body, cutoff, acc, h | .refineCast _ val body, cutoff, acc, h => by
    simp only [coneDynSimRefs, Bool.and_eq_true] at h
    dsimp only [remapConeDynExpr, collectDynFreeBvars]
    rw [collectDynFreeBvars_remapConeDynExpr hCone val cutoff acc h.1,
        collectDynFreeBvars_remapConeDynExpr hCone body (cutoff + 1) _ h.2]

theorem collectDynFreeBvarsList_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (es : List DynExpr) (cutoff : Nat) (acc : List Nat),
      coneDynSimRefsList allAdts.length canonDefs.length cone es = true →
      collectDynFreeBvarsList (coneVcAdts cone) cutoff (remapConeDynExprList cone es) acc =
        collectDynFreeBvarsList allAdts cutoff es acc
  | [], _, _, _ => rfl
  | x :: xs, cutoff, acc, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprList, collectDynFreeBvarsList]
    rw [collectDynFreeBvars_remapConeDynExpr hCone x cutoff acc h.1,
        collectDynFreeBvarsList_remapConeDynExpr hCone xs cutoff _ h.2]

theorem collectDynFreeBvarsFields_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (fs : List (PString × DynExpr)) (cutoff : Nat) (acc : List Nat),
      coneDynSimRefsFields allAdts.length canonDefs.length cone fs = true →
      collectDynFreeBvarsFields (coneVcAdts cone) cutoff (remapConeDynExprFields cone fs) acc =
        collectDynFreeBvarsFields allAdts cutoff fs acc
  | [], _, _, _ => rfl
  | (_, x) :: xs, cutoff, acc, h => by
    simp only [coneDynSimRefsFields, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprFields, collectDynFreeBvarsFields]
    rw [collectDynFreeBvars_remapConeDynExpr hCone x cutoff acc h.1,
        collectDynFreeBvarsFields_remapConeDynExpr hCone xs cutoff _ h.2]

theorem collectDynFreeBvarsRows_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (rs : List (List DynExpr)) (cutoff : Nat) (acc : List Nat),
      coneDynSimRefsRows allAdts.length canonDefs.length cone rs = true →
      collectDynFreeBvarsRows (coneVcAdts cone) cutoff (remapConeDynExprRows cone rs) acc =
        collectDynFreeBvarsRows allAdts cutoff rs acc
  | [], _, _, _ => rfl
  | r :: rs, cutoff, acc, h => by
    simp only [coneDynSimRefsRows, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprRows, collectDynFreeBvarsRows]
    rw [collectDynFreeBvarsList_remapConeDynExpr hCone r cutoff acc h.1,
        collectDynFreeBvarsRows_remapConeDynExpr hCone rs cutoff _ h.2]

theorem collectDynFreeBvarsBranches_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) (adtId : Nat)
    (hAdt : (decide (adtId ≥ allAdts.length) || coneHasAdt cone adtId) = true) :
    ∀ (bs : List (Nat × DynExpr)) (cutoff : Nat) (acc : List Nat),
      coneDynSimRefsBranches allAdts.length canonDefs.length cone bs = true →
      collectDynFreeBvarsBranches (coneVcAdts cone) cutoff (coneRemapAdt cone adtId)
          (remapConeDynExprBranches cone bs) acc =
        collectDynFreeBvarsBranches allAdts cutoff adtId bs acc
  | [], _, _, _ => rfl
  | (vi, b) :: rest, cutoff, acc, h => by
    simp only [coneDynSimRefsBranches, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprBranches, collectDynFreeBvarsBranches]
    rw [vcBranchArity_eq_branchArity, vcBranchArity_eq_branchArity,
        branchArity_coneVcAdts hCone hAdt vi,
        collectDynFreeBvars_remapConeDynExpr hCone b (cutoff + branchArity allAdts adtId vi) acc h.1,
        collectDynFreeBvarsBranches_remapConeDynExpr hCone adtId hAdt rest cutoff _ h.2]

theorem collectDynFreeBvarsBodies_remapConeDynExpr {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone) :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec : Nat) (acc : List Nat),
      coneDynSimRefsList allAdts.length canonDefs.length cone bs = true →
      collectDynFreeBvarsBodies (coneVcAdts cone) cutoff ars nRec (remapConeDynExprList cone bs) acc =
        collectDynFreeBvarsBodies allAdts cutoff ars nRec bs acc
  | [], _, _, _, _, _ => rfl
  | b :: bs, cutoff, [], nRec, acc, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprList, collectDynFreeBvarsBodies]
    rw [collectDynFreeBvars_remapConeDynExpr hCone b (cutoff + nRec) acc h.1,
        collectDynFreeBvarsBodies_remapConeDynExpr hCone bs cutoff [] nRec _ h.2]
  | b :: bs, cutoff, m :: ms, nRec, acc, h => by
    simp only [coneDynSimRefsList, Bool.and_eq_true] at h
    dsimp only [remapConeDynExprList, collectDynFreeBvarsBodies]
    rw [collectDynFreeBvars_remapConeDynExpr hCone b (cutoff + m + nRec) acc h.1,
        collectDynFreeBvarsBodies_remapConeDynExpr hCone bs cutoff ms nRec _ h.2]
end

def DynEnvAgreeOn (P : Nat → Prop) (cutoff : Nat) (σ1 σ2 : Nat → DynExpr) : Prop :=
  (∀ i, i < cutoff → σ1 i = σ2 i) ∧
  (∀ i, cutoff ≤ i → P (i - cutoff) → σ1 i = σ2 i)

theorem dynEnvAgreeOn_dynLiftN (Δ : Adts) {P : Nat → Prop} {cutoff : Nat} (k : Nat)
    {σ1 σ2 : Nat → DynExpr} (h : DynEnvAgreeOn P cutoff σ1 σ2) :
    DynEnvAgreeOn P (cutoff + k) (dynLiftN Δ k σ1) (dynLiftN Δ k σ2) := by
  refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
  · unfold dynLiftN
    by_cases hik : i < k
    · simp [hik]
    · simp only [hik, ↓reduceIte]
      exact congrArg (dynRename Δ (fun j => j + k)) (h.1 (i - k) (by omega))
  · unfold dynLiftN
    have hik : ¬ (i < k) := by omega
    simp only [hik, ↓reduceIte]
    have hsub : (i - k) - cutoff = i - (cutoff + k) := by omega
    exact congrArg (dynRename Δ (fun j => j + k)) (h.2 (i - k) (by omega) (hsub ▸ hP))

mutual
theorem dynSubst_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (e : DynExpr) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvars Δ cutoff e acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubst Δ σ1 e = dynSubst Δ σ2 e
  | .bvar i => fun cutoff acc σ1 σ2 hB hEnv => by
    dsimp only [dynSubst]
    by_cases hlt : i < cutoff
    · exact hEnv.1 i hlt
    · have hge : cutoff ≤ i := by omega
      exact hEnv.2 i hge (hB (i - cutoff) (bvar_mem_collectDynFreeBvars Δ cutoff i acc hge))
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit => fun _ _ _ _ _ _ => rfl
  | .lam ar body => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubst_congr_of_collectDynFreeBvars Δ P body (cutoff + ar) acc
      (dynLiftN Δ ar σ1) (dynLiftN Δ ar σ2) hB (dynEnvAgreeOn_dynLiftN Δ ar hEnv)]
  | .methVal fnBody => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubst_congr_of_collectDynFreeBvars Δ P fnBody (cutoff + 1) acc
      (dynLiftN Δ 1 σ1) (dynLiftN Δ 1 σ2) hB (dynEnvAgreeOn_dynLiftN Δ 1 hEnv)]
  | .recLam ars bodies _ => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubstBodies_congr_of_collectDynFreeBvars Δ P bodies cutoff ars ars.length acc σ1 σ2 hB hEnv]
  | .letrec ars bodies body => fun cutoff acc σ1 σ2 hB hEnv => by
    have hBs : ∀ b ∈ collectDynFreeBvarsBodies Δ cutoff ars ars.length bodies acc, P b :=
      fun b hb => hB b (mem_collectDynFreeBvars_acc Δ body (cutoff + ars.length) _ hb)
    simp [dynSubst,
      dynSubstBodies_congr_of_collectDynFreeBvars Δ P bodies cutoff ars ars.length acc σ1 σ2 hBs hEnv,
      dynSubst_congr_of_collectDynFreeBvars Δ P body (cutoff + ars.length) _
        (dynLiftN Δ ars.length σ1) (dynLiftN Δ ars.length σ2) hB (dynEnvAgreeOn_dynLiftN Δ ars.length hEnv)]
  | .tupleGet u _ | .getField u _ | .getFieldDirect u _
  | .rowColCount u | .tableEmpty1 u | .tableEmptyFromRow u | .tableLen u | .tableColCount u | .tableEmpty u
  | .allocRef u | .deref u | .rawArrayLen u | .isAdt _ u | .isVariant _ _ u | .raise u =>
    fun cutoff acc σ1 σ2 hB hEnv => by
      simp [dynSubst, dynSubst_congr_of_collectDynFreeBvars Δ P u cutoff acc σ1 σ2 hB hEnv]
  | .tuple _ es | .rawArrayLit es | .adtCtor _ _ _ es
  | .primApp _ es | .eqStep _ _ _ es => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubstExprs_congr_of_collectDynFreeBvars Δ P es cutoff acc σ1 σ2 hB hEnv]
  | .record _ fs | .rowLit _ fs => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubstFields_congr_of_collectDynFreeBvars Δ P fs cutoff acc σ1 σ2 hB hEnv]
  | .recExtend base updates => fun cutoff acc σ1 σ2 hB hEnv => by
    have hBase : ∀ b ∈ collectDynFreeBvars Δ cutoff base acc, P b :=
      fun b hb => hB b (mem_collectDynFreeBvarsFields_acc Δ updates cutoff _ hb)
    simp [dynSubst,
      dynSubst_congr_of_collectDynFreeBvars Δ P base cutoff acc σ1 σ2 hBase hEnv,
      dynSubstFields_congr_of_collectDynFreeBvars Δ P updates cutoff _ σ1 σ2 hB hEnv]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ a b => fun cutoff acc σ1 σ2 hB hEnv => by
    have hA : ∀ x ∈ collectDynFreeBvars Δ cutoff a acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvars_acc Δ b cutoff _ hx)
    simp [dynSubst,
      dynSubst_congr_of_collectDynFreeBvars Δ P a cutoff acc σ1 σ2 hA hEnv,
      dynSubst_congr_of_collectDynFreeBvars Δ P b cutoff _ σ1 σ2 hB hEnv]
  | .let_ a b | .refineCast _ a b => fun cutoff acc σ1 σ2 hB hEnv => by
    have hA : ∀ x ∈ collectDynFreeBvars Δ cutoff a acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvars_acc Δ b (cutoff + 1) _ hx)
    simp [dynSubst,
      dynSubst_congr_of_collectDynFreeBvars Δ P a cutoff acc σ1 σ2 hA hEnv,
      dynSubst_congr_of_collectDynFreeBvars Δ P b (cutoff + 1) _
        (dynLiftN Δ 1 σ1) (dynLiftN Δ 1 σ2) hB (dynEnvAgreeOn_dynLiftN Δ 1 hEnv)]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c
  | .tableRename a b c | .rawArraySet a b c | .if_ a b c => fun cutoff acc σ1 σ2 hB hEnv => by
    have hB2 : ∀ x ∈ collectDynFreeBvars Δ cutoff b (collectDynFreeBvars Δ cutoff a acc), P x :=
      fun x hx => hB x (mem_collectDynFreeBvars_acc Δ c cutoff _ hx)
    have hA : ∀ x ∈ collectDynFreeBvars Δ cutoff a acc, P x :=
      fun x hx => hB2 x (mem_collectDynFreeBvars_acc Δ b cutoff _ hx)
    simp [dynSubst,
      dynSubst_congr_of_collectDynFreeBvars Δ P a cutoff acc σ1 σ2 hA hEnv,
      dynSubst_congr_of_collectDynFreeBvars Δ P b cutoff _ σ1 σ2 hB2 hEnv,
      dynSubst_congr_of_collectDynFreeBvars Δ P c cutoff _ σ1 σ2 hB hEnv]
  | .tableLit _ _ rows => fun cutoff acc σ1 σ2 hB hEnv => by
    simp [dynSubst, dynSubstRows_congr_of_collectDynFreeBvars Δ P rows cutoff acc σ1 σ2 hB hEnv]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => fun cutoff acc σ1 σ2 hB hEnv => by
    have hTbl : ∀ x ∈ collectDynFreeBvars Δ cutoff tbl acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvarsList_acc Δ args cutoff _ hx)
    simp [dynSubst,
      dynSubst_congr_of_collectDynFreeBvars Δ P tbl cutoff acc σ1 σ2 hTbl hEnv,
      dynSubstExprs_congr_of_collectDynFreeBvars Δ P args cutoff _ σ1 σ2 hB hEnv]
  | .cases_ adtId scrut branches elseBr => fun cutoff acc σ1 σ2 hB hEnv => by
    cases elseBr with
    | none =>
      have hScrut : ∀ x ∈ collectDynFreeBvars Δ cutoff scrut acc, P x :=
        fun x hx => hB x (mem_collectDynFreeBvarsBranches_acc Δ branches cutoff adtId _ hx)
      simp [dynSubst, dynSubstOpt,
        dynSubst_congr_of_collectDynFreeBvars Δ P scrut cutoff acc σ1 σ2 hScrut hEnv,
        dynSubstBranches_congr_of_collectDynFreeBvars Δ P adtId branches cutoff _ σ1 σ2 hB hEnv]
    | some eb =>
      have hBr : ∀ x ∈ collectDynFreeBvarsBranches Δ cutoff adtId branches
          (collectDynFreeBvars Δ cutoff scrut acc), P x :=
        fun x hx => hB x (mem_collectDynFreeBvars_acc Δ eb cutoff _ hx)
      have hScrut : ∀ x ∈ collectDynFreeBvars Δ cutoff scrut acc, P x :=
        fun x hx => hBr x (mem_collectDynFreeBvarsBranches_acc Δ branches cutoff adtId _ hx)
      simp [dynSubst, dynSubstOpt,
        dynSubst_congr_of_collectDynFreeBvars Δ P scrut cutoff acc σ1 σ2 hScrut hEnv,
        dynSubstBranches_congr_of_collectDynFreeBvars Δ P adtId branches cutoff _ σ1 σ2 hBr hEnv,
        dynSubst_congr_of_collectDynFreeBvars Δ P eb cutoff _ σ1 σ2 hB hEnv]

theorem dynSubstExprs_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (es : List DynExpr) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvarsList Δ cutoff es acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubstExprs Δ σ1 es = dynSubstExprs Δ σ2 es
  | [], _, _, _, _, _, _ => rfl
  | x :: xs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hX : ∀ b ∈ collectDynFreeBvars Δ cutoff x acc, P b :=
      fun b hb => hB b (mem_collectDynFreeBvarsList_acc Δ xs cutoff _ hb)
    simp [dynSubstExprs,
      dynSubst_congr_of_collectDynFreeBvars Δ P x cutoff acc σ1 σ2 hX hEnv,
      dynSubstExprs_congr_of_collectDynFreeBvars Δ P xs cutoff _ σ1 σ2 hB hEnv]

theorem dynSubstFields_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (fs : List (PString × DynExpr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvarsFields Δ cutoff fs acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubstFields Δ σ1 fs = dynSubstFields Δ σ2 fs
  | [], _, _, _, _, _, _ => rfl
  | (_, x) :: xs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hX : ∀ b ∈ collectDynFreeBvars Δ cutoff x acc, P b :=
      fun b hb => hB b (mem_collectDynFreeBvarsFields_acc Δ xs cutoff _ hb)
    simp [dynSubstFields,
      dynSubst_congr_of_collectDynFreeBvars Δ P x cutoff acc σ1 σ2 hX hEnv,
      dynSubstFields_congr_of_collectDynFreeBvars Δ P xs cutoff _ σ1 σ2 hB hEnv]

theorem dynSubstRows_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (rs : List (List DynExpr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvarsRows Δ cutoff rs acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubstRows Δ σ1 rs = dynSubstRows Δ σ2 rs
  | [], _, _, _, _, _, _ => rfl
  | r :: rs, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hR : ∀ b ∈ collectDynFreeBvarsList Δ cutoff r acc, P b :=
      fun b hb => hB b (mem_collectDynFreeBvarsRows_acc Δ rs cutoff _ hb)
    simp [dynSubstRows,
      dynSubstExprs_congr_of_collectDynFreeBvars Δ P r cutoff acc σ1 σ2 hR hEnv,
      dynSubstRows_congr_of_collectDynFreeBvars Δ P rs cutoff _ σ1 σ2 hB hEnv]

theorem dynSubstBranches_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) (adtId : Nat) :
    ∀ (bs : List (Nat × DynExpr)) (cutoff : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvarsBranches Δ cutoff adtId bs acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubstBranches Δ adtId σ1 bs = dynSubstBranches Δ adtId σ2 bs
  | [], _, _, _, _, _, _ => rfl
  | (vi, b) :: rest, cutoff, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectDynFreeBvars Δ (cutoff + vcBranchArity Δ adtId vi) b acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvarsBranches_acc Δ rest cutoff adtId _ hx)
    rw [vcBranchArity_eq_branchArity] at hHead
    simp [dynSubstBranches,
      dynSubst_congr_of_collectDynFreeBvars Δ P b (cutoff + branchArity Δ adtId vi) acc
        (dynLiftN Δ (branchArity Δ adtId vi) σ1) (dynLiftN Δ (branchArity Δ adtId vi) σ2)
        hHead (dynEnvAgreeOn_dynLiftN Δ _ hEnv),
      dynSubstBranches_congr_of_collectDynFreeBvars Δ P adtId rest cutoff _ σ1 σ2 hB hEnv]

theorem dynSubstBodies_congr_of_collectDynFreeBvars (Δ : Adts) (P : Nat → Prop) :
    ∀ (bs : List DynExpr) (cutoff : Nat) (ars : List Nat) (nRec : Nat) (acc : List Nat) (σ1 σ2 : Nat → DynExpr),
      (∀ b ∈ collectDynFreeBvarsBodies Δ cutoff ars nRec bs acc, P b) →
      DynEnvAgreeOn P cutoff σ1 σ2 →
      dynSubstBodies Δ ars nRec σ1 bs = dynSubstBodies Δ ars nRec σ2 bs
  | [], _, _, _, _, _, _, _, _ => rfl
  | b :: bs, cutoff, [], nRec, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectDynFreeBvars Δ (cutoff + nRec) b acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvarsBodies_acc Δ bs cutoff [] nRec _ hx)
    simp [dynSubstBodies,
      dynSubst_congr_of_collectDynFreeBvars Δ P b (cutoff + nRec) acc
        (dynLiftN Δ nRec σ1) (dynLiftN Δ nRec σ2) hHead (dynEnvAgreeOn_dynLiftN Δ nRec hEnv),
      dynSubstBodies_congr_of_collectDynFreeBvars Δ P bs cutoff [] nRec _ σ1 σ2 hB hEnv]
  | b :: bs, cutoff, m :: ms, nRec, acc, σ1, σ2, hB, hEnv => by
    have hHead : ∀ x ∈ collectDynFreeBvars Δ (cutoff + m + nRec) b acc, P x :=
      fun x hx => hB x (mem_collectDynFreeBvarsBodies_acc Δ bs cutoff ms nRec _ hx)
    rw [Nat.add_assoc] at hHead
    simp [dynSubstBodies,
      dynSubst_congr_of_collectDynFreeBvars Δ P b (cutoff + (m + nRec)) acc
        (dynLiftN Δ (m + nRec) σ1) (dynLiftN Δ (m + nRec) σ2)
        hHead (dynEnvAgreeOn_dynLiftN Δ (m + nRec) hEnv),
      dynSubstBodies_congr_of_collectDynFreeBvars Δ P bs cutoff ms nRec _ σ1 σ2 hB hEnv]
end

def scrubVcEnvVals : List VcBinderEntry → List DynExpr → List DynExpr
  | ent :: bRest, v :: vRest =>
    (if isPureVcBinder ent then v else .lit .nothing) :: scrubVcEnvVals bRest vRest
  | _, vs => vs

@[simp] theorem scrubVcEnvVals_length :
    ∀ (env : List VcBinderEntry) (vs : List DynExpr),
      (scrubVcEnvVals env vs).length = vs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: bRest, _ :: vRest => congrArg (· + 1) (scrubVcEnvVals_length bRest vRest)

theorem scrubVcEnvVals_getElem?_of_pure :
    ∀ {env : List VcBinderEntry} {vs : List DynExpr} {j : Nat} {ent : VcBinderEntry},
      env[j]? = some ent →
      isPureVcBinder ent = true →
      (scrubVcEnvVals env vs)[j]? = vs[j]?
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _ => by simp [scrubVcEnvVals]
  | ent0 :: bRest, v0 :: vRest, 0, ent, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [scrubVcEnvVals, hp]
  | _ :: bRest, _ :: vRest, j + 1, ent, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    dsimp only [scrubVcEnvVals, List.getElem?_cons_succ]
    exact scrubVcEnvVals_getElem?_of_pure h hp

theorem scrubVcEnvVals_dynSubstEnv_eq_of_pure {env : List VcBinderEntry} (vs : List DynExpr)
    {j : Nat} {ent : VcBinderEntry}
    (hj : env[j]? = some ent) (hp : isPureVcBinder ent = true) :
    dynSubstEnv (scrubVcEnvVals env vs) j = dynSubstEnv vs j := by
  have hget := scrubVcEnvVals_getElem?_of_pure (vs := vs) hj hp
  unfold dynSubstEnv
  by_cases hlt : j < vs.length
  · have hltS : j < (scrubVcEnvVals env vs).length := by simpa using hlt
    simp only [hlt, hltS, ↓reduceDIte]
    rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    exact hget
  · simp only [hlt, scrubVcEnvVals_length, ↓reduceDIte]

theorem scrubVcEnvVals_cone_dynSubstEnv_eq_of_pure (cone : ReachableCone)
    {env : List VcBinderEntry} (vs : List DynExpr)
    {j : Nat} {ent : VcBinderEntry}
    (hj : env[j]? = some ent) (hp : isPureVcBinder ent = true) :
    dynSubstEnv ((scrubVcEnvVals env vs).map (remapConeDynExpr cone)) j =
      dynSubstEnv (vs.map (remapConeDynExpr cone)) j := by
  have hget := scrubVcEnvVals_getElem?_of_pure (vs := vs) hj hp
  unfold dynSubstEnv
  by_cases hlt : j < vs.length
  · have hlt1 : j < ((scrubVcEnvVals env vs).map (remapConeDynExpr cone)).length := by simp [hlt]
    have hlt2 : j < (vs.map (remapConeDynExpr cone)).length := by simp [hlt]
    simp only [hlt1, hlt2, ↓reduceDIte, List.getElem_map]
    have hltS : j < (scrubVcEnvVals env vs).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    exact congrArg (remapConeDynExpr cone) hget
  · simp only [List.length_map, scrubVcEnvVals_length, hlt, ↓reduceDIte]

theorem scrubVcEnvVals_wf_of_fullBindersHold
    {allAdts : Adts} {canonDefs : DynDefs}
    {allB : List VcBinderEntry} {allV : List DynExpr} :
    ∀ {bs : List VcBinderEntry} {vs : List DynExpr},
      FullBindersHold allAdts canonDefs allB allV bs vs →
      ∀ w ∈ scrubVcEnvVals bs vs,
        isDynVal w = true ∧
        (∀ d : Nat → Bool, rtDynStoreFree d w = true) ∧
        noDynCodeRefs w = true ∧
        (∀ (Δ : Adts) (ρ : Nat → Nat), dynRename Δ ρ w = w)
  | [], [], _, _, hm => by cases hm
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h
  | ent :: bRest, v :: vRest, hB, w, hm => by
    dsimp only [scrubVcEnvVals] at hm
    rcases List.mem_cons.mp hm with rfl | htail
    · by_cases hp : isPureVcBinder ent = true
      · simp only [hp, ↓reduceIte]
        exact FullBindersHold_pure_slot hB 0 ent v rfl rfl hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
    · exact scrubVcEnvVals_wf_of_fullBindersHold hB.2 w htail

theorem scrubVcEnvVals_storeFree
    {allAdts : Adts} {canonDefs : DynDefs} (defPure : Nat → Bool)
    {env : List VcBinderEntry} {vs : List DynExpr}
    (hB : FullBindersHold allAdts canonDefs env vs env vs) :
    dynExprListStoreFreeParam true defPure (scrubVcEnvVals env vs) = true := by
  rw [dynExprListStoreFreeParam_iff_forall]
  intro w hw
  exact (scrubVcEnvVals_wf_of_fullBindersHold hB w hw).2.1 defPure

theorem scrubVcEnvVals_coneDynSimRefs
    {allAdts : Adts} {canonDefs : Defs} (cone : ReachableCone)
    {env : List VcBinderEntry} {vs : List DynExpr}
    (hB : FullBindersHold allAdts (eraseDefs canonDefs) env vs env vs) :
    coneDynSimRefsList allAdts.length canonDefs.length cone (scrubVcEnvVals env vs) = true := by
  rw [coneDynSimRefsList_iff_forall]
  intro w hw
  exact noDynCodeRefs_implies_coneDynSimRefs _ _ cone w
    (scrubVcEnvVals_wf_of_fullBindersHold hB w hw).2.2.1

theorem scrubVcEnvVals_cone_closed
    {allAdts : Adts} {canonDefs : Defs} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    {env : List VcBinderEntry} {vs : List DynExpr}
    (hB : FullBindersHold allAdts (eraseDefs canonDefs) env vs env vs) :
    ∀ wc ∈ (scrubVcEnvVals env vs).map (remapConeDynExpr cone),
      dynRename (coneVcAdts cone) (fun j => j + 1) wc = wc := by
  intro wc hwc
  rcases List.mem_map.mp hwc with ⟨w, hw, rfl⟩
  obtain ⟨_, _, hnr, hcl⟩ := scrubVcEnvVals_wf_of_fullBindersHold hB w hw
  have href := noDynCodeRefs_implies_coneDynSimRefs allAdts.length canonDefs.length cone w hnr
  rw [remapConeDynExpr_dynRename hCone (fun j => j + 1) w href, hcl allAdts (fun j => j + 1)]

private def PureBvarInEnv (env : List VcBinderEntry) (j : Nat) : Prop :=
  ∃ ent, env[j]? = some ent ∧ isPureVcBinder ent = true

private theorem pureBvars_of_isDynExprPureInVcEnv
    {Δ : Adts} {env : List VcBinderEntry} {defPure : Nat → Bool} {cutoff : Nat} {d : DynExpr}
    (h : isDynExprPureInVcEnv Δ env defPure cutoff d = true) :
    dynExprStoreFreeGiven defPure d = true ∧
    ∀ j ∈ collectDynFreeBvars Δ cutoff d [], PureBvarInEnv env j := by
  unfold isDynExprPureInVcEnv at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hrow := h.2 j hj
  cases he : env[j]? with
  | none => rw [he] at hrow; cases hrow
  | some ent => rw [he] at hrow; dsimp only at hrow; exact ⟨ent, he, hrow⟩

theorem dynSubstList_eq_scrub_of_pure
    {Δ : Adts} {env : List VcBinderEntry} {defPure : Nat → Bool} {d : DynExpr}
    (vs : List DynExpr)
    (hp : isDynExprPureInVcEnv Δ env defPure 0 d = true) :
    dynSubstList Δ vs d = dynSubstList Δ (scrubVcEnvVals env vs) d := by
  obtain ⟨_, hB⟩ := pureBvars_of_isDynExprPureInVcEnv hp
  refine dynSubst_congr_of_collectDynFreeBvars Δ (PureBvarInEnv env) d 0 [] _ _ hB ?_
  refine ⟨fun i hi => by omega, fun i _ ⟨ent, hj, hpEnt⟩ => ?_⟩
  simp only [Nat.sub_zero] at hj
  exact (scrubVcEnvVals_dynSubstEnv_eq_of_pure vs hj hpEnt).symm

theorem dynSubstList_cons_eq_scrub_of_pure
    {Δ : Adts} {env : List VcBinderEntry} {defPure : Nat → Bool} {d : DynExpr}
    (w : DynExpr) (vs : List DynExpr)
    (hp : isDynExprPureInVcEnv Δ env defPure 1 d = true) :
    dynSubstList Δ (w :: vs) d = dynSubstList Δ (w :: scrubVcEnvVals env vs) d := by
  obtain ⟨_, hB⟩ := pureBvars_of_isDynExprPureInVcEnv hp
  refine dynSubst_congr_of_collectDynFreeBvars Δ (PureBvarInEnv env) d 1 [] _ _ hB ?_
  refine ⟨fun i hi => ?_, fun i hi ⟨ent, hj, hpEnt⟩ => ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · cases i with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel] at hj
      rw [dynSubstEnv_cons_succ, dynSubstEnv_cons_succ]
      exact (scrubVcEnvVals_dynSubstEnv_eq_of_pure vs hj hpEnt).symm

theorem dynSubstList_let_eq_scrub_of_pure
    {Δ : Adts} {env : List VcBinderEntry} {defPure : Nat → Bool} {valD condD : DynExpr}
    (vs : List DynExpr)
    (hv : isDynExprPureInVcEnv Δ env defPure 0 valD = true)
    (hc : isDynExprPureInVcEnv Δ env defPure 1 condD = true) :
    dynSubstList Δ vs (.let_ valD condD) =
      dynSubstList Δ (scrubVcEnvVals env vs) (.let_ valD condD) := by
  have h1 := dynSubstList_eq_scrub_of_pure vs hv
  obtain ⟨_, hcB⟩ := pureBvars_of_isDynExprPureInVcEnv hc
  have hEnv0 : DynEnvAgreeOn (PureBvarInEnv env) 0 (dynSubstEnv vs) (dynSubstEnv (scrubVcEnvVals env vs)) :=
    ⟨fun i hi => by omega, fun i _ ⟨ent, hj, hpEnt⟩ => by
      simp only [Nat.sub_zero] at hj
      exact (scrubVcEnvVals_dynSubstEnv_eq_of_pure vs hj hpEnt).symm⟩
  have h2 := dynSubst_congr_of_collectDynFreeBvars Δ (PureBvarInEnv env) condD 1 []
    (dynLiftN Δ 1 (dynSubstEnv vs)) (dynLiftN Δ 1 (dynSubstEnv (scrubVcEnvVals env vs)))
    hcB (dynEnvAgreeOn_dynLiftN Δ 1 hEnv0)
  dsimp only [dynSubstList, dynSubst] at h1 ⊢
  rw [h1, h2]

theorem vcOpenDynExpr_cone_eq_scrub_of_pure
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    {env : List VcBinderEntry} (vs : List DynExpr) {d : DynExpr}
    (hp : isDynExprPureInVcEnv allAdts env defPure 0 d = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone d = true) :
    vcOpenDynExpr (coneVcAdts cone) (vs.map (remapConeDynExpr cone)) (remapConeDynExpr cone d) =
      dynSubstList (coneVcAdts cone) ((scrubVcEnvVals env vs).map (remapConeDynExpr cone))
        (remapConeDynExpr cone d) := by
  rw [vcOpenDynExpr_eq_dynSubstList]
  obtain ⟨_, hB⟩ := pureBvars_of_isDynExprPureInVcEnv hp
  refine dynSubst_congr_of_collectDynFreeBvars (coneVcAdts cone) (PureBvarInEnv env)
    (remapConeDynExpr cone d) 0 [] _ _ ?_ ?_
  · rw [collectDynFreeBvars_remapConeDynExpr hCone d 0 [] href]
    exact hB
  · refine ⟨fun i hi => by omega, fun i _ ⟨ent, hj, hpEnt⟩ => ?_⟩
    simp only [Nat.sub_zero] at hj
    exact (scrubVcEnvVals_cone_dynSubstEnv_eq_of_pure cone vs hj hpEnt).symm

theorem vcOpenDynExpr_cone_cons_eq_scrub_of_pure
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    {env : List VcBinderEntry} (wc : DynExpr) (vs : List DynExpr) {d : DynExpr}
    (hp : isDynExprPureInVcEnv allAdts env defPure 1 d = true)
    (href : coneDynSimRefs allAdts.length canonDefs.length cone d = true) :
    vcOpenDynExpr (coneVcAdts cone) (wc :: vs.map (remapConeDynExpr cone)) (remapConeDynExpr cone d) =
      dynSubstList (coneVcAdts cone) (wc :: (scrubVcEnvVals env vs).map (remapConeDynExpr cone))
        (remapConeDynExpr cone d) := by
  rw [vcOpenDynExpr_eq_dynSubstList]
  obtain ⟨_, hB⟩ := pureBvars_of_isDynExprPureInVcEnv hp
  refine dynSubst_congr_of_collectDynFreeBvars (coneVcAdts cone) (PureBvarInEnv env)
    (remapConeDynExpr cone d) 1 [] _ _ ?_ ?_
  · rw [collectDynFreeBvars_remapConeDynExpr hCone d 1 [] href]
    exact hB
  · refine ⟨fun i hi => ?_, fun i hi ⟨ent, hj, hpEnt⟩ => ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; rfl
    · cases i with
      | zero => omega
      | succ j =>
        simp only [Nat.add_sub_cancel] at hj
        rw [dynSubstEnv_cons_succ, dynSubstEnv_cons_succ]
        exact (scrubVcEnvVals_cone_dynSubstEnv_eq_of_pure cone vs hj hpEnt).symm

theorem vcPureGoalDynExpr_cone_eq_scrub_of_pure
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    {env : List VcBinderEntry} {vs : List DynExpr}
    (hBinders : FullBindersHold allAdts (eraseDefs canonDefs) env vs env vs)
    {valExpr condExpr : Expr}
    (hv : isExprPureInVcEnv allAdts env defPure 0 valExpr = true)
    (hc : isExprPureInVcEnv allAdts env defPure 1 condExpr = true)
    (hvRef : coneDynSimRefs allAdts.length canonDefs.length cone (eraseExpr valExpr) = true)
    (hcRef : coneDynSimRefs allAdts.length canonDefs.length cone (eraseExpr condExpr) = true) :
    let vcAdts := coneVcAdts cone
    let vsCone := vs.map (remapConeDynExpr cone)
    let scrubCone := (scrubVcEnvVals env vs).map (remapConeDynExpr cone)
    vcPureGoalDynExpr vcAdts cone vsCone valExpr condExpr =
      dynSubstList vcAdts scrubCone (.let_ (coneDynExpr cone valExpr) (coneDynExpr cone condExpr)) := by
  intro vcAdts vsCone scrubCone
  have hGoalEq : vcPureGoalDynExpr vcAdts cone vsCone valExpr condExpr =
      vcPureGoalDynExpr vcAdts cone scrubCone valExpr condExpr := by
    obtain ⟨_, hvB⟩ := pureBvars_of_isDynExprPureInVcEnv hv
    obtain ⟨_, hcB⟩ := pureBvars_of_isDynExprPureInVcEnv hc
    have hvBCone : ∀ j ∈ collectDynFreeBvars vcAdts 0 (coneDynExpr cone valExpr) [], PureBvarInEnv env j := by
      unfold coneDynExpr; rw [collectDynFreeBvars_remapConeDynExpr hCone _ 0 [] hvRef]; exact hvB
    have hcBCone : ∀ j ∈ collectDynFreeBvars vcAdts 1 (coneDynExpr cone condExpr) [], PureBvarInEnv env j := by
      unfold coneDynExpr; rw [collectDynFreeBvars_remapConeDynExpr hCone _ 1 [] hcRef]; exact hcB
    have hSubAgree : DynEnvAgreeOn (PureBvarInEnv env) 0 (dynSubstEnv vsCone) (dynSubstEnv scrubCone) :=
      ⟨fun i hi => by omega, fun i _ ⟨ent, hj, hpEnt⟩ => by
        simp only [Nat.sub_zero] at hj
        exact (scrubVcEnvVals_cone_dynSubstEnv_eq_of_pure cone vs hj hpEnt).symm⟩
    unfold vcPureGoalDynExpr
    dsimp only
    by_cases hnb : !hasInnerDynValBinder (coneDynExpr cone valExpr) &&
        !hasInnerDynValBinder (coneDynExpr cone condExpr)
    · simp only [hnb, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnb
      rw [directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.1,
          directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.1,
          directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.2,
          directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.2,
          vcDirectDynEnv_zero_eq_dynSubstEnv, vcDirectDynEnv_zero_eq_dynSubstEnv]
      have hValEq := dynSubst_congr_of_collectDynFreeBvars vcAdts (PureBvarInEnv env)
        (coneDynExpr cone valExpr) 0 [] _ _ hvBCone hSubAgree
      have hDirAgree1 : DynEnvAgreeOn (PureBvarInEnv env) 1
          (vcDirectDynEnv 1 vsCone) (vcDirectDynEnv 1 scrubCone) := by
        refine ⟨fun i hi => ?_, fun i hi ⟨ent, hj, hpEnt⟩ => ?_⟩
        · have hi0 : i = 0 := by omega
          subst hi0; rfl
        · cases i with
          | zero => omega
          | succ j =>
            simp only [Nat.add_sub_cancel] at hj
            have hnl : ¬ (j + 1 < 1) := by omega
            simp only [vcDirectDynEnv, hnl, ↓reduceIte, Nat.add_sub_cancel]
            have hget := scrubVcEnvVals_getElem?_of_pure (vs := vs) hj hpEnt
            by_cases hlt : j < vs.length
            · have h1 : j < vsCone.length := by simp [vsCone, hlt]
              have h2 : j < scrubCone.length := by simp [scrubCone, hlt]
              simp only [h1, h2, ↓reduceDIte]
              dsimp only [vsCone, scrubCone]
              rw [List.getElem_map, List.getElem_map]
              have hltS : j < (scrubVcEnvVals env vs).length := by simpa using hlt
              rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
              exact congrArg (remapConeDynExpr cone) hget.symm
            · have h1 : ¬ (j < vsCone.length) := by simp [vsCone, hlt]
              have h2 : ¬ (j < scrubCone.length) := by simp [scrubCone, hlt]
              have hlen : vsCone.length = scrubCone.length := by simp [vsCone, scrubCone]
              simp only [h2, ↓reduceDIte, hlen]
      have hCondEq := dynSubst_congr_of_collectDynFreeBvars vcAdts (PureBvarInEnv env)
        (coneDynExpr cone condExpr) 1 [] _ _ hcBCone hDirAgree1
      rw [hValEq, hCondEq]
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, vcOpenDynExpr_eq_dynSubstList]
      have hValEq := dynSubst_congr_of_collectDynFreeBvars vcAdts (PureBvarInEnv env)
        (coneDynExpr cone valExpr) 0 [] _ _ hvBCone hSubAgree
      have hCondEq := dynSubst_congr_of_collectDynFreeBvars vcAdts (PureBvarInEnv env)
        (coneDynExpr cone condExpr) 1 [] _ _ hcBCone (dynEnvAgreeOn_dynLiftN vcAdts 1 hSubAgree)
      dsimp only [dynSubstList, dynSubst]
      rw [hValEq, hCondEq]
  rw [hGoalEq]
  exact vcPureGoalDynExpr_eq_dynSubstList vcAdts cone
    (scrubVcEnvVals_cone_closed hCone hBinders) valExpr condExpr

theorem fullBinders_to_coneBinders
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    (binders : List VcBinderEntry) {vs : List DynExpr}
    (hBindersAll : FullBindersHold allAdts (eraseDefs canonDefs) binders vs binders vs)
    (hRhsPure : ∀ ent ∈ binders, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
      isExprPureInVcEnv allAdts binders defPure 0 rhs = true ∧
      coneDynSimRefs allAdts.length canonDefs.length cone (eraseExpr rhs) = true) :
    ConeBindersHold (coneVcAdts cone) (coneVcDynDefs cone) (dynStoreFreeDefPred (coneVcDynDefs cone))
      cone binders (vs.map (remapConeDynExpr cone)) binders (vs.map (remapConeDynExpr cone)) := by
  have hPureSlot : ∀ (idx : Nat) ent v, binders[idx]? = some ent → vs[idx]? = some v →
      isPureVcBinder ent = true →
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
    intro idx ent v hb hv hp
    obtain ⟨_, hsf, hnr, _⟩ := FullBindersHold_pure_slot hBindersAll idx ent v hb hv hp
    exact ⟨hsf, hnr⟩
  have hScrubSf : dynExprListStoreFreeParam true defPure (scrubVcEnvVals binders vs) = true :=
    scrubVcEnvVals_storeFree defPure hBindersAll
  have hScrubRefs : coneDynSimRefsList allAdts.length canonDefs.length cone (scrubVcEnvVals binders vs) = true :=
    scrubVcEnvVals_coneDynSimRefs cone hBindersAll
  have hAux : ∀ {bs : List VcBinderEntry} {ws : List DynExpr},
      (∀ ent ∈ bs, ent ∈ binders) →
      FullBindersHold allAdts (eraseDefs canonDefs) binders vs bs ws →
      ConeBindersHold (coneVcAdts cone) (coneVcDynDefs cone) (dynStoreFreeDefPred (coneVcDynDefs cone))
        cone binders (vs.map (remapConeDynExpr cone)) bs (ws.map (remapConeDynExpr cone)) := by
    intro bs
    induction bs with
    | nil =>
      intro ws _ h
      cases ws with
      | nil => trivial
      | cons _ _ => exact False.elim h
    | cons ent bRest ih =>
      intro ws hSub h
      cases ws with
      | nil => exact False.elim h
      | cons w wRest =>
        rcases h with ⟨hHead, hTail⟩
        refine ⟨?_, ih (fun b hb => hSub b (List.mem_cons_of_mem _ hb)) hTail⟩
        unfold FullBinderAt at hHead
        unfold denoteVcBinderAt
        by_cases hipr : ent.isPolyOrRef = true
        · simp only [hipr, ↓reduceIte] at hHead ⊢
          rw [isDynVal_remapConeDynExpr]
          exact hHead
        · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
          have hiprF : ent.isPolyOrRef = false := Bool.eq_false_iff.mpr hipr
          cases hRhs : ent.letRhs? with
          | none =>
            simp only [hRhs] at hHead ⊢
            exact fullValPred_to_coneValPred hCone hDefs binders hPureSlot ent.predSpec hHead
          | some rhs =>
            simp only [hRhs] at hHead ⊢
            refine ⟨fullValPred_to_coneValPred hCone hDefs binders hPureSlot ent.predSpec hHead.1, ?_⟩
            obtain ⟨hRhsP, hRhsRef⟩ := hRhsPure ent (hSub ent List.mem_cons_self) hiprF rhs hRhs
            have hEqFull := hHead.2
            rw [dynSubstList_eq_scrub_of_pure vs hRhsP] at hEqFull
            unfold coneDynExpr
            rw [vcOpenDynExpr_cone_eq_scrub_of_pure hCone vs hRhsP hRhsRef,
                ← remapConeDynExprList_eq_map]
            have ⟨hSubEq, hSubRef⟩ := remapConeDynExpr_dynSubstList_and_refs hCone hScrubRefs hRhsRef
            rw [hSubEq]
            obtain ⟨hRhsSfG, _⟩ := pureBvars_of_isDynExprPureInVcEnv hRhsP
            have hSubSf : rtDynStoreFree defPure
                (dynSubstList allAdts (scrubVcEnvVals binders vs) (eraseExpr rhs)) = true :=
              dynExprStoreFreeParam_dynSubstList true defPure allAdts hScrubSf
                (dynExprStoreFreeGiven_implies_param true defPure hRhsSfG)
            exact (cone_evalPureEq_iff hCone hDefs hSubSf hSubRef).mpr hEqFull
  exact hAux (fun _ h => h) hBindersAll

private theorem remapConeDynExpr_eq_bvar_iff (cone : ReachableCone) (d : DynExpr) (bIdx : Nat) :
    remapConeDynExpr cone d = .bvar bIdx ↔ d = .bvar bIdx := by
  cases d <;> simp [remapConeDynExpr]

private theorem dynRename_eq_bvar_iff (Δ : Adts) (ρ : Nat → Nat) (d : DynExpr) (k : Nat) :
    dynRename Δ ρ d = .bvar k ↔ ∃ j, d = .bvar j ∧ ρ j = k := by
  cases d <;> simp [dynRename]

private theorem FullPathFactAt_casesMatch_bvar
    (allAdts : Adts) (canonDefs : DynDefs) (allVs : List DynExpr)
    (s : Expr) (adtId vi : Nat) (ts : List Ty) (fIdxs : List Nat) (aid bIdx : Nat)
    (hs : eraseExpr s = .bvar bIdx) :
    FullPathFactAt allAdts canonDefs allVs (.casesMatch s adtId vi ts fIdxs) aid =
      (if bIdx < allVs.length then
        dynSubstList allAdts allVs (.bvar bIdx) =
          .adtCtor adtId vi (some aid)
            (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing))
       else
        ∃ a0 a1 : Nat,
          PureRed allAdts canonDefs a0 (dynSubstList allAdts allVs (eraseExpr s)) a1
            (.adtCtor adtId vi (some aid)
              (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)))) := by
  unfold FullPathFactAt
  dsimp only
  generalize hd : eraseExpr s = d
  rw [hs] at hd
  subst hd
  by_cases hlt : bIdx < allVs.length
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

private theorem FullPathFactAt_casesMatch_non_bvar
    (allAdts : Adts) (canonDefs : DynDefs) (allVs : List DynExpr)
    (s : Expr) (adtId vi : Nat) (ts : List Ty) (fIdxs : List Nat) (aid : Nat)
    (hnb : ¬ ∃ bIdx, eraseExpr s = .bvar bIdx) :
    FullPathFactAt allAdts canonDefs allVs (.casesMatch s adtId vi ts fIdxs) aid =
      (∃ a0 a1 : Nat,
        PureRed allAdts canonDefs a0 (dynSubstList allAdts allVs (eraseExpr s)) a1
          (.adtCtor adtId vi (some aid)
            (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)))) := by
  unfold FullPathFactAt
  dsimp only
  cases hd : eraseExpr s with
  | bvar bIdx => exact absurd ⟨bIdx, hd⟩ hnb
  | _ => rfl

private theorem denoteVcPathFactAt_casesMatch_bvar
    (vcAdts : Adts) (vcDefs : DynDefs) (cone : ReachableCone) (allVs : List DynExpr)
    (s : Expr) (adtId vi : Nat) (ts : List Ty) (fIdxs : List Nat) (aid bIdx : Nat)
    (hs : coneDynExpr cone s = .bvar bIdx) :
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.casesMatch s adtId vi ts fIdxs) aid =
      (if bIdx < allVs.length then
        vcOpenDynExpr vcAdts allVs (.bvar bIdx) =
          .adtCtor (coneRemapAdt cone adtId) vi (some aid)
            (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing))
       else
        ∃ a0 a1 : Nat,
          PureRed vcAdts vcDefs a0 (vcOpenDynExpr vcAdts allVs (coneDynExpr cone s)) a1
            (.adtCtor (coneRemapAdt cone adtId) vi (some aid)
              (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)))) := by
  unfold denoteVcPathFactAt
  dsimp only
  generalize hd : coneDynExpr cone s = d
  rw [hs] at hd
  subst hd
  by_cases hlt : bIdx < allVs.length
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

private theorem denoteVcPathFactAt_casesMatch_non_bvar
    (vcAdts : Adts) (vcDefs : DynDefs) (cone : ReachableCone) (allVs : List DynExpr)
    (s : Expr) (adtId vi : Nat) (ts : List Ty) (fIdxs : List Nat) (aid : Nat)
    (hnb : ¬ ∃ bIdx, coneDynExpr cone s = .bvar bIdx) :
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.casesMatch s adtId vi ts fIdxs) aid =
      (∃ a0 a1 : Nat,
        PureRed vcAdts vcDefs a0 (vcOpenDynExpr vcAdts allVs (coneDynExpr cone s)) a1
          (.adtCtor (coneRemapAdt cone adtId) vi (some aid)
            (fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)))) := by
  unfold denoteVcPathFactAt
  dsimp only
  cases hd : coneDynExpr cone s with
  | bvar bIdx => exact absurd ⟨bIdx, hd⟩ hnb
  | _ => rfl

theorem fullPathFacts_to_conePathFacts
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    (hDefs : DynDefsStoreFreeOn (eraseDefs canonDefs) defPure)
    (binders : List VcBinderEntry) {vs : List DynExpr}
    (hBindersAll : FullBindersHold allAdts (eraseDefs canonDefs) binders vs binders vs)
    {pfs : List VcPathFact}
    (hIfPure : ∀ pol c, VcPathFact.ifCond pol c ∈ pfs →
      isExprPureInVcEnv allAdts binders defPure 0 c = true ∧
      coneDynSimRefs allAdts.length canonDefs.length cone (eraseExpr c) = true)
    (hCasesPure : ∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pfs →
      isExprPureInVcEnv allAdts binders defPure 0 s = true ∧
      coneDynSimRefs allAdts.length canonDefs.length cone (eraseExpr s) = true)
    (hFacts : FullPathFactsHold allAdts (eraseDefs canonDefs) vs pfs) :
    ConePathFactsHold (coneVcAdts cone) (coneVcDynDefs cone) cone (vs.map (remapConeDynExpr cone)) pfs := by
  have hScrubSf : dynExprListStoreFreeParam true defPure (scrubVcEnvVals binders vs) = true :=
    scrubVcEnvVals_storeFree defPure hBindersAll
  have hScrubRefs : coneDynSimRefsList allAdts.length canonDefs.length cone (scrubVcEnvVals binders vs) = true :=
    scrubVcEnvVals_coneDynSimRefs cone hBindersAll
  induction pfs with
  | nil => trivial
  | cons pf rest ih =>
    cases pf with
    | ifCond pol c =>
      rcases hFacts with ⟨hHead, hTail⟩
      refine ⟨?_, ih (fun p0 c0 hm => hIfPure p0 c0 (List.mem_cons_of_mem _ hm))
        (fun s0 a0 v0 t0 f0 hm => hCasesPure s0 a0 v0 t0 f0 (List.mem_cons_of_mem _ hm)) hTail⟩
      obtain ⟨hcP, hcRef⟩ := hIfPure pol c List.mem_cons_self
      obtain ⟨hcSfG, _⟩ := pureBvars_of_isDynExprPureInVcEnv hcP
      have hSubSf : rtDynStoreFree defPure
          (dynSubstList allAdts (scrubVcEnvVals binders vs) (eraseExpr c)) = true :=
        dynExprStoreFreeParam_dynSubstList true defPure allAdts hScrubSf
          (dynExprStoreFreeGiven_implies_param true defPure hcSfG)
      have ⟨hSubEq, hSubRef⟩ := remapConeDynExpr_dynSubstList_and_refs hCone hScrubRefs hcRef
      cases pol
      · dsimp only [FullPathFactAt] at hHead
        dsimp only [denoteVcPathFactAt]
        rw [dynSubstList_eq_scrub_of_pure vs hcP] at hHead
        unfold coneDynExpr
        rw [vcOpenDynExpr_cone_eq_scrub_of_pure hCone vs hcP hcRef,
            ← remapConeDynExprList_eq_map, hSubEq]
        exact (cone_evalPureFalse_iff hCone hDefs hSubSf hSubRef).mpr hHead
      · dsimp only [FullPathFactAt] at hHead
        dsimp only [denoteVcPathFactAt]
        rw [dynSubstList_eq_scrub_of_pure vs hcP] at hHead
        unfold coneDynExpr
        rw [vcOpenDynExpr_cone_eq_scrub_of_pure hCone vs hcP hcRef,
            ← remapConeDynExprList_eq_map, hSubEq]
        exact (cone_evalPureTrue_iff hCone hDefs hSubSf hSubRef).mpr hHead
    | casesMatch s adtId vi ts fIdxs =>
      rcases hFacts with ⟨⟨aid, hHead⟩, hTail⟩
      refine ⟨⟨aid, ?_⟩, ih (fun p0 c0 hm => hIfPure p0 c0 (List.mem_cons_of_mem _ hm))
        (fun s0 a0 v0 t0 f0 hm => hCasesPure s0 a0 v0 t0 f0 (List.mem_cons_of_mem _ hm)) hTail⟩
      obtain ⟨hsP, hsRef⟩ := hCasesPure s adtId vi ts fIdxs List.mem_cons_self
      obtain ⟨hsSfG, _⟩ := pureBvars_of_isDynExprPureInVcEnv hsP
      have hFieldsCone :
          fIdxs.map (fun idx =>
            if h : idx < (vs.map (remapConeDynExpr cone)).length then
              (vs.map (remapConeDynExpr cone))[idx]
            else .lit .nothing) =
          remapConeDynExprList cone
            (fIdxs.map (fun idx => if h : idx < vs.length then vs[idx] else .lit .nothing)) := by
        rw [remapConeDynExprList_eq_map, List.map_map]
        refine List.map_congr_left (fun idx _ => ?_)
        dsimp only [Function.comp]
        by_cases hlt : idx < vs.length
        · have hltM : idx < (vs.map (remapConeDynExpr cone)).length := by simp [hlt]
          simp only [hlt, hltM, ↓reduceDIte, List.getElem_map]
        · have hltM : ¬ (idx < (vs.map (remapConeDynExpr cone)).length) := by simp [hlt]
          simp only [hlt, hltM, ↓reduceDIte, remapConeDynExpr]
      have hPureRedTransfer :
          (∃ a0 a1 : Nat,
            PureRed allAdts (eraseDefs canonDefs) a0 (dynSubstList allAdts vs (eraseExpr s)) a1
              (.adtCtor adtId vi (some aid)
                (fIdxs.map (fun idx => if h : idx < vs.length then vs[idx] else .lit .nothing)))) →
          ∃ a0 a1 : Nat,
            PureRed (coneVcAdts cone) (coneVcDynDefs cone) a0
              (vcOpenDynExpr (coneVcAdts cone) (vs.map (remapConeDynExpr cone)) (coneDynExpr cone s)) a1
              (.adtCtor (coneRemapAdt cone adtId) vi (some aid)
                (fIdxs.map (fun idx =>
                  if h : idx < (vs.map (remapConeDynExpr cone)).length then
                    (vs.map (remapConeDynExpr cone))[idx]
                  else .lit .nothing))) := by
        rintro ⟨a0, a1, hRed⟩
        rw [dynSubstList_eq_scrub_of_pure vs hsP] at hRed
        have hSubSf : rtDynStoreFree defPure
            (dynSubstList allAdts (scrubVcEnvVals binders vs) (eraseExpr s)) = true :=
          dynExprStoreFreeParam_dynSubstList true defPure allAdts hScrubSf
            (dynExprStoreFreeGiven_implies_param true defPure hsSfG)
        have ⟨hSubEq, hSubRef⟩ := remapConeDynExpr_dynSubstList_and_refs hCone hScrubRefs hsRef
        refine ⟨a0, a1, ?_⟩
        unfold coneDynExpr
        rw [vcOpenDynExpr_cone_eq_scrub_of_pure hCone vs hsP hsRef,
            ← remapConeDynExprList_eq_map, hSubEq, hFieldsCone]
        exact cone_pureRed_to_cone hCone hDefs hSubSf hSubRef hRed
      by_cases hIsBvar : ∃ bIdx, eraseExpr s = .bvar bIdx
      · rcases hIsBvar with ⟨bIdx, hsDyn⟩
        have hConeBvar : coneDynExpr cone s = .bvar bIdx := by
          unfold coneDynExpr; rw [hsDyn]; rfl
        rw [FullPathFactAt_casesMatch_bvar _ _ _ _ _ _ _ _ _ _ hsDyn] at hHead
        rw [denoteVcPathFactAt_casesMatch_bvar _ _ _ _ _ _ _ _ _ _ _ hConeBvar]
        by_cases hlt : bIdx < vs.length
        · have hltM : bIdx < (vs.map (remapConeDynExpr cone)).length := by simp [hlt]
          simp only [hlt, hltM, ↓reduceIte] at hHead ⊢
          rw [vcOpenDynExpr_eq_dynSubstList]
          dsimp only [dynSubstList, dynSubst, dynSubstEnv] at hHead ⊢
          simp only [hlt, hltM, ↓reduceDIte] at hHead ⊢
          rw [List.getElem_map, hFieldsCone]
          exact congrArg (remapConeDynExpr cone) hHead
        · have hltM : ¬ (bIdx < (vs.map (remapConeDynExpr cone)).length) := by simp [hlt]
          simp only [hlt, hltM, ↓reduceIte] at hHead ⊢
          exact hPureRedTransfer hHead
      · have hNotConeBvar : ¬ ∃ bIdx, coneDynExpr cone s = .bvar bIdx := by
          rintro ⟨k, hk⟩
          unfold coneDynExpr at hk
          exact hIsBvar ⟨k, (remapConeDynExpr_eq_bvar_iff cone _ k).mp hk⟩
        rw [FullPathFactAt_casesMatch_non_bvar _ _ _ _ _ _ _ _ _ hIsBvar] at hHead
        rw [denoteVcPathFactAt_casesMatch_non_bvar _ _ _ _ _ _ _ _ _ _ hNotConeBvar]
        exact hPureRedTransfer hHead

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

@[simp] theorem isPureValPredSpec_renameValPredSpec (ρ : Nat → Nat) :
    ∀ (spec : ValPredSpec), isPureValPredSpec (renameValPredSpec ρ spec) = isPureValPredSpec spec
  | .num | .str | .bool | .nothing | .anyVal
  | .adtOther _ _ _ | .record _ | .recordSeedOnly _ => rfl
  | .list _ _ ep => isPureValPredSpec_renameValPredSpec ρ ep
  | .refine base _ _ _ => isPureValPredSpec_renameValPredSpec ρ base

@[simp] theorem isPureVcBinder_pruneRenameBinder (Δ : Adts) (ρ : Nat → Nat) (ent : VcBinderEntry) :
    isPureVcBinder (pruneRenameBinder Δ ρ ent) = isPureVcBinder ent := by
  simp [pruneRenameBinder, isPureVcBinder]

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
    (rawVs subVs : List DynExpr)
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
          | some _ => simp
      · have hOut := hRhoOut idx hge
        have hne1 : newEnv[ρ idx]? = none := List.getElem?_eq_none (by omega)
        have hne2 : env[idx]? = none := List.getElem?_eq_none (by omega)
        rw [hne1, hne2]

mutual
private theorem FullValPredHolds_prune_iff
    (allAdts : Adts) (canonDefs : DynDefs)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry) (rawVs subVs : List DynExpr)
    (hEnvLen : env.length = n) (hNewEnvLen : newEnv.length = nextIdx)
    (hRawLen : rawVs.length = n) (hSubLen : subVs.length = nextIdx)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧
      newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) ∧
      subVs[ρ idx]? = rawVs[idx]?)
    (hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx) :
    ∀ (spec : ValPredSpec) (acc : List Nat) (x : DynExpr),
      (∀ b ∈ collectValPredBvars spec acc, n ≤ b ∨ live b = true) →
      (FullValPredHolds allAdts canonDefs newEnv subVs (renameValPredSpec ρ spec) x ↔
       FullValPredHolds allAdts canonDefs env rawVs spec x)
  | .num | .str | .bool | .nothing | .anyVal => fun _ _ _ => Iff.rfl
  | .adtOther _ _ _ | .recordSeedOnly _ => fun _ _ _ => Iff.rfl
  | .list adtId elemTy elemPred => fun acc x hB => by
    dsimp only [renameValPredSpec, FullValPredHolds]
    constructor
    · intro h
      induction h with
      | empty aid => exact .empty aid
      | @link aid hd tl hhd _ iht =>
        exact .link aid
          ((FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
            hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut elemPred acc hd hB).mp hhd)
          iht
    · intro h
      induction h with
      | empty aid => exact .empty aid
      | @link aid hd tl hhd _ iht =>
        exact .link aid
          ((FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
            hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut elemPred acc hd hB).mpr hhd)
          iht
  | .record [] => fun _ _ _ => Iff.rfl
  | .record (f :: fs) => fun acc r hB => by
    dsimp only [renameValPredSpec, renameValPredSpecFields]
    rcases f with ⟨fnm, fp⟩
    dsimp only [renameValPredSpecFields, FullValPredHolds]
    exact and_congr Iff.rfl
      (FullValPredRecordFieldsHold_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
        hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut ((fnm, fp) :: fs) acc r hB)
  | .refine base none tyArgs valArgs => fun acc x hB => by
    dsimp only [collectValPredBvars] at hB
    obtain ⟨hBaseB, _⟩ := foldl_valPredArgs_mem valArgs (collectValPredBvars base acc) hB
    dsimp only [renameValPredSpec, FullValPredHolds]
    exact FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut base acc x hBaseB
  | .refine base (some predDefIdx) tyArgs valArgs => fun acc x hB => by
    dsimp only [collectValPredBvars] at hB
    obtain ⟨hBaseB, hVasB⟩ := foldl_valPredArgs_mem valArgs (collectValPredBvars base acc) hB
    rw [renameValPredSpec_refine_eq]
    dsimp only [FullValPredHolds]
    rw [isPureValPredSpec_renameValPredSpec]
    have hBaseIff := FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
      hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut base acc x hBaseB
    by_cases hnp : (!isPureValPredSpec base) = true
    · simp only [hnp, ↓reduceIte]
      exact hBaseIff
    · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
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
    (allAdts : Adts) (canonDefs : DynDefs)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry) (rawVs subVs : List DynExpr)
    (hEnvLen : env.length = n) (hNewEnvLen : newEnv.length = nextIdx)
    (hRawLen : rawVs.length = n) (hSubLen : subVs.length = nextIdx)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧
      newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) ∧
      subVs[ρ idx]? = rawVs[idx]?)
    (hRhoOut : ∀ idx, n ≤ idx → nextIdx ≤ ρ idx) :
    ∀ (fs : List (PString × ValPredSpec)) (acc : List Nat) (r : DynExpr),
      (∀ b ∈ collectValPredBvarsFields fs acc, n ≤ b ∨ live b = true) →
      (FullValPredRecordFieldsHold allAdts canonDefs newEnv subVs (renameValPredSpecFields ρ fs) r ↔
       FullValPredRecordFieldsHold allAdts canonDefs env rawVs fs r)
  | [], _, _, _ => Iff.rfl
  | [(fnm, fp)], acc, r, hB => by
    dsimp only [collectValPredBvarsFields] at hB
    dsimp only [renameValPredSpecFields, FullValPredRecordFieldsHold]
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hB).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hB).mpr hfp⟩
  | (fnm, fp) :: f2 :: rest, acc, r, hB => by
    dsimp only [collectValPredBvarsFields] at hB
    have hHeadB : ∀ b ∈ collectValPredBvars fp acc, n ≤ b ∨ live b = true :=
      fun b hb => hB b (mem_collectValPredBvarsFields_acc (f2 :: rest) _ hb)
    rcases f2 with ⟨fnm2, fp2⟩
    dsimp only [renameValPredSpecFields, FullValPredRecordFieldsHold]
    refine and_congr ?_
      (FullValPredRecordFieldsHold_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
        hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut ((fnm2, fp2) :: rest) _ r hB)
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hHeadB).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live env newEnv rawVs subVs
          hEnvLen hNewEnvLen hRawLen hSubLen hRhoIn hRhoOut fp acc fv hHeadB).mpr hfp⟩
end

theorem FullBindersHold_iff_forall_getElem?
    (allAdts : Adts) (canonDefs : DynDefs)
    (allB : List VcBinderEntry) (allV : List DynExpr)
    {bs : List VcBinderEntry} {vs : List DynExpr}
    (h : bs.length = vs.length) :
    FullBindersHold allAdts canonDefs allB allV bs vs ↔
      ∀ (p : Nat) ent v, bs[p]? = some ent → vs[p]? = some v →
        FullBinderAt allAdts canonDefs allB allV ent v := by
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
    (allAdts : Adts) (canonDefs : DynDefs) (allVs : List DynExpr) :
    ∀ (pfs : List VcPathFact),
      FullPathFactsHold allAdts canonDefs allVs pfs ↔
      ∀ pf ∈ pfs, ∃ aid, FullPathFactAt allAdts canonDefs allVs pf aid
  | [] => ⟨fun _ _ hm => (nomatch hm), fun _ => trivial⟩
  | .ifCond pol c :: rest => by
    dsimp only [FullPathFactsHold]
    rw [FullPathFactsHold_iff_forall_mem allAdts canonDefs allVs rest]
    constructor
    · rintro ⟨h0, hTail⟩ pf hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨0, h0⟩
      · exact hTail pf hmem
    · intro hall
      obtain ⟨_, h0⟩ := hall (.ifCond pol c) List.mem_cons_self
      refine ⟨?_, fun pf hm => hall pf (List.mem_cons_of_mem _ hm)⟩
      cases pol <;> exact h0
  | .casesMatch s adtId vi ts fIdxs :: rest => by
    dsimp only [FullPathFactsHold]
    rw [FullPathFactsHold_iff_forall_mem allAdts canonDefs allVs rest]
    constructor
    · rintro ⟨h0, hTail⟩ pf hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact h0
      · exact hTail pf hmem
    · intro hall
      exact ⟨hall (.casesMatch s adtId vi ts fIdxs) List.mem_cons_self,
        fun pf hm => hall pf (List.mem_cons_of_mem _ hm)⟩

private theorem dynSubstList_prune_eq0
    (allAdts : Adts) (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List DynExpr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → dynSubstEnv subVs (ρ j) = dynSubstEnv rawVs j)
    {e : Expr}
    (he : ∀ b ∈ collectFreeBvars allAdts 0 e [], n ≤ b ∨ live b = true) :
    dynSubstList allAdts subVs (eraseExpr (vcRenameExpr allAdts ρ e)) =
      dynSubstList allAdts rawVs (eraseExpr e) := by
  unfold dynSubstList
  rw [eraseExpr_vcRenameExpr, dynSubst_dynRename]
  refine dynSubst_congr_of_collectDynFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (eraseExpr e) 0 [] _ _ he ?_
  exact ⟨fun i hi => by omega, fun i _ hP => by simpa using hAgree i hP⟩

private theorem dynSubstList_prune_eq1_cons
    (allAdts : Adts) (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List DynExpr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → dynSubstEnv subVs (ρ j) = dynSubstEnv rawVs j)
    (w : DynExpr) {cond : Expr}
    (hc : ∀ b ∈ collectFreeBvars allAdts 1 cond [], n ≤ b ∨ live b = true) :
    dynSubstList allAdts (w :: subVs) (eraseExpr (vcRenameExpr allAdts (vcLiftRen 1 ρ) cond)) =
      dynSubstList allAdts (w :: rawVs) (eraseExpr cond) := by
  unfold dynSubstList
  rw [eraseExpr_vcRenameExpr, vcLiftRen_eq_liftRen, dynSubst_dynRename]
  refine dynSubst_congr_of_collectDynFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (eraseExpr cond) 1 [] _ _ hc ?_
  refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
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
      rw [hlr, dynSubstEnv_cons_succ, dynSubstEnv_cons_succ]
      exact hAgree j (by simpa using hP)

private theorem dynSubstList_prune_let_eq
    (allAdts : Adts) (n : Nat) (live : Nat → Bool) (ρ : Nat → Nat)
    (rawVs subVs : List DynExpr)
    (hAgree : ∀ j, n ≤ j ∨ live j = true → dynSubstEnv subVs (ρ j) = dynSubstEnv rawVs j)
    {val cond : Expr}
    (hv : ∀ b ∈ collectFreeBvars allAdts 0 val [], n ≤ b ∨ live b = true)
    (hc : ∀ b ∈ collectFreeBvars allAdts 1 cond [], n ≤ b ∨ live b = true) :
    dynSubstList allAdts subVs
        (.let_ (eraseExpr (vcRenameExpr allAdts ρ val))
               (eraseExpr (vcRenameExpr allAdts (vcLiftRen 1 ρ) cond))) =
      dynSubstList allAdts rawVs (.let_ (eraseExpr val) (eraseExpr cond)) := by
  have hValEq := dynSubstList_prune_eq0 allAdts n live ρ rawVs subVs hAgree hv
  unfold dynSubstList at hValEq ⊢
  dsimp only [dynSubst]
  rw [hValEq]
  congr 1
  rw [eraseExpr_vcRenameExpr, vcLiftRen_eq_liftRen, dynSubst_dynRename]
  refine dynSubst_congr_of_collectDynFreeBvars allAdts (fun j => n ≤ j ∨ live j = true)
    (eraseExpr cond) 1 [] _ _ hc ?_
  refine ⟨fun i hi => ?_, fun i hi hP => ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · cases i with
    | zero => omega
    | succ j =>
      unfold dynLiftN liftRen
      have hnj : ¬ (j + 1 < 1) := by omega
      have hnr : ¬ (1 + ρ j < 1) := by omega
      have hs1 : j + 1 - 1 = j := by omega
      have hs2 : 1 + ρ j - 1 = ρ j := by omega
      simp only [hnj, hnr, ↓reduceIte, hs1, hs2]
      exact congrArg (dynRename allAdts (fun m => m + 1)) (hAgree j (by simpa using hP))

private theorem dynExprStoreFreeGiven_dynRename (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) (d : DynExpr) :
    dynExprStoreFreeGiven defPure (dynRename Δ ρ d) = dynExprStoreFreeGiven defPure d := by
  rw [← dynExprStoreFreeParam_false_eq, ← dynExprStoreFreeParam_false_eq]
  exact dynExprStoreFreeParam_dynRename false defPure Δ ρ d

private theorem isDynExprPureInVcEnv_prune
    (allAdts : Adts) (defPure : Nat → Bool)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry)
    (hEnvLen : env.length = n)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧ newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ))
    (cutoff : Nat) (d : DynExpr)
    (hLive : ∀ b ∈ collectDynFreeBvars allAdts cutoff d [], n ≤ b ∨ live b = true)
    (hPure : isDynExprPureInVcEnv allAdts env defPure cutoff d = true) :
    isDynExprPureInVcEnv allAdts newEnv defPure cutoff (dynRename allAdts (liftRen cutoff ρ) d) = true := by
  obtain ⟨hsf, hB⟩ := pureBvars_of_isDynExprPureInVcEnv hPure
  unfold isDynExprPureInVcEnv
  rw [Bool.and_eq_true, dynExprStoreFreeGiven_dynRename, List.all_eq_true]
  refine ⟨hsf, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_collectDynFreeBvars_dynRename allAdts ρ d cutoff x hx
  obtain ⟨ent, hent, hpEnt⟩ := hB y hy
  have hyLt : y < n := by
    have := (List.getElem?_eq_some_iff.mp hent).1
    omega
  have hyLive : live y = true := (hLive y hy).elim (fun _ => by omega) id
  obtain ⟨_, hne⟩ := hRhoIn y hyLt hyLive
  rw [hne, hent]
  simp [hpEnt]

private theorem isDynExprPureInVcEnv_prune0
    (allAdts : Adts) (defPure : Nat → Bool)
    (n nextIdx : Nat) (ρ : Nat → Nat) (live : Nat → Bool)
    (env newEnv : List VcBinderEntry)
    (hEnvLen : env.length = n)
    (hRhoIn : ∀ idx, idx < n → live idx = true →
      ρ idx < nextIdx ∧ newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ))
    (d : DynExpr)
    (hLive : ∀ b ∈ collectDynFreeBvars allAdts 0 d [], n ≤ b ∨ live b = true)
    (hPure : isDynExprPureInVcEnv allAdts env defPure 0 d = true) :
    isDynExprPureInVcEnv allAdts newEnv defPure 0 (dynRename allAdts ρ d) = true := by
  have h := isDynExprPureInVcEnv_prune allAdts defPure n nextIdx ρ live env newEnv hEnvLen hRhoIn 0 d hLive hPure
  rwa [liftRen_zero] at h

theorem pruneDeadAnonBinders_sound
    (allAdts : Adts) (canonDefs : DynDefs) (defPure : Nat → Bool)
    (env : List VcBinderEntry) (purePathFacts : List VcPathFact)
    (isValPure : Bool)
    (canonValExpr canonCondExpr : Expr) (actualPred : ValPredSpec)
    {rawVs : List DynExpr}
    (hLen : rawVs.length = env.length)
    (hBinders : FullBindersHold allAdts canonDefs env rawVs env rawVs)
    (hFacts : FullPathFactsHold allAdts canonDefs rawVs purePathFacts) :
    let res := pruneDeadAnonBinders allAdts env purePathFacts isValPure canonValExpr canonCondExpr actualPred
    let newEnv := res.1
    let newFacts := res.2.1
    let newVal := res.2.2.1
    let newCond := res.2.2.2.1
    let newActualPred := res.2.2.2.2
    ∃ subVs : List DynExpr,
      subVs.length = newEnv.length ∧
      (∀ v ∈ subVs, v ∈ rawVs) ∧
      FullBindersHold allAdts canonDefs newEnv subVs newEnv subVs ∧
      FullPathFactsHold allAdts canonDefs subVs newFacts ∧
      ((∀ ent ∈ env, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
          isExprPureInVcEnv allAdts env defPure 0 rhs = true) →
        ∀ ent ∈ newEnv, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
          isExprPureInVcEnv allAdts newEnv defPure 0 rhs = true) ∧
      ((∀ pol c, VcPathFact.ifCond pol c ∈ purePathFacts →
          isExprPureInVcEnv allAdts env defPure 0 c = true) →
        ∀ pol c, VcPathFact.ifCond pol c ∈ newFacts →
          isExprPureInVcEnv allAdts newEnv defPure 0 c = true) ∧
      ((∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ purePathFacts →
          isExprPureInVcEnv allAdts env defPure 0 s = true) →
        ∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ newFacts →
          isExprPureInVcEnv allAdts newEnv defPure 0 s = true) ∧
      (isValPure = true → isExprPureInVcEnv allAdts env defPure 0 canonValExpr = true →
        isExprPureInVcEnv allAdts newEnv defPure 0 newVal = true) ∧
      (isExprPureInVcEnv allAdts env defPure 1 canonCondExpr = true →
        isExprPureInVcEnv allAdts newEnv defPure 1 newCond = true) ∧
      (isValPure = true →
        dynSubstList allAdts subVs (.let_ (eraseExpr newVal) (eraseExpr newCond)) =
          dynSubstList allAdts rawVs (.let_ (eraseExpr canonValExpr) (eraseExpr canonCondExpr))) ∧
      (isValPure = false →
        ∀ w, FullValPredHolds allAdts canonDefs env rawVs actualPred w →
          FullValPredHolds allAdts canonDefs newEnv subVs newActualPred w) ∧
      (∀ w, dynSubstList allAdts (w :: subVs) (eraseExpr newCond) =
          dynSubstList allAdts (w :: rawVs) (eraseExpr canonCondExpr)) := by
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
        have hRhoInEnv : ∀ idx, idx < n → live idx = true →
            ρ idx < nextIdx ∧ newEnv[ρ idx]? = (env[idx]?).map (pruneRenameBinder allAdts ρ) :=
          fun idx hlt hlv => ⟨(hRhoIn idx hlt hlv).1, (hRhoIn idx hlt hlv).2.1⟩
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
        have hAgree : ∀ j, n ≤ j ∨ live j = true → dynSubstEnv subVs (ρ j) = dynSubstEnv rawVs j := by
          intro j hj
          rcases Nat.lt_or_ge j n with hlt | hge
          · have hlv : live j = true := hj.elim (fun _ => by omega) id
            obtain ⟨hrLt, _, hsv⟩ := hRhoIn j hlt hlv
            unfold dynSubstEnv
            have hrSub : ρ j < subVs.length := by omega
            have hjRaw : j < rawVs.length := by omega
            simp only [hrSub, hjRaw, ↓reduceDIte]
            rw [List.getElem?_eq_getElem hrSub, List.getElem?_eq_getElem hjRaw, Option.some.injEq] at hsv
            exact hsv
          · have hrOut := hRhoOut j hge
            have hrEq := hRhoOutEq j hge
            unfold dynSubstEnv
            have hnSub : ¬ (ρ j < subVs.length) := by omega
            have hnRaw : ¬ (j < rawVs.length) := by omega
            simp only [hnSub, hnRaw, ↓reduceDIte]
            refine congrArg DynExpr.bvar ?_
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
        have hRawForall := (FullBindersHold_iff_forall_getElem? allAdts canonDefs env rawVs hLen.symm).mp hBinders
        have hNewBinders : FullBindersHold allAdts canonDefs newEnv subVs newEnv subVs := by
          rw [FullBindersHold_iff_forall_getElem? allAdts canonDefs newEnv subVs (hNewEnvLen.trans hSubLen.symm)]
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
              have hPredIff := FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live
                env newEnv rawVs subVs rfl hNewEnvLen hLen hSubLen hRhoIn hRhoOut ent.predSpec [] v hClRow.1
              cases hRhs : ent.letRhs? with
              | none =>
                simp only [hRhs, Option.map] at hOrigB ⊢
                exact hPredIff.mpr hOrigB
              | some rhs =>
                simp only [hRhs, Option.map] at hOrigB ⊢
                simp only [hRhs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hClRow
                refine ⟨hPredIff.mpr hOrigB.1, ?_⟩
                rw [dynSubstList_prune_eq0 allAdts n live ρ rawVs subVs hAgree hClRow.2]
                exact hOrigB.2
        have hFactsForall := (FullPathFactsHold_iff_forall_mem allAdts canonDefs rawVs purePathFacts).mp hFacts
        have hNewFacts : FullPathFactsHold allAdts canonDefs subVs newFacts := by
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
                 rw [dynSubstList_prune_eq0 allAdts n live ρ rawVs subVs hAgree hPfCl0]
                 exact hOrigPf)
            | casesMatch s adtId vi ts fIdxs =>
              dsimp only [pathFactFreeBvars] at hPfCl0
              obtain ⟨hScrutCl, hFIdxsCl⟩ := foldl_nat_dedup_mem fIdxs (collectFreeBvars allAdts 0 s []) hPfCl0
              unfold pruneRenamePathFact
              have hScrutEq := dynSubstList_prune_eq0 allAdts n live ρ rawVs subVs hAgree hScrutCl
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
              by_cases hIsBvar : ∃ bIdx, eraseExpr s = .bvar bIdx
              · rcases hIsBvar with ⟨bIdx, hsDyn⟩
                have hRenBvar : eraseExpr (vcRenameExpr allAdts ρ s) = .bvar (ρ bIdx) := by
                  rw [eraseExpr_vcRenameExpr, hsDyn]; rfl
                rw [FullPathFactAt_casesMatch_bvar _ _ _ _ _ _ _ _ _ _ hsDyn] at hOrigPf
                rw [FullPathFactAt_casesMatch_bvar _ _ _ _ _ _ _ _ _ _ hRenBvar]
                unfold collectFreeBvars at hScrutCl
                rw [hsDyn] at hScrutCl
                have hbCl := hScrutCl bIdx (bvar_mem_collectDynFreeBvars allAdts 0 bIdx [] (Nat.zero_le _))
                rcases Nat.lt_or_ge bIdx n with hlt | hge
                · have hlv : live bIdx = true := hbCl.elim (fun _ => by omega) id
                  obtain ⟨hrLt, _, _⟩ := hRhoIn bIdx hlt hlv
                  have hrSub : ρ bIdx < subVs.length := by omega
                  have hbRaw : bIdx < rawVs.length := by omega
                  simp only [hrSub, hbRaw, ↓reduceIte] at hOrigPf ⊢
                  have hSubBvar : dynSubstList allAdts subVs (.bvar (ρ bIdx)) =
                      dynSubstList allAdts rawVs (.bvar bIdx) := by
                    dsimp only [dynSubstList, dynSubst]
                    exact hAgree bIdx (Or.inr hlv)
                  rw [hSubBvar, hFieldsEq]
                  exact hOrigPf
                · have hrOut := hRhoOut bIdx hge
                  have hnSub : ¬ (ρ bIdx < subVs.length) := by omega
                  have hnRaw : ¬ (bIdx < rawVs.length) := by omega
                  simp only [hnSub, hnRaw, ↓reduceIte] at hOrigPf ⊢
                  rw [hScrutEq, hFieldsEq]
                  exact hOrigPf
              · have hNotRenBvar : ¬ ∃ k, eraseExpr (vcRenameExpr allAdts ρ s) = .bvar k := by
                  rintro ⟨k, hk⟩
                  rw [eraseExpr_vcRenameExpr, dynRename_eq_bvar_iff] at hk
                  rcases hk with ⟨j, hj, _⟩
                  exact hIsBvar ⟨j, hj⟩
                rw [FullPathFactAt_casesMatch_non_bvar _ _ _ _ _ _ _ _ _ hIsBvar] at hOrigPf
                rw [FullPathFactAt_casesMatch_non_bvar _ _ _ _ _ _ _ _ _ hNotRenBvar]
                rw [hScrutEq, hFieldsEq]
                exact hOrigPf
        refine ⟨subVs, hSubLen.trans hNewEnvLen.symm, fun v hv => filterMap_mem_raw rawVs keptIndices hv,
          hNewBinders, hNewFacts, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hRhsPure ent hMem hnp rhs hrhs
          rcases List.mem_filterMap.mp hMem with ⟨idx, hIdxKept, hMap⟩
          obtain ⟨p, hpGet⟩ := List.mem_iff_getElem?.mp hIdxKept
          have hpLt : p < keptIndices.length := (List.getElem?_eq_some_iff.mp hpGet).1
          obtain ⟨idx0, hk0, _, hIdxLt, hIdxLive, _⟩ := hKeptSpec p hpLt
          rw [hpGet] at hk0
          rcases Option.some.inj hk0 with rfl
          simp only [Nat.zero_add] at hIdxLt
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
              have hClRow := hBindersCl idx (List.mem_range.mpr hIdxLt)
              have hIdxLive' : liveArr.getD idx false = true := hIdxLive
              simp only [hIdxLive', Bool.not_true, Bool.false_eq_true, false_or, hEnt, Bool.and_eq_true,
                hOrigRhs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hClRow
              unfold isExprPureInVcEnv
              rw [eraseExpr_vcRenameExpr]
              exact isDynExprPureInVcEnv_prune0 allAdts defPure n nextIdx ρ live env newEnv
                rfl hRhoInEnv (eraseExpr origRhs) hClRow.2
                (hRhsPure origEnt (List.mem_of_getElem? hEnt) hnp origRhs hOrigRhs)
        · intro hIfPure pol c hMem
          change VcPathFact.ifCond pol c ∈ newFacts at hMem
          rcases List.mem_filterMap.mp hMem with ⟨pf, hOrigMem, hFm⟩
          by_cases hIrrel : (!(isPathFactRelevant n live (pathFactFreeBvars allAdts pf))) = true
          · simp only [hIrrel, ↓reduceIte] at hFm; cases hFm
          · simp only [hIrrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hFm
            have hRel : isPathFactRelevant n live (pathFactFreeBvars allAdts pf) = true := by
              revert hIrrel
              cases isPathFactRelevant n live (pathFactFreeBvars allAdts pf) <;> simp
            have hRel' : isPathFactRelevant env.length (fun i => liveArr.getD i false) (pathFactFreeBvars allAdts pf) = true := hRel
            have hPfCl0 := hFactsCl pf hOrigMem
            simp only [hRel', Bool.not_true, Bool.false_eq_true, false_or] at hPfCl0
            cases pf with
            | casesMatch _ _ _ _ _ => cases hFm
            | ifCond pol0 c0 =>
              dsimp only [pruneRenamePathFact] at hFm
              rcases VcPathFact.ifCond.inj hFm with ⟨rfl, rfl⟩
              unfold isExprPureInVcEnv
              rw [eraseExpr_vcRenameExpr]
              exact isDynExprPureInVcEnv_prune0 allAdts defPure n nextIdx ρ live env newEnv
                rfl hRhoInEnv (eraseExpr c0) hPfCl0 (hIfPure pol0 c0 hOrigMem)
        · intro hCasesPure s aid vi ts fIdxs hMem
          change VcPathFact.casesMatch s aid vi ts fIdxs ∈ newFacts at hMem
          rcases List.mem_filterMap.mp hMem with ⟨pf, hOrigMem, hFm⟩
          by_cases hIrrel : (!(isPathFactRelevant n live (pathFactFreeBvars allAdts pf))) = true
          · simp only [hIrrel, ↓reduceIte] at hFm; cases hFm
          · simp only [hIrrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hFm
            have hRel : isPathFactRelevant n live (pathFactFreeBvars allAdts pf) = true := by
              revert hIrrel
              cases isPathFactRelevant n live (pathFactFreeBvars allAdts pf) <;> simp
            have hRel' : isPathFactRelevant env.length (fun i => liveArr.getD i false) (pathFactFreeBvars allAdts pf) = true := hRel
            have hPfCl0 := hFactsCl pf hOrigMem
            simp only [hRel', Bool.not_true, Bool.false_eq_true, false_or] at hPfCl0
            cases pf with
            | ifCond _ _ => cases hFm
            | casesMatch s0 aid0 vi0 ts0 f0 =>
              dsimp only [pruneRenamePathFact] at hFm
              rcases VcPathFact.casesMatch.inj hFm with ⟨rfl, rfl, rfl, rfl, rfl⟩
              dsimp only [pathFactFreeBvars] at hPfCl0
              obtain ⟨hScrutCl, _⟩ := foldl_nat_dedup_mem f0 (collectFreeBvars allAdts 0 s0 []) hPfCl0
              unfold isExprPureInVcEnv
              rw [eraseExpr_vcRenameExpr]
              exact isDynExprPureInVcEnv_prune0 allAdts defPure n nextIdx ρ live env newEnv
                rfl hRhoInEnv (eraseExpr s0) hScrutCl (hCasesPure s0 aid0 vi0 ts0 f0 hOrigMem)
        · intro hvp hPure
          simp only [hvp, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hValOrPredCl
          unfold isExprPureInVcEnv
          rw [eraseExpr_vcRenameExpr]
          exact isDynExprPureInVcEnv_prune0 allAdts defPure n nextIdx ρ live env newEnv
            rfl hRhoInEnv (eraseExpr canonValExpr) hValOrPredCl hPure
        · intro hPure
          unfold isExprPureInVcEnv
          rw [eraseExpr_vcRenameExpr, vcLiftRen_eq_liftRen]
          exact isDynExprPureInVcEnv_prune allAdts defPure n nextIdx ρ live env newEnv
            rfl hRhoInEnv 1 (eraseExpr canonCondExpr) hCondCl hPure
        · intro hvp
          simp only [hvp, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hValOrPredCl
          exact dynSubstList_prune_let_eq allAdts n live ρ rawVs subVs hAgree hValOrPredCl hCondCl
        · intro hvp w hw
          simp only [hvp, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hValOrPredCl
          exact (FullValPredHolds_prune_iff allAdts canonDefs n nextIdx ρ live
            env newEnv rawVs subVs rfl hNewEnvLen hLen hSubLen hRhoIn hRhoOut actualPred [] w hValOrPredCl).mpr hw
        · intro w
          exact dynSubstList_prune_eq1_cons allAdts n live ρ rawVs subVs hAgree w hCondCl

private theorem filterEnvPureRhsAux_length (Δ : Adts) (allEnv : List VcBinderEntry) (defPure : Nat → Bool) :
    ∀ (es : List VcBinderEntry), (filterEnvPureRhsAux Δ allEnv defPure es).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (filterEnvPureRhsAux_length Δ allEnv defPure rest)

theorem filterEnvPureRhs_length (Δ : Adts) (defPure : Nat → Bool) (env : List VcBinderEntry) :
    (filterEnvPureRhs Δ defPure env).length = env.length :=
  filterEnvPureRhsAux_length Δ env defPure env

private theorem filterEnvPureRhsAux_isPureVcBinder (Δ : Adts) (allEnv : List VcBinderEntry) (defPure : Nat → Bool) :
    ∀ (es : List VcBinderEntry) (i : Nat),
      ((filterEnvPureRhsAux Δ allEnv defPure es)[i]?).map isPureVcBinder =
        (es[i]?).map isPureVcBinder
  | [], _ => rfl
  | ent :: rest, 0 => by
    dsimp only [filterEnvPureRhsAux, List.getElem?_cons_zero]
    cases ent.letRhs? with
    | none => rfl
    | some _ => by_cases h : ent.isPolyOrRef <;> simp [h, isPureVcBinder]
  | _ :: rest, j + 1 => filterEnvPureRhsAux_isPureVcBinder Δ allEnv defPure rest j

theorem isDynExprPureInVcEnv_filterEnvPureRhs
    (Δ : Adts) (defPure : Nat → Bool) (env : List VcBinderEntry) (cutoff : Nat) (d : DynExpr) :
    isDynExprPureInVcEnv Δ (filterEnvPureRhs Δ defPure env) defPure cutoff d =
      isDynExprPureInVcEnv Δ env defPure cutoff d := by
  unfold isDynExprPureInVcEnv filterEnvPureRhs
  congr 1
  congr 1
  funext j
  have hg := filterEnvPureRhsAux_isPureVcBinder Δ env defPure env j
  cases h1 : (filterEnvPureRhsAux Δ env defPure env)[j]? with
  | none =>
    rw [h1] at hg
    cases h2 : env[j]? with
    | none => rfl
    | some _ => rw [h2] at hg; cases hg
  | some ent1 =>
    rw [h1] at hg
    cases h2 : env[j]? with
    | none => rw [h2] at hg; cases hg
    | some ent2 =>
      rw [h2, Option.map_some, Option.map_some, Option.some.injEq] at hg
      exact hg

theorem isExprPureInVcEnv_filterEnvPureRhs
    (Δ : Adts) (defPure : Nat → Bool) (env : List VcBinderEntry) (cutoff : Nat) (e : Expr) :
    isExprPureInVcEnv Δ (filterEnvPureRhs Δ defPure env) defPure cutoff e =
      isExprPureInVcEnv Δ env defPure cutoff e :=
  isDynExprPureInVcEnv_filterEnvPureRhs Δ defPure env cutoff (eraseExpr e)

private theorem resolveFullValPredArgs_filterEnvPureRhs
    (Δ : Adts) (defPure : Nat → Bool) (rawEnv : List VcBinderEntry) (rawVs : List DynExpr) :
    ∀ (vas : List ValPredArg),
      resolveFullValPredArgs (filterEnvPureRhs Δ defPure rawEnv) rawVs vas =
      resolveFullValPredArgs rawEnv rawVs vas
  | [] => rfl
  | va :: rest => by
    have ih := resolveFullValPredArgs_filterEnvPureRhs Δ defPure rawEnv rawVs rest
    cases va with
    | unresolvable => rfl
    | globalDef _ =>
      dsimp only [resolveFullValPredArgs]
      rw [ih]
    | localBvar idx =>
      dsimp only [resolveFullValPredArgs]
      have hg := filterEnvPureRhsAux_isPureVcBinder Δ rawEnv defPure rawEnv idx
      unfold filterEnvPureRhs at ih ⊢
      cases h1 : (filterEnvPureRhsAux Δ rawEnv defPure rawEnv)[idx]? with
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
          | some _ =>
            dsimp only
            rw [hg, ih]

mutual
theorem FullValPredHolds_filterEnvPureRhs
    (allAdts : Adts) (canonDefs : DynDefs) (defPure : Nat → Bool)
    (rawEnv : List VcBinderEntry) (rawVs : List DynExpr) :
    ∀ (spec : ValPredSpec) (x : DynExpr),
      FullValPredHolds allAdts canonDefs (filterEnvPureRhs allAdts defPure rawEnv) rawVs spec x ↔
      FullValPredHolds allAdts canonDefs rawEnv rawVs spec x
  | .num | .str | .bool | .nothing | .anyVal => fun _ => Iff.rfl
  | .adtOther _ _ _ | .recordSeedOnly _ => fun _ => Iff.rfl
  | .list _ _ ep => fun x => by
    dsimp only [FullValPredHolds]
    constructor
    · intro h; induction h with
      | empty aid => exact .empty aid
      | @link aid hd tl hhd _ iht =>
        exact .link aid ((FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs ep hd).mp hhd) iht
    · intro h; induction h with
      | empty aid => exact .empty aid
      | @link aid hd tl hhd _ iht =>
        exact .link aid ((FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs ep hd).mpr hhd) iht
  | .record [] => fun _ => Iff.rfl
  | .record (f :: fs) => fun r =>
    and_congr Iff.rfl
      (FullValPredRecordFieldsHold_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs (f :: fs) r)
  | .refine base none _ _ => fun x =>
    FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs base x
  | .refine base (some _) _ valArgs => fun x => by
    dsimp only [FullValPredHolds]
    by_cases hnp : (!isPureValPredSpec base) = true
    · simp only [hnp, ↓reduceIte]
      exact FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs base x
    · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
      rw [resolveFullValPredArgs_filterEnvPureRhs]
      exact and_congr (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs base x) Iff.rfl

theorem FullValPredRecordFieldsHold_filterEnvPureRhs
    (allAdts : Adts) (canonDefs : DynDefs) (defPure : Nat → Bool)
    (rawEnv : List VcBinderEntry) (rawVs : List DynExpr) :
    ∀ (fs : List (PString × ValPredSpec)) (r : DynExpr),
      FullValPredRecordFieldsHold allAdts canonDefs (filterEnvPureRhs allAdts defPure rawEnv) rawVs fs r ↔
      FullValPredRecordFieldsHold allAdts canonDefs rawEnv rawVs fs r
  | [], _ => Iff.rfl
  | [(fnm, fp)], r => by
    dsimp only [FullValPredRecordFieldsHold]
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs fp fv).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs fp fv).mpr hfp⟩
  | (fnm, fp) :: f2 :: rest, r => by
    dsimp only [FullValPredRecordFieldsHold]
    refine and_congr ?_
      (FullValPredRecordFieldsHold_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs (f2 :: rest) r)
    constructor
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs fp fv).mp hfp⟩
    · rintro ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm, hfp⟩
      exact ⟨hr, aid, vfs, fv, rfl, hvfs, hlk, hnm,
        (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs fp fv).mpr hfp⟩
end

theorem filterEnvPureRhs_sound
    (allAdts : Adts) (canonDefs : DynDefs) (defPure : Nat → Bool)
    (rawEnv : List VcBinderEntry) (rawVs : List DynExpr)
    (hBinders : FullBindersHold allAdts canonDefs rawEnv rawVs rawEnv rawVs) :
    let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
    FullBindersHold allAdts canonDefs filtEnv rawVs filtEnv rawVs ∧
    (∀ ent ∈ filtEnv, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
      isExprPureInVcEnv allAdts filtEnv defPure 0 rhs = true) ∧
    (∀ spec w,
      FullValPredHolds allAdts canonDefs rawEnv rawVs spec w →
      FullValPredHolds allAdts canonDefs filtEnv rawVs spec w) := by
  have hAux : ∀ (bs : List VcBinderEntry) (vs : List DynExpr),
      FullBindersHold allAdts canonDefs rawEnv rawVs bs vs →
      FullBindersHold allAdts canonDefs (filterEnvPureRhs allAdts defPure rawEnv) rawVs
        (filterEnvPureRhsAux allAdts rawEnv defPure bs) vs := by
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
          dsimp only [filterEnvPureRhsAux]
          simp only [hRhs] at hHead ⊢
          by_cases hipr : ent.isPolyOrRef = true
          · simp only [hipr, ↓reduceIte] at hHead ⊢; exact hHead
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
            exact (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs ent.predSpec v).mpr hHead
        | some rhs =>
          dsimp only [filterEnvPureRhsAux]
          simp only [hRhs] at hHead ⊢
          by_cases hipr : ent.isPolyOrRef = true
          · simp only [hipr, ↓reduceIte] at hHead ⊢; exact hHead
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
            by_cases hsf : isExprPureInVcEnv allAdts rawEnv defPure 0 rhs = true
            · simp only [hsf, ↓reduceIte]
              exact ⟨(FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs ent.predSpec v).mpr hHead.1, hHead.2⟩
            · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
              exact (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs ent.predSpec v).mpr hHead.1
  have hPure : ∀ (bs : List VcBinderEntry),
      ∀ ent ∈ filterEnvPureRhsAux allAdts rawEnv defPure bs,
        ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
          isExprPureInVcEnv allAdts (filterEnvPureRhs allAdts defPure rawEnv) defPure 0 rhs = true := by
    intro bs
    induction bs with
    | nil => intro _ hm; cases hm
    | cons b rest ih =>
      intro ent hm hnp rhs hrhs
      dsimp only [filterEnvPureRhsAux] at hm
      rcases List.mem_cons.mp hm with rfl | htail
      · cases hbRhs : b.letRhs? with
        | none => simp [hbRhs] at hrhs
        | some r0 =>
          simp only [hbRhs] at hnp hrhs
          by_cases hipr : b.isPolyOrRef = true
          · simp [hipr] at hrhs
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hrhs
            by_cases hsf : isExprPureInVcEnv allAdts rawEnv defPure 0 r0 = true
            · simp only [hsf, ↓reduceIte, Option.some.injEq] at hrhs
              subst hrhs
              rw [isExprPureInVcEnv_filterEnvPureRhs]
              exact hsf
            · simp [hsf] at hrhs
      · exact ih ent htail hnp rhs hrhs
  exact ⟨hAux rawEnv rawVs hBinders, hPure rawEnv,
    fun spec w hw => (FullValPredHolds_filterEnvPureRhs allAdts canonDefs defPure rawEnv rawVs spec w).mpr hw⟩

theorem filterEnvPureRhs_pure
    (allAdts : Adts) (defPure : Nat → Bool) (rawEnv : List VcBinderEntry) :
    let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
    ∀ ent ∈ filtEnv, ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
      isExprPureInVcEnv allAdts filtEnv defPure 0 rhs = true := by
  have hPure : ∀ (bs : List VcBinderEntry),
      ∀ ent ∈ filterEnvPureRhsAux allAdts rawEnv defPure bs,
        ent.isPolyOrRef = false → ∀ rhs, ent.letRhs? = some rhs →
          isExprPureInVcEnv allAdts (filterEnvPureRhs allAdts defPure rawEnv) defPure 0 rhs = true := by
    intro bs
    induction bs with
    | nil => intro _ hm; cases hm
    | cons b rest ih =>
      intro ent hm hnp rhs hrhs
      dsimp only [filterEnvPureRhsAux] at hm
      rcases List.mem_cons.mp hm with rfl | htail
      · cases hbRhs : b.letRhs? with
        | none => simp [hbRhs] at hrhs
        | some r0 =>
          simp only [hbRhs] at hnp hrhs
          by_cases hipr : b.isPolyOrRef = true
          · simp [hipr] at hrhs
          · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hrhs
            by_cases hsf : isExprPureInVcEnv allAdts rawEnv defPure 0 r0 = true
            · simp only [hsf, ↓reduceIte, Option.some.injEq] at hrhs
              subst hrhs
              rw [isExprPureInVcEnv_filterEnvPureRhs]
              exact hsf
            · simp [hsf] at hrhs
      · exact ih ent htail hnp rhs hrhs
  exact hPure rawEnv

theorem filterPurePathFacts_pure
    (allAdts : Adts) (defPure : Nat → Bool)
    (rawEnv : List VcBinderEntry) (rawPathFacts : List VcPathFact) :
    let pureFacts := filterPurePathFacts allAdts rawEnv defPure rawPathFacts
    let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
    (∀ pol c, VcPathFact.ifCond pol c ∈ pureFacts →
      isExprPureInVcEnv allAdts filtEnv defPure 0 c = true) ∧
    (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pureFacts →
      isExprPureInVcEnv allAdts filtEnv defPure 0 s = true) := by
  unfold filterPurePathFacts
  refine ⟨?_, ?_⟩
  · intro pol c hm
    have hsf := (List.mem_filter.mp hm).2
    dsimp only [isPathFactStoreFree] at hsf
    rw [isExprPureInVcEnv_filterEnvPureRhs]
    exact hsf
  · intro s aid vi ts fIdxs hm
    have hsf := (List.mem_filter.mp hm).2
    dsimp only [isPathFactStoreFree] at hsf
    rw [isExprPureInVcEnv_filterEnvPureRhs]
    exact hsf

theorem filterPurePathFacts_sound
    (allAdts : Adts) (canonDefs : DynDefs) (defPure : Nat → Bool)
    (rawEnv : List VcBinderEntry) (rawVs : List DynExpr) (rawPathFacts : List VcPathFact)
    (hFacts : FullPathFactsHold allAdts canonDefs rawVs rawPathFacts) :
    let pureFacts := filterPurePathFacts allAdts rawEnv defPure rawPathFacts
    let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
    FullPathFactsHold allAdts canonDefs rawVs pureFacts ∧
    (∀ pol c, VcPathFact.ifCond pol c ∈ pureFacts →
      isExprPureInVcEnv allAdts filtEnv defPure 0 c = true) ∧
    (∀ s aid vi ts fIdxs, VcPathFact.casesMatch s aid vi ts fIdxs ∈ pureFacts →
      isExprPureInVcEnv allAdts filtEnv defPure 0 s = true) := by
  have ⟨hp1, hp2⟩ := filterPurePathFacts_pure allAdts defPure rawEnv rawPathFacts
  unfold filterPurePathFacts
  have hOrig := (FullPathFactsHold_iff_forall_mem allAdts canonDefs rawVs rawPathFacts).mp hFacts
  exact ⟨(FullPathFactsHold_iff_forall_mem allAdts canonDefs rawVs _).mpr
    (fun pf hm => hOrig pf (List.mem_filter.mp hm).1), hp1, hp2⟩

end StaticPyretVerify
