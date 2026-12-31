import StaticPyretVerify.DynStepProps
import StaticPyret.Typing

namespace StaticPyretVerify

open StaticPyret

section PrefixStoreFreeStep

private theorem prefix_getElem?_some {α : Type} {xs ys : List α}
    (hpre : xs <+: ys) {i : Nat} {x : α} (h : xs[i]? = some x) :
    ys[i]? = some x := by
  rcases hpre with ⟨zs, rfl⟩
  have hlt : i < xs.length := by
    rcases Nat.lt_or_ge i xs.length with h1 | h2
    · exact h1
    · rw [List.getElem?_eq_none h2] at h; cases h
  rw [List.getElem?_append_left hlt]
  exact h

mutual
theorem dynStepFn_prefix_of_rtStoreFree
    {Δ : Adts} {D0 D' : DynDefs} (hpre : D0 <+: D') {defPure : Nat → Bool}
    {σ : DynStore} {a : Nat} :
    ∀ {e : DynExpr} {res : DynStore × Nat × DynStepOutcome},
      rtDynStoreFree defPure e = true →
      dynStepFn Δ D0 σ a e = some res →
      dynStepFn Δ D' σ a e = some res
  | .bvar _, _, _, h => by cases h
  | .lit _, _, _, h => by cases h
  | .lam _ _, _, _, h => by cases h
  | .recLam _ _ _, _, _, h => by cases h
  | .methVal _, _, _, h => by cases h
  | .refVal _, _, _, h => by cases h
  | .arrVal _, _, _, h => by cases h
  | .eqStep _ _ _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .tryCatch _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .allocRef _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .allocUninit, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .deref _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .setRef _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .rawArrayLit _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .rawArrayOf _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .rawArrayGet _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .rawArraySet _ _ _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .rawArrayLen _, _, hsf, _ => by simp [rtDynStoreFree, dynExprStoreFreeParam] at hsf
  | .gvar i, _, _, h => by
    unfold dynStepFn at h ⊢
    cases hd : D0[i]? with
    | none => rw [hd] at h; cases h
    | some body =>
      rw [hd] at h
      rw [prefix_getElem?_some hpre hd]
      exact h
  | .letrec _ _ _, _, _, h => by
    unfold dynStepFn at h ⊢; exact h
  | .tuple optId es, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepArgList Δ D0 σ a es with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepArgList Δ D0 σ a es ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf hns, hs]
      rw [hs] at h; exact h
  | .tupleGet e idx, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv : isDynVal e = true
    · simp [hv] at h ⊢; exact h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .record optId fs, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepFieldList Δ D0 σ a fs with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepFieldList Δ D0 σ a fs ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepFieldList_prefix_of_rtStoreFree hpre hsf hns, hs]
      rw [hs] at h; exact h
  | .recExtend base updates, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv : isDynVal base = true
    · simp only [hv, ↓reduceIte] at h ⊢
      cases hs : dynStepFieldList Δ D0 σ a updates with
      | stuck => rw [hs] at h; cases h
      | allVals | stepped _ _ _ _ _ _ | errored _ _ _ _ =>
        have hns : dynStepFieldList Δ D0 σ a updates ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepFieldList_prefix_of_rtStoreFree hpre hsf.2 hns, hs]
        rw [hs] at h; exact h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a base with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .getField e k, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv : isDynVal e = true
    · simp [hv] at h ⊢; exact h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .getFieldDirect e k, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv : isDynVal e = true
    · simp [hv] at h ⊢; exact h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .rowLit optId fs, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepFieldList Δ D0 σ a fs with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepFieldList Δ D0 σ a fs ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepFieldList_prefix_of_rtStoreFree hpre hsf hns, hs]
      rw [hs] at h; exact h
  | .rowLit1 col val, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal col = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal val = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a val with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a col with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .rowGet row col, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal row = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal col = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a col with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a row with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .rowHas row col, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal row = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal col = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a col with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a row with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .rowColCount row, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal row = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a row with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .rowColNameN row idx, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal row = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal idx = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a idx with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a row with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableLit optId cols rows, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepRowList Δ D0 σ a rows with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepRowList Δ D0 σ a rows ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepRowList_prefix_of_rtStoreFree hpre hsf hns, hs]
      rw [hs] at h; exact h
  | .tableEmpty1 col, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal col = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a col with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .tableEmptyFromRow row, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal row = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a row with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .tableLen tbl, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .tableColCount tbl, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .tableColNameN tbl idx, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal idx = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a idx with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableRowN tbl idx, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal idx = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a idx with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableCell tbl ri col, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal ri = true
      · simp only [hv2, ↓reduceIte] at h ⊢
        by_cases hv3 : isDynVal col = true
        · simp [hv3] at h ⊢; exact h
        · simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hs : dynStepFn Δ D0 σ a col with
          | none => rw [hs] at h; cases h
          | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a ri with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .tableCellIndex tbl ri ci, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal ri = true
      · simp only [hv2, ↓reduceIte] at h ⊢
        by_cases hv3 : isDynVal ci = true
        · simp [hv3] at h ⊢; exact h
        · simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hs : dynStepFn Δ D0 σ a ci with
          | none => rw [hs] at h; cases h
          | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a ri with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .tableRow tbl args, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      cases hs : dynStepArgList Δ D0 σ a args with
      | stuck => rw [hs] at h; cases h
      | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
        have hns : dynStepArgList Δ D0 σ a args ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.2 hns, hs]
        rw [hs] at h; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableEmpty tbl, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .tableAddRow tbl row, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal row = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a row with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableStack t1 t2, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal t2 = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a t2 with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a t1 with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableHConcat t1 t2, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal t2 = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a t2 with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a t1 with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableReplaceCol tbl col vt, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal col = true
      · simp only [hv2, ↓reduceIte] at h ⊢
        by_cases hv3 : isDynVal vt = true
        · simp [hv3] at h ⊢; exact h
        · simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hs : dynStepFn Δ D0 σ a vt with
          | none => rw [hs] at h; cases h
          | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a col with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .tableDrop tbl col, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal col = true
      · simp [hv2] at h ⊢; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a col with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .tableRename tbl oc nc, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      by_cases hv2 : isDynVal oc = true
      · simp only [hv2, ↓reduceIte] at h ⊢
        by_cases hv3 : isDynVal nc = true
        · simp [hv3] at h ⊢; exact h
        · simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hs : dynStepFn Δ D0 σ a nc with
          | none => rw [hs] at h; cases h
          | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a oc with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.2 hs]; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .tableSelect tbl cols, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal tbl = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      cases hs : dynStepArgList Δ D0 σ a cols with
      | stuck => rw [hs] at h; cases h
      | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
        have hns : dynStepArgList Δ D0 σ a cols ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.2 hns, hs]
        rw [hs] at h; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a tbl with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .adtCtor _ _ _ args, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepArgList Δ D0 σ a args with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepArgList Δ D0 σ a args ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf hns, hs]
      rw [hs] at h; exact h
  | .cases_ _ scrut _ _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal scrut = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a scrut with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .isAdt _ e, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal e = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .isVariant _ _ e, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal e = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .asTag _ s _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal s = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a s with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .app fn args, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal fn = true
    · simp only [hv1, ↓reduceIte] at h ⊢
      cases hs : dynStepArgList Δ D0 σ a args with
      | stuck => rw [hs] at h; cases h
      | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
        have hns : dynStepArgList Δ D0 σ a args ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.2 hns, hs]
        rw [hs] at h; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a fn with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .primApp _ args, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    cases hs : dynStepArgList Δ D0 σ a args with
    | stuck => rw [hs] at h; cases h
    | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
      have hns : dynStepArgList Δ D0 σ a args ≠ .stuck := by rw [hs]; intro hc; cases hc
      rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.2 hns, hs]
      rw [hs] at h; exact h
  | .let_ val _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal val = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a val with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .if_ c _ _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal c = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a c with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1.1 hs]; exact h
  | .seq e1 _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal e1 = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e1 with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .raise e, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal e = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf hs]; exact h
  | .refineCast _ val _, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv1 : isDynVal val = true
    · simp [hv1] at h ⊢; exact h
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : dynStepFn Δ D0 σ a val with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.1 hs]; exact h
  | .refineCheck _ v cond, _, hsf, h => by
    simp only [rtDynStoreFree, dynExprStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFn at h ⊢
    by_cases hv0 : isDynVal v = true
    · simp only [hv0, ↓reduceIte] at h ⊢
      by_cases hv1 : isDynVal cond = true
      · simp [hv1] at h ⊢; exact h
      · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : dynStepFn Δ D0 σ a cond with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; rw [dynStepFn_prefix_of_rtStoreFree hpre hsf.2 hs]; exact h
    · simp [hv0] at h

theorem dynStepArgList_prefix_of_rtStoreFree
    {Δ : Adts} {D0 D' : DynDefs} (hpre : D0 <+: D') {defPure : Nat → Bool}
    {σ : DynStore} {a : Nat} :
    ∀ {es : List DynExpr},
      dynExprListStoreFreeParam true defPure es = true →
      dynStepArgList Δ D0 σ a es ≠ .stuck →
      dynStepArgList Δ D' σ a es = dynStepArgList Δ D0 σ a es
  | [], _, _ => rfl
  | e :: rest, hsf, hns => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepArgList at hns ⊢
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte] at hns ⊢
      cases hs : dynStepArgList Δ D0 σ a rest with
      | stuck => rw [hs] at hns; exact False.elim (hns rfl)
      | allVals | stepped _ _ _ _ _ | errored _ _ _ _ =>
        have hns' : dynStepArgList Δ D0 σ a rest ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.2 hns', hs]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hns ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at hns; exact False.elim (hns rfl)
      | some r =>
        have he' : rtDynStoreFree defPure e = true := hsf.1
        rw [dynStepFn_prefix_of_rtStoreFree hpre he' hs]

theorem dynStepFieldList_prefix_of_rtStoreFree
    {Δ : Adts} {D0 D' : DynDefs} (hpre : D0 <+: D') {defPure : Nat → Bool}
    {σ : DynStore} {a : Nat} :
    ∀ {fs : List (PString × DynExpr)},
      dynExprFieldsStoreFreeParam true defPure fs = true →
      dynStepFieldList Δ D0 σ a fs ≠ .stuck →
      dynStepFieldList Δ D' σ a fs = dynStepFieldList Δ D0 σ a fs
  | [], _, _ => rfl
  | (_, e) :: rest, hsf, hns => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepFieldList at hns ⊢
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte] at hns ⊢
      cases hs : dynStepFieldList Δ D0 σ a rest with
      | stuck => rw [hs] at hns; exact False.elim (hns rfl)
      | allVals | stepped _ _ _ _ _ _ | errored _ _ _ _ =>
        have hns' : dynStepFieldList Δ D0 σ a rest ≠ .stuck := by rw [hs]; intro hc; cases hc
        rw [dynStepFieldList_prefix_of_rtStoreFree hpre hsf.2 hns', hs]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hns ⊢
      cases hs : dynStepFn Δ D0 σ a e with
      | none => rw [hs] at hns; exact False.elim (hns rfl)
      | some r =>
        have he' : rtDynStoreFree defPure e = true := hsf.1
        rw [dynStepFn_prefix_of_rtStoreFree hpre he' hs]

theorem dynStepRowList_prefix_of_rtStoreFree
    {Δ : Adts} {D0 D' : DynDefs} (hpre : D0 <+: D') {defPure : Nat → Bool}
    {σ : DynStore} {a : Nat} :
    ∀ {rows : List (List DynExpr)},
      dynExprRowsStoreFreeParam true defPure rows = true →
      dynStepRowList Δ D0 σ a rows ≠ .stuck →
      dynStepRowList Δ D' σ a rows = dynStepRowList Δ D0 σ a rows
  | [], _, _ => rfl
  | r :: rs, hsf, hns => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at hsf
    unfold dynStepRowList at hns ⊢
    cases hsr : dynStepArgList Δ D0 σ a r with
    | stuck => rw [hsr] at hns; exact False.elim (hns rfl)
    | allVals =>
      have hnsr : dynStepArgList Δ D0 σ a r ≠ .stuck := by rw [hsr]; intro hc; cases hc
      rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.1 hnsr, hsr]
      rw [hsr] at hns
      cases hss : dynStepRowList Δ D0 σ a rs with
      | stuck => rw [hss] at hns; exact False.elim (hns rfl)
      | allVals | stepped _ _ _ _ _ _ _ | errored _ _ _ _ =>
        have hnss : dynStepRowList Δ D0 σ a rs ≠ .stuck := by rw [hss]; intro hc; cases hc
        rw [dynStepRowList_prefix_of_rtStoreFree hpre hsf.2 hnss, hss]
    | stepped _ _ _ _ _ | errored _ _ _ _ =>
      have hnsr : dynStepArgList Δ D0 σ a r ≠ .stuck := by rw [hsr]; intro hc; cases hc
      rw [dynStepArgList_prefix_of_rtStoreFree hpre hsf.1 hnsr, hsr]
end

theorem dynStepFnStar_prefix_to_pureRed_of_rtDynStoreFree
    {Δ : Adts} {D0 D' : DynDefs} {defPure : Nat → Bool}
    (hpre : D0 <+: D')
    (hDefs : DynDefsStoreFreeOn D' defPure)
    {σ₀ σ₁ : DynStore} {a₀ a₁ : Nat} {e v : DynExpr}
    (he : rtDynStoreFree defPure e = true)
    (hstar : DynStepFnStar Δ D0 σ₀ a₀ e σ₁ a₁ v) :
    σ₁ = σ₀ ∧ PureRed Δ D' a₀ e a₁ v := by
  induction hstar with
  | refl _ alloc e0 =>
    exact ⟨rfl, .refl alloc e0⟩
  | head hnv hstep _ ih =>
    have hstep' := dynStepFn_prefix_of_rtStoreFree hpre he hstep
    obtain ⟨rfl, hout, hall⟩ := rtDynStoreFree_dynStepFn_pure hDefs he hstep'
    obtain ⟨rfl, hred⟩ := ih (hout _ rfl)
    exact ⟨rfl, .head hnv hall hred⟩

end PrefixStoreFreeStep

def ErrPayloadRel {k : Nat} (topAt : World k → DynExpr → DynExpr → Prop)
    (w : World k) : Option DynExpr → Option DynExpr → Prop
  | none, none => True
  | some v1, some v2 => isDynVal v1 = true ∧ isDynVal v2 = true ∧ topAt w v1 v2
  | _, _ => False

theorem ErrPayloadRel.mono {k : Nat}
    {top1 top2 : World k → DynExpr → DynExpr → Prop} {w : World k}
    {o1 o2 : Option DynExpr}
    (htop : ∀ u1 u2, top1 w u1 u2 → top2 w u1 u2)
    (h : ErrPayloadRel top1 w o1 o2) :
    ErrPayloadRel top2 w o1 o2 := by
  cases o1 <;> cases o2
  · trivial
  · exact False.elim h
  · exact False.elim h
  · exact ⟨h.1, h.2.1, htop _ _ h.2.2⟩

def stepSimWith
    (errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop)
    (Δ : Adts) :
    (k : Nat) → World k →
    ((j : Nat) → World j → DynExpr → DynExpr → Prop) →
    DynStore → DynStore → Nat → Nat → DynExpr → DynExpr → Prop
  | 0, w, R, σ1, σ2, a1, a2, e1, e2 =>
    isDynVal e2 = true →
      ∃ (σ1' : DynStore) (a1' : Nat) (v1 : DynExpr) (w' : World 0),
        DynStepFnStar Δ (wBase w).defs1 σ1 a1 e1 σ1' a1' v1 ∧
        isDynVal v1 = true ∧
        WExtKeepDefs 0 w w' ∧
        StoreSat 0 w' σ1' σ2 ∧
        (wBase w').alloc1 ≤ a1' ∧
        (wBase w').alloc2 ≤ a2 ∧
        R 0 w' v1 e2
  | k' + 1, w, R, σ1, σ2, a1, a2, e1, e2 =>
    if isDynVal e2 = true then
      ∃ (σ1' : DynStore) (a1' : Nat) (v1 : DynExpr) (w' : World (k' + 1)),
        DynStepFnStar Δ (wBase w).defs1 σ1 a1 e1 σ1' a1' v1 ∧
        isDynVal v1 = true ∧
        WExtKeepDefs (k' + 1) w w' ∧
        StoreSat (k' + 1) w' σ1' σ2 ∧
        (wBase w').alloc1 ≤ a1' ∧
        (wBase w').alloc2 ≤ a2 ∧
        R (k' + 1) w' v1 e2
    else
      (∃ res2, dynStepFn Δ (wBase w).defs2 σ2 a2 e2 = some res2) ∧
      (∀ σ2' a2' e2',
        dynStepFn Δ (wBase w).defs2 σ2 a2 e2 = some (σ2', a2', .step e2') →
        ∃ (σ1' : DynStore) (a1' : Nat) (e1' : DynExpr) (w' : World k'),
          DynStepFnPlus Δ (wBase w).defs1 σ1 a1 e1 σ1' a1' e1' ∧
          WExtKeepDefs k' (trunc1 w) w' ∧
          StoreSat k' w' σ1' σ2' ∧
          (wBase w').alloc1 ≤ a1' ∧
          (wBase w').alloc2 ≤ a2' ∧
          stepSimWith errRel Δ k' w' R σ1' σ2' a1' a2' e1' e2') ∧
      (∀ σ2' a2' err optV2,
        dynStepFn Δ (wBase w).defs2 σ2 a2 e2 = some (σ2', a2', .err err optV2) →
        ∃ (σ1_m : DynStore) (a1_m : Nat) (e1_err : DynExpr)
          (σ1' : DynStore) (a1' : Nat) (optV1 : Option DynExpr) (w' : World k'),
          DynStepFnStar Δ (wBase w).defs1 σ1 a1 e1 σ1_m a1_m e1_err ∧
          isDynVal e1_err = false ∧
          dynStepFn Δ (wBase w).defs1 σ1_m a1_m e1_err = some (σ1', a1', .err err optV1) ∧
          WExtKeepDefs k' (trunc1 w) w' ∧
          StoreSat k' w' σ1' σ2' ∧
          (wBase w').alloc1 ≤ a1' ∧
          (wBase w').alloc2 ≤ a2' ∧
          ErrPayloadRel (errRel k') w' optV1 optV2)

def exprRelWith
    (errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop)
    (Δ : Adts)
    (k : Nat) (w : World k)
    (R : (j : Nat) → World j → DynExpr → DynExpr → Prop)
    (e1 e2 : DynExpr) : Prop :=
  ∀ (σ1 σ2 : DynStore) (a1 a2 : Nat),
    StoreSat k w σ1 σ2 →
    (wBase w).alloc1 ≤ a1 →
    (wBase w).alloc2 ≤ a2 →
    stepSimWith errRel Δ k w R σ1 σ2 a1 a2 e1 e2

theorem stepSimWith_congr_keepDefs
    {err1 err2 : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} :
    ∀ {k : Nat} {w : World k}
      {R1 R2 : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      {σ1 σ2 : DynStore} {a1 a2 : Nat}
      {e1 e2 : DynExpr},
      (∀ m, m < k → ∀ wm, (wBase wm).defs1 = (wBase w).defs1 → ∀ u1 u2, err1 m wm u1 u2 → err2 m wm u1 u2) →
      (∀ j, j ≤ k → ∀ wj, (wBase wj).defs1 = (wBase w).defs1 → ∀ u1 u2, R1 j wj u1 u2 → R2 j wj u1 u2) →
      stepSimWith err1 Δ k w R1 σ1 σ2 a1 a2 e1 e2 →
      stepSimWith err2 Δ k w R2 σ1 σ2 a1 a2 e1 e2
  | 0, w, _, _, _, _, _, _, _, e2, _, hpost, h => by
    intro hv2
    obtain ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2', hr⟩ := h hv2
    exact ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2',
      hpost 0 (Nat.le_refl 0) w' hkeep.2.1 v1 e2 hr⟩
  | k' + 1, w, R1, R2, σ1, σ2, a1, a2, e1, e2, herr, hpost, h => by
    dsimp only [stepSimWith] at h ⊢
    by_cases hv2 : isDynVal e2 = true
    · simp only [hv2, ↓reduceIte] at h ⊢
      obtain ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2', hr⟩ := h
      exact ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2',
        hpost (k' + 1) (Nat.le_refl _) w' hkeep.2.1 v1 e2 hr⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hprog, hstep, herrBr⟩ := h
      refine ⟨hprog, ?_, ?_⟩
      · intro σ2' a2' e2' hs2
        obtain ⟨σ1', a1', e1', w', hstar, hkeep, hsat', ha1', ha2', hcont⟩ :=
          hstep σ2' a2' e2' hs2
        have hd' : (wBase w').defs1 = (wBase w).defs1 := by
          simpa only [wBase_trunc1] using hkeep.2.1
        refine ⟨σ1', a1', e1', w', hstar, hkeep, hsat', ha1', ha2', ?_⟩
        exact stepSimWith_congr_keepDefs
          (fun m hm wm hdm => herr m (Nat.lt_trans hm (Nat.lt_succ_self k')) wm (hdm.trans hd'))
          (fun j hj wj hdj => hpost j (Nat.le_succ_of_le hj) wj (hdj.trans hd'))
          hcont
      · intro σ2' a2' err optV2 hs2
        obtain ⟨σ1_m, a1_m, e1_err, σ1', a1', optV1, w', hstar, hnv1, hs1, hkeep, hsat', ha1', ha2', hpay⟩ :=
          herrBr σ2' a2' err optV2 hs2
        have hd' : (wBase w').defs1 = (wBase w).defs1 := by
          simpa only [wBase_trunc1] using hkeep.2.1
        exact ⟨σ1_m, a1_m, e1_err, σ1', a1', optV1, w', hstar, hnv1, hs1, hkeep, hsat', ha1', ha2',
          hpay.mono (herr k' (Nat.lt_succ_self k') w' hd')⟩

theorem exprRelWith_congr_full
    {err1 err2 : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts}
    {k : Nat} {w : World k}
    {R1 R2 : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (herr : ∀ m, m < k → ∀ wm u1 u2, err1 m wm u1 u2 → err2 m wm u1 u2)
    (hpost : ∀ j, j ≤ k → ∀ wj u1 u2, R1 j wj u1 u2 → R2 j wj u1 u2)
    (h : exprRelWith err1 Δ k w R1 e1 e2) :
    exprRelWith err2 Δ k w R2 e1 e2 :=
  fun σ1 σ2 a1 a2 hsat ha1 ha2 =>
    stepSimWith_congr_keepDefs
      (fun m hm wm _ => herr m hm wm)
      (fun j hj wj _ => hpost j hj wj)
      (h σ1 σ2 a1 a2 hsat ha1 ha2)

theorem exprRelWith_iff_full
    {err1 err2 : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k : Nat} {w : World k}
    {R1 R2 : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (herr : ∀ m, m < k → ∀ wm u1 u2, err1 m wm u1 u2 ↔ err2 m wm u1 u2)
    (hpost : ∀ j, j ≤ k → ∀ wj u1 u2, R1 j wj u1 u2 ↔ R2 j wj u1 u2) :
    exprRelWith err1 Δ k w R1 e1 e2 ↔ exprRelWith err2 Δ k w R2 e1 e2 :=
  ⟨exprRelWith_congr_full (fun m hm wm u1 u2 => (herr m hm wm u1 u2).mp)
    (fun j hj wj u1 u2 => (hpost j hj wj u1 u2).mp),
   exprRelWith_congr_full (fun m hm wm u1 u2 => (herr m hm wm u1 u2).mpr)
    (fun j hj wj u1 u2 => (hpost j hj wj u1 u2).mpr)⟩

theorem exprRelWith_val
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k : Nat} {w : World k}
    {R : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {v1 v2 : DynExpr}
    (hv1 : isDynVal v1 = true)
    (hv2 : isDynVal v2 = true)
    (hr : R k w v1 v2) :
    exprRelWith errRel Δ k w R v1 v2 := by
  intro σ1 σ2 a1 a2 hsat ha1 ha2
  cases k with
  | zero =>
    intro _
    exact ⟨σ1, a1, v1, w, .refl σ1 a1 v1, hv1, WExtKeepDefs.refl 0 w, hsat, ha1, ha2, hr⟩
  | succ k' =>
    dsimp only [stepSimWith]
    simp only [hv2, ↓reduceIte]
    exact ⟨σ1, a1, v1, w, .refl σ1 a1 v1, hv1, WExtKeepDefs.refl (k' + 1) w, hsat, ha1, ha2, hr⟩

theorem exprRelWith_step_pair
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k : Nat} {w : World k}
    {R : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (hnv2 : isDynVal e2 = false)
    (hstep : ∀ (k' : Nat) (heq : k = k' + 1) (σ1 σ2 : DynStore) (a1 a2 : Nat),
      let w1 : World (k' + 1) := heq ▸ w
      StoreSat (k' + 1) w1 σ1 σ2 →
      (wBase w1).alloc1 ≤ a1 →
      (wBase w1).alloc2 ≤ a2 →
      ∃ σ2' a2' e2' σ1' a1' e1' w',
        dynStepFn Δ (wBase w1).defs2 σ2 a2 e2 = some (σ2', a2', .step e2') ∧
        DynStepFnPlus Δ (wBase w1).defs1 σ1 a1 e1 σ1' a1' e1' ∧
        WExtKeepDefs k' (trunc1 w1) w' ∧
        StoreSat k' w' σ1' σ2' ∧
        (wBase w').alloc1 ≤ a1' ∧
        (wBase w').alloc2 ≤ a2' ∧
        exprRelWith errRel Δ k' w' R e1' e2') :
    exprRelWith errRel Δ k w R e1 e2 := by
  intro σ1 σ2 a1 a2 hsat ha1 ha2
  cases k with
  | zero =>
    intro hv2; rw [hnv2] at hv2; cases hv2
  | succ k' =>
    dsimp only [stepSimWith]
    simp only [hnv2, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨σ2', a2', e2', σ1', a1', e1', w', hs2, hstar1, hkeep, hsat', ha1', ha2', hcont⟩ :=
      hstep k' rfl σ1 σ2 a1 a2 hsat ha1 ha2
    refine ⟨⟨(σ2', a2', .step e2'), hs2⟩, ?_, ?_⟩
    · intro σ2'' a2'' e2'' hs2'
      rw [hs2] at hs2'
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs2'
      rcases hs2' with ⟨rfl, rfl, rfl⟩
      exact ⟨σ1', a1', e1', w', hstar1, hkeep, hsat', ha1', ha2',
        hcont σ1' σ2' a1' a2' hsat' ha1' ha2'⟩
    · intro σ2'' a2'' err optV2 hs2'
      rw [hs2] at hs2'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs2'
      nomatch hs2'.2.2

theorem exprRelWith_err_pair
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} {k : Nat} {w : World k}
    {R : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (hnv2 : isDynVal e2 = false)
    (herr : ∀ (k' : Nat) (heq : k = k' + 1) (σ1 σ2 : DynStore) (a1 a2 : Nat),
      let w1 : World (k' + 1) := heq ▸ w
      StoreSat (k' + 1) w1 σ1 σ2 →
      (wBase w1).alloc1 ≤ a1 →
      (wBase w1).alloc2 ≤ a2 →
      ∃ σ2' a2' err optV2 σ1_m a1_m e1_err σ1' a1' optV1 w',
        dynStepFn Δ (wBase w1).defs2 σ2 a2 e2 = some (σ2', a2', .err err optV2) ∧
        DynStepFnStar Δ (wBase w1).defs1 σ1 a1 e1 σ1_m a1_m e1_err ∧
        isDynVal e1_err = false ∧
        dynStepFn Δ (wBase w1).defs1 σ1_m a1_m e1_err = some (σ1', a1', .err err optV1) ∧
        WExtKeepDefs k' (trunc1 w1) w' ∧
        StoreSat k' w' σ1' σ2' ∧
        (wBase w').alloc1 ≤ a1' ∧
        (wBase w').alloc2 ≤ a2' ∧
        ErrPayloadRel (errRel k') w' optV1 optV2) :
    exprRelWith errRel Δ k w R e1 e2 := by
  intro σ1 σ2 a1 a2 hsat ha1 ha2
  cases k with
  | zero =>
    intro hv2; rw [hnv2] at hv2; cases hv2
  | succ k' =>
    dsimp only [stepSimWith]
    simp only [hnv2, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨σ2', a2', err, optV2, σ1_m, a1_m, e1_err, σ1', a1', optV1, w',
      hs2, hstar1, hnv1, hs1, hkeep, hsat', ha1', ha2', hpay⟩ :=
      herr k' rfl σ1 σ2 a1 a2 hsat ha1 ha2
    refine ⟨⟨(σ2', a2', .err err optV2), hs2⟩, ?_, ?_⟩
    · intro σ2'' a2'' e2'' hs2'
      rw [hs2] at hs2'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs2'
      nomatch hs2'.2.2
    · intro σ2'' a2'' err' optV2' hs2'
      rw [hs2] at hs2'
      simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.err.injEq] at hs2'
      rcases hs2' with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨σ1_m, a1_m, e1_err, σ1', a1', optV1, w', hstar1, hnv1, hs1, hkeep, hsat', ha1', ha2', hpay⟩

structure DynEvalCtx (Δ : Adts) where
  K : DynExpr → DynExpr
  nonVal : ∀ {e : DynExpr}, isDynVal e = false → isDynVal (K e) = false
  mapStep : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat} {e e' : DynExpr},
    isDynVal e = false →
    dynStepFn Δ D σ a e = some (σ', a', .step e') →
    dynStepFn Δ D σ a (K e) = some (σ', a', .step (K e'))
  mapErr : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat} {e : DynExpr}
    {err : DynErr} {optV : Option DynExpr},
    isDynVal e = false →
    dynStepFn Δ D σ a e = some (σ', a', .err err optV) →
    dynStepFn Δ D σ a (K e) = some (σ', a', .err err optV)

theorem DynEvalCtx.mapStar {Δ : Adts} (C : DynEvalCtx Δ)
    {D : DynDefs} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1) :
    DynStepFnStar Δ D σ0 a0 (C.K e0) σ1 a1 (C.K e1) := by
  induction h with
  | refl σ a e => exact .refl σ a (C.K e)
  | head hnv hstep _ ih => exact .head (C.nonVal hnv) (C.mapStep hnv hstep) ih

theorem DynEvalCtx.mapPlus {Δ : Adts} (C : DynEvalCtx Δ)
    {D : DynDefs} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : DynStepFnPlus Δ D σ0 a0 e0 σ1 a1 e1) :
    DynStepFnPlus Δ D σ0 a0 (C.K e0) σ1 a1 (C.K e1) := by
  cases h with
  | head hnv hstep hrest => exact .head (C.nonVal hnv) (C.mapStep hnv hstep) (C.mapStar hrest)

theorem stepSimWith_bind_trace
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} (C1 C2 : DynEvalCtx Δ) {e1_0 : DynExpr} :
    ∀ {k : Nat} {w : World k}
      {R Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      {σ1_0 σ1 σ2 : DynStore} {a1_0 a1 a2 : Nat}
      {e1 e2 : DynExpr},
      DynStepFnStar Δ (wBase w).defs1 σ1_0 a1_0 e1_0 σ1 a1 e1 →
      stepSimWith errRel Δ k w R σ1 σ2 a1 a2 e1 e2 →
      (∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (v1 v2 : DynExpr),
        WExtKeepDefs j (truncLe hjk w) w' →
        isDynVal v1 = true →
        isDynVal v2 = true →
        (∃ σ1' a1', DynStepFnStar Δ (wBase w').defs1 σ1_0 a1_0 e1_0 σ1' a1' v1) →
        R j w' v1 v2 →
        exprRelWith errRel Δ j w' Q (C1.K v1) (C2.K v2)) →
      stepSimWith errRel Δ k w Q σ1 σ2 a1 a2 (C1.K e1) (C2.K e2)
  | 0, w, R, Q, σ1_0, σ1, σ2, a1_0, a1, a2, e1, e2, hpre, he, hK => by
    intro hKv2
    by_cases hv2 : isDynVal e2 = true
    · obtain ⟨σ1', a1', v1, w1, hstar1, hv1, hkeep1, hsat1, ha1', ha2', hr⟩ := he hv2
      have hkeep1' : WExtKeepDefs 0 (truncLe (Nat.le_refl 0) w) w1 := by
        simpa using hkeep1
      have htot1 : DynStepFnStar Δ (wBase w1).defs1 σ1_0 a1_0 e1_0 σ1' a1' v1 := by
        rw [hkeep1.2.1]; exact hpre.trans hstar1
      have hKrel := hK 0 (Nat.le_refl 0) w1 v1 e2 hkeep1' hv1 hv2 ⟨σ1', a1', htot1⟩ hr
      obtain ⟨σ1'', a1'', u1, w2, hstar2, hu1, hkeep2, hsat2, ha1'', ha2'', hq⟩ :=
        hKrel σ1' σ2 a1' a2 hsat1 ha1' ha2' hKv2
      rw [hkeep1.2.1] at hstar2
      exact ⟨σ1'', a1'', u1, w2, (C1.mapStar hstar1).trans hstar2, hu1,
        hkeep1.trans hkeep2, hsat2, ha1'', ha2'', hq⟩
    · have hnv2 : isDynVal e2 = false := Bool.eq_false_iff.mpr hv2
      rw [C2.nonVal hnv2] at hKv2; cases hKv2
  | k' + 1, w, R, Q, σ1_0, σ1, σ2, a1_0, a1, a2, e1, e2, hpre, he, hK => by
    by_cases hv2 : isDynVal e2 = true
    · dsimp only [stepSimWith] at he
      simp only [hv2, ↓reduceIte] at he
      obtain ⟨σ1', a1', v1, w1, hstar1, hv1, hkeep1, hsat1, ha1', ha2', hr⟩ := he
      have hkeep1' : WExtKeepDefs (k' + 1) (truncLe (Nat.le_refl (k' + 1)) w) w1 := by
        simpa using hkeep1
      have htot1 : DynStepFnStar Δ (wBase w1).defs1 σ1_0 a1_0 e1_0 σ1' a1' v1 := by
        rw [hkeep1.2.1]; exact hpre.trans hstar1
      have hKrel := (hK (k' + 1) (Nat.le_refl _) w1 v1 e2 hkeep1' hv1 hv2 ⟨σ1', a1', htot1⟩ hr)
        σ1' σ2 a1' a2 hsat1 ha1' ha2'
      dsimp only [stepSimWith] at hKrel ⊢
      by_cases hKv2 : isDynVal (C2.K e2) = true
      · simp only [hKv2, ↓reduceIte] at hKrel ⊢
        obtain ⟨σ1'', a1'', u1, w2, hstar2, hu1, hkeep2, hsat2, ha1'', ha2'', hq⟩ := hKrel
        rw [hkeep1.2.1] at hstar2
        exact ⟨σ1'', a1'', u1, w2, (C1.mapStar hstar1).trans hstar2, hu1,
          hkeep1.trans hkeep2, hsat2, ha1'', ha2'', hq⟩
      · simp only [hKv2] at hKrel ⊢
        obtain ⟨hprog2, hstep2, herr2⟩ := hKrel
        rw [hkeep1.2.2] at hprog2 hstep2 herr2
        refine ⟨hprog2, ?_, ?_⟩
        · intro σ2' a2' u2' hs2
          obtain ⟨σ1'', a1'', u1', w2, hstar2, hkeep2, hsat2, ha1'', ha2'', hcont⟩ :=
            hstep2 σ2' a2' u2' hs2
          rw [hkeep1.2.1] at hstar2
          have hkeepTr : WExtKeepDefs k' (trunc1 w) w2 :=
            (trunc1_mono_keepDefs hkeep1).trans hkeep2
          exact ⟨σ1'', a1'', u1', w2, (C1.mapStar hstar1).trans_plus hstar2, hkeepTr,
            hsat2, ha1'', ha2'', hcont⟩
        · intro σ2' a2' err optV2 hs2
          obtain ⟨σ1_m, a1_m, u1_err, σ1'', a1'', optV1, w2, hstar2, hnv1, hs1, hkeep2, hsat2, ha1'', ha2'', hpay⟩ :=
            herr2 σ2' a2' err optV2 hs2
          rw [hkeep1.2.1] at hstar2 hs1
          have hkeepTr : WExtKeepDefs k' (trunc1 w) w2 :=
            (trunc1_mono_keepDefs hkeep1).trans hkeep2
          exact ⟨σ1_m, a1_m, u1_err, σ1'', a1'', optV1, w2,
            (C1.mapStar hstar1).trans hstar2, hnv1, hs1, hkeepTr, hsat2, ha1'', ha2'', hpay⟩
    · have hnv2 : isDynVal e2 = false := Bool.eq_false_iff.mpr hv2
      have hKnv2 : isDynVal (C2.K e2) = false := C2.nonVal hnv2
      dsimp only [stepSimWith] at he ⊢
      simp only [hv2, hKnv2, Bool.false_eq_true, ↓reduceIte] at he ⊢
      obtain ⟨⟨res2, hres2⟩, hstep, herrBr⟩ := he
      rcases res2 with ⟨σ2_0, a2_0, out2⟩
      have hKprog : ∃ resK, dynStepFn Δ (wBase w).defs2 σ2 a2 (C2.K e2) = some resK := by
        cases out2 with
        | step e2_0 => exact ⟨(σ2_0, a2_0, .step (C2.K e2_0)), C2.mapStep hnv2 hres2⟩
        | err err0 opt0 => exact ⟨(σ2_0, a2_0, .err err0 opt0), C2.mapErr hnv2 hres2⟩
      refine ⟨hKprog, ?_, ?_⟩
      · intro σ2' a2' u2' hsK2
        cases out2 with
        | err err0 opt0 =>
          rw [C2.mapErr hnv2 hres2] at hsK2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsK2
          nomatch hsK2.2.2
        | step e2_0 =>
          rw [C2.mapStep hnv2 hres2] at hsK2
          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hsK2
          rcases hsK2 with ⟨rfl, rfl, rfl⟩
          obtain ⟨σ1', a1', e1', w1, hstar1, hkeep1, hsat1, ha1', ha2', hcont⟩ :=
            hstep σ2_0 a2_0 e2_0 hres2
          have hd1 : (wBase w1).defs1 = (wBase w).defs1 := by
            simpa only [wBase_trunc1] using hkeep1.2.1
          have hpre' : DynStepFnStar Δ (wBase w1).defs1 σ1_0 a1_0 e1_0 σ1' a1' e1' := by
            rw [hd1]; exact hpre.trans hstar1.toStar
          refine ⟨σ1', a1', C1.K e1', w1, C1.mapPlus hstar1, hkeep1, hsat1, ha1', ha2', ?_⟩
          refine stepSimWith_bind_trace C1 C2 hpre' hcont ?_
          intro j hjk' w2 v1 v2 hkeep2 hv1' hv2' htr hr
          have hkeepTot : WExtKeepDefs j (truncLe (Nat.le_succ_of_le hjk') w) w2 := by
            rw [truncLe_succ_right hjk' w]
            exact (truncLe_mono_keepDefs hjk' hkeep1).trans hkeep2
          exact hK j (Nat.le_succ_of_le hjk') w2 v1 v2 hkeepTot hv1' hv2' htr hr
      · intro σ2' a2' err optV2 hsK2
        cases out2 with
        | step e2_0 =>
          rw [C2.mapStep hnv2 hres2] at hsK2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsK2
          nomatch hsK2.2.2
        | err err0 opt0 =>
          rw [C2.mapErr hnv2 hres2] at hsK2
          simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.err.injEq] at hsK2
          rcases hsK2 with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨σ1_m, a1_m, e1_err, σ1', a1', optV1, w1, hstar1, hnv1, hs1, hkeep1, hsat1, ha1', ha2', hpay⟩ :=
            herrBr σ2_0 a2_0 err0 opt0 hres2
          exact ⟨σ1_m, a1_m, C1.K e1_err, σ1', a1', optV1, w1,
            C1.mapStar hstar1, C1.nonVal hnv1, C1.mapErr hnv1 hs1, hkeep1, hsat1, ha1', ha2', hpay⟩

theorem exprRelWith_bind_trace
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} (C1 C2 : DynEvalCtx Δ)
    {k : Nat} {w : World k}
    {R Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (he : exprRelWith errRel Δ k w R e1 e2)
    (hK : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (v1 v2 : DynExpr),
      WExtKeepDefs j (truncLe hjk w) w' →
      isDynVal v1 = true →
      isDynVal v2 = true →
      (∃ σ0 σ1' a0 a1', DynStepFnStar Δ (wBase w').defs1 σ0 a0 e1 σ1' a1' v1) →
      R j w' v1 v2 →
      exprRelWith errRel Δ j w' Q (C1.K v1) (C2.K v2)) :
    exprRelWith errRel Δ k w Q (C1.K e1) (C2.K e2) :=
  fun σ1 σ2 a1 a2 hsat ha1 ha2 =>
    stepSimWith_bind_trace C1 C2 (.refl σ1 a1 e1) (he σ1 σ2 a1 a2 hsat ha1 ha2)
      (fun j hjk w' v1 v2 hkeep hv1 hv2 ⟨σ1', a1', htr⟩ hr =>
        hK j hjk w' v1 v2 hkeep hv1 hv2 ⟨σ1, σ1', a1, a1', htr⟩ hr)

theorem exprRelWith_bind
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} (C1 C2 : DynEvalCtx Δ)
    {k : Nat} {w : World k}
    {R Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    {e1 e2 : DynExpr}
    (he : exprRelWith errRel Δ k w R e1 e2)
    (hK : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (v1 v2 : DynExpr),
      WExtKeepDefs j (truncLe hjk w) w' →
      isDynVal v1 = true →
      isDynVal v2 = true →
      R j w' v1 v2 →
      exprRelWith errRel Δ j w' Q (C1.K v1) (C2.K v2)) :
    exprRelWith errRel Δ k w Q (C1.K e1) (C2.K e2) :=
  exprRelWith_bind_trace C1 C2 he (fun j hjk w' v1 v2 hkeep hv1 hv2 _ hr => hK j hjk w' v1 v2 hkeep hv1 hv2 hr)

abbrev RawFam := (m : Nat) → World m → DynExpr → DynExpr → Prop

inductive RawTail where
  | closed
  | slush (rel : RawFam)

structure RawSchema where
  entries : List (PString × RawFam)
  tail : RawTail
  ordered : Bool

inductive SemTail where
  | closed
  | slush (R : SemTypeFam)

structure SemSchema where
  entries : List (PString × SemTypeFam)
  tail : SemTail
  ordered : Bool

def SemTail.toRaw : SemTail → RawTail
  | .closed => .closed
  | .slush Rf => .slush Rf.rel

def SemSchema.toRaw (s : SemSchema) : RawSchema where
  entries := s.entries.map (fun (k, Rf) => (k, Rf.rel))
  tail := s.tail.toRaw
  ordered := s.ordered

def lookupRawKey : List (PString × RawFam) → PString → Option RawFam
  | [], _ => none
  | (k', r) :: rest, k => if k' == k then some r else lookupRawKey rest k

def lookupSemKey : List (PString × SemTypeFam) → PString → Option SemTypeFam
  | [], _ => none
  | (k', Rf) :: rest, k => if k' == k then some Rf else lookupSemKey rest k

theorem lookupRawKey_toRaw (es : List (PString × SemTypeFam)) (k : PString) :
    lookupRawKey (es.map (fun (nm, Rf) => (nm, Rf.rel))) k =
      (lookupSemKey es k).map SemTypeFam.rel := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, Rf⟩
    dsimp only [List.map, lookupRawKey, lookupSemKey]
    by_cases h : (nm == k) = true
    · simp [h]
    · simp [h, ih]

def evalColKey (ρK : List PString) : ColKey → PString
  | .lit s => s
  | .kvar i => ρK.getD i PString.empty

def evalColKeyList (ρK : List PString) (ks : List ColKey) : List PString :=
  ks.map (evalColKey ρK)

def lookupKeyFieldSyntax (ρK : List PString) : List (ColKey × Ty) → PString → Option Ty
  | [], _ => none
  | (ck, t) :: rest, k =>
    if evalColKey ρK ck == k then some t else lookupKeyFieldSyntax ρK rest k

theorem lookupKeyFieldSyntax_mem {ρK : List PString} :
    ∀ {es : List (ColKey × Ty)} {k : PString} {t : Ty},
      lookupKeyFieldSyntax ρK es k = some t →
      ∃ ck, (ck, t) ∈ es ∧ evalColKey ρK ck = k
  | [], _, _, h => by cases h
  | (ck, t') :: rest, k, t, h => by
    dsimp only [lookupKeyFieldSyntax] at h
    by_cases heq : (evalColKey ρK ck == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨ck, List.mem_cons_self, LawfulBEq.eq_of_beq heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ck0, hm, hk⟩ := lookupKeyFieldSyntax_mem h
      exact ⟨ck0, List.mem_cons_of_mem _ hm, hk⟩

def semKeyApart (ak : PString) (rs : SemSchema) : Bool :=
  rs.entries.all (fun (ek, _) => ak != ek) &&
  match rs.tail with
  | .closed => true
  | .slush _ => false

def HasRefInvRaw : (n : Nat) → World n → Nat → Nat → RawFam → Prop
  | 0, w, l1, l2, _ => (wBase w).locBij.Rel l1 l2
  | n + 1, w, l1, l2, rel =>
    (wBase w).locBij.Rel l1 l2 ∧
    ∃ P, (l1, l2, .refKind, P) ∈ wCells w ∧
      ∀ (k : Nat) (hk : k ≤ n) (wk : World k),
        (wBase w).defs1 <+: (wBase wk).defs1 →
        ∀ (v1 v2 : DynExpr),
          evalAt P k hk wk v1 v2 ↔ rel k wk v1 v2

def HasArrInvRaw : (n : Nat) → World n → Nat → Nat → RawFam → Prop
  | 0, w, l1, l2, _ => (wBase w).locBij.Rel l1 l2
  | n + 1, w, l1, l2, rel =>
    (wBase w).locBij.Rel l1 l2 ∧
    ∃ P, (l1, l2, .arrKind, P) ∈ wCells w ∧
      ∀ (k : Nat) (hk : k ≤ n) (wk : World k),
        (wBase w).defs1 <+: (wBase wk).defs1 →
        ∀ (v1 v2 : DynExpr),
          evalAt P k hk wk v1 v2 ↔ rel k wk v1 v2

@[simp] theorem HasRefInvRaw_sem (n : Nat) (w : World n) (l1 l2 : Nat) (Rf : SemTypeFam) :
    HasRefInvRaw n w l1 l2 Rf.rel = HasRefInv n w l1 l2 Rf := by
  cases n <;> rfl

@[simp] theorem HasArrInvRaw_sem (n : Nat) (w : World n) (l1 l2 : Nat) (Rf : SemTypeFam) :
    HasArrInvRaw n w l1 l2 Rf.rel = HasArrInv n w l1 l2 Rf := by
  cases n <;> rfl

theorem HasRefInvRaw.congr_defs {n : Nat} {w : World n} {l1 l2 : Nat} {r1 r2 : RawFam}
    (heq : ∀ j, j < n → ∀ wj, (wBase w).defs1 <+: (wBase wj).defs1 →
      ∀ u1 u2, r1 j wj u1 u2 ↔ r2 j wj u1 u2)
    (h : HasRefInvRaw n w l1 l2 r1) :
    HasRefInvRaw n w l1 l2 r2 := by
  cases n with
  | zero => exact h
  | succ m =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    exact ⟨hl, P, hmem, fun k hk wk hpre v1 v2 =>
      (hiff k hk wk hpre v1 v2).trans (heq k (Nat.lt_succ_of_le hk) wk hpre v1 v2)⟩

theorem HasArrInvRaw.congr_defs {n : Nat} {w : World n} {l1 l2 : Nat} {r1 r2 : RawFam}
    (heq : ∀ j, j < n → ∀ wj, (wBase w).defs1 <+: (wBase wj).defs1 →
      ∀ u1 u2, r1 j wj u1 u2 ↔ r2 j wj u1 u2)
    (h : HasArrInvRaw n w l1 l2 r1) :
    HasArrInvRaw n w l1 l2 r2 := by
  cases n with
  | zero => exact h
  | succ m =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    exact ⟨hl, P, hmem, fun k hk wk hpre v1 v2 =>
      (hiff k hk wk hpre v1 v2).trans (heq k (Nat.lt_succ_of_le hk) wk hpre v1 v2)⟩

theorem HasRefInvRaw.congr {n : Nat} {w : World n} {l1 l2 : Nat} {r1 r2 : RawFam}
    (heq : ∀ j, j < n → ∀ wj u1 u2, r1 j wj u1 u2 ↔ r2 j wj u1 u2)
    (h : HasRefInvRaw n w l1 l2 r1) :
    HasRefInvRaw n w l1 l2 r2 :=
  h.congr_defs (fun j hj wj _ u1 u2 => heq j hj wj u1 u2)

theorem HasArrInvRaw.congr {n : Nat} {w : World n} {l1 l2 : Nat} {r1 r2 : RawFam}
    (heq : ∀ j, j < n → ∀ wj u1 u2, r1 j wj u1 u2 ↔ r2 j wj u1 u2)
    (h : HasArrInvRaw n w l1 l2 r1) :
    HasArrInvRaw n w l1 l2 r2 :=
  h.congr_defs (fun j hj wj _ u1 u2 => heq j hj wj u1 u2)

theorem HasRefInvRaw.mono {n : Nat} {w w' : World n} {l1 l2 : Nat} {r : RawFam}
    (hext : WExt n w w') (h : HasRefInvRaw n w l1 l2 r) : HasRefInvRaw n w' l1 l2 r := by
  cases n with
  | zero => exact hext.locSub h
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    obtain ⟨P', hmem', hpeq⟩ := hext.2 l1 l2 .refKind P hmem
    exact ⟨hext.1.locSub hl, P', hmem', fun k hk wk hpre v1 v2 =>
      (hpeq.symm.evalAt_iff k hk wk v1 v2).trans
        (hiff k hk wk (hext.1.defs1Pre.trans hpre) v1 v2)⟩

theorem HasArrInvRaw.mono {n : Nat} {w w' : World n} {l1 l2 : Nat} {r : RawFam}
    (hext : WExt n w w') (h : HasArrInvRaw n w l1 l2 r) : HasArrInvRaw n w' l1 l2 r := by
  cases n with
  | zero => exact hext.locSub h
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    obtain ⟨P', hmem', hpeq⟩ := hext.2 l1 l2 .arrKind P hmem
    exact ⟨hext.1.locSub hl, P', hmem', fun k hk wk hpre v1 v2 =>
      (hpeq.symm.evalAt_iff k hk wk v1 v2).trans
        (hiff k hk wk (hext.1.defs1Pre.trans hpre) v1 v2)⟩

theorem HasRefInvRaw.anti {n : Nat} {w : World (n + 1)} {l1 l2 : Nat} {r : RawFam}
    (h : HasRefInvRaw (n + 1) w l1 l2 r) : HasRefInvRaw n (trunc1 w) l1 l2 r := by
  cases n with
  | zero => exact h.1
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    refine ⟨hl, P.2, List.mem_map.mpr ⟨(l1, l2, .refKind, P), hmem, rfl⟩, fun k hk wk hpre v1 v2 => ?_⟩
    rw [wBase_trunc1] at hpre
    rw [← evalAt_succ P hk wk]
    exact hiff k (Nat.le_succ_of_le hk) wk hpre v1 v2

theorem HasArrInvRaw.anti {n : Nat} {w : World (n + 1)} {l1 l2 : Nat} {r : RawFam}
    (h : HasArrInvRaw (n + 1) w l1 l2 r) : HasArrInvRaw n (trunc1 w) l1 l2 r := by
  cases n with
  | zero => exact h.1
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    refine ⟨hl, P.2, List.mem_map.mpr ⟨(l1, l2, .arrKind, P), hmem, rfl⟩, fun k hk wk hpre v1 v2 => ?_⟩
    rw [wBase_trunc1] at hpre
    rw [← evalAt_succ P hk wk]
    exact hiff k (Nat.le_succ_of_le hk) wk hpre v1 v2

def extractDynListPairs (adtId : Nat) (abij : PartialBij) :
    DynExpr → DynExpr → Option (List (DynExpr × DynExpr))
  | .adtCtor a1 0 (some id1) [], .adtCtor a2 0 (some id2) [] =>
    if a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs) then some [] else none
  | .adtCtor a1 1 (some id1) [h1, t1], .adtCtor a2 1 (some id2) [h2, t2] =>
    if a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs) then
      match extractDynListPairs adtId abij t1 t2 with
      | some rest => some ((h1, h2) :: rest)
      | none => none
    else none
  | _, _ => none

theorem extractDynListPairs_mono {adtId : Nat} {abij abij' : PartialBij}
    (hsub : abij.Sub abij') :
    ∀ {v1 v2 : DynExpr} {pairs : List (DynExpr × DynExpr)},
      extractDynListPairs adtId abij v1 v2 = some pairs →
      extractDynListPairs adtId abij' v1 v2 = some pairs := by
  intro v1 v2 pairs h
  unfold extractDynListPairs at h
  split at h
  · rename_i a1 id1 a2 id2
    by_cases hc : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hc' : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij'.pairs)) = true := by
        simp [hc.1.1, hc.1.2, hsub hc.2]
      simp [extractDynListPairs, hc', h]
    · simp [hc] at h
  · rename_i a1 id1 h1 t1 a2 id2 h2 t2
    by_cases hc : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs)) = true
    · simp only [hc, ↓reduceIte] at h
      cases htl : extractDynListPairs adtId abij t1 t2 with
      | none => rw [htl] at h; cases h
      | some rest =>
        rw [htl] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hc' : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij'.pairs)) = true := by
          simp [hc.1.1, hc.1.2, hsub hc.2]
        have ihtl := extractDynListPairs_mono hsub htl
        simp [extractDynListPairs, hc', ihtl, h]
    · simp [hc] at h
  · cases h

theorem extractDynListPairs_to_valList {adtId : Nat} {abij : PartialBij} {P : DynExpr → Prop} :
    ∀ {v1 v2 : DynExpr} {pairs : List (DynExpr × DynExpr)},
      extractDynListPairs adtId abij v1 v2 = some pairs →
      (∀ p ∈ pairs, P p.1) →
      ValList adtId P v1 := by
  intro v1 v2 pairs h hP
  unfold extractDynListPairs at h
  split at h
  · rename_i a1 id1 a2 id2
    by_cases hc : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨rfl, _⟩, _⟩
      exact .empty id1
    · simp [hc] at h
  · rename_i a1 id1 h1 t1 a2 id2 h2 t2
    by_cases hc : (a1 == adtId && a2 == adtId && decide ((id1, id2) ∈ abij.pairs)) = true
    · simp only [hc, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨heqA, _⟩, _⟩
      subst heqA
      cases htl : extractDynListPairs a1 abij t1 t2 with
      | none => rw [htl] at h; cases h
      | some rest =>
        rw [htl] at h
        rcases Option.some.inj h with rfl
        exact .link id1 (hP (h1, h2) List.mem_cons_self)
          (extractDynListPairs_to_valList htl (fun p hp => hP p (List.mem_cons_of_mem _ hp)))
    · simp [hc] at h
  · cases h

def resolveRefineValIndex (defs1 : DynDefs) (γ1 : List DynExpr) (α1 : List (List DynExpr)) :
    ValIndex → Option DynExpr
  | .local idx => γ1[idx]?
  | .param ad p => (α1[ad]?).bind (·[p]?)
  | .global defIdx false => defs1[defIdx]?
  | .global _ true => none
  | .unres => none

def resolveRefineValArgs (defs1 : DynDefs) (γ1 : List DynExpr) (α1 : List (List DynExpr)) :
    List ValIndex → Option (List DynExpr)
  | [] => some []
  | va :: rest =>
    match resolveRefineValIndex defs1 γ1 α1 va, resolveRefineValArgs defs1 γ1 α1 rest with
    | some e, some es => some (e :: es)
    | _, _ => none

theorem resolveRefineValIndex_mono_defs {defs1 defs1' : DynDefs}
    (hpre : defs1 <+: defs1') (γ1 : List DynExpr) (α1 : List (List DynExpr)) :
    ∀ {vi : ValIndex} {e : DynExpr},
      resolveRefineValIndex defs1 γ1 α1 vi = some e →
      resolveRefineValIndex defs1' γ1 α1 vi = some e
  | .local _, _, h => h
  | .param _ _, _, h => h
  | .global _ false, _, h => prefix_getElem?_some hpre h
  | .global _ true, _, h => by cases h
  | .unres, _, h => by cases h

theorem resolveRefineValArgs_mono_defs {defs1 defs1' : DynDefs}
    (hpre : defs1 <+: defs1') (γ1 : List DynExpr) (α1 : List (List DynExpr)) :
    ∀ {vas : List ValIndex} {es : List DynExpr},
      resolveRefineValArgs defs1 γ1 α1 vas = some es →
      resolveRefineValArgs defs1' γ1 α1 vas = some es
  | [], _, h => h
  | va :: rest, _, h => by
    dsimp only [resolveRefineValArgs] at h ⊢
    cases h1 : resolveRefineValIndex defs1 γ1 α1 va with
    | none => rw [h1] at h; cases h
    | some e =>
      rw [h1] at h
      cases h2 : resolveRefineValArgs defs1 γ1 α1 rest with
      | none => rw [h2] at h; cases h
      | some tail =>
        rw [h2] at h
        rw [resolveRefineValIndex_mono_defs hpre γ1 α1 h1,
            resolveRefineValArgs_mono_defs hpre γ1 α1 h2]
        exact h

def RefineSide1Holds (Δ : Adts) (R : Refines) (rId : Nat) (valArgs : List ValIndex)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (defs1 : DynDefs) (v1 : DynExpr) : Prop :=
  match resolveRefineValArgs defs1 γ1 α1 valArgs with
  | none => False
  | some argExprs =>
    match R[rId]? with
    | none => True
    | some rd =>
      match rd.predDefIdx with
      | none => True
      | some predDefIdx =>
        ∃ (D0 : DynDefs),
          D0 <+: defs1 ∧
          ∃ (σ0 σ1 : DynStore) (a0 a1 : Nat),
            DynStepFnStar Δ D0 σ0 a0 (.app (.gvar predDefIdx) (argExprs ++ [v1])) σ1 a1 (.lit (.bool true))

theorem RefineSide1Holds.mono_defs {Δ : Adts} {R : Refines} {rId : Nat} {valArgs : List ValIndex}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {defs1 defs1' : DynDefs} {v1 : DynExpr}
    (hpre : defs1 <+: defs1')
    (h : RefineSide1Holds Δ R rId valArgs γ1 α1 defs1 v1) :
    RefineSide1Holds Δ R rId valArgs γ1 α1 defs1' v1 := by
  unfold RefineSide1Holds at h ⊢
  cases hr : resolveRefineValArgs defs1 γ1 α1 valArgs with
  | none => rw [hr] at h; exact False.elim h
  | some argExprs =>
    rw [hr] at h
    rw [resolveRefineValArgs_mono_defs hpre γ1 α1 hr]
    dsimp only at h ⊢
    cases hR : R[rId]? with
    | none => trivial
    | some rd =>
      rw [hR] at h
      dsimp only at h ⊢
      cases hp : rd.predDefIdx with
      | none => trivial
      | some predDefIdx =>
        rw [hp] at h
        dsimp only at h ⊢
        rcases h with ⟨D0, hpre0, σ0, σ1, a0, a1, hstar⟩
        exact ⟨D0, hpre0.trans hpre, σ0, σ1, a0, a1, hstar⟩

mutual
def tyMeasure : Ty → Nat
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => 1
  | .arrow ps r => 1 + tyListMeasure ps + tyMeasure r
  | .meth s fn => 1 + tyMeasure s + tyMeasure fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
    1 + tyMeasure b
  | .tuple ts => 1 + tyListMeasure ts
  | .record fs => 1 + tyFieldsMeasure fs
  | .openRec s | .table s | .row s => 1 + schemaMeasure s
  | .data _ args => 1 + tyVarsMeasure args
  | .refine _ args _ u => 1 + tyVarsMeasure args + tyMeasure u
  | .union a b => 1 + tyMeasure a + tyMeasure b

def rowTailMeasure : RowTail → Nat
  | .closed | .rvar _ => 1
  | .slush t => 1 + tyMeasure t

def schemaMeasure : Schema → Nat
  | .mk es tl _ => 1 + keyFieldsMeasure es + rowTailMeasure tl

def keyFieldsMeasure : List (ColKey × Ty) → Nat
  | [] => 0
  | (_, t) :: rest => 1 + tyMeasure t + keyFieldsMeasure rest

def tyListMeasure : List Ty → Nat
  | [] => 0
  | t :: ts => 1 + tyMeasure t + tyListMeasure ts

def tyFieldsMeasure : List (PString × Ty) → Nat
  | [] => 0
  | (_, t) :: rest => 1 + tyMeasure t + tyFieldsMeasure rest

def tyVarsMeasure : List (Variance × Ty) → Nat
  | [] => 0
  | (_, t) :: rest => 1 + tyMeasure t + tyVarsMeasure rest
end

theorem tyMeasure_lt_of_mem_list {t : Ty} :
    ∀ {ts : List Ty}, t ∈ ts → tyMeasure t < 1 + tyListMeasure ts
  | [], h => by cases h
  | t' :: rest, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [tyListMeasure]; omega
    · have ih := tyMeasure_lt_of_mem_list hm
      simp only [tyListMeasure] at ih ⊢; omega

theorem tyMeasure_lt_of_getElem_list {ts : List Ty} {i : Nat} (hi : i < ts.length) :
    tyMeasure ts[i] < 1 + tyListMeasure ts :=
  tyMeasure_lt_of_mem_list (List.getElem_mem hi)

theorem tyMeasure_lt_of_mem_fields {k : PString} {t : Ty} :
    ∀ {fs : List (PString × Ty)}, (k, t) ∈ fs → tyMeasure t < 1 + tyFieldsMeasure fs
  | [], h => by cases h
  | (_, _) :: rest, h => by
    rcases List.mem_cons.mp h with heq | hm
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [tyFieldsMeasure]; omega
    · have ih := tyMeasure_lt_of_mem_fields hm
      simp only [tyFieldsMeasure] at ih ⊢; omega

theorem tyMeasure_lt_of_lookupField {fs : List (PString × Ty)} {k : PString} {t : Ty}
    (h : lookupField fs k = some t) : tyMeasure t < 1 + tyFieldsMeasure fs := by
  induction fs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k', t'⟩
    dsimp only [lookupField] at h
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [tyFieldsMeasure]; omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      have ihr := ih h
      simp only [tyFieldsMeasure] at ihr ⊢; omega

theorem tyMeasure_lt_of_mem_keyFields {ck : ColKey} {t : Ty} :
    ∀ {es : List (ColKey × Ty)}, (ck, t) ∈ es → tyMeasure t < 1 + keyFieldsMeasure es
  | [], h => by cases h
  | (_, _) :: rest, h => by
    rcases List.mem_cons.mp h with heq | hm
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [keyFieldsMeasure]; omega
    · have ih := tyMeasure_lt_of_mem_keyFields hm
      simp only [keyFieldsMeasure] at ih ⊢; omega

theorem tyMeasure_lt_of_lookupKeyFieldSyntax {ρK : List PString} {es : List (ColKey × Ty)}
    {k : PString} {t : Ty} (h : lookupKeyFieldSyntax ρK es k = some t) :
    tyMeasure t < 1 + keyFieldsMeasure es := by
  obtain ⟨ck, hm, _⟩ := lookupKeyFieldSyntax_mem h
  exact tyMeasure_lt_of_mem_keyFields hm

theorem tyMeasure_lt_of_mem_vars {vr : Variance} {t : Ty} :
    ∀ {vs : List (Variance × Ty)}, (vr, t) ∈ vs → tyMeasure t < 1 + tyVarsMeasure vs
  | [], h => by cases h
  | (_, _) :: rest, h => by
    rcases List.mem_cons.mp h with heq | hm
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [tyVarsMeasure]; omega
    · have ih := tyMeasure_lt_of_mem_vars hm
      simp only [tyVarsMeasure] at ih ⊢; omega

def topBit : Ty → Nat
  | .top => 0
  | _ => 1

private theorem lex3_lt_k {j k a1 a2 b1 b2 : Nat} (hj : j < k) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, a1, b1) (k, a2, b2) :=
  .left _ _ hj

private theorem lex3_top {j k : Nat} {t : Ty} (hnot : t ≠ .top) (hj : j ≤ k) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, topBit .top, tyMeasure .top) (k, topBit t, tyMeasure t) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    have htb : topBit t = 1 := by cases t <;> first | contradiction | rfl
    rw [htb]
    exact .right _ (.left _ _ Nat.zero_lt_one)

private theorem lex3_le_sub {j k : Nat} {t' t : Ty} (hnot : t ≠ .top) (hj : j ≤ k)
    (hm : tyMeasure t' < tyMeasure t) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, topBit t', tyMeasure t') (k, topBit t, tyMeasure t) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    have htb : topBit t = 1 := by cases t <;> first | contradiction | rfl
    rw [htb]
    by_cases htop' : t' = .top
    · subst htop'
      exact .right _ (.left _ _ Nat.zero_lt_one)
    · have htb' : topBit t' = 1 := by cases t' <;> first | contradiction | rfl
      rw [htb']
      exact .right _ (.right _ hm)

def botRawFam : RawFam := fun _ _ _ _ => False

def extMuRaw (k : Nat)
    (prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop)
    (P : World k → DynExpr → DynExpr → Prop) : RawFam :=
  fun m wm u1 u2 =>
    if hm : m < k then prev m hm wm u1 u2
    else if heq : m = k then P (heq ▸ wm) u1 u2
    else False

@[simp] theorem extMuRaw_lt {k m : Nat}
    (prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop)
    (P : World k → DynExpr → DynExpr → Prop)
    (hm : m < k) (wm : World m) (u1 u2 : DynExpr) :
    extMuRaw k prev P m wm u1 u2 = prev m hm wm u1 u2 := by
  simp [extMuRaw, hm]

@[simp] theorem extMuRaw_eq {k : Nat}
    (prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop)
    (P : World k → DynExpr → DynExpr → Prop)
    (wk : World k) (u1 u2 : DynExpr) :
    extMuRaw k prev P k wk u1 u2 = P wk u1 u2 := by
  simp [extMuRaw]

def SemFieldCanBeMethAtRaw (defs1 : DynDefs) (r : RawFam) : Prop :=
  ∃ (w0 : World 0) (ar : Nat) (d1 d2 : DynExpr),
    (wBase w0).defs1 = defs1 ∧ r 0 w0 (.lam ar d1) (.lam ar d2)

def rawInterp (Δ : Adts) (R : Refines)
    (k : Nat) (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (t : Ty)
    (w : World k) (v1 v2 : DynExpr) : Prop :=
  match t with
  | .bot => False
  | .num =>
    ∃ n : NumVal, v1 = .lit (.num n) ∧ v2 = .lit (.num n)
  | .str =>
    ∃ s : PString, v1 = .lit (.str s) ∧ v2 = .lit (.str s)
  | .singStr ck =>
    let s := evalColKey ρK ck
    v1 = .lit (.str s) ∧ v2 = .lit (.str s)
  | .bool =>
    ∃ b : Bool, v1 = .lit (.bool b) ∧ v2 = .lit (.bool b)
  | .nothing =>
    v1 = .lit .nothing ∧ v2 = .lit .nothing
  | .tvar i =>
    (ρT.getD i botRawFam) k w v1 v2
  | .top =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    isDynMethVal v1 = false ∧
    isDynMethVal v2 = false ∧
    match k with
    | 0 => True
    | k' + 1 =>
      match v1, v2 with
      | .refVal l1, .refVal l2 =>
        ∃ Rf : SemTypeFam,
          (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          HasRefInv (k' + 1) w l1 l2 Rf
      | .arrVal l1, .arrVal l2 =>
        ∃ Rf : SemTypeFam,
          (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          HasArrInv (k' + 1) w l1 l2 Rf
      | .tuple (some _) vs1, .tuple (some _) vs2 =>
        vs1.length = vs2.length ∧
        ∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
          isDynMethVal vs1[i] = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vs1[i] vs2[i]
      | .record (some _) fs1, .record (some _) fs2 =>
        distinctStrings (fs1.map Prod.fst) = true ∧
        fs1.map Prod.fst = fs2.map Prod.fst ∧
        ∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
          isDynMethVal fs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) fs1[i].2 fs2[i].2
      | .rowLit (some _) fs1, .rowLit (some _) fs2 =>
        distinctStrings (fs1.map Prod.fst) = true ∧
        fs1.map Prod.fst = fs2.map Prod.fst ∧
        ∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
          rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) fs1[i].2 fs2[i].2
      | .tableLit (some _) cols1 rs1, .tableLit (some _) cols2 rs2 =>
        cols1 = cols2 ∧
        distinctStrings cols1 = true ∧
        rs1.length = rs2.length ∧
        ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
          rs1[rIdx].length = cols1.length ∧
          rs2[rIdx].length = cols1.length ∧
          ∀ (cIdx : Nat) (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) rs1[rIdx][cIdx] rs2[rIdx][cIdx]
      | .adtCtor a1 c1 (some _) vs1, .adtCtor a2 c2 (some _) vs2 =>
        a1 = a2 ∧ c1 = c2 ∧
        ∃ (adt : AdtDecl) (vdecl : VariantDecl) (Rs : List SemTypeFam),
          Δ[a1]? = some adt ∧
          adt.variants[c1]? = some vdecl ∧
          Rs.length = adt.variances.length ∧
          vs1.length = vdecl.fields.length ∧
          vs2.length = vdecl.fields.length ∧
          (∀ Rf ∈ Rs, ∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          ∀ (i : Nat) (hi : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R k' (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]
      | _, _ => True
  | .arrow ps r =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    isDynFuncVal v1 = true ∧
    isDynFuncVal v2 = true ∧
    match k with
    | 0 => True
    | k' + 1 =>
      ∀ (j' : Nat) (hj : j' ≤ k') (wj : World (j' + 1)),
        WExt (j' + 1) (truncLe (Nat.succ_le_succ hj) w) wj →
        ((wBase (trunc1 wj)).defs1.length = (wBase (trunc1 wj)).defs2.length ∧
         (∀ (i : Nat) (d1 : DynExpr), (wBase (trunc1 wj)).defs1[i]? = some d1 → isDynVal d1 = true) ∧
         (∀ (i : Nat) (d2 : DynExpr), (wBase (trunc1 wj)).defs2[i]? = some d2 → isDynVal d2 = true) ∧
         (∀ (adtId : Nat) (adt : AdtDecl) (h : AdtEqualsHook),
           Δ[adtId]? = some adt →
           adt.equalsHook = some h →
           ∀ (d1 : DynExpr), (wBase (trunc1 wj)).defs1[h.defIdx]? = some d1 →
             ∃ (d2 : DynExpr),
               (wBase (trunc1 wj)).defs2[h.defIdx]? = some d2 ∧
               rawInterp Δ R j' [] [] [] [] []
                 (expectedEqualsHookTy adtId adt h.eqResAdtId h.eqModeAdtId)
                 (trunc1 wj) d1 d2) ∧
         PureDefsBridge Δ (wBase (trunc1 wj)).defs1.length (wBase (trunc1 wj)).defs1
           (wBase (trunc1 wj)).canonDefs (maxDynStoreFreePred (wBase (trunc1 wj)).canonDefs)) →
        ∀ (vs1 vs2 : List DynExpr),
          vs1.length = ps.length →
          vs2.length = ps.length →
          (∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i]) →
          exprRelWith
            (fun m wm u1 u2 => if hm : m < k' + 1 then rawInterp Δ R m [] [] [] [] [] .top wm u1 u2 else False)
            Δ (j' + 1) wj
            (fun m wm u1 u2 => if hm : m ≤ k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (vs1 :: α1) r wm u1 u2 else False)
            (.app v1 vs1) (.app v2 vs2)
  | .meth s fn =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    (∃ ar b1 b2, v1 = .methVal (.lam ar b1) ∧ v2 = .methVal (.lam ar b2)) ∧
    match k with
    | 0 => True
    | k' + 1 =>
      ∀ (ar : Nat) (b1 b2 : DynExpr),
        v1 = .methVal (.lam ar b1) →
        v2 = .methVal (.lam ar b2) →
        ∀ (j' : Nat) (hj : j' ≤ k') (wj : World j'),
          WExt j' (truncLe hj (trunc1 w)) wj →
          ∀ (self1 self2 : DynExpr),
            rawInterp Δ R j' ρT ρK ρR γ1 α1 s wj self1 self2 →
            rawInterp Δ R j' ρT ρK ρR γ1 α1 fn wj
              (bindDynMethodSelf Δ self1 (.lam ar b1))
              (bindDynMethodSelf Δ self2 (.lam ar b2))
  | .forall_ b =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∀ (Rf : SemTypeFam),
      (∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
        Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
      rawInterp Δ R k (Rf.rel :: ρT) ρK ρR γ1 α1 b w v1 v2
  | .forallKey avoid b =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∀ (s : PString),
      (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
      rawInterp Δ R k ρT (s :: ρK) ρR γ1 α1 b w v1 v2
  | .forallRow avoid b =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∀ (rs : SemSchema),
      rs.ordered = false →
      distinctStrings (rs.entries.map Prod.fst) = true →
      (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
      (∀ (p : PString × SemTypeFam), p ∈ rs.entries →
        ∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
          p.2.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
      (∀ (Rt : SemTypeFam), rs.tail = .slush Rt →
        ∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
          Rt.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
      rawInterp Δ R k ρT ρK (rs.toRaw :: ρR) γ1 α1 b w v1 v2
  | .mu body =>
    let prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop :=
      fun j _ wj u1 u2 => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body) wj u1 u2
    rawInterp Δ R k [] [] [] [] [] .top w v1 v2 ∧
    ∀ (P : World k → DynExpr → DynExpr → Prop),
      (∀ (wk : World k) (u1 u2 : DynExpr),
        rawInterp Δ R k [] [] [] [] [] .top wk u1 u2 →
        rawInterp Δ R k (extMuRaw k prev P :: ρT) ρK ρR γ1 α1 body wk u1 u2 → P wk u1 u2) →
      P w v1 v2
  | .tuple ts =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (id1 id2 : Nat) (vs1 vs2 : List DynExpr),
      v1 = .tuple (some id1) vs1 ∧
      v2 = .tuple (some id2) vs2 ∧
      vs1.length = ts.length ∧
      vs2.length = ts.length ∧
      ∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        rawInterp Δ R k ρT ρK ρR γ1 α1 ts[i] w vs1[i] vs2[i]
  | .record fs =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (id1 id2 : Nat) (vfs1 vfs2 : List (PString × DynExpr)),
      v1 = .record (some id1) vfs1 ∧
      v2 = .record (some id2) vfs2 ∧
      distinctStrings (vfs1.map Prod.fst) = true ∧
      vfs1.map Prod.fst = vfs2.map Prod.fst ∧
      (match k with
       | 0 => True
       | k' + 1 =>
         ∀ (i : Nat) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
           isDynMethVal vfs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vfs1[i].2 vfs2[i].2) ∧
      ∀ (col : PString) (ft : Ty),
        lookupField fs col = some ft →
        ∃ fv1 fv2,
          lookupDynFieldExpr vfs1 col = some fv1 ∧
          lookupDynFieldExpr vfs2 col = some fv2 ∧
          rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2
  | .openRec (.mk es tl ord) =>
    let fieldAt (m : Nat) (wm : World m) (col : PString) : Option (DynExpr → DynExpr → Prop) :=
      match hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        if hm : m ≤ k then
          have _ : tyMeasure ft < 1 + keyFieldsMeasure es :=
            tyMeasure_lt_of_lookupKeyFieldSyntax hlk
          some (rawInterp Δ R m ρT ρK ρR γ1 α1 ft wm)
        else none
      | none =>
        match tl with
        | .rvar r =>
          match ρR[r]? with
          | some rs => (lookupRawKey rs.entries col).map (fun rf => rf m wm)
          | none => none
        | _ => none
    let canBeMeth (defs1 : DynDefs) (col : PString) : Prop :=
      match hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        have _ : tyMeasure ft < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        ∃ (w0 : World 0) (ar : Nat) (d1 d2 : DynExpr),
          (wBase w0).defs1 = defs1 ∧
          rawInterp Δ R 0 ρT ρK ρR γ1 α1 ft w0 (.lam ar d1) (.lam ar d2)
      | none =>
        match tl with
        | .rvar r =>
          match ρR[r]? with
          | some rs =>
            match lookupRawKey rs.entries col with
            | some rf => SemFieldCanBeMethAtRaw defs1 rf
            | none => False
          | none => False
        | _ => False
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (id1 id2 : Nat) (vfs1 vfs2 : List (PString × DynExpr)),
      v1 = .record (some id1) vfs1 ∧
      v2 = .record (some id2) vfs2 ∧
      distinctStrings (vfs1.map Prod.fst) = true ∧
      vfs1.map Prod.fst = vfs2.map Prod.fst ∧
      (match k with
       | 0 => True
       | k' + 1 =>
         ∀ (i : Nat) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
           isDynMethVal vfs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vfs1[i].2 vfs2[i].2) ∧
      (∀ (col : PString) (P_col : DynExpr → DynExpr → Prop),
        fieldAt k w col = some P_col →
        ∃ fv1 fv2,
          lookupDynFieldExpr vfs1 col = some fv1 ∧
          lookupDynFieldExpr vfs2 col = some fv2 ∧
          ((isDynMethVal fv1 = false ∧ isDynMethVal fv2 = false ∧ P_col fv1 fv2) ∨
           (∃ ar b1 b2, fv1 = .methVal (.lam ar b1) ∧ fv2 = .methVal (.lam ar b2) ∧ canBeMeth (wBase w).defs1 col))) ∧
      (match k with
       | 0 => True
       | k' + 1 =>
         ∀ (j' : Nat) (hj : j' ≤ k') (wj : World j'),
           WExt j' (truncLe hj (trunc1 w)) wj →
           ∀ (id1' id2' : Nat) (uvs1 uvs2 : List (PString × DynExpr)),
             (wBase wj).allocBij.Rel id1' id2' →
             distinctStrings (uvs1.map Prod.fst) = true →
             uvs1.map Prod.fst = uvs2.map Prod.fst →
             ValShapeSimFields (wBase wj).allocBij (wBase wj).locBij uvs1 uvs2 →
             (∀ (uIdx : Nat) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
               ∃ P_u,
                 fieldAt j' wj uvs1[uIdx].1 = some P_u ∧
                 ((isDynMethVal uvs1[uIdx].2 = false ∧ isDynMethVal uvs2[uIdx].2 = false ∧
                   P_u uvs1[uIdx].2 uvs2[uIdx].2) ∨
                  (∃ ar ub1 ub2,
                    uvs1[uIdx].2 = .methVal (.lam ar ub1) ∧
                    uvs2[uIdx].2 = .methVal (.lam ar ub2) ∧
                    canBeMeth (wBase wj).defs1 uvs1[uIdx].1 ∧
                    ∀ (i' : Nat) (hi : i' ≤ j') (wi : World i'),
                      WExt i' (truncLe hi wj) wi →
                      ∀ (s1 s2 : DynExpr),
                        rawInterp Δ R i' ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) wi s1 s2 →
                        ∀ P_ui, fieldAt i' wi uvs1[uIdx].1 = some P_ui →
                          P_ui (bindDynMethodSelf Δ s1 (.lam ar ub1))
                            (bindDynMethodSelf Δ s2 (.lam ar ub2))))) →
             let vfs1' := replaceDynRecExtendFields uvs1 vfs1
             let vfs2' := replaceDynRecExtendFields uvs2 vfs2
             let rec1' := DynExpr.record (some id1') vfs1'
             let rec2' := DynExpr.record (some id2') vfs2'
             ∀ (col : PString) (P_j : DynExpr → DynExpr → Prop) (fn1 fn2 : DynExpr),
               fieldAt j' wj col = some P_j →
               lookupDynFieldExpr vfs1' col = some (.methVal fn1) →
               lookupDynFieldExpr vfs2' col = some (.methVal fn2) →
               P_j (bindDynMethodSelf Δ rec1' fn1) (bindDynMethodSelf Δ rec2' fn2))
  | .row (.mk es tl _) =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (id1 id2 : Nat) (fs1 fs2 : List (PString × DynExpr)),
      v1 = .rowLit (some id1) fs1 ∧
      v2 = .rowLit (some id2) fs2 ∧
      distinctStrings (fs1.map Prod.fst) = true ∧
      fs1.map Prod.fst = fs2.map Prod.fst ∧
      (∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
        rawInterp Δ R k [] [] [] [] [] .top w fs1[i].2 fs2[i].2) ∧
      (∀ (col : PString) (ft : Ty) (hlk : lookupKeyFieldSyntax ρK es col = some ft),
        have _ : tyMeasure ft < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        ∃ fv1 fv2,
          lookupDynFieldExpr fs1 col = some fv1 ∧
          lookupDynFieldExpr fs2 col = some fv2 ∧
          rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2) ∧
      (match tl with
       | .closed =>
         ∀ (col : PString) (fv1 : DynExpr),
           lookupDynFieldExpr fs1 col = some fv1 →
           (lookupKeyFieldSyntax ρK es col).isSome = true
       | .slush ut =>
         ∀ (col : PString) (fv1 fv2 : DynExpr),
           lookupKeyFieldSyntax ρK es col = none →
           lookupDynFieldExpr fs1 col = some fv1 →
           lookupDynFieldExpr fs2 col = some fv2 →
           rawInterp Δ R k ρT ρK ρR γ1 α1 ut w fv1 fv2
       | .rvar r =>
         match ρR[r]? with
         | none =>
           ∀ (col : PString) (fv1 : DynExpr),
             lookupDynFieldExpr fs1 col = some fv1 →
             (lookupKeyFieldSyntax ρK es col).isSome = true
         | some rs =>
           (∀ (col : PString) (rf : RawFam),
             lookupKeyFieldSyntax ρK es col = none →
             lookupRawKey rs.entries col = some rf →
             ∃ fv1 fv2,
               lookupDynFieldExpr fs1 col = some fv1 ∧
               lookupDynFieldExpr fs2 col = some fv2 ∧
               rf k w fv1 fv2) ∧
           match rs.tail with
           | .closed =>
             ∀ (col : PString) (fv1 : DynExpr),
               lookupDynFieldExpr fs1 col = some fv1 →
               (lookupKeyFieldSyntax ρK es col).isSome = true ∨
               (lookupRawKey rs.entries col).isSome = true
           | .slush rSlush =>
             ∀ (col : PString) (fv1 fv2 : DynExpr),
               lookupKeyFieldSyntax ρK es col = none →
               lookupRawKey rs.entries col = none →
               lookupDynFieldExpr fs1 col = some fv1 →
               lookupDynFieldExpr fs2 col = some fv2 →
               rSlush k w fv1 fv2)
  | .table (.mk es tl ord) =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (id1 id2 : Nat) (cols : List PString) (rs1 rs2 : List (List DynExpr)),
      v1 = .tableLit (some id1) cols rs1 ∧
      v2 = .tableLit (some id2) cols rs2 ∧
      distinctStrings cols = true ∧
      rs1.length = rs2.length ∧
      (∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
        rs1[rIdx].length = cols.length ∧
        rs2[rIdx].length = cols.length ∧
        ∀ (cIdx : Nat) (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
          rawInterp Δ R k [] [] [] [] [] .top w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
      (ord = true →
        tl = .closed ∧ cols = es.map (fun (ck, _) => evalColKey ρK ck) ∧
        ∀ (cIdx : Nat) (hc : cIdx < cols.length) (he : cIdx < es.length)
          (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
          (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
          have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
            tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
          rawInterp Δ R k ρT ρK ρR γ1 α1 es[cIdx].2 w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
      (∀ (col : PString) (ft : Ty) (hlk : lookupKeyFieldSyntax ρK es col = some ft),
        have _ : tyMeasure ft < 1 + keyFieldsMeasure es :=
          tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        ∃ (cIdx : Nat) (hc : cIdx < cols.length),
          cols[cIdx] = col ∧
          ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
            rawInterp Δ R k ρT ρK ρR γ1 α1 ft w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
      (match tl with
       | .closed =>
         ∀ (cIdx : Nat) (hc : cIdx < cols.length),
           (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true
       | .slush ut =>
         ∀ (cIdx : Nat) (hc : cIdx < cols.length),
           lookupKeyFieldSyntax ρK es cols[cIdx] = none →
           ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
             (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
             rawInterp Δ R k ρT ρK ρR γ1 α1 ut w rs1[rIdx][cIdx] rs2[rIdx][cIdx]
       | .rvar r =>
         match ρR[r]? with
         | none =>
           ∀ (cIdx : Nat) (hc : cIdx < cols.length),
             (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true
         | some rs =>
           (∀ (col : PString) (rf : RawFam),
             lookupKeyFieldSyntax ρK es col = none →
             lookupRawKey rs.entries col = some rf →
             ∃ (cIdx : Nat) (hc : cIdx < cols.length),
               cols[cIdx] = col ∧
               ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                 (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                 rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
           match rs.tail with
           | .closed =>
             ∀ (cIdx : Nat) (hc : cIdx < cols.length),
               (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true ∨
               (lookupRawKey rs.entries cols[cIdx]).isSome = true
           | .slush rSlush =>
             ∀ (cIdx : Nat) (hc : cIdx < cols.length),
               lookupKeyFieldSyntax ρK es cols[cIdx] = none →
               lookupRawKey rs.entries cols[cIdx] = none →
               ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                 (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                 rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx])
  | .ref elemTy =>
    ∃ l1 l2 : Nat,
      v1 = .refVal l1 ∧
      v2 = .refVal l2 ∧
      HasRefInvRaw k w l1 l2
        (fun m wm u1 u2 =>
          if hm : m < k then rawInterp Δ R m ρT ρK ρR γ1 α1 elemTy wm u1 u2 else False) ∧
      match k with
      | 0 => True
      | k' + 1 =>
        ∃ Rf : SemTypeFam,
          (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          HasRefInv (k' + 1) w l1 l2 Rf
  | .rawArray elemTy =>
    ∃ l1 l2 : Nat,
      v1 = .arrVal l1 ∧
      v2 = .arrVal l2 ∧
      HasArrInvRaw k w l1 l2
        (fun m wm u1 u2 =>
          if hm : m < k then rawInterp Δ R m ρT ρK ρR γ1 α1 elemTy wm u1 u2 else False) ∧
      match k with
      | 0 => True
      | k' + 1 =>
        ∃ Rf : SemTypeFam,
          (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          HasArrInv (k' + 1) w l1 l2 Rf
  | .data adtId args =>
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
    ∃ (adt : AdtDecl) (varIdx id1 id2 : Nat) (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
      Δ[adtId]? = some adt ∧
      adt.variants[varIdx]? = some vdecl ∧
      v1 = .adtCtor adtId varIdx (some id1) vs1 ∧
      v2 = .adtCtor adtId varIdx (some id2) vs2 ∧
      vs1.length = vdecl.fields.length ∧
      vs2.length = vdecl.fields.length ∧
      (match args with
       | [(vr, elemTy)] =>
         (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
         ∃ pairs,
           extractDynListPairs adtId (wBase w).allocBij v1 v2 = some pairs ∧
           ∀ p ∈ pairs, rawInterp Δ R k ρT ρK ρR γ1 α1 elemTy w p.1 p.2
       | _ => True) ∧
      match k with
      | 0 => True
      | k' + 1 =>
        let argRaws : List RawFam :=
          args.map (fun (_, argTy) =>
            fun m wm u1 u2 =>
              if hm : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)
        (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R k' argRaws [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ∧
        ∃ (Rs : List SemTypeFam),
          Rs.length = adt.variances.length ∧
          (∀ Rf ∈ Rs, ∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
            Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
          ∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
            rawInterp Δ R k' (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]
  | .refine rId _ valArgs u =>
    rawInterp Δ R k ρT ρK ρR γ1 α1 u w v1 v2 ∧
    RefineSide1Holds Δ R rId valArgs γ1 α1 (wBase w).defs1 v1
  | .union a b =>
    rawInterp Δ R k ρT ρK ρR γ1 α1 a w v1 v2 ∨
    rawInterp Δ R k ρT ρK ρR γ1 α1 b w v1 v2
termination_by (k, topBit t, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex3_lt_k; omega)
    | (apply lex3_top (by intro hc; cases hc); omega)
    | (apply lex3_le_sub (by intro hc; cases hc) (by omega);
       try (simp only [tyMeasure, schemaMeasure, rowTailMeasure, tyVarsMeasure]);
       try (have := tyMeasure_lt_of_getElem_list (by assumption));
       try (have := tyMeasure_lt_of_lookupField (by assumption));
       omega)

def WorldDefsWf (Δ : Adts) (R : Refines) (k : Nat) (w : World k) : Prop :=
  (wBase w).defs1.length = (wBase w).defs2.length ∧
  (∀ (i : Nat) (d1 : DynExpr), (wBase w).defs1[i]? = some d1 → isDynVal d1 = true) ∧
  (∀ (i : Nat) (d2 : DynExpr), (wBase w).defs2[i]? = some d2 → isDynVal d2 = true) ∧
  (∀ (adtId : Nat) (adt : AdtDecl) (h : AdtEqualsHook),
    Δ[adtId]? = some adt →
    adt.equalsHook = some h →
    ∀ (d1 : DynExpr), (wBase w).defs1[h.defIdx]? = some d1 →
      ∃ (d2 : DynExpr),
        (wBase w).defs2[h.defIdx]? = some d2 ∧
        rawInterp Δ R k [] [] [] [] []
          (expectedEqualsHookTy adtId adt h.eqResAdtId h.eqModeAdtId)
          w d1 d2) ∧
  PureDefsBridge Δ (wBase w).defs1.length (wBase w).defs1
    (wBase w).canonDefs (maxDynStoreFreePred (wBase w).canonDefs)

end StaticPyretVerify
