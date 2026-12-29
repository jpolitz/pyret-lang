import StaticPyretVerify.VerifyVC

namespace StaticPyretVerify

open StaticPyret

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

def DefsStoreFreeOn (D : Defs) (defPure : Nat → Bool) : Prop :=
  ∀ idx, defPure idx = true → ∃ d, D[idx]? = some d ∧ exprStoreFreeGiven defPure d.body = true

def AnyStoreFreeDef (D : Defs) (idx : Nat) : Prop :=
  ∃ defPure : Nat → Bool, DefsStoreFreeOn D defPure ∧ defPure idx = true

theorem isValidStoreFreeMask_sound {allDefs : List DefEntry} {mask : Array Bool}
    (h : isValidStoreFreeMask allDefs mask = true) :
    DefsStoreFreeOn allDefs (fun j => mask.getD j false) := by
  unfold isValidStoreFreeMask at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hSize, hAll⟩
  intro idx hIdx
  dsimp only at hIdx
  have hlt : idx < mask.size := by
    rcases Nat.lt_or_ge idx mask.size with hlt | hge
    · exact hlt
    · have hgd : mask.getD idx false = false := by
        simp [Array.getD, Nat.not_lt.mpr hge]
      rw [hgd] at hIdx
      cases hIdx
  have hmem : idx ∈ List.range allDefs.length := by
    rw [List.mem_range, ← hSize]
    exact hlt
  have hRow := hAll idx hmem
  rw [hIdx] at hRow
  simp only [Bool.not_true, Bool.false_or] at hRow
  cases hd : allDefs[idx]? with
  | none => rw [hd] at hRow; cases hRow
  | some d =>
    rw [hd] at hRow
    exact ⟨d, rfl, hRow⟩

theorem storeFreeDefPred_sound (allDefs : List DefEntry) :
    DefsStoreFreeOn allDefs (storeFreeDefPred allDefs) := by
  unfold storeFreeDefPred
  dsimp only
  split
  · rename_i hValid
    exact isValidStoreFreeMask_sound hValid
  · intro _ hFalse
    cases hFalse

theorem storeFreeDefPred_implies_anyStoreFreeDef {D : Defs} {idx : Nat}
    (h : storeFreeDefPred D idx = true) :
    AnyStoreFreeDef D idx :=
  ⟨storeFreeDefPred D, storeFreeDefPred_sound D, h⟩

theorem delta_step_indep (Δ₁ Δ₂ : Adts) (σ₁ σ₂ : Store) (p : Prim) (args : List Expr)
    (hp : isEffectfulPrim p = false) :
    δ_step Δ₁ σ₁ p args = δ_step Δ₂ σ₂ p args := by
  cases p <;> first | contradiction | rfl

private theorem wrapNum_ok_is_lit {r : Except DynErr NumVal} {v' : Expr}
    (h : wrapNum r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok nv => cases h; exact ⟨.num nv, rfl⟩

private theorem wrapStr_ok_is_lit {r : Except DynErr PString} {v' : Expr}
    (h : wrapStr r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok s => cases h; exact ⟨.str s, rfl⟩

private theorem wrapBool_ok_is_lit {r : Except DynErr Bool} {v' : Expr}
    (h : wrapBool r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok b => cases h; exact ⟨.bool b, rfl⟩

private theorem unaryNumNum_ok_is_lit {f : NumVal → Except DynErr NumVal} {args : List Expr} {v' : Expr}
    (h : unaryNumNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem binNumNum_ok_is_lit {f : NumVal → NumVal → Except DynErr NumVal} {args : List Expr} {v' : Expr}
    (h : binNumNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem unaryNumBool_ok_is_lit {f : NumVal → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : unaryNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem binNumBool_ok_is_lit {f : NumVal → NumVal → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : binNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem triNumBool_ok_is_lit {f : NumVal → NumVal → NumVal → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : triNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold triNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem unaryNumStr_ok_is_lit {f : NumVal → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : unaryNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem binNumStr_ok_is_lit {f : NumVal → NumVal → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : binNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryStrStr_ok_is_lit {f : PString → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : unaryStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem binStrStr_ok_is_lit {f : PString → PString → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : binStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem triStrStr_ok_is_lit {f : PString → PString → PString → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : triStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold triStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryStrNum_ok_is_lit {f : PString → Except DynErr NumVal} {args : List Expr} {v' : Expr}
    (h : unaryStrNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem binStrNum_ok_is_lit {f : PString → PString → Except DynErr NumVal} {args : List Expr} {v' : Expr}
    (h : binStrNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem unaryStrBool_ok_is_lit {f : PString → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : unaryStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem binStrBool_ok_is_lit {f : PString → PString → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : binStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem strNumStr_ok_is_lit {f : PString → NumVal → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : strNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem strNumNumStr_ok_is_lit {f : PString → NumVal → NumVal → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : strNumNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strNumNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryBoolBool_ok_is_lit {f : Bool → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : unaryBoolBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryBoolBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem unaryTopStr_ok_is_lit {f : Expr → Except DynErr PString} {args : List Expr} {v' : Expr}
    (h : unaryTopStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopStr at h
  split at h
  · split at h
    · exact wrapStr_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem unaryTopBool_ok_is_lit {f : Expr → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : unaryTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem unaryTopNothing_ok_is_lit {args : List Expr} {v' : Expr}
    (h : unaryTopNothing args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopNothing at h
  split at h
  · split at h
    · cases h; exact ⟨.nothing, rfl⟩
    · cases h
  · cases h

private theorem strTopNothing_ok_is_lit {args : List Expr} {v' : Expr}
    (h : strTopNothing args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strTopNothing at h
  split at h
  · split at h
    · cases h; exact ⟨.nothing, rfl⟩
    · cases h
  · cases h

private theorem binTopBool_ok_is_lit {f : Expr → Expr → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : binTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem numTopTopBool_ok_is_lit {f : NumVal → Expr → Expr → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : numTopTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold numTopTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem recStrBool_ok_is_lit {f : List (PString × Expr) → PString → Except DynErr Bool} {args : List Expr} {v' : Expr}
    (h : recStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold recStrBool at h
  split at h
  · split at h
    · split at h
      · exact wrapBool_ok_is_lit (Option.some.inj h)
      · cases h
    · cases h
  · cases h

private theorem hostPrimStep_ok_is_lit {arity : Nat} {args : List Expr} {v' : Expr}
    (h : hostPrimStep arity args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold hostPrimStep at h; split at h <;> cases h

private theorem raiseFieldNotFoundStep_ok_is_lit {args : List Expr} {v' : Expr}
    (h : raiseFieldNotFoundStep args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold raiseFieldNotFoundStep at h; split at h <;> cases h

private theorem raiseEqualityFailureStep_ok_is_lit {args : List Expr} {v' : Expr}
    (h : raiseEqualityFailureStep args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold raiseEqualityFailureStep at h; split at h <;> cases h

private theorem unmodeledHostPrimStep_ok_is_lit {arity : Nat} {args : List Expr} {v' : Expr}
    (h : unmodeledHostPrimStep arity args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unmodeledHostPrimStep at h; split at h <;> cases h

theorem delta_step_ok_is_lit {Δ : Adts} {σ : Store} {p : Prim} {args : List Expr} {v' : Expr}
    (h : δ_step Δ σ p args = some (.ok v')) :
    ∃ l : Lit, v' = .lit l := by
  cases p <;>
    first
    | exact unaryNumNum_ok_is_lit h
    | exact binNumNum_ok_is_lit h
    | exact unaryNumBool_ok_is_lit h
    | exact binNumBool_ok_is_lit h
    | exact triNumBool_ok_is_lit h
    | exact unaryNumStr_ok_is_lit h
    | exact binNumStr_ok_is_lit h
    | exact unaryStrStr_ok_is_lit h
    | exact binStrStr_ok_is_lit h
    | exact triStrStr_ok_is_lit h
    | exact unaryStrNum_ok_is_lit h
    | exact binStrNum_ok_is_lit h
    | exact unaryStrBool_ok_is_lit h
    | exact binStrBool_ok_is_lit h
    | exact strNumStr_ok_is_lit h
    | exact strNumNumStr_ok_is_lit h
    | exact unaryBoolBool_ok_is_lit h
    | exact unaryTopStr_ok_is_lit h
    | exact unaryTopBool_ok_is_lit h
    | exact unaryTopNothing_ok_is_lit h
    | exact strTopNothing_ok_is_lit h
    | exact binTopBool_ok_is_lit h
    | exact numTopTopBool_ok_is_lit h
    | exact recStrBool_ok_is_lit h
    | exact hostPrimStep_ok_is_lit h
    | exact raiseFieldNotFoundStep_ok_is_lit h
    | exact raiseEqualityFailureStep_ok_is_lit h
    | exact unmodeledHostPrimStep_ok_is_lit h

def isEqStructCtor : Expr → Bool
  | .lit _ | .tuple _ _ | .record _ _ | .adtCtor _ _ _ _ _
  | .rowLit _ _ | .tableLit _ _ _ _ | .refVal _ | .arrVal _ => true
  | _ => false

structure PurePrimRel (fAdt : Nat → Nat) (R : Expr → Expr → Prop) : Prop where
  fAdt_inj : ∀ a b, fAdt a = fAdt b → a = b
  isVal_eq : ∀ {e1 e2}, R e1 e2 → isVal e1 = isVal e2
  isFuncVal_eq : ∀ {e1 e2}, R e1 e2 → isFuncVal e1 = isFuncVal e2
  isMethVal_eq : ∀ {e1 e2}, R e1 e2 → isMethVal e1 = isMethVal e2
  valDepth_eq : ∀ {e1 e2}, R e1 e2 → valDepth e1 = valDepth e2
  peel_rel : ∀ {e1 e2}, R e1 e2 → R (peelWrappers e1) (peelWrappers e2)
  eqStruct_eq : ∀ {e1 e2}, R e1 e2 → isEqStructCtor e1 = isEqStructCtor e2
  lit_inv : ∀ {e1 l}, R e1 (.lit l) → e1 = .lit l
  refVal_inv : ∀ {e1 loc}, R e1 (.refVal loc) → e1 = .refVal loc
  arrVal_inv : ∀ {e1 loc}, R e1 (.arrVal loc) → e1 = .arrVal loc
  tuple_inv : ∀ {e1 id es2}, R e1 (.tuple id es2) →
    ∃ es1, e1 = .tuple id es1 ∧ List.Forall₂ R es1 es2
  record_inv : ∀ {e1 id fs2}, R e1 (.record id fs2) →
    ∃ fs1, e1 = .record id fs1 ∧ List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2
  rowLit_inv : ∀ {e1 id fs2}, R e1 (.rowLit id fs2) →
    ∃ fs1, e1 = .rowLit id fs1 ∧ List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2
  tableLit_inv : ∀ {e1 id cols ts2 rows2}, R e1 (.tableLit id cols ts2 rows2) →
    ∃ ts1 rows1, e1 = .tableLit id cols ts1 rows1 ∧ List.Forall₂ (List.Forall₂ R) rows1 rows2
  adtCtor_inv : ∀ {e1 a2 c ts2 id args2}, R e1 (.adtCtor a2 c ts2 id args2) →
    ∃ ts1 args1, e1 = .adtCtor (fAdt a2) c ts1 id args1 ∧ List.Forall₂ R args1 args2

private theorem foldlM_eq_of_forall2 {α β γ : Type} {m : Type → Type} [Monad m]
    {P : α → β → Prop} {f1 : γ → α → m γ} {f2 : γ → β → m γ}
    {xs : List α} {ys : List β}
    (hrel : List.Forall₂ P xs ys)
    (hf : ∀ acc x y, P x y → f1 acc x = f2 acc y) :
    ∀ init, xs.foldlM f1 init = ys.foldlM f2 init := by
  intro init
  induction hrel generalizing init with
  | nil => rfl
  | cons hxy _ ih =>
    dsimp only [List.foldlM]
    rw [hf init _ _ hxy]
    exact congrArg (Bind.bind _) (funext fun next => ih next)

private theorem forall2_zip {α1 α2 β1 β2 : Type} {R1 : α1 → α2 → Prop} {R2 : β1 → β2 → Prop} :
    ∀ {xs1 : List α1} {xs2 : List α2} {ys1 : List β1} {ys2 : List β2},
      List.Forall₂ R1 xs1 xs2 →
      List.Forall₂ R2 ys1 ys2 →
      List.Forall₂ (fun p1 p2 => R1 p1.1 p2.1 ∧ R2 p1.2 p2.2) (xs1.zip ys1) (xs2.zip ys2)
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, [], [], _, .nil => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hy hys =>
    .cons ⟨hx, hy⟩ (forall2_zip hxs hys)

private theorem map_fst_eq_of_forall2 {R : Expr → Expr → Prop} :
    ∀ {fs1 fs2 : List (PString × Expr)},
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2 →
      fs1.map Prod.fst = fs2.map Prod.fst
  | [], [], .nil => rfl
  | (_, _) :: _, (_, _) :: _, .cons ⟨hk, _⟩ hrest => by
    dsimp at hk
    simp [hk, map_fst_eq_of_forall2 hrest]

private theorem lookupExprField_rel_of_forall2 {R : Expr → Expr → Prop} (k : PString) :
    ∀ {fs1 fs2 : List (PString × Expr)},
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2 →
      ((lookupExprField fs1 k = none ∧ lookupExprField fs2 k = none) ∨
       (∃ v1 v2, lookupExprField fs1 k = some v1 ∧ lookupExprField fs2 k = some v2 ∧ R v1 v2))
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | (k1, v1) :: rest1, (k2, v2) :: rest2, .cons ⟨hk, hv⟩ hrest => by
    dsimp at hk hv
    subst hk
    unfold lookupExprField
    by_cases hkeq : k1 == k
    · simp only [hkeq, ↓reduceIte]
      exact Or.inr ⟨v1, v2, rfl, rfl, hv⟩
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupExprField_rel_of_forall2 k hrest

private theorem lookupExprField_isSome_eq_of_forall2 {R : Expr → Expr → Prop} (k : PString)
    {fs1 fs2 : List (PString × Expr)}
    (h : List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2) :
    (lookupExprField fs1 k).isSome = (lookupExprField fs2 k).isSome := by
  rcases lookupExprField_rel_of_forall2 k h with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, _⟩
  · simp [hn1, hn2]
  · simp [hs1, hs2]

private theorem all_lookup_isSome_eq_of_forall2 {R : Expr → Expr → Prop}
    {target1 target2 : List (PString × Expr)}
    (ht : List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) target1 target2) :
    ∀ {fs1 fs2 : List (PString × Expr)},
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2 →
      fs1.all (fun (k, _) => (lookupExprField target1 k).isSome) =
      fs2.all (fun (k, _) => (lookupExprField target2 k).isSome)
  | [], [], .nil => rfl
  | (k1, _) :: _, (k2, _) :: _, .cons ⟨hk, _⟩ hrest => by
    dsimp at hk
    subst hk
    simp [lookupExprField_isSome_eq_of_forall2 k1 ht, all_lookup_isSome_eq_of_forall2 ht hrest]

private theorem sameRecordKeySet_eq_of_forall2 {R : Expr → Expr → Prop}
    {fs1 fs2 gs1 gs2 : List (PString × Expr)}
    (hf : List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2)
    (hg : List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) gs1 gs2) :
    sameRecordKeySet fs1 gs1 = sameRecordKeySet fs2 gs2 := by
  unfold sameRecordKeySet
  rw [hf.length_eq, hg.length_eq,
      all_lookup_isSome_eq_of_forall2 hg hf,
      all_lookup_isSome_eq_of_forall2 hf hg]

private theorem any_field_key_eq_of_forall2 {R : Expr → Expr → Prop} (k : PString) :
    ∀ {fs1 fs2 : List (PString × Expr)},
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2 →
      fs1.any (fun (fk, _) => fk == k) = fs2.any (fun (fk, _) => fk == k)
  | [], [], .nil => rfl
  | (k1, _) :: _, (k2, _) :: _, .cons ⟨hk, _⟩ hrest => by
    dsimp at hk; subst hk
    simp [any_field_key_eq_of_forall2 k hrest]

private theorem not_eqStruct_eqValLoop_left
    (numLeaf : NumVal → NumVal → Except DynErr EqAns) (fuel : Nat)
    {v1 w1 : Expr}
    (hnf : (isFuncVal (peelWrappers v1) && isFuncVal (peelWrappers w1)) = false)
    (hnm : (isMethVal (peelWrappers v1) && isMethVal (peelWrappers w1)) = false)
    (hns : isEqStructCtor (peelWrappers v1) = false) :
    eqValLoop numLeaf (fuel + 1) v1 w1 = .ok .eqFalse := by
  unfold eqValLoop
  dsimp only
  simp only [hnf, hnm, Bool.false_eq_true, ↓reduceIte]
  generalize peelWrappers v1 = u1 at hns ⊢
  cases u1 <;> first | contradiction | rfl

private theorem not_eqStruct_eqValLoop_right
    (numLeaf : NumVal → NumVal → Except DynErr EqAns) (fuel : Nat)
    {v1 w1 : Expr}
    (hnf : (isFuncVal (peelWrappers v1) && isFuncVal (peelWrappers w1)) = false)
    (hnm : (isMethVal (peelWrappers v1) && isMethVal (peelWrappers w1)) = false)
    (hns : isEqStructCtor (peelWrappers w1) = false) :
    eqValLoop numLeaf (fuel + 1) v1 w1 = .ok .eqFalse := by
  unfold eqValLoop
  dsimp only
  simp only [hnf, hnm, Bool.false_eq_true, ↓reduceIte]
  generalize peelWrappers v1 = u1 at ⊢
  generalize peelWrappers w1 = z1 at hns ⊢
  cases z1 <;> try contradiction
  all_goals (
    cases u1 with
    | lit l => cases l <;> rfl
    | _ => rfl
  )

theorem eqValLoop_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R)
    (numLeaf : NumVal → NumVal → Except DynErr EqAns) :
    ∀ (fuel : Nat) {v1 v2 w1 w2 : Expr},
      R v1 v2 → R w1 w2 →
      eqValLoop numLeaf fuel v1 w1 = eqValLoop numLeaf fuel v2 w2
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, v1, v2, w1, w2, hv, hw => by
    have hu : R (peelWrappers v1) (peelWrappers v2) := hR.peel_rel hv
    have hz : R (peelWrappers w1) (peelWrappers w2) := hR.peel_rel hw
    by_cases hfn : (isFuncVal (peelWrappers v2) && isFuncVal (peelWrappers w2)) = true
    · have hfn1 : (isFuncVal (peelWrappers v1) && isFuncVal (peelWrappers w1)) = true := by
        rw [hR.isFuncVal_eq hu, hR.isFuncVal_eq hz]; exact hfn
      simp [eqValLoop, hfn1, hfn]
    · have hfn2 : (isFuncVal (peelWrappers v2) && isFuncVal (peelWrappers w2)) = false :=
        Bool.eq_false_iff.mpr hfn
      have hfn1 : (isFuncVal (peelWrappers v1) && isFuncVal (peelWrappers w1)) = false := by
        rw [hR.isFuncVal_eq hu, hR.isFuncVal_eq hz]; exact hfn2
      by_cases hmt : (isMethVal (peelWrappers v2) && isMethVal (peelWrappers w2)) = true
      · have hmt1 : (isMethVal (peelWrappers v1) && isMethVal (peelWrappers w1)) = true := by
          rw [hR.isMethVal_eq hu, hR.isMethVal_eq hz]; exact hmt
        simp [eqValLoop, hfn1, hfn2, hmt1, hmt]
      · have hmt2 : (isMethVal (peelWrappers v2) && isMethVal (peelWrappers w2)) = false :=
          Bool.eq_false_iff.mpr hmt
        have hmt1 : (isMethVal (peelWrappers v1) && isMethVal (peelWrappers w1)) = false := by
          rw [hR.isMethVal_eq hu, hR.isMethVal_eq hz]; exact hmt2
        by_cases hsu : isEqStructCtor (peelWrappers v2) = true
        · by_cases hsz : isEqStructCtor (peelWrappers w2) = true
          · unfold eqValLoop
            dsimp only
            simp only [hfn1, hfn2, hmt1, hmt2, Bool.false_eq_true, ↓reduceIte]
            generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu hsu ⊢
            generalize peelWrappers w1 = z1, peelWrappers w2 = z2 at hz hsz ⊢
            cases u2 <;> try cases hsu
            all_goals (
              cases z2 <;> try cases hsz
            )
            · rw [hR.lit_inv hu, hR.lit_inv hz]
            · rename_i l _ _; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; rw [hR.lit_inv hu]; cases l <;> rfl
            · rename_i l _ _; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; rw [hR.lit_inv hu]; cases l <;> rfl
            · rename_i l _ _; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; rw [hR.lit_inv hu]; cases l <;> rfl
            · rename_i l _ _ _ _; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; rw [hR.lit_inv hu]; cases l <;> rfl
            · rw [hR.lit_inv hu, hR.refVal_inv hz]
            · rw [hR.lit_inv hu, hR.arrVal_inv hz]
            · rename_i l _ _ _ _ _; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; rw [hR.lit_inv hu]; cases l <;> rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; rw [hR.lit_inv hz]; try rfl
            · obtain ⟨es1, rfl, hes⟩ := hR.tuple_inv hu
              obtain ⟨gs1, rfl, hgs⟩ := hR.tuple_inv hz
              dsimp only
              rw [hes.length_eq, hgs.length_eq]
              split; · rfl
              split; · rfl
              exact foldlM_eq_of_forall2 (forall2_zip hes hgs)
                (fun acc (_, _) (_, _) ⟨ha, hb⟩ => by
                  rw [eqValLoop_congr hR numLeaf fuel ha hb]) EqAns.eqTrue
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; rw [hR.refVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; rw [hR.arrVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; rw [hR.lit_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · obtain ⟨fs1, rfl, hfs⟩ := hR.record_inv hu
              obtain ⟨gs1, rfl, hgs⟩ := hR.record_inv hz
              dsimp only
              rw [sameRecordKeySet_eq_of_forall2 hfs hgs]
              split; · rfl
              split; · rfl
              exact foldlM_eq_of_forall2 hfs
                (fun acc (k1, a1) (k2, a2) ⟨hk, ha⟩ => by
                  dsimp at hk ha; subst hk
                  split; · rfl
                  rcases lookupExprField_rel_of_forall2 k1 hgs with ⟨hn1, hn2⟩ | ⟨b1, b2, hs1, hs2, hb⟩
                  · simp [hn1, hn2]
                  · simp only [hs1, hs2]
                    rw [eqValLoop_congr hR numLeaf fuel ha hb]) EqAns.eqTrue
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; rw [hR.refVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; rw [hR.arrVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; rw [hR.lit_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · obtain ⟨fs1, rfl, hfs⟩ := hR.rowLit_inv hu
              obtain ⟨gs1, rfl, hgs⟩ := hR.rowLit_inv hz
              dsimp only
              rw [map_fst_eq_of_forall2 hfs, map_fst_eq_of_forall2 hgs]
              split; · rfl
              split; · rfl
              exact foldlM_eq_of_forall2 (forall2_zip hfs hgs)
                (fun acc ((_, a1), (_, b1)) ((_, a2), (_, b2)) ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => by
                  dsimp at ha hb
                  rw [eqValLoop_congr hR numLeaf fuel ha hb]) EqAns.eqTrue
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; rw [hR.refVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; rw [hR.arrVal_inv hz]; try rfl
            · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; rw [hR.lit_inv hz]; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · obtain ⟨_, rows1, rfl, hrows⟩ := hR.tableLit_inv hu
              obtain ⟨_, srows1, rfl, hsrows⟩ := hR.tableLit_inv hz
              dsimp only
              rw [hrows.length_eq, hsrows.length_eq]
              split; · rfl
              split; · rfl
              exact foldlM_eq_of_forall2 (forall2_zip hrows hsrows)
                (fun acc (r1, s1) (r2, s2) ⟨hr, hs⟩ => by
                  dsimp at hr hs
                  rw [hr.length_eq, hs.length_eq]
                  split; · rfl
                  split; · rfl
                  exact foldlM_eq_of_forall2 (forall2_zip hr hs)
                    (fun racc (_, _) (_, _) ⟨ha, hb⟩ => by
                      rw [eqValLoop_congr hR numLeaf fuel ha hb]) acc) EqAns.eqTrue
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; rw [hR.refVal_inv hz]; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; rw [hR.arrVal_inv hz]; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · rw [hR.refVal_inv hu, hR.lit_inv hz]; try rfl
            · rw [hR.refVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · rw [hR.refVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · rw [hR.refVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · rw [hR.refVal_inv hu]; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · rw [hR.refVal_inv hu, hR.refVal_inv hz]
            · rw [hR.refVal_inv hu, hR.arrVal_inv hz]; try rfl
            · rw [hR.refVal_inv hu]; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · rw [hR.arrVal_inv hu, hR.lit_inv hz]; try rfl
            · rw [hR.arrVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · rw [hR.arrVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · rw [hR.arrVal_inv hu]; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · rw [hR.arrVal_inv hu]; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · rw [hR.arrVal_inv hu, hR.refVal_inv hz]; try rfl
            · rw [hR.arrVal_inv hu, hR.arrVal_inv hz]
            · rw [hR.arrVal_inv hu]; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; rw [hR.lit_inv hz]; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; obtain ⟨_, rfl, _⟩ := hR.record_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hz; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; rw [hR.refVal_inv hz]; try rfl
            · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; rw [hR.arrVal_inv hz]; try rfl
            · rename_i a_u _ _ _ _ a_z _ _ _ _
              obtain ⟨_, args1, rfl, hargs1⟩ := hR.adtCtor_inv hu
              obtain ⟨_, args2, rfl, hargs2⟩ := hR.adtCtor_inv hz
              dsimp only
              have haEq : (fAdt a_u != fAdt a_z) = (a_u != a_z) := by
                by_cases h : a_u = a_z
                · subst h; simp
                · have hne : fAdt a_u ≠ fAdt a_z := fun heq => h (hR.fAdt_inj _ _ heq)
                  have hb1 : (a_u == a_z) = false := beq_false_of_ne h
                  have hb2 : (fAdt a_u == fAdt a_z) = false := beq_false_of_ne hne
                  simp [bne, hb1, hb2]
              rw [haEq, hargs1.length_eq, hargs2.length_eq]
              split; · rfl
              split; · rfl
              exact foldlM_eq_of_forall2 (forall2_zip hargs1 hargs2)
                (fun acc (_, _) (_, _) ⟨ha, hb⟩ => by
                  rw [eqValLoop_congr hR numLeaf fuel ha hb]) EqAns.eqTrue
          · have hsz2 : isEqStructCtor (peelWrappers w2) = false := Bool.eq_false_iff.mpr hsz
            have hsz1 : isEqStructCtor (peelWrappers w1) = false := by rw [hR.eqStruct_eq hz]; exact hsz2
            rw [not_eqStruct_eqValLoop_right numLeaf fuel hfn1 hmt1 hsz1,
                not_eqStruct_eqValLoop_right numLeaf fuel hfn2 hmt2 hsz2]
        · have hsu2 : isEqStructCtor (peelWrappers v2) = false := Bool.eq_false_iff.mpr hsu
          have hsu1 : isEqStructCtor (peelWrappers v1) = false := by rw [hR.eqStruct_eq hu]; exact hsu2
          rw [not_eqStruct_eqValLoop_left numLeaf fuel hfn1 hmt1 hsu1,
              not_eqStruct_eqValLoop_left numLeaf fuel hfn2 hmt2 hsu2]

private def isOrdCtor : Expr → Bool
  | .lit _ | .tuple _ _ => true
  | _ => false

private theorem isOrdCtor_eq_of_rel {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {u1 u2 : Expr} (hu : R u1 u2) :
    isOrdCtor u1 = isOrdCtor u2 := by
  by_cases hs : isEqStructCtor u2 = true
  · cases u2 <;> try cases hs
    · rw [hR.lit_inv hu]
    · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; rfl
    · obtain ⟨_, rfl, _⟩ := hR.record_inv hu; rfl
    · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; rfl
    · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; rfl
    · rw [hR.refVal_inv hu]
    · rw [hR.arrVal_inv hu]
    · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; rfl
  · have hs2 : isEqStructCtor u2 = false := Bool.eq_false_iff.mpr hs
    have hs1 : isEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hs2
    have ho1 : isOrdCtor u1 = false := by cases u1 <;> first | rfl | cases hs1
    have ho2 : isOrdCtor u2 = false := by cases u2 <;> first | rfl | cases hs2
    rw [ho1, ho2]

private theorem not_ordCtor_valOrderCmpLoop_left (fuel : Nat) {v1 w1 : Expr}
    (hno : isOrdCtor (peelWrappers v1) = false) :
    valOrderCmpLoop (fuel + 1) v1 w1 = .error .domainError := by
  unfold valOrderCmpLoop
  generalize peelWrappers v1 = u1 at hno ⊢
  cases u1 <;> first | contradiction | rfl

private theorem not_ordCtor_valOrderCmpLoop_right (fuel : Nat) {v1 w1 : Expr}
    (hno : isOrdCtor (peelWrappers w1) = false) :
    valOrderCmpLoop (fuel + 1) v1 w1 = .error .domainError := by
  unfold valOrderCmpLoop
  generalize peelWrappers v1 = u1 at ⊢
  generalize peelWrappers w1 = z1 at hno ⊢
  cases z1 <;> try contradiction
  all_goals (
    cases u1 with
    | lit l => cases l <;> rfl
    | _ => rfl
  )

theorem valOrderCmpLoop_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) :
    ∀ (fuel : Nat) {v1 v2 w1 w2 : Expr},
      R v1 v2 → R w1 w2 →
      valOrderCmpLoop fuel v1 w1 = valOrderCmpLoop fuel v2 w2
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, v1, v2, w1, w2, hv, hw => by
    have hu : R (peelWrappers v1) (peelWrappers v2) := hR.peel_rel hv
    have hz : R (peelWrappers w1) (peelWrappers w2) := hR.peel_rel hw
    by_cases hou : isOrdCtor (peelWrappers v2) = true
    · by_cases hoz : isOrdCtor (peelWrappers w2) = true
      · unfold valOrderCmpLoop
        generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu hou ⊢
        generalize peelWrappers w1 = z1, peelWrappers w2 = z2 at hz hoz ⊢
        cases u2 with
        | lit lu =>
          rw [hR.lit_inv hu]
          cases z2 with
          | lit lz => rw [hR.lit_inv hz]
          | tuple idz esz =>
            obtain ⟨_, rfl, _⟩ := hR.tuple_inv hz
            cases lu <;> rfl
          | _ => cases hoz
        | tuple idu esu =>
          obtain ⟨es1, rfl, hes⟩ := hR.tuple_inv hu
          cases z2 with
          | lit lz => rw [hR.lit_inv hz]
          | tuple idz esz =>
            obtain ⟨gs1, rfl, hgs⟩ := hR.tuple_inv hz
            dsimp only
            rw [hes.length_eq, hgs.length_eq]
            split; · rfl
            exact foldlM_eq_of_forall2 (forall2_zip hes hgs)
              (fun acc (_, _) (_, _) ⟨ha, hb⟩ => by
                rw [valOrderCmpLoop_congr hR fuel ha hb]) Ordering.eq
          | _ => cases hoz
        | _ => cases hou
      · have hoz2 : isOrdCtor (peelWrappers w2) = false := Bool.eq_false_iff.mpr hoz
        have hoz1 : isOrdCtor (peelWrappers w1) = false := by rw [isOrdCtor_eq_of_rel hR hz]; exact hoz2
        rw [not_ordCtor_valOrderCmpLoop_right fuel hoz1,
            not_ordCtor_valOrderCmpLoop_right fuel hoz2]
    · have hou2 : isOrdCtor (peelWrappers v2) = false := Bool.eq_false_iff.mpr hou
      have hou1 : isOrdCtor (peelWrappers v1) = false := by rw [isOrdCtor_eq_of_rel hR hu]; exact hou2
      rw [not_ordCtor_valOrderCmpLoop_left fuel hou1,
          not_ordCtor_valOrderCmpLoop_left fuel hou2]

private theorem lit_arg_eq_of_rel {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {a1 a2 : Expr} (ha : R a1 a2) :
    (∀ l, a1 = .lit l ↔ a2 = .lit l) := by
  intro l
  constructor
  · intro h1
    subst h1
    by_cases hsa2 : isEqStructCtor a2 = true
    · cases a2 <;> try cases hsa2
      · exact (hR.lit_inv ha).symm
      · obtain ⟨_, h, _⟩ := hR.tuple_inv ha; cases h
      · obtain ⟨_, h, _⟩ := hR.record_inv ha; cases h
      · obtain ⟨_, h, _⟩ := hR.rowLit_inv ha; cases h
      · obtain ⟨_, _, h, _⟩ := hR.tableLit_inv ha; cases h
      · have h := hR.refVal_inv ha; cases h
      · have h := hR.arrVal_inv ha; cases h
      · obtain ⟨_, _, h, _⟩ := hR.adtCtor_inv ha; cases h
    · have hf2 : isEqStructCtor a2 = false := Bool.eq_false_iff.mpr hsa2
      have hf1 : isEqStructCtor (.lit l) = false := by rw [hR.eqStruct_eq ha]; exact hf2
      cases hf1
  · intro h2
    subst h2
    exact hR.lit_inv ha

private theorem unaryLit_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List Expr → Option (Except DynErr Expr))
    (hOnlyLit : ∀ e, (∀ l, e ≠ .lit l) → fn [e] = none)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2)
    (hLenNe1 : ∀ xs, xs.length ≠ 1 → fn xs = none) :
    fn args1 = fn args2 := by
  cases hargs with
  | nil => rw [hLenNe1 [] (by simp)]
  | @cons a1 a2 rest1 rest2 ha hrest =>
    cases hrest with
    | nil =>
      by_cases hla : ∃ l, a2 = .lit l
      · rcases hla with ⟨l, rfl⟩
        rw [hR.lit_inv ha]
      · have hnl2 : ∀ l, a2 ≠ .lit l := fun l h => hla ⟨l, h⟩
        have hnl1 : ∀ l, a1 ≠ .lit l := fun l h => hnl2 l ((lit_arg_eq_of_rel hR ha l).mp h)
        rw [hOnlyLit a1 hnl1, hOnlyLit a2 hnl2]
    | cons _ _ =>
      rw [hLenNe1 (a1 :: _) (by simp), hLenNe1 (a2 :: _) (by simp)]

private theorem binLit_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List Expr → Option (Except DynErr Expr))
    (hOnlyLit : ∀ e1 e2, ((∀ l, e1 ≠ .lit l) ∨ (∀ l, e2 ≠ .lit l)) → fn [e1, e2] = none)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2)
    (hLenNe2 : ∀ xs, xs.length ≠ 2 → fn xs = none) :
    fn args1 = fn args2 := by
  cases hargs with
  | nil => rw [hLenNe2 [] (by simp)]
  | @cons a1 a2 _ _ ha hrest =>
    cases hrest with
    | nil => rw [hLenNe2 [a1] (by simp), hLenNe2 [a2] (by simp)]
    | @cons b1 b2 _ _ hb hrest2 =>
      cases hrest2 with
      | nil =>
        by_cases hla : ∃ l, a2 = .lit l
        · rcases hla with ⟨la, rfl⟩
          rw [hR.lit_inv ha]
          by_cases hlb : ∃ l, b2 = .lit l
          · rcases hlb with ⟨lb, rfl⟩
            rw [hR.lit_inv hb]
          · have hnb2 : ∀ l, b2 ≠ .lit l := fun l h => hlb ⟨l, h⟩
            have hnb1 : ∀ l, b1 ≠ .lit l := fun l h => hnb2 l ((lit_arg_eq_of_rel hR hb l).mp h)
            rw [hOnlyLit _ b1 (Or.inr hnb1), hOnlyLit _ b2 (Or.inr hnb2)]
        · have hna2 : ∀ l, a2 ≠ .lit l := fun l h => hla ⟨l, h⟩
          have hna1 : ∀ l, a1 ≠ .lit l := fun l h => hna2 l ((lit_arg_eq_of_rel hR ha l).mp h)
          rw [hOnlyLit a1 b1 (Or.inl hna1), hOnlyLit a2 b2 (Or.inl hna2)]
      | cons _ _ =>
        rw [hLenNe2 (a1 :: b1 :: _) (by simp), hLenNe2 (a2 :: b2 :: _) (by simp)]

private theorem triLit_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List Expr → Option (Except DynErr Expr))
    (hOnlyLit : ∀ e1 e2 e3,
      ((∀ l, e1 ≠ .lit l) ∨ (∀ l, e2 ≠ .lit l) ∨ (∀ l, e3 ≠ .lit l)) → fn [e1, e2, e3] = none)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2)
    (hLenNe3 : ∀ xs, xs.length ≠ 3 → fn xs = none) :
    fn args1 = fn args2 := by
  cases hargs with
  | nil => rw [hLenNe3 [] (by simp)]
  | @cons a1 a2 _ _ ha hrest =>
    cases hrest with
    | nil => rw [hLenNe3 [a1] (by simp), hLenNe3 [a2] (by simp)]
    | @cons b1 b2 _ _ hb hrest2 =>
      cases hrest2 with
      | nil => rw [hLenNe3 [a1, b1] (by simp), hLenNe3 [a2, b2] (by simp)]
      | @cons c1 c2 _ _ hc hrest3 =>
        cases hrest3 with
        | nil =>
          by_cases hla : ∃ l, a2 = .lit l
          · rcases hla with ⟨la, rfl⟩
            rw [hR.lit_inv ha]
            by_cases hlb : ∃ l, b2 = .lit l
            · rcases hlb with ⟨lb, rfl⟩
              rw [hR.lit_inv hb]
              by_cases hlc : ∃ l, c2 = .lit l
              · rcases hlc with ⟨lc, rfl⟩
                rw [hR.lit_inv hc]
              · have hnc2 : ∀ l, c2 ≠ .lit l := fun l h => hlc ⟨l, h⟩
                have hnc1 : ∀ l, c1 ≠ .lit l := fun l h => hnc2 l ((lit_arg_eq_of_rel hR hc l).mp h)
                rw [hOnlyLit _ _ c1 (Or.inr (Or.inr hnc1)), hOnlyLit _ _ c2 (Or.inr (Or.inr hnc2))]
            · have hnb2 : ∀ l, b2 ≠ .lit l := fun l h => hlb ⟨l, h⟩
              have hnb1 : ∀ l, b1 ≠ .lit l := fun l h => hnb2 l ((lit_arg_eq_of_rel hR hb l).mp h)
              rw [hOnlyLit _ b1 _ (Or.inr (Or.inl hnb1)), hOnlyLit _ b2 _ (Or.inr (Or.inl hnb2))]
          · have hna2 : ∀ l, a2 ≠ .lit l := fun l h => hla ⟨l, h⟩
            have hna1 : ∀ l, a1 ≠ .lit l := fun l h => hna2 l ((lit_arg_eq_of_rel hR ha l).mp h)
            rw [hOnlyLit a1 _ _ (Or.inl hna1), hOnlyLit a2 _ _ (Or.inl hna2)]
        | cons _ _ =>
          rw [hLenNe3 (a1 :: b1 :: c1 :: _) (by simp), hLenNe3 (a2 :: b2 :: c2 :: _) (by simp)]

private theorem binTopBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {f : Expr → Expr → Except DynErr Bool}
    (hf : ∀ {v1 v2 w1 w2}, R v1 v2 → R w1 w2 → f v1 w1 = f v2 w2)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binTopBool f args1 = binTopBool f args2 := by
  cases hargs with
  | nil => rfl
  | cons ha hrest =>
    cases hrest with
    | nil => rfl
    | cons hb hrest2 =>
      cases hrest2 with
      | nil =>
        dsimp only [binTopBool]
        rw [hR.isVal_eq ha, hR.isVal_eq hb, hf ha hb]
      | cons _ _ => rfl

private theorem numTopTopBool_len_ne3 (f : NumVal → Expr → Expr → Except DynErr Bool) :
    ∀ (xs : List Expr), xs.length ≠ 3 → numTopTopBool f xs = none
  | [], _ => rfl
  | [a], _ => by unfold numTopTopBool; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [a, _], _ => by unfold numTopTopBool; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [_, _, _], h => False.elim (h rfl)
  | a :: _ :: _ :: _ :: _, _ => by unfold numTopTopBool; cases a with | lit l => cases l <;> rfl | _ => rfl

private theorem numTopTopBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {f : NumVal → Expr → Expr → Except DynErr Bool}
    (hf : ∀ (n : NumVal) {v1 v2 w1 w2}, R v1 v2 → R w1 w2 → f n v1 w1 = f n v2 w2)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    numTopTopBool f args1 = numTopTopBool f args2 := by
  cases hargs with
  | nil => rfl
  | @cons a1 a2 _ _ ha hrest =>
    cases hrest with
    | nil => rw [numTopTopBool_len_ne3 f [a1] (by simp), numTopTopBool_len_ne3 f [a2] (by simp)]
    | @cons b1 b2 _ _ hb hrest2 =>
      cases hrest2 with
      | nil => rw [numTopTopBool_len_ne3 f [a1, b1] (by simp), numTopTopBool_len_ne3 f [a2, b2] (by simp)]
      | @cons c1 c2 _ _ hc hrest3 =>
        cases hrest3 with
        | nil =>
          by_cases hla : ∃ nv, a2 = .lit (.num nv)
          · rcases hla with ⟨nv, rfl⟩
            rw [hR.lit_inv ha]
            dsimp only [numTopTopBool]
            rw [hR.isVal_eq hb, hR.isVal_eq hc, hf nv hb hc]
          · have hna2 : ∀ nv, a2 ≠ .lit (.num nv) := fun nv h => hla ⟨nv, h⟩
            have hna1 : ∀ nv, a1 ≠ .lit (.num nv) := fun nv h =>
              hna2 nv ((lit_arg_eq_of_rel hR ha (.num nv)).mp h)
            have hn1 : numTopTopBool f [a1, b1, c1] = none := by
              unfold numTopTopBool
              cases a1 with
              | lit l => cases l with | num nv => exact False.elim (hna1 nv rfl) | _ => rfl
              | _ => rfl
            have hn2 : numTopTopBool f [a2, b2, c2] = none := by
              unfold numTopTopBool
              cases a2 with
              | lit l => cases l with | num nv => exact False.elim (hna2 nv rfl) | _ => rfl
              | _ => rfl
            rw [hn1, hn2]
        | cons _ _ =>
          rw [numTopTopBool_len_ne3 f (a1 :: b1 :: c1 :: _) (by simp),
              numTopTopBool_len_ne3 f (a2 :: b2 :: c2 :: _) (by simp)]

private theorem unaryTopBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {f : Expr → Except DynErr Bool}
    (hf : ∀ {v1 v2}, R v1 v2 → f v1 = f v2)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool f args1 = unaryTopBool f args2 := by
  cases hargs with
  | nil => rfl
  | cons ha hrest =>
    cases hrest with
    | nil =>
      dsimp only [unaryTopBool]
      rw [hR.isVal_eq ha, hf ha]
    | cons _ _ => rfl

private theorem tag_check_peel_eq {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 : Expr} (hv : R v1 v2) :
    let u1 := peelWrappers v1
    let u2 := peelWrappers v2
    (match u1 with | .lit (.bool _) => true | _ => false) =
      (match u2 with | .lit (.bool _) => true | _ => false) ∧
    (match u1 with | .lit (.num _) => true | _ => false) =
      (match u2 with | .lit (.num _) => true | _ => false) ∧
    (match u1 with | .lit (.str _) => true | _ => false) =
      (match u2 with | .lit (.str _) => true | _ => false) ∧
    (match u1 with | .lit .nothing => true | _ => false) =
      (match u2 with | .lit .nothing => true | _ => false) ∧
    (match u1 with | .tuple (some _) _ => true | _ => false) =
      (match u2 with | .tuple (some _) _ => true | _ => false) ∧
    (match u1 with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false) =
      (match u2 with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false) ∧
    (match u1 with | .tableLit (some _) _ _ _ => true | _ => false) =
      (match u2 with | .tableLit (some _) _ _ _ => true | _ => false) ∧
    (match u1 with | .rowLit (some _) _ => true | _ => false) =
      (match u2 with | .rowLit (some _) _ => true | _ => false) ∧
    (match u1 with | .arrVal _ => true | _ => false) =
      (match u2 with | .arrVal _ => true | _ => false) ∧
    (match u1 with | .refVal _ => true | _ => false) =
      (match u2 with | .refVal _ => true | _ => false) := by
  have hu := hR.peel_rel hv
  generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu
  by_cases hs : isEqStructCtor u2 = true
  · cases u2 <;> try cases hs
    · rw [hR.lit_inv hu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt _; obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; cases opt <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt _; obtain ⟨_, rfl, _⟩ := hR.record_inv hu; cases opt <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt _; obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; cases opt <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt _ _ _; obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; cases opt <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hR.refVal_inv hu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hR.arrVal_inv hu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i _ _ _ opt _; obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; cases opt <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hs2 : isEqStructCtor u2 = false := Bool.eq_false_iff.mpr hs
    have hs1 : isEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hs2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (refine Eq.trans (b := false) ?_ (Eq.symm ?_)
       · cases u1 <;> first | contradiction | rfl
       · cases u2 <;> first | contradiction | rfl)

private theorem hasField_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr}
    (hargs : List.Forall₂ R args1 args2) :
    recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) args1 =
    recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) args2 := by
  cases hargs with
  | nil => rfl
  | @cons v1 v2 _ _ hv hrest =>
    cases hrest with
    | nil => rfl
    | @cons k1 k2 _ _ hk hrest2 =>
      cases hrest2 with
      | nil =>
        by_cases hlk : ∃ s, k2 = .lit (.str s)
        · rcases hlk with ⟨s, rfl⟩
          rw [hR.lit_inv hk]
          unfold recStrBool
          dsimp only
          have hu := hR.peel_rel hv
          generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
          by_cases hrec : ∃ id fs2, u2 = .record (some id) fs2
          · rcases hrec with ⟨id, fs2, rfl⟩
            obtain ⟨fs1, rfl, hfs⟩ := hR.record_inv hu
            rw [hR.isVal_eq hv]
            simp only [any_field_key_eq_of_forall2 s hfs]
          · refine Eq.trans (b := none) ?_ (Eq.symm ?_)
            · by_cases hsu2 : isEqStructCtor u2 = true
              · cases u2 <;> try cases hsu2
                · rw [hR.lit_inv hu]
                · obtain ⟨_, rfl, _⟩ := hR.tuple_inv hu; rfl
                · rename_i opt fs
                  cases opt with
                  | none => obtain ⟨_, rfl, _⟩ := hR.record_inv hu; rfl
                  | some id => exact False.elim (hrec ⟨id, fs, rfl⟩)
                · obtain ⟨_, rfl, _⟩ := hR.rowLit_inv hu; rfl
                · obtain ⟨_, _, rfl, _⟩ := hR.tableLit_inv hu; rfl
                · rw [hR.refVal_inv hu]
                · rw [hR.arrVal_inv hu]
                · obtain ⟨_, _, rfl, _⟩ := hR.adtCtor_inv hu; rfl
              · have hf2 : isEqStructCtor u2 = false := Bool.eq_false_iff.mpr hsu2
                have hf1 : isEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hf2
                cases u1 <;> first | contradiction | rfl
            · cases u2 with
              | record opt fs =>
                cases opt with
                | none => rfl
                | some id => exact False.elim (hrec ⟨id, fs, rfl⟩)
              | _ => rfl
        · have hnk2 : ∀ s, k2 ≠ .lit (.str s) := fun s h => hlk ⟨s, h⟩
          have hnk1 : ∀ s, k1 ≠ .lit (.str s) := fun s h =>
            hnk2 s ((lit_arg_eq_of_rel hR hk (.str s)).mp h)
          have hn1 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [v1, k1] = none := by
            unfold recStrBool
            cases k1 with
            | lit l => cases l with | str s => exact False.elim (hnk1 s rfl) | _ => rfl
            | _ => rfl
          have hn2 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [v2, k2] = none := by
            unfold recStrBool
            cases k2 with
            | lit l => cases l with | str s => exact False.elim (hnk2 s rfl) | _ => rfl
            | _ => rfl
          rw [hn1, hn2]
      | @cons c1 c2 tail1 tail2 _ _ =>
        have hn1 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) (v1 :: k1 :: c1 :: tail1) = none := by
          unfold recStrBool; cases k1 with | lit l => cases l <;> rfl | _ => rfl
        have hn2 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) (v2 :: k2 :: c2 :: tail2) = none := by
          unfold recStrBool; cases k2 with | lit l => cases l <;> rfl | _ => rfl
        rw [hn1, hn2]

private theorem equalAlwaysFn_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 w1 w2 : Expr} (hv : R v1 v2) (hw : R w1 w2) :
    equalAlwaysFn v1 w1 = equalAlwaysFn v2 w2 := by
  dsimp only [equalAlwaysFn]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, eqValLoop_congr hR equalAlwaysLeaf _ hv hw]

private theorem withinAlwaysValWith_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (numCmp : NumVal → NumVal → NumVal → Except DynErr Bool)
    (tol : NumVal) {v1 v2 w1 w2 : Expr} (hv : R v1 v2) (hw : R w1 w2) :
    withinAlwaysValWith numCmp tol v1 w1 = withinAlwaysValWith numCmp tol v2 w2 := by
  dsimp only [withinAlwaysValWith]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, eqValLoop_congr hR _ _ hv hw]

private theorem valLtFn_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 w1 w2 : Expr} (hv : R v1 v2) (hw : R w1 w2) :
    valLtFn v1 w1 = valLtFn v2 w2 := by
  dsimp only [valLtFn]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, valOrderCmpLoop_congr hR _ hv hw]

private theorem valGtFn_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 w1 w2 : Expr} (hv : R v1 v2) (hw : R w1 w2) :
    valGtFn v1 w1 = valGtFn v2 w2 := by
  dsimp only [valGtFn]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, valOrderCmpLoop_congr hR _ hv hw]

private theorem unaryNumNum_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr NumVal)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumNum f args1 = unaryNumNum f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumNum; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumNum; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryNumBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumBool f args1 = unaryNumBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryNumStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumStr f args1 = unaryNumStr f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumStr; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumStr; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrStr f args1 = unaryStrStr f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrStr; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrStr; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrNum_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr NumVal)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrNum f args1 = unaryStrNum f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrNum; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrNum; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrBool f args1 = unaryStrBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryBoolBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : Bool → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryBoolBool f args1 = unaryBoolBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryBoolBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryBoolBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem raiseFieldNotFoundStep_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    raiseFieldNotFoundStep args1 = raiseFieldNotFoundStep args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold raiseFieldNotFoundStep; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold raiseFieldNotFoundStep; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem raiseEqualityFailureStep_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    raiseEqualityFailureStep args1 = raiseEqualityFailureStep args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold raiseEqualityFailureStep; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold raiseEqualityFailureStep; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem binNumNum_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr NumVal)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binNumNum f args1 = binNumNum f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumNum; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumNum; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binNumBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binNumBool f args1 = binNumBool f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumBool; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumBool; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binNumStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binNumStr f args1 = binNumStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binStrStr f args1 = binStrStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrNum_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr NumVal)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binStrNum f args1 = binStrNum f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrNum; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrNum; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binStrBool f args1 = binStrBool f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrBool; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrBool; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem strNumStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → NumVal → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    strNumStr f args1 = strNumStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold strNumStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold strNumStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem triNumBool_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → NumVal → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    triNumBool f args1 = triNumBool f args2 :=
  triLit_congr hR _
    (fun e1 e2 e3 hor => by
      unfold triNumBool
      rcases hor with h1 | h2 | h3
      · cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => cases l2 <;> (cases e3 with | lit l3 => exact False.elim (h3 l3 rfl) | _ => rfl) | _ => rfl) | _ => rfl)
    hargs
    (fun xs hlen => by
      unfold triNumBool
      cases xs with | nil => rfl | cons a r1 => cases r1 with
      | nil => cases a with | lit l => cases l <;> rfl | _ => rfl
      | cons b r2 => cases r2 with
        | nil => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl
        | cons c r3 => cases r3 with
          | nil => exact False.elim (hlen rfl)
          | cons _ _ => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl) | _ => rfl) | _ => rfl)

private theorem triStrStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → PString → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    triStrStr f args1 = triStrStr f args2 :=
  triLit_congr hR _
    (fun e1 e2 e3 hor => by
      unfold triStrStr
      rcases hor with h1 | h2 | h3
      · cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => cases l2 <;> (cases e3 with | lit l3 => exact False.elim (h3 l3 rfl) | _ => rfl) | _ => rfl) | _ => rfl)
    hargs
    (fun xs hlen => by
      unfold triStrStr
      cases xs with | nil => rfl | cons a r1 => cases r1 with
      | nil => cases a with | lit l => cases l <;> rfl | _ => rfl
      | cons b r2 => cases r2 with
        | nil => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl
        | cons c r3 => cases r3 with
          | nil => exact False.elim (hlen rfl)
          | cons _ _ => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl) | _ => rfl) | _ => rfl)

private theorem strNumNumStr_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → NumVal → NumVal → Except DynErr PString)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    strNumNumStr f args1 = strNumNumStr f args2 :=
  triLit_congr hR _
    (fun e1 e2 e3 hor => by
      unfold strNumNumStr
      rcases hor with h1 | h2 | h3
      · cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl
      · cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => cases l2 <;> (cases e3 with | lit l3 => exact False.elim (h3 l3 rfl) | _ => rfl) | _ => rfl) | _ => rfl)
    hargs
    (fun xs hlen => by
      unfold strNumNumStr
      cases xs with | nil => rfl | cons a r1 => cases r1 with
      | nil => cases a with | lit l => cases l <;> rfl | _ => rfl
      | cons b r2 => cases r2 with
        | nil => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl
        | cons c r3 => cases r3 with
          | nil => exact False.elim (hlen rfl)
          | cons _ _ => cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl) | _ => rfl) | _ => rfl)

private theorem withinAlways3_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) (numCmp : NumVal → NumVal → NumVal → Except DynErr Bool)
    {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    numTopTopBool (withinAlwaysValWith numCmp) args1 =
    numTopTopBool (withinAlwaysValWith numCmp) args2 :=
  numTopTopBool_congr hR (fun n {_ _ _ _} hv hw => withinAlwaysValWith_congr hR numCmp n hv hw) hargs

private theorem notEqualAlways_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    binTopBool (fun v1 v2 => (equalAlwaysFn v1 v2).map (!·)) args1 =
    binTopBool (fun v1 v2 => (equalAlwaysFn v1 v2).map (!·)) args2 :=
  binTopBool_congr hR (fun hv hw => by rw [equalAlwaysFn_congr hR hv hw]) hargs

private theorem isFunction_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (isFuncVal v)) args1 =
    unaryTopBool (fun v => .ok (isFuncVal v)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (hR.isFuncVal_eq hv)) hargs

private theorem isBoolean_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.bool _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.bool _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).1) hargs

private theorem isNumber_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.num _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.num _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.1) hargs

private theorem isString_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.str _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.str _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.1) hargs

private theorem isNothing_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit .nothing => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .lit .nothing => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.1) hargs

private theorem isTuple_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .tuple (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .tuple (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.1) hargs

private theorem isObject_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.2.1) hargs

private theorem isTable_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .tableLit (some _) _ _ _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .tableLit (some _) _ _ _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.2.2.1) hargs

private theorem isRow_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .rowLit (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .rowLit (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.2.2.2.1) hargs

private theorem isRawArray_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .arrVal _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .arrVal _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.2.2.2.2.1) hargs

private theorem isRef_congr {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List Expr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match peelWrappers v with | .refVal _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match peelWrappers v with | .refVal _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_peel_eq hR hv).2.2.2.2.2.2.2.2.2) hargs

theorem delta_step_congr_pure {fAdt : Nat → Nat} {R : Expr → Expr → Prop}
    (hR : PurePrimRel fAdt R)
    (Δ₁ Δ₂ : Adts) (σ₁ σ₂ : Store) (p : Prim) {args1 args2 : List Expr}
    (hp : isEffectfulPrim p = false)
    (hargs : List.Forall₂ R args1 args2) :
    δ_step Δ₁ σ₁ p args1 = δ_step Δ₂ σ₂ p args2 := by
  cases p <;> try contradiction
  all_goals dsimp only [δ_step]
  all_goals
    first
    | exact unaryNumNum_congr hR _ hargs
    | exact binNumNum_congr hR _ hargs
    | exact unaryNumBool_congr hR _ hargs
    | exact binNumBool_congr hR _ hargs
    | exact triNumBool_congr hR _ hargs
    | exact unaryNumStr_congr hR _ hargs
    | exact binNumStr_congr hR _ hargs
    | exact unaryStrStr_congr hR _ hargs
    | exact binStrStr_congr hR _ hargs
    | exact triStrStr_congr hR _ hargs
    | exact unaryStrNum_congr hR _ hargs
    | exact binStrNum_congr hR _ hargs
    | exact unaryStrBool_congr hR _ hargs
    | exact binStrBool_congr hR _ hargs
    | exact strNumStr_congr hR _ hargs
    | exact strNumNumStr_congr hR _ hargs
    | exact unaryBoolBool_congr hR _ hargs
    | exact raiseFieldNotFoundStep_congr hR hargs
    | exact raiseEqualityFailureStep_congr hR hargs
    | exact binTopBool_congr hR (fun hv hw => equalAlwaysFn_congr hR hv hw) hargs
    | exact notEqualAlways_congr hR hargs
    | exact binTopBool_congr hR (fun hv hw => withinAlwaysValWith_congr hR _ _ hv hw) hargs
    | exact binTopBool_congr hR (fun hv hw => valLtFn_congr hR hv hw) hargs
    | exact binTopBool_congr hR (fun hv hw => valGtFn_congr hR hv hw) hargs
    | exact withinAlways3_congr hR _ hargs
    | exact hasField_congr hR hargs
    | exact isFunction_congr hR hargs
    | exact isBoolean_congr hR hargs
    | exact isNumber_congr hR hargs
    | exact isString_congr hR hargs
    | exact isNothing_congr hR hargs
    | exact isTuple_congr hR hargs
    | exact isObject_congr hR hargs
    | exact isTable_congr hR hargs
    | exact isRow_congr hR hargs
    | exact isRawArray_congr hR hargs
    | exact isRef_congr hR hargs

mutual
def exprStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : Expr → Bool
  | .bvar _ | .lit _ => true
  | .gvar idx => defPure idx
  | .refVal _ | .arrVal _ => allowLocVals
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => false
  | .primApp p args => !isEffectfulPrim p && exprListStoreFreeParam allowLocVals defPure args
  | .lam _ b | .methVal _ b | .tyLam b | .keyLam _ b | .rowLam _ b =>
    exprStoreFreeParam allowLocVals defPure b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprStoreFreeParam allowLocVals defPure x
  | .recLam _ bodies _ _ => exprListStoreFreeParam allowLocVals defPure bodies
  | .letrec _ bodies body =>
    exprListStoreFreeParam allowLocVals defPure bodies && exprStoreFreeParam allowLocVals defPure body
  | .tuple _ es | .adtCtor _ _ _ _ es => exprListStoreFreeParam allowLocVals defPure es
  | .record _ fs | .rowLit _ fs => exprFieldsStoreFreeParam allowLocVals defPure fs
  | .recExtend base updates =>
    exprStoreFreeParam allowLocVals defPure base && exprFieldsStoreFreeParam allowLocVals defPure updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ _ a b | .seq a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    exprStoreFreeParam allowLocVals defPure a && exprStoreFreeParam allowLocVals defPure b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c =>
    exprStoreFreeParam allowLocVals defPure a &&
    exprStoreFreeParam allowLocVals defPure b &&
    exprStoreFreeParam allowLocVals defPure c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    exprStoreFreeParam allowLocVals defPure tbl && exprListStoreFreeParam allowLocVals defPure args
  | .tableLit _ _ _ rows => exprRowsStoreFreeParam allowLocVals defPure rows
  | .cases_ _ _ _ scrut branches elseBr =>
    exprStoreFreeParam allowLocVals defPure scrut &&
    exprBranchesStoreFreeParam allowLocVals defPure branches &&
    exprOptStoreFreeParam allowLocVals defPure elseBr

def exprListStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List Expr → Bool
  | [] => true
  | x :: xs => exprStoreFreeParam allowLocVals defPure x && exprListStoreFreeParam allowLocVals defPure xs

def exprFieldsStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (PString × Expr) → Bool
  | [] => true
  | (_, x) :: xs => exprStoreFreeParam allowLocVals defPure x && exprFieldsStoreFreeParam allowLocVals defPure xs

def exprRowsStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (List Expr) → Bool
  | [] => true
  | r :: rs => exprListStoreFreeParam allowLocVals defPure r && exprRowsStoreFreeParam allowLocVals defPure rs

def exprBranchesStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => exprStoreFreeParam allowLocVals defPure b && exprBranchesStoreFreeParam allowLocVals defPure bs

def exprOptStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : Option Expr → Bool
  | none => true
  | some e => exprStoreFreeParam allowLocVals defPure e
end

abbrev rtStoreFree (defPure : Nat → Bool) : Expr → Bool :=
  exprStoreFreeParam true defPure

mutual
theorem exprStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (e : Expr), exprStoreFreeParam false defPure e = exprStoreFreeGiven defPure e
  | .bvar _ | .lit _ | .gvar _ | .refVal _ | .arrVal _
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp p args => by simp [exprStoreFreeParam, exprStoreFreeGiven, exprListStoreFreeParam_false_eq defPure args]
  | .lam _ b | .methVal _ b | .tyLam b | .keyLam _ b | .rowLam _ b =>
    exprStoreFreeParam_false_eq defPure b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprStoreFreeParam_false_eq defPure x
  | .recLam _ bodies _ _ => exprListStoreFreeParam_false_eq defPure bodies
  | .letrec _ bodies body => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprListStoreFreeParam_false_eq defPure bodies, exprStoreFreeParam_false_eq defPure body]
  | .tuple _ es | .adtCtor _ _ _ _ es => exprListStoreFreeParam_false_eq defPure es
  | .record _ fs | .rowLit _ fs => exprFieldsStoreFreeParam_false_eq defPure fs
  | .recExtend base updates => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure base, exprFieldsStoreFreeParam_false_eq defPure updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ _ a b | .seq a b | .refineCast _ _ a b | .refineCheck _ _ a b => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure a, exprStoreFreeParam_false_eq defPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure a, exprStoreFreeParam_false_eq defPure b, exprStoreFreeParam_false_eq defPure c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure tbl, exprListStoreFreeParam_false_eq defPure args]
  | .tableLit _ _ _ rows => exprRowsStoreFreeParam_false_eq defPure rows
  | .cases_ _ _ _ scrut branches elseBr => by
    simp [exprStoreFreeParam, exprStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure scrut,
      exprBranchesStoreFreeParam_false_eq defPure branches,
      exprOptStoreFreeParam_false_eq defPure elseBr]

theorem exprListStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (es : List Expr), exprListStoreFreeParam false defPure es = exprListStoreFreeGiven defPure es
  | [] => rfl
  | x :: xs => by
    simp [exprListStoreFreeParam, exprListStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure x, exprListStoreFreeParam_false_eq defPure xs]

theorem exprFieldsStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)), exprFieldsStoreFreeParam false defPure fs = exprFieldsStoreFreeGiven defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [exprFieldsStoreFreeParam, exprFieldsStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure x, exprFieldsStoreFreeParam_false_eq defPure xs]

theorem exprRowsStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (rs : List (List Expr)), exprRowsStoreFreeParam false defPure rs = exprRowsStoreFreeGiven defPure rs
  | [] => rfl
  | r :: rs => by
    simp [exprRowsStoreFreeParam, exprRowsStoreFreeGiven,
      exprListStoreFreeParam_false_eq defPure r, exprRowsStoreFreeParam_false_eq defPure rs]

theorem exprBranchesStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × Expr)), exprBranchesStoreFreeParam false defPure bs = exprBranchesStoreFreeGiven defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [exprBranchesStoreFreeParam, exprBranchesStoreFreeGiven,
      exprStoreFreeParam_false_eq defPure b, exprBranchesStoreFreeParam_false_eq defPure bs]

theorem exprOptStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (opt : Option Expr), exprOptStoreFreeParam false defPure opt = exprOptStoreFreeGiven defPure opt
  | none => rfl
  | some e => exprStoreFreeParam_false_eq defPure e
end

mutual
private theorem exprStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (e : Expr), exprStoreFreeGiven defPure e = true → exprStoreFreeParam allowLocVals defPure e = true
  | .bvar _, _ | .lit _, _ => rfl
  | .gvar _, h => h
  | .refVal _, h | .arrVal _, h
  | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => by cases h
  | .primApp _ args, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, h.1, exprListStoreFreeGiven_implies_param_aux allowLocVals defPure args h.2]
  | .lam _ b, h | .methVal _ b, h | .tyLam b, h | .keyLam _ b, h | .rowLam _ b, h =>
    exprStoreFreeGiven_implies_param_aux allowLocVals defPure b h
  | .tyApp x _, h | .keyApp x _, h | .rowApp x _, h | .fold _ x, h | .unfold x, h
  | .tupleGet x _, h | .instFields x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x _, h | .tableEmptyFromRow x, h | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .sub x _, h | .raise x, h =>
    exprStoreFreeGiven_implies_param_aux allowLocVals defPure x h
  | .recLam _ bodies _ _, h => exprListStoreFreeGiven_implies_param_aux allowLocVals defPure bodies h
  | .letrec _ bodies body, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprListStoreFreeGiven_implies_param_aux allowLocVals defPure bodies h.1,
      exprStoreFreeGiven_implies_param_aux allowLocVals defPure body h.2]
  | .tuple _ es, h | .adtCtor _ _ _ _ es, h => exprListStoreFreeGiven_implies_param_aux allowLocVals defPure es h
  | .record _ fs, h | .rowLit _ fs, h => exprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure fs h
  | .recExtend base updates, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure base h.1,
      exprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h
  | .refineCast _ _ a b, h | .refineCheck _ _ a b, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure a h.1,
      exprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.2]
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h | .tableRename a b c, h | .if_ a b c, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure a h.1.1,
      exprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.1.2,
      exprStoreFreeGiven_implies_param_aux allowLocVals defPure c h.2]
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure tbl h.1,
      exprListStoreFreeGiven_implies_param_aux allowLocVals defPure args h.2]
  | .tableLit _ _ _ rows, h => exprRowsStoreFreeGiven_implies_param_aux allowLocVals defPure rows h
  | .cases_ _ _ _ scrut branches elseBr, h => by
    simp only [exprStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure scrut h.1.1,
      exprBranchesStoreFreeGiven_implies_param_aux allowLocVals defPure branches h.1.2,
      exprOptStoreFreeGiven_implies_param_aux allowLocVals defPure elseBr h.2]

private theorem exprListStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (es : List Expr), exprListStoreFreeGiven defPure es = true → exprListStoreFreeParam allowLocVals defPure es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [exprListStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprListStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure x h.1,
      exprListStoreFreeGiven_implies_param_aux allowLocVals defPure xs h.2]

private theorem exprFieldsStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeGiven defPure fs = true → exprFieldsStoreFreeParam allowLocVals defPure fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [exprFieldsStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprFieldsStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure x h.1,
      exprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure xs h.2]

private theorem exprRowsStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeGiven defPure rs = true → exprRowsStoreFreeParam allowLocVals defPure rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [exprRowsStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprRowsStoreFreeParam, exprListStoreFreeGiven_implies_param_aux allowLocVals defPure r h.1,
      exprRowsStoreFreeGiven_implies_param_aux allowLocVals defPure rs h.2]

private theorem exprBranchesStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeGiven defPure bs = true → exprBranchesStoreFreeParam allowLocVals defPure bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [exprBranchesStoreFreeGiven, Bool.and_eq_true] at h
    simp [exprBranchesStoreFreeParam, exprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.1,
      exprBranchesStoreFreeGiven_implies_param_aux allowLocVals defPure bs h.2]

private theorem exprOptStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeGiven defPure opt = true → exprOptStoreFreeParam allowLocVals defPure opt = true
  | none, _ => rfl
  | some e, h => exprStoreFreeGiven_implies_param_aux allowLocVals defPure e h
end

theorem exprStoreFreeGiven_implies_param (allowLocVals : Bool) (defPure : Nat → Bool)
    {e : Expr} (h : exprStoreFreeGiven defPure e = true) :
    exprStoreFreeParam allowLocVals defPure e = true :=
  exprStoreFreeGiven_implies_param_aux allowLocVals defPure e h

mutual
theorem exprStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : Expr),
      exprStoreFreeParam allowLocVals defPure (rename Δ ρ e) = exprStoreFreeParam allowLocVals defPure e
  | _, .bvar _ | _, .lit _ | _, .gvar _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit _ => rfl
  | _, .allocRef _ _ | _, .deref _ | _, .setRef _ _
  | _, .rawArrayLit _ _ | _, .rawArrayOf _ _ _ | _, .rawArrayGet _ _ | _, .rawArraySet _ _ _ | _, .rawArrayLen _
  | _, .eqStep _ _ _ _ | _, .tryCatch _ _ => rfl
  | ρ, .primApp p args => by
    simp [rename, exprStoreFreeParam, exprListStoreFreeParam_rename allowLocVals defPure Δ ρ args]
  | ρ, .lam _ b | ρ, .methVal _ b =>
    exprStoreFreeParam_rename allowLocVals defPure Δ _ b
  | ρ, .tyLam b | ρ, .keyLam _ b | ρ, .rowLam _ b
  | ρ, .tyApp b _ | ρ, .keyApp b _ | ρ, .rowApp b _ | ρ, .fold _ b | ρ, .unfold b
  | ρ, .tupleGet b _ | ρ, .instFields b _ | ρ, .getField b _ | ρ, .getFieldDirect b _
  | ρ, .rowColCount b | ρ, .tableEmpty1 b _ | ρ, .tableEmptyFromRow b | ρ, .tableLen b | ρ, .tableColCount b | ρ, .tableEmpty b
  | ρ, .isAdt _ b | ρ, .isVariant _ _ b | ρ, .sub b _ | ρ, .raise b =>
    exprStoreFreeParam_rename allowLocVals defPure Δ ρ b
  | ρ, .recLam sig bodies _ _ =>
    exprListStoreFreeParam_renameBodies allowLocVals defPure Δ sig sig.length ρ bodies
  | ρ, .letrec sig bodies body => by
    simp [rename, exprStoreFreeParam,
      exprListStoreFreeParam_renameBodies allowLocVals defPure Δ sig sig.length ρ bodies,
      exprStoreFreeParam_rename allowLocVals defPure Δ _ body]
  | ρ, .tuple _ es | ρ, .adtCtor _ _ _ _ es =>
    exprListStoreFreeParam_rename allowLocVals defPure Δ ρ es
  | ρ, .record _ fs | ρ, .rowLit _ fs =>
    exprFieldsStoreFreeParam_rename allowLocVals defPure Δ ρ fs
  | ρ, .recExtend base updates => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ base,
      exprFieldsStoreFreeParam_rename allowLocVals defPure Δ ρ updates]
  | ρ, .rowLit1 a b | ρ, .rowGet a b | ρ, .rowHas a b | ρ, .rowColNameN a b
  | ρ, .tableColNameN a b | ρ, .tableRowN a b | ρ, .tableAddRow a b | ρ, .tableStack a b | ρ, .tableHConcat a b
  | ρ, .tableDrop a b | ρ, .asTag _ a b | ρ, .seq a b | ρ, .refineCheck _ _ a b => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ a,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ b]
  | ρ, .let_ _ a b | ρ, .refineCast _ _ a b => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ a,
      exprStoreFreeParam_rename allowLocVals defPure Δ _ b]
  | ρ, .tableCell a b c | ρ, .tableCellIndex a b c | ρ, .tableReplaceCol a b c | ρ, .tableRename a b c | ρ, .if_ a b c => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ a,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ b,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ c]
  | ρ, .tableRow tbl args | ρ, .tableSelect tbl args | ρ, .app tbl args => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ tbl,
      exprListStoreFreeParam_rename allowLocVals defPure Δ ρ args]
  | ρ, .tableLit _ _ _ rows =>
    exprRowsStoreFreeParam_rename allowLocVals defPure Δ ρ rows
  | ρ, .cases_ adtId _ _ scrut branches elseBr => by
    simp [rename, exprStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ scrut,
      exprBranchesStoreFreeParam_rename allowLocVals defPure Δ adtId ρ branches,
      exprOptStoreFreeParam_rename allowLocVals defPure Δ ρ elseBr]

theorem exprListStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure (renameExprs Δ ρ es) = exprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | x :: xs => by
    simp [renameExprs, exprListStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ x,
      exprListStoreFreeParam_rename allowLocVals defPure Δ ρ xs]

theorem exprFieldsStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure (renameFields Δ ρ fs) = exprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [renameFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ ρ x,
      exprFieldsStoreFreeParam_rename allowLocVals defPure Δ ρ xs]

theorem exprRowsStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure (renameRows Δ ρ rs) = exprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [renameRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_rename allowLocVals defPure Δ ρ r,
      exprRowsStoreFreeParam_rename allowLocVals defPure Δ ρ rs]

theorem exprBranchesStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals defPure (renameBranches Δ adtId ρ bs) =
        exprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [renameBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ _ b,
      exprBranchesStoreFreeParam_rename allowLocVals defPure Δ adtId ρ bs]

theorem exprOptStoreFreeParam_rename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals defPure (renameOpt Δ ρ opt) = exprOptStoreFreeParam allowLocVals defPure opt
  | none => rfl
  | some e => exprStoreFreeParam_rename allowLocVals defPure Δ ρ e

theorem exprListStoreFreeParam_renameBodies (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (bs : List Expr),
      exprListStoreFreeParam allowLocVals defPure (renameBodies Δ sig nRec ρ bs) =
        exprListStoreFreeParam allowLocVals defPure bs
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [renameBodies, exprListStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ _ b,
      exprListStoreFreeParam_renameBodies allowLocVals defPure Δ [] nRec ρ bs]
  | (_, _, _) :: ss, nRec, ρ, b :: bs => by
    simp [renameBodies, exprListStoreFreeParam,
      exprStoreFreeParam_rename allowLocVals defPure Δ _ b,
      exprListStoreFreeParam_renameBodies allowLocVals defPure Δ ss nRec ρ bs]
end

mutual
theorem exprStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr),
      exprStoreFreeParam allowLocVals defPure (renameAllExpr ρT ρK ρR e) =
        exprStoreFreeParam allowLocVals defPure e
  | _, _, _, .bvar _ | _, _, _, .lit _ | _, _, _, .gvar _ | _, _, _, .refVal _ | _, _, _, .arrVal _ | _, _, _, .allocUninit _ => rfl
  | _, _, _, .allocRef _ _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _ | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .tryCatch _ _ => rfl
  | ρT, ρK, ρR, .primApp _ args => by
    simp [renameAllExpr, exprStoreFreeParam, exprListStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR args]
  | ρT, ρK, ρR, .lam _ b | ρT, ρK, ρR, .methVal _ b =>
    exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b
  | ρT, ρK, ρR, .tyLam b =>
    exprStoreFreeParam_renameAllExpr allowLocVals defPure _ ρK ρR b
  | ρT, ρK, ρR, .keyLam _ b =>
    exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT _ ρR b
  | ρT, ρK, ρR, .rowLam _ b =>
    exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK _ b
  | ρT, ρK, ρR, .tyApp b _ | ρT, ρK, ρR, .keyApp b _ | ρT, ρK, ρR, .rowApp b _ | ρT, ρK, ρR, .fold _ b | ρT, ρK, ρR, .unfold b
  | ρT, ρK, ρR, .tupleGet b _ | ρT, ρK, ρR, .instFields b _ | ρT, ρK, ρR, .getField b _ | ρT, ρK, ρR, .getFieldDirect b _
  | ρT, ρK, ρR, .rowColCount b | ρT, ρK, ρR, .tableEmpty1 b _ | ρT, ρK, ρR, .tableEmptyFromRow b | ρT, ρK, ρR, .tableLen b | ρT, ρK, ρR, .tableColCount b | ρT, ρK, ρR, .tableEmpty b
  | ρT, ρK, ρR, .isAdt _ b | ρT, ρK, ρR, .isVariant _ _ b | ρT, ρK, ρR, .sub b _ | ρT, ρK, ρR, .raise b =>
    exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b
  | ρT, ρK, ρR, .recLam sig bodies _ _ =>
    exprListStoreFreeParam_renameAllBodies allowLocVals defPure sig ρT ρK ρR bodies
  | ρT, ρK, ρR, .letrec sig bodies body => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprListStoreFreeParam_renameAllBodies allowLocVals defPure sig ρT ρK ρR bodies,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR body]
  | ρT, ρK, ρR, .tuple _ es | ρT, ρK, ρR, .adtCtor _ _ _ _ es =>
    exprListStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR es
  | ρT, ρK, ρR, .record _ fs | ρT, ρK, ρR, .rowLit _ fs =>
    exprFieldsStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR fs
  | ρT, ρK, ρR, .recExtend base updates => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR base,
      exprFieldsStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR updates]
  | ρT, ρK, ρR, .rowLit1 a b | ρT, ρK, ρR, .rowGet a b | ρT, ρK, ρR, .rowHas a b | ρT, ρK, ρR, .rowColNameN a b
  | ρT, ρK, ρR, .tableColNameN a b | ρT, ρK, ρR, .tableRowN a b | ρT, ρK, ρR, .tableAddRow a b | ρT, ρK, ρR, .tableStack a b | ρT, ρK, ρR, .tableHConcat a b
  | ρT, ρK, ρR, .tableDrop a b | ρT, ρK, ρR, .asTag _ a b | ρT, ρK, ρR, .let_ _ a b | ρT, ρK, ρR, .seq a b
  | ρT, ρK, ρR, .refineCast _ _ a b | ρT, ρK, ρR, .refineCheck _ _ a b => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR a,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b]
  | ρT, ρK, ρR, .tableCell a b c | ρT, ρK, ρR, .tableCellIndex a b c | ρT, ρK, ρR, .tableReplaceCol a b c | ρT, ρK, ρR, .tableRename a b c | ρT, ρK, ρR, .if_ a b c => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR a,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR c]
  | ρT, ρK, ρR, .tableRow tbl args | ρT, ρK, ρR, .tableSelect tbl args | ρT, ρK, ρR, .app tbl args => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR tbl,
      exprListStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR args]
  | ρT, ρK, ρR, .tableLit _ _ _ rows =>
    exprRowsStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR rows
  | ρT, ρK, ρR, .cases_ _ _ _ scrut branches elseBr => by
    simp [renameAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR scrut,
      exprBranchesStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR branches,
      exprOptStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR elseBr]

theorem exprListStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure (renameAllExprList ρT ρK ρR es) =
        exprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | x :: xs => by
    simp [renameAllExprList, exprListStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR x,
      exprListStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR xs]

theorem exprFieldsStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure (renameAllExprFields ρT ρK ρR fs) =
        exprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [renameAllExprFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR x,
      exprFieldsStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR xs]

theorem exprRowsStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) (ρT ρK ρR : Nat → Nat) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure (renameAllExprRows ρT ρK ρR rs) =
        exprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [renameAllExprRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR r,
      exprRowsStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR rs]

theorem exprBranchesStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) (ρT ρK ρR : Nat → Nat) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals defPure (renameAllExprBranches ρT ρK ρR bs) =
        exprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [renameAllExprBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b,
      exprBranchesStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR bs]

theorem exprOptStoreFreeParam_renameAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) (ρT ρK ρR : Nat → Nat) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals defPure (renameAllExprOpt ρT ρK ρR opt) =
        exprOptStoreFreeParam allowLocVals defPure opt
  | none => rfl
  | some e => exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR e

theorem exprListStoreFreeParam_renameAllBodies (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (sig : List RecSig) (ρT ρK ρR : Nat → Nat) (bs : List Expr),
      exprListStoreFreeParam allowLocVals defPure (renameAllBodies sig ρT ρK ρR bs) =
        exprListStoreFreeParam allowLocVals defPure bs
  | _, _, _, _, [] => rfl
  | [], ρT, ρK, ρR, b :: bs => by
    simp [renameAllBodies, exprListStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure ρT ρK ρR b,
      exprListStoreFreeParam_renameAllBodies allowLocVals defPure [] ρT ρK ρR bs]
  | (pbs, _, _) :: ss, ρT, ρK, ρR, b :: bs => by
    simp [renameAllBodies, exprListStoreFreeParam,
      exprStoreFreeParam_renameAllExpr allowLocVals defPure _ _ _ b,
      exprListStoreFreeParam_renameAllBodies allowLocVals defPure ss ρT ρK ρR bs]
end

mutual
theorem exprStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e : Expr),
      exprStoreFreeParam allowLocVals defPure (substAllExpr σT σK σR e) =
        exprStoreFreeParam allowLocVals defPure e
  | _, _, _, .bvar _ | _, _, _, .lit _ | _, _, _, .gvar _ | _, _, _, .refVal _ | _, _, _, .arrVal _ | _, _, _, .allocUninit _ => rfl
  | _, _, _, .allocRef _ _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _ | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .tryCatch _ _ => rfl
  | σT, σK, σR, .primApp _ args => by
    simp [substAllExpr, exprStoreFreeParam, exprListStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR args]
  | σT, σK, σR, .lam _ b | σT, σK, σR, .methVal _ b =>
    exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b
  | σT, σK, σR, .tyLam b =>
    exprStoreFreeParam_substAllExpr allowLocVals defPure _ σK _ b
  | σT, σK, σR, .keyLam _ b =>
    exprStoreFreeParam_substAllExpr allowLocVals defPure _ _ _ b
  | σT, σK, σR, .rowLam _ b =>
    exprStoreFreeParam_substAllExpr allowLocVals defPure _ σK _ b
  | σT, σK, σR, .tyApp b _ | σT, σK, σR, .keyApp b _ | σT, σK, σR, .rowApp b _ | σT, σK, σR, .fold _ b | σT, σK, σR, .unfold b
  | σT, σK, σR, .tupleGet b _ | σT, σK, σR, .instFields b _ | σT, σK, σR, .getField b _ | σT, σK, σR, .getFieldDirect b _
  | σT, σK, σR, .rowColCount b | σT, σK, σR, .tableEmpty1 b _ | σT, σK, σR, .tableEmptyFromRow b | σT, σK, σR, .tableLen b | σT, σK, σR, .tableColCount b | σT, σK, σR, .tableEmpty b
  | σT, σK, σR, .isAdt _ b | σT, σK, σR, .isVariant _ _ b | σT, σK, σR, .sub b _ | σT, σK, σR, .raise b =>
    exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b
  | σT, σK, σR, .recLam sig bodies _ _ =>
    exprListStoreFreeParam_substAllBodies allowLocVals defPure sig σT σK σR bodies
  | σT, σK, σR, .letrec sig bodies body => by
    simp [substAllExpr, exprStoreFreeParam,
      exprListStoreFreeParam_substAllBodies allowLocVals defPure sig σT σK σR bodies,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR body]
  | σT, σK, σR, .tuple _ es | σT, σK, σR, .adtCtor _ _ _ _ es =>
    exprListStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR es
  | σT, σK, σR, .record _ fs | σT, σK, σR, .rowLit _ fs =>
    exprFieldsStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR fs
  | σT, σK, σR, .recExtend base updates => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR base,
      exprFieldsStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR updates]
  | σT, σK, σR, .rowLit1 a b | σT, σK, σR, .rowGet a b | σT, σK, σR, .rowHas a b | σT, σK, σR, .rowColNameN a b => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR a,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b]
  | σT, σK, σR, .tableColNameN a b | σT, σK, σR, .tableRowN a b | σT, σK, σR, .tableAddRow a b | σT, σK, σR, .tableStack a b | σT, σK, σR, .tableHConcat a b
  | σT, σK, σR, .tableDrop a b | σT, σK, σR, .asTag _ a b | σT, σK, σR, .let_ _ a b | σT, σK, σR, .seq a b
  | σT, σK, σR, .refineCast _ _ a b | σT, σK, σR, .refineCheck _ _ a b => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR a,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b]
  | σT, σK, σR, .tableCell a b c | σT, σK, σR, .tableCellIndex a b c | σT, σK, σR, .tableReplaceCol a b c | σT, σK, σR, .tableRename a b c | σT, σK, σR, .if_ a b c => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR a,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR c]
  | σT, σK, σR, .tableRow tbl args | σT, σK, σR, .tableSelect tbl args | σT, σK, σR, .app tbl args => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR tbl,
      exprListStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR args]
  | σT, σK, σR, .tableLit _ _ _ rows =>
    exprRowsStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR rows
  | σT, σK, σR, .cases_ _ _ _ scrut branches elseBr => by
    simp [substAllExpr, exprStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR scrut,
      exprBranchesStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR branches,
      exprOptStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR elseBr]

theorem exprListStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure (substAllExprList σT σK σR es) =
        exprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | x :: xs => by
    simp [substAllExprList, exprListStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR x,
      exprListStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR xs]

theorem exprFieldsStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure (substAllExprFields σT σK σR fs) =
        exprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [substAllExprFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR x,
      exprFieldsStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR xs]

theorem exprRowsStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure (substAllExprRows σT σK σR rs) =
        exprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [substAllExprRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR r,
      exprRowsStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR rs]

theorem exprBranchesStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLocVals defPure (substAllExprBranches σT σK σR bs) =
        exprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [substAllExprBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b,
      exprBranchesStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR bs]

theorem exprOptStoreFreeParam_substAllExpr (allowLocVals : Bool) (defPure : Nat → Bool)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (opt : Option Expr),
      exprOptStoreFreeParam allowLocVals defPure (substAllExprOpt σT σK σR opt) =
        exprOptStoreFreeParam allowLocVals defPure opt
  | none => rfl
  | some e => exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR e

theorem exprListStoreFreeParam_substAllBodies (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (bs : List Expr),
      exprListStoreFreeParam allowLocVals defPure (substAllBodies sig σT σK σR bs) =
        exprListStoreFreeParam allowLocVals defPure bs
  | _, _, _, _, [] => rfl
  | [], σT, σK, σR, b :: bs => by
    simp [substAllBodies, exprListStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure σT σK σR b,
      exprListStoreFreeParam_substAllBodies allowLocVals defPure [] σT σK σR bs]
  | (pbs, _, _) :: ss, σT, σK, σR, b :: bs => by
    simp [substAllBodies, exprListStoreFreeParam,
      exprStoreFreeParam_substAllExpr allowLocVals defPure _ _ _ b,
      exprListStoreFreeParam_substAllBodies allowLocVals defPure ss σT σK σR bs]
end

theorem exprStoreFreeParam_applyPolyArgsExpr (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (pbs : List PolyBinder) (pArgs : List PolyArg) (e : Expr),
      exprStoreFreeParam allowLocVals defPure (applyPolyArgsExpr pbs pArgs e) =
        exprStoreFreeParam allowLocVals defPure e
  | .ty :: bs, .ty a0 :: args, e => by
    rw [applyPolyArgsExpr]
    dsimp only
    rw [exprStoreFreeParam_applyPolyArgsExpr allowLocVals defPure _ args _,
        exprStoreFreeParam_substAllExpr]
  | .key av :: bs, .key k0 :: args, e => by
    rw [applyPolyArgsExpr]
    dsimp only
    rw [exprStoreFreeParam_applyPolyArgsExpr allowLocVals defPure _ args _,
        exprStoreFreeParam_substAllExpr]
  | .row av :: bs, .row s0 :: args, e => by
    rw [applyPolyArgsExpr]
    dsimp only
    rw [exprStoreFreeParam_applyPolyArgsExpr allowLocVals defPure _ args _,
        exprStoreFreeParam_substAllExpr]
  | [], _, _ => by simp [applyPolyArgsExpr]
  | _ :: _, [], _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .key _ :: _, _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .row _ :: _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .ty _ :: _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .row _ :: _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .ty _ :: _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .key _ :: _, _ => by simp [applyPolyArgsExpr]
termination_by _ pArgs _ => pArgs.length

private theorem liftN_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} {Δ : Adts}
    (k : Nat) {env : Nat → Expr}
    (henv : ∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) :
    ∀ i, exprStoreFreeParam allowLocVals defPure (liftN Δ k env i) = true := by
  intro i
  unfold liftN
  split
  · rfl
  · rw [exprStoreFreeParam_rename]; exact henv (i - k)

private theorem shiftAllSubstEnv_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    (dt dk dr : Nat) {env : Nat → Expr}
    (henv : ∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) :
    ∀ i, exprStoreFreeParam allowLocVals defPure (shiftAllSubstEnv dt dk dr env i) = true := by
  intro i
  unfold shiftAllSubstEnv shiftAllExpr
  rw [exprStoreFreeParam_renameAllExpr]
  exact henv i

private theorem shiftEnvByBinders_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (pbs : List PolyBinder) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      ∀ i, exprStoreFreeParam allowLocVals defPure (shiftEnvByBinders pbs env i) = true
  | [], _, henv => henv
  | .ty :: bs, _, henv => shiftEnvByBinders_storeFreeParam bs _ (shiftAllSubstEnv_storeFreeParam 1 0 0 henv)
  | .key _ :: bs, _, henv => shiftEnvByBinders_storeFreeParam bs _ (shiftAllSubstEnv_storeFreeParam 0 1 0 henv)
  | .row _ :: bs, _, henv => shiftEnvByBinders_storeFreeParam bs _ (shiftAllSubstEnv_storeFreeParam 0 0 1 henv)

mutual
private theorem exprStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (e : Expr) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprStoreFreeParam allowLocVals defPure e = true →
      exprStoreFreeParam allowLocVals defPure (subst Δ env e) = true
  | .bvar i, _, henv, _ => henv i
  | .lit _, _, _, _ => rfl
  | .gvar _, _, _, h => h
  | .refVal _, _, _, h | .arrVal _, _, _, h => h
  | .allocRef _ _, _, _, h | .allocUninit _, _, _, h | .deref _, _, _, h | .setRef _ _, _, _, h
  | .rawArrayLit _ _, _, _, h | .rawArrayOf _ _ _, _, _, h | .rawArrayGet _ _, _, _, h | .rawArraySet _ _ _, _, _, h | .rawArrayLen _, _, _, h
  | .eqStep _ _ _ _, _, _, h | .tryCatch _ _, _, _, h => by cases h
  | .primApp _ args, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam, h.1, exprListStoreFreeParam_subst_aux allowLocVals defPure Δ args env henv h.2]
  | .lam ps b, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (liftN Δ ps.length env) (liftN_storeFreeParam ps.length henv) h
  | .methVal _ b, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (liftN Δ 1 env) (liftN_storeFreeParam 1 henv) h
  | .tyLam b, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (shiftAllSubstEnv 1 0 0 env) (shiftAllSubstEnv_storeFreeParam 1 0 0 henv) h
  | .keyLam _ b, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (shiftAllSubstEnv 0 1 0 env) (shiftAllSubstEnv_storeFreeParam 0 1 0 henv) h
  | .rowLam _ b, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (shiftAllSubstEnv 0 0 1 env) (shiftAllSubstEnv_storeFreeParam 0 0 1 henv) h
  | .tyApp x _, env, henv, h | .keyApp x _, env, henv, h | .rowApp x _, env, henv, h | .fold _ x, env, henv, h | .unfold x, env, henv, h
  | .tupleGet x _, env, henv, h | .instFields x _, env, henv, h | .getField x _, env, henv, h | .getFieldDirect x _, env, henv, h
  | .rowColCount x, env, henv, h | .tableEmpty1 x _, env, henv, h | .tableEmptyFromRow x, env, henv, h | .tableLen x, env, henv, h | .tableColCount x, env, henv, h | .tableEmpty x, env, henv, h
  | .isAdt _ x, env, henv, h | .isVariant _ _ x, env, henv, h | .sub x _, env, henv, h | .raise x, env, henv, h =>
    exprStoreFreeParam_subst_aux allowLocVals defPure Δ x env henv h
  | .recLam sig bodies _ _, env, henv, h =>
    exprListStoreFreeParam_substBodies_aux allowLocVals defPure Δ sig sig.length bodies env henv h
  | .letrec sig bodies body, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprListStoreFreeParam_substBodies_aux allowLocVals defPure Δ sig sig.length bodies env henv h.1,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ body (liftN Δ sig.length env) (liftN_storeFreeParam sig.length henv) h.2]
  | .tuple _ es, env, henv, h | .adtCtor _ _ _ _ es, env, henv, h =>
    exprListStoreFreeParam_subst_aux allowLocVals defPure Δ es env henv h
  | .record _ fs, env, henv, h | .rowLit _ fs, env, henv, h =>
    exprFieldsStoreFreeParam_subst_aux allowLocVals defPure Δ fs env henv h
  | .recExtend base updates, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ base env henv h.1,
      exprFieldsStoreFreeParam_subst_aux allowLocVals defPure Δ updates env henv h.2]
  | .rowLit1 a b, env, henv, h | .rowGet a b, env, henv, h | .rowHas a b, env, henv, h | .rowColNameN a b, env, henv, h
  | .tableColNameN a b, env, henv, h | .tableRowN a b, env, henv, h | .tableAddRow a b, env, henv, h | .tableStack a b, env, henv, h | .tableHConcat a b, env, henv, h
  | .tableDrop a b, env, henv, h | .asTag _ a b, env, henv, h | .seq a b, env, henv, h
  | .refineCheck _ _ a b, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ a env henv h.1,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b env henv h.2]
  | .let_ _ a b, env, henv, h | .refineCast _ _ a b, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ a env henv h.1,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (liftN Δ 1 env) (liftN_storeFreeParam 1 henv) h.2]
  | .tableCell a b c, env, henv, h | .tableCellIndex a b c, env, henv, h | .tableReplaceCol a b c, env, henv, h | .tableRename a b c, env, henv, h | .if_ a b c, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ a env henv h.1.1,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b env henv h.1.2,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ c env henv h.2]
  | .tableRow tbl args, env, henv, h | .tableSelect tbl args, env, henv, h | .app tbl args, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ tbl env henv h.1,
      exprListStoreFreeParam_subst_aux allowLocVals defPure Δ args env henv h.2]
  | .tableLit _ _ _ rows, env, henv, h =>
    exprRowsStoreFreeParam_subst_aux allowLocVals defPure Δ rows env henv h
  | .cases_ adtId _ _ scrut branches elseBr, env, henv, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [subst, exprStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ scrut env henv h.1.1,
      exprBranchesStoreFreeParam_subst_aux allowLocVals defPure Δ adtId branches env henv h.1.2,
      exprOptStoreFreeParam_subst_aux allowLocVals defPure Δ elseBr env henv h.2]

private theorem exprListStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (es : List Expr) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprListStoreFreeParam allowLocVals defPure es = true →
      exprListStoreFreeParam allowLocVals defPure (substExprs Δ env es) = true
  | [], _, _, _ => rfl
  | x :: xs, env, henv, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h
    simp [substExprs, exprListStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ x env henv h.1,
      exprListStoreFreeParam_subst_aux allowLocVals defPure Δ xs env henv h.2]

private theorem exprFieldsStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprFieldsStoreFreeParam allowLocVals defPure fs = true →
      exprFieldsStoreFreeParam allowLocVals defPure (substFields Δ env fs) = true
  | [], _, _, _ => rfl
  | (_, x) :: xs, env, henv, h => by
    simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at h
    simp [substFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ x env henv h.1,
      exprFieldsStoreFreeParam_subst_aux allowLocVals defPure Δ xs env henv h.2]

private theorem exprRowsStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (rs : List (List Expr)) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprRowsStoreFreeParam allowLocVals defPure rs = true →
      exprRowsStoreFreeParam allowLocVals defPure (substRows Δ env rs) = true
  | [], _, _, _ => rfl
  | r :: rs, env, henv, h => by
    simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at h
    simp [substRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_subst_aux allowLocVals defPure Δ r env henv h.1,
      exprRowsStoreFreeParam_subst_aux allowLocVals defPure Δ rs env henv h.2]

private theorem exprBranchesStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprBranchesStoreFreeParam allowLocVals defPure bs = true →
      exprBranchesStoreFreeParam allowLocVals defPure (substBranches Δ adtId env bs) = true
  | [], _, _, _ => rfl
  | (vIdx, b) :: bs, env, henv, h => by
    simp only [exprBranchesStoreFreeParam, Bool.and_eq_true] at h
    simp [substBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (liftN Δ (branchArity Δ adtId vIdx) env) (liftN_storeFreeParam (branchArity Δ adtId vIdx) henv) h.1,
      exprBranchesStoreFreeParam_subst_aux allowLocVals defPure Δ adtId bs env henv h.2]

private theorem exprOptStoreFreeParam_subst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (opt : Option Expr) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprOptStoreFreeParam allowLocVals defPure opt = true →
      exprOptStoreFreeParam allowLocVals defPure (substOpt Δ env opt) = true
  | none, _, _, _ => rfl
  | some e, env, henv, h => exprStoreFreeParam_subst_aux allowLocVals defPure Δ e env henv h

private theorem exprListStoreFreeParam_substBodies_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (sig : List RecSig) (nRec : Nat) (bs : List Expr) (env : Nat → Expr),
      (∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true) →
      exprListStoreFreeParam allowLocVals defPure bs = true →
      exprListStoreFreeParam allowLocVals defPure (substBodies Δ sig nRec env bs) = true
  | _, _, [], _, _, _ => rfl
  | [], nRec, b :: bs, env, henv, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h
    simp [substBodies, exprListStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b (liftN Δ nRec env) (liftN_storeFreeParam nRec henv) h.1,
      exprListStoreFreeParam_substBodies_aux allowLocVals defPure Δ [] nRec bs env henv h.2]
  | (pbs, ps, _) :: ss, nRec, b :: bs, env, henv, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h
    simp [substBodies, exprListStoreFreeParam,
      exprStoreFreeParam_subst_aux allowLocVals defPure Δ b
        (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs env))
        (liftN_storeFreeParam (ps.length + nRec) (shiftEnvByBinders_storeFreeParam pbs env henv)) h.1,
      exprListStoreFreeParam_substBodies_aux allowLocVals defPure Δ ss nRec bs env henv h.2]
end

theorem exprStoreFreeParam_subst (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts)
    {env : Nat → Expr} (henv : ∀ i, exprStoreFreeParam allowLocVals defPure (env i) = true)
    {e : Expr} (he : exprStoreFreeParam allowLocVals defPure e = true) :
    exprStoreFreeParam allowLocVals defPure (subst Δ env e) = true :=
  exprStoreFreeParam_subst_aux allowLocVals defPure Δ e env henv he

theorem exprListStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure es = true ↔
      ∀ e ∈ es, exprStoreFreeParam allowLocVals defPure e = true
  | [] => by simp [exprListStoreFreeParam]
  | x :: xs => by
    simp [exprListStoreFreeParam, exprListStoreFreeParam_iff_forall allowLocVals defPure xs]

theorem exprFieldsStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure fs = true ↔
      ∀ p ∈ fs, exprStoreFreeParam allowLocVals defPure p.2 = true
  | [] => by simp [exprFieldsStoreFreeParam]
  | (_, x) :: xs => by
    simp [exprFieldsStoreFreeParam, exprFieldsStoreFreeParam_iff_forall allowLocVals defPure xs]

theorem exprRowsStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure rs = true ↔
      ∀ r ∈ rs, exprListStoreFreeParam allowLocVals defPure r = true
  | [] => by simp [exprRowsStoreFreeParam]
  | r :: rs => by
    simp [exprRowsStoreFreeParam, exprRowsStoreFreeParam_iff_forall allowLocVals defPure rs]

theorem exprStoreFreeParam_substList (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts)
    {vs : List Expr} {e : Expr}
    (hvs : exprListStoreFreeParam allowLocVals defPure vs = true)
    (he : exprStoreFreeParam allowLocVals defPure e = true) :
    exprStoreFreeParam allowLocVals defPure (substList Δ vs e) = true := by
  refine exprStoreFreeParam_subst allowLocVals defPure Δ ?_ he
  intro i
  unfold substEnv
  split
  · rename_i hlt
    exact (exprListStoreFreeParam_iff_forall allowLocVals defPure vs).mp hvs vs[i] (List.getElem_mem hlt)
  · rfl

private theorem mkRecLams_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {sig : List RecSig} {bodies : List Expr}
    (hb : exprListStoreFreeParam allowLocVals defPure bodies = true) :
    exprListStoreFreeParam allowLocVals defPure (mkRecLams sig bodies) = true := by
  rw [exprListStoreFreeParam_iff_forall]
  intro e he
  unfold mkRecLams at he
  rw [List.mem_map] at he
  rcases he with ⟨_, _, rfl⟩
  exact hb

private theorem lookupFieldExpr_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {vfs : List (PString × Expr)} {k : PString} {fv : Expr}
    (hvfs : exprFieldsStoreFreeParam allowLocVals defPure vfs = true)
    (hlook : lookupFieldExpr vfs k = some fv) :
    exprStoreFreeParam allowLocVals defPure fv = true := by
  induction vfs with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at hvfs
    unfold lookupFieldExpr at hlook
    split at hlook
    · cases hlook; exact hvfs.1
    · exact ih hvfs.2 hlook

private theorem findCasesBranch_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {branches : List (Nat × Expr)} {vIdx : Nat} {body : Expr}
    (hbrs : exprBranchesStoreFreeParam allowLocVals defPure branches = true)
    (hfind : findCasesBranch branches vIdx = some body) :
    exprStoreFreeParam allowLocVals defPure body = true := by
  induction branches with
  | nil => cases hfind
  | cons hd tl ih =>
    rcases hd with ⟨vi, b⟩
    simp only [exprBranchesStoreFreeParam, Bool.and_eq_true] at hbrs
    unfold findCasesBranch at hfind
    split at hfind
    · cases hfind; exact hbrs.1
    · exact ih hbrs.2 hfind

private theorem wrapPolyApps_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (pArgs : List PolyArg) (e : Expr),
      exprStoreFreeParam allowLocVals defPure e = true →
      exprStoreFreeParam allowLocVals defPure (wrapPolyApps e pArgs) = true
  | [], _, he => he
  | .ty t :: rest, e, he => wrapPolyApps_storeFreeParam rest (.tyApp e t) he
  | .key k :: rest, e, he => wrapPolyApps_storeFreeParam rest (.keyApp e k) he
  | .row s :: rest, e, he => wrapPolyApps_storeFreeParam rest (.rowApp e s) he

private theorem applyInstFields_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)},
      exprFieldsStoreFreeParam allowLocVals defPure vfs = true →
      exprFieldsStoreFreeParam allowLocVals defPure (applyInstFields Δ insts vfs) = true
  | [], _ => rfl
  | (k, fv) :: rest, h => by
    simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at h
    simp only [applyInstFields, exprFieldsStoreFreeParam, Bool.and_eq_true]
    refine ⟨?_, applyInstFields_storeFreeParam Δ insts h.2⟩
    cases lookupFieldInst insts k with
    | none => exact h.1
    | some pair =>
      rcases pair with ⟨pArgs, ps⟩
      cases fv with
      | methVal selfTy fnBody =>
        exact wrapPolyApps_storeFreeParam pArgs fnBody h.1
      | _ =>
        dsimp only [applyInstFieldVal, exprStoreFreeParam]
        rw [Bool.and_eq_true]
        refine ⟨wrapPolyApps_storeFreeParam pArgs _ ?_, ?_⟩
        · rw [exprStoreFreeParam_rename]; exact h.1
        · rw [exprListStoreFreeParam_iff_forall]
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨_, _, rfl⟩
          rfl

private theorem mergeRecExtend_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {vfs uvs : List (PString × Expr)}
    (hvfs : exprFieldsStoreFreeParam allowLocVals defPure vfs = true)
    (huvs : exprFieldsStoreFreeParam allowLocVals defPure uvs = true) :
    exprFieldsStoreFreeParam allowLocVals defPure (mergeRecExtend vfs uvs) = true := by
  rw [exprFieldsStoreFreeParam_iff_forall] at hvfs huvs ⊢
  intro p hp
  unfold mergeRecExtend at hp
  rw [List.mem_append] at hp
  rcases hp with hp1 | hp2
  · induction vfs with
    | nil => cases hp1
    | cons hd tl ih =>
      rcases hd with ⟨k, fv⟩
      simp only [replaceRecExtendFields, List.mem_cons] at hp1
      rcases hp1 with rfl | htl
      · dsimp only
        cases hlk : lookupFieldExpr uvs k with
        | none => exact hvfs (k, fv) List.mem_cons_self
        | some uv =>
          exact lookupFieldExpr_storeFreeParam
            ((exprFieldsStoreFreeParam_iff_forall allowLocVals defPure uvs).mpr huvs) hlk
      · exact ih (fun q hq => hvfs q (List.mem_cons_of_mem _ hq)) htl
  · induction uvs with
    | nil => cases hp2
    | cons hd tl ih =>
      rcases hd with ⟨k, uv⟩
      unfold appendRecExtendFields at hp2
      split at hp2
      · exact ih (fun q hq => huvs q (List.mem_cons_of_mem _ hq)) hp2
      · simp only [List.mem_cons] at hp2
        rcases hp2 with rfl | htl
        · exact huvs (k, uv) List.mem_cons_self
        · exact ih (fun q hq => huvs q (List.mem_cons_of_mem _ hq)) htl

private theorem peelFold_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (v : Expr),
      exprStoreFreeParam allowLocVals defPure v = true →
      exprStoreFreeParam allowLocVals defPure (peelFold v) = true
  | .fold _ e, h => peelFold_storeFreeParam e h
  | .bvar _, h | .gvar _, h | .lit _, h | .lam _ _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tyLam _, h | .tyApp _ _, h | .keyLam _ _, h | .keyApp _ _, h
  | .rowLam _ _, h | .rowApp _ _, h | .unfold _, h
  | .tuple _ _, h | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h | .rowLit1 _ _, h | .rowGet _ _, h
  | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h | .tableLit _ _ _ _, h
  | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h
  | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h
  | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h
  | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h | .adtCtor _ _ _ _ _, h
  | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h | .asTag _ _ _, h
  | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h
  | .seq _ _, h | .sub _ _, h | .tryCatch _ _, h | .raise _, h
  | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => h

private theorem extractGroundVal_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {tag : GroundTag} {s w : Expr}
    (hs : exprStoreFreeParam allowLocVals defPure s = true)
    (hext : extractGroundVal tag s = some w) :
    exprStoreFreeParam allowLocVals defPure w = true := by
  cases tag with
  | num =>
    revert hext; unfold extractGroundVal; dsimp only
    cases peelWrappers s with
    | lit l => cases l <;> (intro hext; cases hext; try rfl)
    | _ => intro hext; cases hext
  | str =>
    revert hext; unfold extractGroundVal; dsimp only
    cases peelWrappers s with
    | lit l => cases l <;> (intro hext; cases hext; try rfl)
    | _ => intro hext; cases hext
  | bool =>
    revert hext; unfold extractGroundVal; dsimp only
    cases peelWrappers s with
    | lit l => cases l <;> (intro hext; cases hext; try rfl)
    | _ => intro hext; cases hext
  | nothing =>
    revert hext; unfold extractGroundVal; dsimp only
    cases peelWrappers s with
    | lit l => cases l <;> (intro hext; cases hext; try rfl)
    | _ => intro hext; cases hext
  | adt0 adtId =>
    unfold extractGroundVal at hext
    have hpf := peelFold_storeFreeParam s hs
    generalize peelFold s = u at hpf hext
    cases u with
    | adtCtor a varIdx tyArgs optId vs =>
      cases optId with
      | none => cases hext
      | some id =>
        dsimp only at hext
        cases ha : (a == adtId)
        · simp [ha] at hext
        · simp [ha] at hext; subst hext; exact hpf
    | _ => cases hext

private theorem zipWith_fields_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (cols : List PString) (vs : List Expr),
      exprListStoreFreeParam allowLocVals defPure vs = true →
      exprFieldsStoreFreeParam allowLocVals defPure (List.zipWith Prod.mk cols vs) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cs, _ :: rest, hvs => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at hvs
    simp [List.zipWith, exprFieldsStoreFreeParam, hvs.1,
      zipWith_fields_storeFreeParam cs rest hvs.2]

private theorem zip_fields_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    (cols : List PString) (vs : List Expr)
    (hvs : exprListStoreFreeParam allowLocVals defPure vs = true) :
    exprFieldsStoreFreeParam allowLocVals defPure (cols.zip vs) = true :=
  zipWith_fields_storeFreeParam cols vs hvs

private theorem projectRow_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {row : List Expr} (hr : exprListStoreFreeParam allowLocVals defPure row = true) :
    ∀ (js : List Nat) (out : List Expr),
      projectRow row js = some out →
      exprListStoreFreeParam allowLocVals defPure out = true
  | [], _, h => by cases h; rfl
  | j :: js, _, h => by
    unfold projectRow at h
    cases hj : row[j]? with
    | none => simp [hj] at h
    | some cell =>
      cases hrest : projectRow row js with
      | none => simp [hj, hrest] at h
      | some cells =>
        simp [hj, hrest] at h
        subst h
        simp [exprListStoreFreeParam,
          (exprListStoreFreeParam_iff_forall allowLocVals defPure row).mp hr cell (List.mem_of_getElem? hj),
          projectRow_storeFreeParam hr js cells hrest]

private theorem projectRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (rows : List (List Expr)) (js : List Nat) (out : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure rows = true →
      projectRows rows js = some out →
      exprRowsStoreFreeParam allowLocVals defPure out = true
  | [], _, _, _, h => by cases h; rfl
  | r :: rs, js, _, hrows, h => by
    simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at hrows
    unfold projectRows at h
    cases hr : projectRow r js with
    | none => simp [hr] at h
    | some r' =>
      cases hrs : projectRows rs js with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp [hr, hrs] at h
        subst h
        simp [exprRowsStoreFreeParam, projectRow_storeFreeParam hrows.1 js r' hr,
          projectRows_storeFreeParam rs js rs' hrows.2 hrs]

private theorem hconcatRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (rows1 rows2 out : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure rows1 = true →
      exprRowsStoreFreeParam allowLocVals defPure rows2 = true →
      hconcatRows rows1 rows2 = some out →
      exprRowsStoreFreeParam allowLocVals defPure out = true
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | r1 :: rs1, r2 :: rs2, _, h1, h2, h => by
    simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at h1 h2
    unfold hconcatRows at h
    cases hrest : hconcatRows rs1 rs2 with
    | none => simp [hrest] at h
    | some rest =>
      simp [hrest] at h
      subst h
      simp only [exprRowsStoreFreeParam, Bool.and_eq_true]
      refine ⟨?_, hconcatRows_storeFreeParam rs1 rs2 rest h1.2 h2.2 hrest⟩
      rw [exprListStoreFreeParam_iff_forall]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact (exprListStoreFreeParam_iff_forall allowLocVals defPure r1).mp h1.1 x hx1
      · exact (exprListStoreFreeParam_iff_forall allowLocVals defPure r2).mp h2.1 x hx2

private theorem replaceColInRow_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (j : Nat) (v : Expr) (row out : List Expr),
      exprStoreFreeParam allowLocVals defPure v = true →
      exprListStoreFreeParam allowLocVals defPure row = true →
      replaceColInRow j v row = some out →
      exprListStoreFreeParam allowLocVals defPure out = true
  | 0, _, [], _, _, _, h => by cases h
  | _ + 1, _, [], _, _, _, h => by cases h
  | 0, _, _ :: _, _, hv, hrow, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at hrow
    cases h
    simp [exprListStoreFreeParam, hv, hrow.2]
  | j + 1, v, c :: cs, _, hv, hrow, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at hrow
    unfold replaceColInRow at h
    cases hrest : replaceColInRow j v cs with
    | none => simp [hrest] at h
    | some cs' =>
      simp [hrest] at h
      subst h
      simp [exprListStoreFreeParam, hrow.1, replaceColInRow_storeFreeParam j v cs cs' hv hrow.2 hrest]

private theorem replaceColInRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} (j : Nat) :
    ∀ (rows vRows out : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure rows = true →
      exprRowsStoreFreeParam allowLocVals defPure vRows = true →
      replaceColInRows j rows vRows = some out →
      exprRowsStoreFreeParam allowLocVals defPure out = true
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | r :: rs, vr :: vrs, _, hrows, hvrows, h => by
    cases vr with
    | nil => cases h
    | cons v vrRest =>
      cases vrRest with
      | cons _ _ => cases h
      | nil =>
        simp only [exprRowsStoreFreeParam, exprListStoreFreeParam, Bool.and_true, Bool.and_eq_true] at hrows hvrows
        unfold replaceColInRows at h
        cases hr : replaceColInRow j v r with
        | none => simp [hr] at h
        | some r' =>
          cases hrs : replaceColInRows j rs vrs with
          | none => simp [hr, hrs] at h
          | some rs' =>
            simp [hr, hrs] at h
            subst h
            simp [exprRowsStoreFreeParam, replaceColInRow_storeFreeParam j v r r' hvrows.1 hrows.1 hr,
              replaceColInRows_storeFreeParam j rs vrs rs' hrows.2 hvrows.2 hrs]

private theorem dropIdxList_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (j : Nat) (row : List Expr),
      exprListStoreFreeParam allowLocVals defPure row = true →
      exprListStoreFreeParam allowLocVals defPure (dropIdxList j row) = true
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => by simp only [exprListStoreFreeParam, Bool.and_eq_true] at h; exact h.2
  | j + 1, _ :: cs, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h
    simp [dropIdxList, exprListStoreFreeParam, h.1, dropIdxList_storeFreeParam j cs h.2]

private def ArgStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : Defs) (σ₀ : Store) (a₀ : Nat) (es : List Expr) : ArgStepResult → Prop
  | .allVals => ∀ σ : Store, stepArgList Δ D σ a₀ es = .allVals
  | .stepped σ₁ a₁ vs e₁ rest =>
    σ₁ = σ₀ ∧
    exprListStoreFreeParam allowLocVals defPure (vs ++ e₁ :: rest) = true ∧
    ∀ σ : Store, stepArgList Δ D σ a₀ es = .stepped σ a₁ vs e₁ rest
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : Store, stepArgList Δ D σ a₀ es = .errored σ a₁ err optV
  | .stuck => ∀ σ : Store, stepArgList Δ D σ a₀ es = .stuck

private def FieldStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : Defs) (σ₀ : Store) (a₀ : Nat) (fs : List (PString × Expr)) : FieldStepResult → Prop
  | .allVals => ∀ σ : Store, stepFieldList Δ D σ a₀ fs = .allVals
  | .stepped σ₁ a₁ vfs k e₁ rest =>
    σ₁ = σ₀ ∧
    exprFieldsStoreFreeParam allowLocVals defPure (vfs ++ (k, e₁) :: rest) = true ∧
    ∀ σ : Store, stepFieldList Δ D σ a₀ fs = .stepped σ a₁ vfs k e₁ rest
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : Store, stepFieldList Δ D σ a₀ fs = .errored σ a₁ err optV
  | .stuck => ∀ σ : Store, stepFieldList Δ D σ a₀ fs = .stuck

private def RowStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : Defs) (σ₀ : Store) (a₀ : Nat) (rows : List (List Expr)) : RowStepResult → Prop
  | .allVals => ∀ σ : Store, stepRowList Δ D σ a₀ rows = .allVals
  | .stepped σ₁ a₁ vrows vs e₁ restCells restRows =>
    σ₁ = σ₀ ∧
    exprRowsStoreFreeParam allowLocVals defPure (vrows ++ (vs ++ e₁ :: restCells) :: restRows) = true ∧
    ∀ σ : Store, stepRowList Δ D σ a₀ rows = .stepped σ a₁ vrows vs e₁ restCells restRows
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : Store, stepRowList Δ D σ a₀ rows = .errored σ a₁ err optV
  | .stuck => ∀ σ : Store, stepRowList Δ D σ a₀ rows = .stuck

private theorem exprListStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List Expr}
    (hx : exprListStoreFreeParam allowLocVals defPure xs = true)
    (hy : exprListStoreFreeParam allowLocVals defPure ys = true) :
    exprListStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [exprListStoreFreeParam_iff_forall] at hx hy ⊢
  intro e he
  rw [List.mem_append] at he
  exact he.elim (hx e) (hy e)

private theorem exprFieldsStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List (PString × Expr)}
    (hx : exprFieldsStoreFreeParam allowLocVals defPure xs = true)
    (hy : exprFieldsStoreFreeParam allowLocVals defPure ys = true) :
    exprFieldsStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [exprFieldsStoreFreeParam_iff_forall] at hx hy ⊢
  intro p hp
  rw [List.mem_append] at hp
  exact hp.elim (hx p) (hy p)

private theorem exprRowsStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List (List Expr)}
    (hx : exprRowsStoreFreeParam allowLocVals defPure xs = true)
    (hy : exprRowsStoreFreeParam allowLocVals defPure ys = true) :
    exprRowsStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [exprRowsStoreFreeParam_iff_forall] at hx hy ⊢
  intro r hr
  rw [List.mem_append] at hr
  exact hr.elim (hx r) (hy r)

set_option maxHeartbeats 800000 in
mutual
theorem exprStoreFreeParam_stepFn_pure
    (allowLocVals : Bool) (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    (σ₀ : Store) (a₀ : Nat) :
    ∀ (e : Expr),
      exprStoreFreeParam allowLocVals defPure e = true →
      match stepFn Δ D σ₀ a₀ e with
      | none => ∀ σ : Store, stepFn Δ D σ a₀ e = none
      | some (σ₁, a₁, out) =>
        σ₁ = σ₀ ∧
        (∀ e₁, out = .step e₁ → exprStoreFreeParam allowLocVals defPure e₁ = true) ∧
        (∀ σ : Store, stepFn Δ D σ a₀ e = some (σ, a₁, out))
  | .bvar _, _ | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _
  | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _ | .refVal _, _ | .arrVal _, _ =>
    fun _ => rfl
  | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => by cases h
  | .gvar i, h => by
    obtain ⟨d, hd, hbody⟩ := hDefs i h
    simp [stepFn, hd, exprStoreFreeGiven_implies_param allowLocVals defPure hbody]
  | .letrec sig bodies body, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    simp [stepFn, exprStoreFreeParam_substList allowLocVals defPure Δ (mkRecLams_storeFreeParam h.1) h.2]
  | .fold muTy x, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp [hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih
        rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step x' =>
          dsimp only
          exact ⟨by simp, fun _ heq => by cases heq; exact hout x' rfl, fun σ => by simp [hσ σ]⟩
        | err err optV =>
          dsimp only
          exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .unfold x, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | fold _ v =>
        by_cases hcond : isVal v = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨by simp, fun _ heq => by cases heq; exact h, fun _ => by simp⟩
        · simp only [hcond]
          exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih
        rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step x' =>
          dsimp only
          exact ⟨by simp, fun _ heq => by cases heq; exact hout x' rfl, fun σ => by simp [hσ σ]⟩
        | err _ _ =>
          dsimp only
          exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tyApp x argTy, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | tyLam body =>
        dsimp only
        refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
        cases heq
        unfold substTyExpr0
        rw [exprStoreFreeParam_substAllExpr]
        exact h
      | recLam sig bodies idx pArgs =>
        dsimp only
        cases sig[idx]? with
        | none => exact fun _ => by simp
        | some entry =>
          rcases entry with ⟨pbs, _, _⟩
          by_cases hcond : pArgs.length < pbs.length
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact h, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .keyApp x k, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | keyLam _ body =>
        dsimp only
        refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
        cases heq; unfold substKeyExpr0; rw [exprStoreFreeParam_substAllExpr]; exact h
      | recLam sig bodies idx pArgs =>
        dsimp only
        cases sig[idx]? with
        | none => exact fun _ => by simp
        | some entry =>
          rcases entry with ⟨pbs, _, _⟩
          by_cases hcond : pArgs.length < pbs.length
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact h, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowApp x sch, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | rowLam _ body =>
        dsimp only
        refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
        cases heq; unfold substRowExpr0; rw [exprStoreFreeParam_substAllExpr]; exact h
      | recLam sig bodies idx pArgs =>
        dsimp only
        cases sig[idx]? with
        | none => exact fun _ => by simp
        | some entry =>
          rcases entry with ⟨pbs, _, _⟩
          by_cases hcond : pArgs.length < pbs.length
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact h, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tuple optId es, h => by
    unfold stepFn
    have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ es h
    cases hs : stepArgList Δ D σ₀ a₀ es with
    | allVals =>
      rw [hs] at ih
      cases optId with
      | none => exact ⟨by simp, fun _ heq => by cases heq; exact h, fun σ => by simp [ih σ]⟩
      | some _ => exact fun σ => by simp [ih σ]
    | stepped σ₁ a₁ vs e' rest =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; exact hsf, fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .tupleGet x idx, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | tuple optId vs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValList vs = true
          · simp only [hcond, ↓reduceIte]
            cases hget : vs[idx]? with
            | none => dsimp only; exact fun _ => by simp
            | some v =>
              dsimp only
              refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
              cases heq
              exact (exprListStoreFreeParam_iff_forall allowLocVals defPure vs).mp h v (List.mem_of_getElem? hget)
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .record optId fs, h => by
    unfold stepFn
    have ih := exprFieldsStoreFreeParam_stepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ fs h
    cases hs : stepFieldList Δ D σ₀ a₀ fs with
    | allVals =>
      rw [hs] at ih
      cases optId with
      | none => exact ⟨by simp, fun _ heq => by cases heq; exact h, fun σ => by simp [ih σ]⟩
      | some _ => exact fun σ => by simp [ih σ]
    | stepped σ₁ a₁ vfs k e' rest =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; exact hsf, fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .recExtend base updates, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal base = true
    · simp only [hv, ↓reduceIte]
      have ih := exprFieldsStoreFreeParam_stepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ updates h.2
      cases hs : stepFieldList Δ D σ₀ a₀ updates with
      | allVals =>
        rw [hs] at ih
        cases base with
        | record optId vfs =>
          cases optId with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isValFields vfs = true
            · simp only [hcond, ↓reduceIte]
              exact ⟨by simp, fun _ heq => by cases heq; exact mergeRecExtend_storeFreeParam h.1 h.2,
                fun σ => by simp [ih σ]⟩
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ uvs k e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hsf],
          fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ base h.1
      cases hs : stepFn Δ D σ₀ a₀ base with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2],
            fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .instFields x insts, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | record optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some id =>
          by_cases hcond : isValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact applyInstFields_storeFreeParam Δ insts h, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .getField x k, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | record optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some id =>
          by_cases hcond : isValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            cases hlk : lookupFieldExpr vfs k with
            | none => dsimp only; exact fun _ => by simp
            | some fv =>
              have hfv := lookupFieldExpr_storeFreeParam h hlk
              cases fv <;> dsimp only
              case methVal selfTy fnBody =>
                refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                cases heq
                unfold bindMethodSelf
                dsimp only [exprStoreFreeParam] at h
                cases selfTy <;>
                  exact exprStoreFreeParam_substList allowLocVals defPure Δ
                    (by simp [exprListStoreFreeParam, exprStoreFreeParam, h]) hfv
              all_goals exact ⟨by simp, fun _ heq => by cases heq; exact hfv, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .getFieldDirect x k, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | record optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            cases hlk : lookupFieldExpr vfs k with
            | none => dsimp only; exact fun _ => by simp
            | some fv =>
              have hfv := lookupFieldExpr_storeFreeParam h hlk
              cases fv <;> dsimp only
              case methVal _ _ => exact fun _ => by simp
              all_goals exact ⟨by simp, fun _ heq => by cases heq; exact hfv, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowLit optId fs, h => by
    unfold stepFn
    have ih := exprFieldsStoreFreeParam_stepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ fs h
    cases hs : stepFieldList Δ D σ₀ a₀ fs with
    | allVals =>
      rw [hs] at ih
      cases optId with
      | none => exact ⟨by simp, fun _ heq => by cases heq; exact h, fun σ => by simp [ih σ]⟩
      | some _ => exact fun σ => by simp [ih σ]
    | stepped σ₁ a₁ vfs k e' rest =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; exact hsf, fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .rowLit1 col val, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isVal val = true
      · simp only [hvv, ↓reduceIte]
        cases col with
        | lit l =>
          cases l with
          | str s => exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, exprFieldsStoreFreeParam, h.2], fun _ => by simp⟩
          | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.2
        cases hs : stepFn Δ D σ₀ a₀ val with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.1
      cases hs : stepFn Δ D σ₀ a₀ col with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowGet row col, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                by_cases hcond : isValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  cases hlk : lookupFieldExpr vfs k with
                  | none => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | some fv =>
                    dsimp only
                    exact ⟨by simp, fun _ heq => by cases heq; exact lookupFieldExpr_storeFreeParam h.1 hlk, fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : stepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : stepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowHas row col, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                by_cases hcond : isValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : stepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : stepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowColCount row, h => by
    unfold stepFn
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h
      cases hs : stepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowColNameN row idx, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvi : isVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                by_cases hcond : isValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  cases hrc : evalRowColNameN vfs nv with
                  | ok _ => dsimp only; exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : stepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : stepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableLit optId cols hintTys rows, h => by
    unfold stepFn
    have ih := exprRowsStoreFreeParam_stepRowList_pure allowLocVals Δ hDefs σ₀ a₀ rows h
    cases hs : stepRowList Δ D σ₀ a₀ rows with
    | allVals =>
      rw [hs] at ih
      cases optId with
      | none => exact ⟨by simp, fun _ heq => by cases heq; exact h, fun σ => by simp [ih σ]⟩
      | some _ => exact fun σ => by simp [ih σ]
    | stepped σ₁ a₁ vrows vs e' restCells restRows =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; exact hsf, fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .tableEmpty1 col valTy, h => by
    unfold stepFn
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases col with
      | lit l =>
        cases l with
        | str _ => exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
        | _ => exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h
      cases hs : stepFn Δ D σ₀ a₀ col with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableEmptyFromRow row, h => by
    unfold stepFn
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h
      cases hs : stepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableLen tbl, h => by
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableColCount tbl, h => by
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableColNameN tbl idx, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl with
        | tableLit optId cols _ rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                by_cases hcond : isValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases htc : evalTableColNameN cols nv with
                  | ok _ => dsimp only; exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : stepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRowN tbl idx, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl with
        | tableLit optId cols _ rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                by_cases hcond : isValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalTableRowN cols rows nv with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outFs =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalTableRowN at hr
                    cases hchk : checkExactIndex nv rows.length with
                    | error err => simp [hchk] at hr
                    | ok i =>
                      simp only [hchk] at hr
                      cases hri : rows[i]? with
                      | none => simp [hri] at hr
                      | some r =>
                        simp [hri] at hr; subst hr
                        exact zip_fields_storeFreeParam cols r
                          ((exprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1 r (List.mem_of_getElem? hri))
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : stepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableCell tbl rowIdx col, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isVal col = true
        · simp only [hvc, ↓reduceIte]
          cases tbl with
          | tableLit optId cols _ rows =>
            cases optId with
            | none => exact fun _ => by simp
            | some _ =>
              cases rowIdx with
              | lit lr =>
                cases lr with
                | num nv =>
                  cases col with
                  | lit lc =>
                    cases lc with
                    | str k =>
                      by_cases hcond : isValRows rows = true
                      · simp only [hcond, ↓reduceIte]
                        cases hc : evalTableCell cols rows nv k with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok cell =>
                          dsimp only
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalTableCell at hc
                          cases hchk : checkExactIndex nv rows.length with
                          | error _ => simp [hchk] at hc
                          | ok i =>
                            simp only [hchk] at hc
                            cases hri : rows[i]? with
                            | none => cases hci : findColIdx cols k <;> simp [hri, hci] at hc
                            | some r =>
                              cases hci : findColIdx cols k with
                              | none => simp [hri, hci] at hc
                              | some j =>
                                simp only [hri, hci] at hc
                                cases hrj : r[j]? with
                                | none => simp [hrj] at hc
                                | some c =>
                                  simp [hrj] at hc; subst hc
                                  have hr := (exprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1.1 r (List.mem_of_getElem? hri)
                                  exact (exprListStoreFreeParam_iff_forall allowLocVals defPure r).mp hr _ (List.mem_of_getElem? hrj)
                      · simp only [hcond]
                        exact fun _ => by simp
                    | _ => exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
          cases hs : stepFn Δ D σ₀ a₀ col with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ rowIdx h.1.2
        cases hs : stepFn Δ D σ₀ a₀ rowIdx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableCellIndex tbl rowIdx colIdx, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isVal colIdx = true
        · simp only [hvc, ↓reduceIte]
          cases tbl with
          | tableLit optId cols _ rows =>
            cases optId with
            | none => exact fun _ => by simp
            | some _ =>
              cases rowIdx with
              | lit lr =>
                cases lr with
                | num rnv =>
                  cases colIdx with
                  | lit lc =>
                    cases lc with
                    | num cnv =>
                      by_cases hcond : isValRows rows = true
                      · simp only [hcond, ↓reduceIte]
                        cases hc : evalTableCellIndex cols rows rnv cnv with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok cell =>
                          dsimp only
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalTableCellIndex at hc
                          cases hchk1 : checkExactIndex rnv rows.length with
                          | error _ => simp [hchk1] at hc
                          | ok i =>
                            simp only [hchk1] at hc
                            cases hchk2 : checkExactIndex cnv cols.length with
                            | error _ => simp [hchk2] at hc
                            | ok j =>
                              simp only [hchk2] at hc
                              cases hri : rows[i]? with
                              | none => simp [hri] at hc
                              | some r =>
                                simp only [hri] at hc
                                cases hrj : r[j]? with
                                | none => simp [hrj] at hc
                                | some c =>
                                  simp [hrj] at hc; subst hc
                                  have hr := (exprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1.1 r (List.mem_of_getElem? hri)
                                  exact (exprListStoreFreeParam_iff_forall allowLocVals defPure r).mp hr _ (List.mem_of_getElem? hrj)
                      · simp only [hcond]
                        exact fun _ => by simp
                    | _ => exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ colIdx h.2
          cases hs : stepFn Δ D σ₀ a₀ colIdx with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ rowIdx h.1.2
        cases hs : stepFn Δ D σ₀ a₀ rowIdx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRow tbl args, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
      cases hs : stepArgList Δ D σ₀ a₀ args with
      | allVals =>
        rw [hs] at ih
        cases tbl with
        | tableLit optId cols _ rows =>
          cases optId with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isValRows rows = true
            · simp only [hcond, ↓reduceIte]
              cases hr : evalTableRow cols args with
              | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [ih σ]⟩
              | ok outFs =>
                dsimp only
                refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                cases heq
                unfold evalTableRow at hr
                split at hr
                · cases hr; exact zip_fields_storeFreeParam cols args h.2
                · cases hr
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableEmpty tbl, h => by
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableAddRow tbl row, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isVal row = true
      · simp only [hvr, ↓reduceIte]
        cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases row with
            | rowLit optId2 vfs =>
              cases optId2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isValRows rows && isValFields vfs) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalTableAddRow cols rows vfs with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalTableAddRow at hr
                    split at hr
                    · cases hr
                      refine exprRowsStoreFreeParam_append h.1 ?_
                      simp only [exprRowsStoreFreeParam, Bool.and_true]
                      rw [exprListStoreFreeParam_iff_forall]
                      intro x hx
                      rw [List.mem_map] at hx
                      rcases hx with ⟨p, hp, rfl⟩
                      exact (exprFieldsStoreFreeParam_iff_forall allowLocVals defPure vfs).mp h.2 p hp
                    · cases hr
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.2
        cases hs : stepFn Δ D σ₀ a₀ row with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableStack t1 t2, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv1 : isVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 with
        | tableLit opt1 cols1 hint1 rows1 =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases t2 with
            | tableLit opt2 cols2 _ rows2 =>
              cases opt2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isValRows rows1 && isValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalTableStack cols1 rows1 cols2 rows2 with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalTableStack at hr
                    cases hne : (cols1.length != cols2.length)
                    · simp only [hne] at hr
                      cases hci : evalTableColIdxs cols2 cols1 with
                      | none => simp [hci] at hr
                      | some perm =>
                        simp only [hci] at hr
                        cases hpr : projectRows rows2 perm with
                        | none => simp [hpr] at hr
                        | some rows2' =>
                          simp [hpr] at hr; subst hr
                          exact exprRowsStoreFreeParam_append h.1 (projectRows_storeFreeParam rows2 perm rows2' h.2 hpr)
                    · simp [hne] at hr
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ t2 h.2
        cases hs : stepFn Δ D σ₀ a₀ t2 with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ t1 h.1
      cases hs : stepFn Δ D σ₀ a₀ t1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableHConcat t1 t2, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv1 : isVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 with
        | tableLit opt1 cols1 hint1 rows1 =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases t2 with
            | tableLit opt2 cols2 hint2 rows2 =>
              cases opt2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isValRows rows1 && isValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalTableHConcat cols1 rows1 cols2 rows2 with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalTableHConcat at hr
                    split at hr
                    · cases hr
                    · cases hhc : hconcatRows rows1 rows2 with
                      | none => simp [hhc] at hr
                      | some rs =>
                        simp [hhc] at hr; subst hr
                        exact hconcatRows_storeFreeParam rows1 rows2 rs h.1 h.2 hhc
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ t2 h.2
        cases hs : stepFn Δ D σ₀ a₀ t2 with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ t1 h.1
      cases hs : stepFn Δ D σ₀ a₀ t1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableReplaceCol tbl col valsTbl, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        by_cases hvv : isVal valsTbl = true
        · simp only [hvv, ↓reduceIte]
          cases tbl with
          | tableLit opt1 cols hintTys rows =>
            cases opt1 with
            | none => exact fun _ => by simp
            | some _ =>
              cases col with
              | lit lc =>
                cases lc with
                | str k =>
                  cases valsTbl with
                  | tableLit opt2 vCols vHints vRows =>
                    cases opt2 with
                    | none => exact fun _ => by simp
                    | some _ =>
                      by_cases hcond : (isValRows rows && isValRows vRows) = true
                      · simp only [hcond, ↓reduceIte]
                        cases hr : evalTableReplaceCol cols hintTys rows k vCols vHints vRows with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok pair =>
                          dsimp only
                          rcases pair with ⟨outHints, outRows⟩
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalTableReplaceCol at hr
                          cases hci : findColIdx cols k with
                          | none => simp [hci] at hr
                          | some j =>
                            simp only [hci] at hr
                            split at hr
                            · cases hr
                            · cases hrc : replaceColInRows j rows vRows with
                              | none => simp [hrc] at hr
                              | some rs' =>
                                simp [hrc] at hr; obtain ⟨_, rfl⟩ := hr
                                exact replaceColInRows_storeFreeParam j rows vRows rs' h.1.1 h.2 hrc
                      · simp only [hcond]
                        exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
          have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ valsTbl h.2
          cases hs : stepFn Δ D σ₀ a₀ valsTbl with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.1.2
        cases hs : stepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableDrop tbl col, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt1 cols hintTys rows =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases col with
            | lit lc =>
              cases lc with
              | str k =>
                by_cases hcond : isValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalTableDrop cols hintTys rows k with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok triple =>
                    dsimp only
                    rcases triple with ⟨outCols, outHints, outRows⟩
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalTableDrop at hr
                    cases hci : findColIdx cols k with
                    | none => simp [hci] at hr
                    | some j =>
                      simp [hci] at hr; obtain ⟨_, _, rfl⟩ := hr
                      dsimp only [exprStoreFreeParam]
                      rw [exprRowsStoreFreeParam_iff_forall]
                      intro r' hr'
                      rw [List.mem_map] at hr'
                      rcases hr' with ⟨r, hrMem, rfl⟩
                      exact dropIdxList_storeFreeParam j r
                        ((exprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1 r hrMem)
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : stepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRename tbl oldCol newCol, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvo : isVal oldCol = true
      · simp only [hvo, ↓reduceIte]
        by_cases hvn : isVal newCol = true
        · simp only [hvn, ↓reduceIte]
          cases tbl with
          | tableLit opt1 cols hintTys rows =>
            cases opt1 with
            | none => exact fun _ => by simp
            | some _ =>
              cases oldCol with
              | lit lo =>
                cases lo with
                | str kOld =>
                  cases newCol with
                  | lit ln =>
                    cases ln with
                    | str kNew =>
                      by_cases hcond : isValRows rows = true
                      · simp only [hcond, ↓reduceIte]
                        cases htr : evalTableRename cols kOld kNew with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok _ => dsimp only; exact ⟨by simp, fun _ heq => by cases heq; exact h.1.1, fun _ => by simp⟩
                      · simp only [hcond]
                        exact fun _ => by simp
                    | _ => exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
          have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ newCol h.2
          cases hs : stepFn Δ D σ₀ a₀ newCol with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ oldCol h.1.2
        cases hs : stepFn Δ D σ₀ a₀ oldCol with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableSelect tbl colsExprs, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvt : isVal tbl = true
    · simp only [hvt, ↓reduceIte]
      have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ colsExprs h.2
      cases hs : stepArgList Δ D σ₀ a₀ colsExprs with
      | allVals =>
        rw [hs] at ih
        cases tbl with
        | tableLit opt1 cols hintTys rows =>
          cases opt1 with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isValRows rows = true
            · simp only [hcond, ↓reduceIte]
              cases hr : evalTableSelect cols hintTys rows colsExprs with
              | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [ih σ]⟩
              | ok triple =>
                dsimp only
                rcases triple with ⟨outCols, outHints, outRows⟩
                refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                cases heq
                unfold evalTableSelect at hr
                cases hstr : extractStrList colsExprs with
                | none => simp [hstr] at hr
                | some cs =>
                  simp only [hstr] at hr
                  split at hr
                  · cases hr
                  · cases hci : evalTableColIdxs cols cs with
                    | none => simp [hci] at hr
                    | some idxs =>
                      simp only [hci] at hr
                      cases hpr : projectRows rows idxs with
                      | none => simp [hpr] at hr
                      | some rs' =>
                        simp [hpr] at hr; obtain ⟨_, _, rfl⟩ := hr
                        exact projectRows_storeFreeParam rows idxs rs' h.1 hpr
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : stepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .adtCtor adtId varIdx tyArgs optId args, h => by
    unfold stepFn
    have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h
    cases hs : stepArgList Δ D σ₀ a₀ args with
    | allVals =>
      rw [hs] at ih
      cases optId with
      | none => exact ⟨by simp, fun _ heq => by cases heq; exact h, fun σ => by simp [ih σ]⟩
      | some _ => exact fun σ => by simp [ih σ]
    | stepped σ₁ a₁ vs e' rest =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; exact hsf, fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .cases_ adtId tyArgs retTy scrut branches elseBr, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvs : isVal scrut = true
    · simp only [hvs, ↓reduceIte]
      cases scrut with
      | adtCtor _ varIdx _ optId vs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isValList vs = true
          · simp only [hcond, ↓reduceIte]
            cases hfb : findCasesBranch branches varIdx with
            | some body =>
              dsimp only
              refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
              cases heq
              exact exprStoreFreeParam_substList allowLocVals defPure Δ h.1.1 (findCasesBranch_storeFreeParam h.1.2 hfb)
            | none =>
              dsimp only
              cases elseBr with
              | none => exact fun _ => by simp
              | some elseE =>
                exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ scrut h.1.1
      cases hs : stepFn Δ D σ₀ a₀ scrut with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .isAdt adtId x, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp [hv, exprStoreFreeParam]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .isVariant adtId varIdx x, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp [hv, exprStoreFreeParam]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .asTag tag s elseE, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal s = true
    · simp only [hv, ↓reduceIte]
      cases hext : extractGroundVal tag s with
      | some w =>
        exact ⟨by simp, fun _ heq => by cases heq; exact extractGroundVal_storeFreeParam h.1 hext, fun _ => by simp⟩
      | none =>
        exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ s h.1
      cases hs : stepFn Δ D σ₀ a₀ s with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .app fn args, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvf : isVal fn = true
    · simp only [hvf, ↓reduceIte]
      have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
      cases hs : stepArgList Δ D σ₀ a₀ args with
      | allVals =>
        rw [hs] at ih
        cases fn with
        | lam ps body =>
          by_cases hcond : (args.length == ps.length) = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact exprStoreFreeParam_substList allowLocVals defPure Δ h.2 h.1,
              fun σ => by simp [ih σ]⟩
          · simp only [hcond]
            exact fun σ => by simp [ih σ]
        | recLam sig bodies idx pArgs =>
          by_cases hcond1 : (sig.length == bodies.length) = true
          · simp only [hcond1, ↓reduceIte]
            cases hsig : sig[idx]? with
            | none => dsimp only; exact fun σ => by simp [ih σ]
            | some entry =>
              rcases entry with ⟨pbs, ps, _⟩
              cases hbod : bodies[idx]? with
              | none => dsimp only; exact fun σ => by simp [ih σ]
              | some fbody =>
                dsimp only
                by_cases hcond2 : (pArgs.length == pbs.length && args.length == ps.length) = true
                · simp only [hcond2, ↓reduceIte]
                  refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                  cases heq
                  have hfbody := (exprListStoreFreeParam_iff_forall allowLocVals defPure bodies).mp h.1 fbody (List.mem_of_getElem? hbod)
                  refine exprStoreFreeParam_substList allowLocVals defPure Δ
                    (exprListStoreFreeParam_append h.2 (mkRecLams_storeFreeParam h.1)) ?_
                  rw [exprStoreFreeParam_applyPolyArgsExpr]
                  exact hfbody
                · simp only [hcond2]
                  exact fun σ => by simp [ih σ]
          · simp only [hcond1]
            exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ fn h.1
      cases hs : stepFn Δ D σ₀ a₀ fn with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .primApp p args, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold stepFn
    have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
    cases hs : stepArgList Δ D σ₀ a₀ args with
    | allVals =>
      rw [hs] at ih
      cases hds : δ_step Δ σ₀ p args with
      | none =>
        exact fun σ => by
          have hdsσ : δ_step Δ σ p args = none := by rw [delta_step_indep Δ Δ σ σ₀ p args h.1]; exact hds
          simp [ih σ, hdsσ]
      | some res =>
        cases res with
        | ok v' =>
          obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hds
          dsimp only
          refine ⟨by simp, fun _ heq => by cases heq; rfl, fun σ => ?_⟩
          have hdsσ : δ_step Δ σ p args = some (.ok (.lit l)) := by
            rw [delta_step_indep Δ Δ σ σ₀ p args h.1]; exact hds
          simp [ih σ, hdsσ]
        | error err =>
          dsimp only
          refine ⟨by simp, (fun _ heq => nomatch heq), fun σ => ?_⟩
          have hdsσ : δ_step Δ σ p args = some (.error err) := by
            rw [delta_step_indep Δ Δ σ σ₀ p args h.1]; exact hds
          simp [ih σ, hdsσ]
    | stepped σ₁ a₁ vs e' rest =>
      rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .let_ ty val body, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal val = true
    · simp only [hv, ↓reduceIte]
      refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
      cases heq
      exact exprStoreFreeParam_substList allowLocVals defPure Δ (by simp [exprListStoreFreeParam, h.1]) h.2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.1
      cases hs : stepFn Δ D σ₀ a₀ val with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .if_ cond tBr eBr, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal cond = true
    · simp only [hv, ↓reduceIte]
      cases cond with
      | lit l =>
        cases l with
        | bool b =>
          cases b
          · exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
          · exact ⟨by simp, fun _ heq => by cases heq; exact h.1.2, fun _ => by simp⟩
        | _ => exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ cond h.1.1
      cases hs : stepFn Δ D σ₀ a₀ cond with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .seq e1 e2, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal e1 = true
    · simp only [hv, ↓reduceIte]
      exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ e1 h.1
      cases hs : stepFn Δ D σ₀ a₀ e1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .sub x T, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      exact ⟨by simp, fun _ heq => by cases heq; exact h, fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .raise x, h => by
    unfold stepFn
    by_cases hv : isVal x = true
    · simp only [hv, ↓reduceIte]
      exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : stepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [exprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .refineCast ty lbl val cond, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hv : isVal val = true
    · simp only [hv, ↓reduceIte]
      refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
      cases heq
      simp only [exprStoreFreeParam, Bool.and_eq_true]
      exact ⟨h.1, exprStoreFreeParam_substList allowLocVals defPure Δ (by simp [exprListStoreFreeParam, h.1]) h.2⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.1
      cases hs : stepFn Δ D σ₀ a₀ val with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .refineCheck ty lbl v cond, h => by
    simp only [exprStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFn
    by_cases hvv : isVal v = true
    · simp only [hvv, ↓reduceIte]
      by_cases hvc : isVal cond = true
      · simp only [hvc, ↓reduceIte]
        cases cond with
        | lit l =>
          cases l with
          | bool b =>
            cases b
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
            · exact ⟨by simp, fun _ heq => by cases heq; exact h.1, fun _ => by simp⟩
          | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ cond h.2
        cases hs : stepFn Δ D σ₀ a₀ cond with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [exprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
      exact fun _ => by simp

theorem exprListStoreFreeParam_stepArgList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    (σ₀ : Store) (a₀ : Nat) :
    ∀ (es : List Expr),
      exprListStoreFreeParam allowLocVals defPure es = true →
      ArgStepPureSpec allowLocVals defPure Δ D σ₀ a₀ es (stepArgList Δ D σ₀ a₀ es)
  | [], _ => fun _ => rfl
  | e :: rest, h => by
    simp only [exprListStoreFreeParam, Bool.and_eq_true] at h
    unfold stepArgList
    by_cases hv : isVal e = true
    · simp only [hv, ↓reduceIte]
      have ih := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ rest h.2
      cases hs : stepArgList Δ D σ₀ a₀ rest with
      | allVals => rw [hs] at ih; intro σ; simp [stepArgList, hv, ih σ]
      | stepped σ₁ a₁ vs e' rest' =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [exprListStoreFreeParam, h.1, hsf], fun σ => by simp [stepArgList, hv, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [stepArgList, hv, hσ σ]⟩
      | stuck =>
        rw [hs] at ih; intro σ; simp [stepArgList, hv, ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ e h.1
      cases hs : stepFn Δ D σ₀ a₀ e with
      | none => rw [hs] at ih; intro σ; simp [stepArgList, hv, ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step e' =>
          exact ⟨by simp, by simp [exprListStoreFreeParam, hout e' rfl, h.2],
            fun σ => by simp [stepArgList, hv, hσ σ]⟩
        | err err optV =>
          exact ⟨by simp, fun σ => by simp [stepArgList, hv, hσ σ]⟩

theorem exprFieldsStoreFreeParam_stepFieldList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    (σ₀ : Store) (a₀ : Nat) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLocVals defPure fs = true →
      FieldStepPureSpec allowLocVals defPure Δ D σ₀ a₀ fs (stepFieldList Δ D σ₀ a₀ fs)
  | [], _ => fun _ => rfl
  | (k, e) :: rest, h => by
    simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at h
    unfold stepFieldList
    by_cases hv : isVal e = true
    · simp only [hv, ↓reduceIte]
      have ih := exprFieldsStoreFreeParam_stepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ rest h.2
      cases hs : stepFieldList Δ D σ₀ a₀ rest with
      | allVals => rw [hs] at ih; intro σ; simp [stepFieldList, hv, ih σ]
      | stepped σ₁ a₁ vfs fk e' rest' =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [exprFieldsStoreFreeParam, h.1, hsf], fun σ => by simp [stepFieldList, hv, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [stepFieldList, hv, hσ σ]⟩
      | stuck =>
        rw [hs] at ih; intro σ; simp [stepFieldList, hv, ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := exprStoreFreeParam_stepFn_pure allowLocVals Δ hDefs σ₀ a₀ e h.1
      cases hs : stepFn Δ D σ₀ a₀ e with
      | none => rw [hs] at ih; intro σ; simp [stepFieldList, hv, ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step e' =>
          exact ⟨by simp, by simp [exprFieldsStoreFreeParam, hout e' rfl, h.2],
            fun σ => by simp [stepFieldList, hv, hσ σ]⟩
        | err err optV =>
          exact ⟨by simp, fun σ => by simp [stepFieldList, hv, hσ σ]⟩

theorem exprRowsStoreFreeParam_stepRowList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    (σ₀ : Store) (a₀ : Nat) :
    ∀ (rows : List (List Expr)),
      exprRowsStoreFreeParam allowLocVals defPure rows = true →
      RowStepPureSpec allowLocVals defPure Δ D σ₀ a₀ rows (stepRowList Δ D σ₀ a₀ rows)
  | [], _ => fun _ => rfl
  | r :: rs, h => by
    simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at h
    unfold stepRowList
    have ihr := exprListStoreFreeParam_stepArgList_pure allowLocVals Δ hDefs σ₀ a₀ r h.1
    cases hsr : stepArgList Δ D σ₀ a₀ r with
    | allVals =>
      rw [hsr] at ihr
      have ihs := exprRowsStoreFreeParam_stepRowList_pure allowLocVals Δ hDefs σ₀ a₀ rs h.2
      cases hss : stepRowList Δ D σ₀ a₀ rs with
      | allVals => rw [hss] at ihs; intro σ; simp [stepRowList, ihr σ, ihs σ]
      | stepped σ₁ a₁ vrows vs e' restCells restRows =>
        rw [hss] at ihs; rcases ihs with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [exprRowsStoreFreeParam, h.1, hsf],
          fun σ => by simp [stepRowList, ihr σ, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hss] at ihs; rcases ihs with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [stepRowList, ihr σ, hσ σ]⟩
      | stuck =>
        rw [hss] at ihs; intro σ; simp [stepRowList, ihr σ, ihs σ]
    | stepped σ₁ a₁ vs e' restCells =>
      rw [hsr] at ihr; rcases ihr with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, by simp [exprRowsStoreFreeParam, hsf, h.2],
        fun σ => by simp [stepRowList, hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hsr] at ihr; rcases ihr with ⟨rfl, hσ⟩
      exact ⟨by simp, fun σ => by simp [stepRowList, hσ σ]⟩
    | stuck =>
      rw [hsr] at ihr; intro σ; simp [stepRowList, ihr σ]
end

theorem exprStoreFreeGiven_stepFn_pure
    {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    {σ₀ σ₁ : Store} {a₀ a₁ : Nat} {e : Expr} {out : StepOutcome}
    (he : exprStoreFreeGiven defPure e = true)
    (hstep : stepFn Δ D σ₀ a₀ e = some (σ₁, a₁, out)) :
    σ₁ = σ₀ ∧
    (∀ e₁, out = .step e₁ → exprStoreFreeGiven defPure e₁ = true) ∧
    (∀ σ : Store, stepFn Δ D σ a₀ e = some (σ, a₁, out)) := by
  have he' : exprStoreFreeParam false defPure e = true := by
    rw [exprStoreFreeParam_false_eq]; exact he
  have hp := exprStoreFreeParam_stepFn_pure false Δ hDefs σ₀ a₀ e he'
  rw [hstep] at hp
  rcases hp with ⟨hσ, hout, hall⟩
  refine ⟨hσ, fun e₁ he₁ => ?_, hall⟩
  rw [← exprStoreFreeParam_false_eq]
  exact hout e₁ he₁

theorem rtStoreFree_stepFn_pure
    {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    {σ₀ σ₁ : Store} {a₀ a₁ : Nat} {e : Expr} {out : StepOutcome}
    (he : rtStoreFree defPure e = true)
    (hstep : stepFn Δ D σ₀ a₀ e = some (σ₁, a₁, out)) :
    σ₁ = σ₀ ∧
    (∀ e₁, out = .step e₁ → rtStoreFree defPure e₁ = true) ∧
    (∀ σ : Store, stepFn Δ D σ a₀ e = some (σ, a₁, out)) := by
  have hp := exprStoreFreeParam_stepFn_pure true Δ hDefs σ₀ a₀ e he
  rw [hstep] at hp
  exact hp

theorem stepFnStar_to_pureRed_of_rtStoreFree
    {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    {σ₀ σ₁ : Store} {a₀ a₁ : Nat} {e v : Expr}
    (he : rtStoreFree defPure e = true)
    (hstar : StepFnStar Δ D σ₀ a₀ e σ₁ a₁ v) :
    σ₁ = σ₀ ∧ PureRed Δ D a₀ e a₁ v := by
  induction hstar with
  | refl s alloc e0 =>
    exact ⟨by simp, .refl alloc e0⟩
  | head hnv hstep _ ih =>
    obtain ⟨rfl, hout, hall⟩ := rtStoreFree_stepFn_pure hDefs he hstep
    obtain ⟨rfl, hred⟩ := ih (hout _ rfl)
    exact ⟨by simp, .head hnv hall hred⟩

theorem stepFnStar_to_pureRed_of_storeFree
    {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsStoreFreeOn D defPure)
    {σ₀ σ₁ : Store} {a₀ a₁ : Nat} {e v : Expr}
    (he : exprStoreFreeGiven defPure e = true)
    (hstar : StepFnStar Δ D σ₀ a₀ e σ₁ a₁ v) :
    σ₁ = σ₀ ∧ PureRed Δ D a₀ e a₁ v :=
  stepFnStar_to_pureRed_of_rtStoreFree hDefs (exprStoreFreeGiven_implies_param true defPure he) hstar

end StaticPyretVerify
