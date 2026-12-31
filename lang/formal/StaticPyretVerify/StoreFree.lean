import StaticPyretVerify.VerifyVC

namespace StaticPyretVerify

open StaticPyret

def DynDefsStoreFreeOn (D : DynDefs) (defPure : Nat → Bool) : Prop :=
  ∀ idx, defPure idx = true → ∃ body, D[idx]? = some body ∧ dynExprStoreFreeGiven defPure body = true

def AnyDynStoreFreeDef (D : DynDefs) (idx : Nat) : Prop :=
  ∃ defPure : Nat → Bool, DynDefsStoreFreeOn D defPure ∧ defPure idx = true

theorem isValidDynStoreFreeMask_sound {allDefs : DynDefs} {mask : Array Bool}
    (h : isValidDynStoreFreeMask allDefs mask = true) :
    DynDefsStoreFreeOn allDefs (fun j => mask.getD j false) := by
  unfold isValidDynStoreFreeMask at h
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
  | some body =>
    rw [hd] at hRow
    exact ⟨body, rfl, hRow⟩

theorem dynStoreFreeDefPred_sound (allDefs : DynDefs) :
    DynDefsStoreFreeOn allDefs (dynStoreFreeDefPred allDefs) := by
  unfold dynStoreFreeDefPred
  dsimp only
  split
  · rename_i hValid
    exact isValidDynStoreFreeMask_sound hValid
  · intro _ hFalse
    cases hFalse

theorem dynStoreFreeDefPred_implies_anyDynStoreFreeDef {D : DynDefs} {idx : Nat}
    (h : dynStoreFreeDefPred D idx = true) :
    AnyDynStoreFreeDef D idx :=
  ⟨dynStoreFreeDefPred D, dynStoreFreeDefPred_sound D, h⟩

theorem storeFreeDefPred_sound (allDefs : List DefEntry) :
    DynDefsStoreFreeOn (eraseDefs allDefs) (storeFreeDefPred allDefs) :=
  dynStoreFreeDefPred_sound (eraseDefs allDefs)

theorem delta_step_indep (Δ₁ Δ₂ : Adts) (σ₁ σ₂ : DynStore) (p : Prim) (args : List DynExpr)
    (hp : isEffectfulPrim p = false) :
    δ_step Δ₁ σ₁ p args = δ_step Δ₂ σ₂ p args := by
  cases p <;> first | contradiction | rfl

private theorem wrapNum_ok_is_lit {r : Except DynErr NumVal} {v' : DynExpr}
    (h : wrapNum r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok nv => cases h; exact ⟨.num nv, rfl⟩

private theorem wrapStr_ok_is_lit {r : Except DynErr PString} {v' : DynExpr}
    (h : wrapStr r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok s => cases h; exact ⟨.str s, rfl⟩

private theorem wrapBool_ok_is_lit {r : Except DynErr Bool} {v' : DynExpr}
    (h : wrapBool r = .ok v') : ∃ l : Lit, v' = .lit l := by
  cases r with
  | error _ => cases h
  | ok b => cases h; exact ⟨.bool b, rfl⟩

private theorem unaryNumNum_ok_is_lit {f : NumVal → Except DynErr NumVal} {args : List DynExpr} {v' : DynExpr}
    (h : unaryNumNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem binNumNum_ok_is_lit {f : NumVal → NumVal → Except DynErr NumVal} {args : List DynExpr} {v' : DynExpr}
    (h : binNumNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem unaryNumBool_ok_is_lit {f : NumVal → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : unaryNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem binNumBool_ok_is_lit {f : NumVal → NumVal → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : binNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem triNumBool_ok_is_lit {f : NumVal → NumVal → NumVal → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : triNumBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold triNumBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem unaryNumStr_ok_is_lit {f : NumVal → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : unaryNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem binNumStr_ok_is_lit {f : NumVal → NumVal → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : binNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryStrStr_ok_is_lit {f : PString → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : unaryStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem binStrStr_ok_is_lit {f : PString → PString → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : binStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem triStrStr_ok_is_lit {f : PString → PString → PString → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : triStrStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold triStrStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryStrNum_ok_is_lit {f : PString → Except DynErr NumVal} {args : List DynExpr} {v' : DynExpr}
    (h : unaryStrNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem binStrNum_ok_is_lit {f : PString → PString → Except DynErr NumVal} {args : List DynExpr} {v' : DynExpr}
    (h : binStrNum f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrNum at h; split at h <;> first | cases h | exact wrapNum_ok_is_lit (Option.some.inj h)

private theorem unaryStrBool_ok_is_lit {f : PString → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : unaryStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryStrBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem binStrBool_ok_is_lit {f : PString → PString → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : binStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binStrBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem strNumStr_ok_is_lit {f : PString → NumVal → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : strNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem strNumNumStr_ok_is_lit {f : PString → NumVal → NumVal → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : strNumNumStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strNumNumStr at h; split at h <;> first | cases h | exact wrapStr_ok_is_lit (Option.some.inj h)

private theorem unaryBoolBool_ok_is_lit {f : Bool → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : unaryBoolBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryBoolBool at h; split at h <;> first | cases h | exact wrapBool_ok_is_lit (Option.some.inj h)

private theorem unaryTopStr_ok_is_lit {f : DynExpr → Except DynErr PString} {args : List DynExpr} {v' : DynExpr}
    (h : unaryTopStr f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopStr at h
  split at h
  · split at h
    · exact wrapStr_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem unaryTopBool_ok_is_lit {f : DynExpr → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : unaryTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem unaryTopNothing_ok_is_lit {args : List DynExpr} {v' : DynExpr}
    (h : unaryTopNothing args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unaryTopNothing at h
  split at h
  · split at h
    · cases h; exact ⟨.nothing, rfl⟩
    · cases h
  · cases h

private theorem strTopNothing_ok_is_lit {args : List DynExpr} {v' : DynExpr}
    (h : strTopNothing args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold strTopNothing at h
  split at h
  · split at h
    · cases h; exact ⟨.nothing, rfl⟩
    · cases h
  · cases h

private theorem binTopBool_ok_is_lit {f : DynExpr → DynExpr → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : binTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold binTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem numTopTopBool_ok_is_lit {f : NumVal → DynExpr → DynExpr → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : numTopTopBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold numTopTopBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem recStrBool_ok_is_lit {f : List (PString × DynExpr) → PString → Except DynErr Bool} {args : List DynExpr} {v' : DynExpr}
    (h : recStrBool f args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold recStrBool at h
  split at h
  · split at h
    · exact wrapBool_ok_is_lit (Option.some.inj h)
    · cases h
  · cases h

private theorem hostPrimStep_ok_is_lit {arity : Nat} {args : List DynExpr} {v' : DynExpr}
    (h : hostPrimStep arity args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold hostPrimStep at h; split at h <;> cases h

private theorem raiseFieldNotFoundStep_ok_is_lit {args : List DynExpr} {v' : DynExpr}
    (h : raiseFieldNotFoundStep args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold raiseFieldNotFoundStep at h; split at h <;> cases h

private theorem raiseEqualityFailureStep_ok_is_lit {args : List DynExpr} {v' : DynExpr}
    (h : raiseEqualityFailureStep args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold raiseEqualityFailureStep at h; split at h <;> cases h

private theorem unmodeledHostPrimStep_ok_is_lit {arity : Nat} {args : List DynExpr} {v' : DynExpr}
    (h : unmodeledHostPrimStep arity args = some (.ok v')) : ∃ l : Lit, v' = .lit l := by
  unfold unmodeledHostPrimStep at h; split at h <;> cases h

theorem delta_step_ok_is_lit {Δ : Adts} {σ : DynStore} {p : Prim} {args : List DynExpr} {v' : DynExpr}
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

def isDynEqStructCtor : DynExpr → Bool
  | .lit _ | .tuple _ _ | .record _ _ | .adtCtor _ _ _ _
  | .rowLit _ _ | .tableLit _ _ _ | .refVal _ | .arrVal _ => true
  | _ => false

structure PurePrimRel (fAdt : Nat → Nat) (R : DynExpr → DynExpr → Prop) : Prop where
  fAdt_inj : ∀ a b, fAdt a = fAdt b → a = b
  isDynVal_eq : ∀ {e1 e2}, R e1 e2 → isDynVal e1 = isDynVal e2
  isDynFuncVal_eq : ∀ {e1 e2}, R e1 e2 → isDynFuncVal e1 = isDynFuncVal e2
  isDynMethVal_eq : ∀ {e1 e2}, R e1 e2 → isDynMethVal e1 = isDynMethVal e2
  valDepth_eq : ∀ {e1 e2}, R e1 e2 → valDepth e1 = valDepth e2
  eqStruct_eq : ∀ {e1 e2}, R e1 e2 → isDynEqStructCtor e1 = isDynEqStructCtor e2
  lit_inv : ∀ {e1 l}, R e1 (.lit l) → e1 = .lit l
  refVal_inv : ∀ {e1 loc2}, R e1 (.refVal loc2) → ∃ loc1, e1 = .refVal loc1
  arrVal_inv : ∀ {e1 loc2}, R e1 (.arrVal loc2) → ∃ loc1, e1 = .arrVal loc1
  tuple_inv : ∀ {e1 id2 es2}, R e1 (.tuple id2 es2) →
    ∃ id1 es1, e1 = .tuple id1 es1 ∧ id1.isSome = id2.isSome ∧ List.Forall₂ R es1 es2
  record_inv : ∀ {e1 id2 fs2}, R e1 (.record id2 fs2) →
    ∃ id1 fs1, e1 = .record id1 fs1 ∧ id1.isSome = id2.isSome ∧
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2
  rowLit_inv : ∀ {e1 id2 fs2}, R e1 (.rowLit id2 fs2) →
    ∃ id1 fs1, e1 = .rowLit id1 fs1 ∧ id1.isSome = id2.isSome ∧
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2
  tableLit_inv : ∀ {e1 id2 cols rows2}, R e1 (.tableLit id2 cols rows2) →
    ∃ id1 rows1, e1 = .tableLit id1 cols rows1 ∧ id1.isSome = id2.isSome ∧
      List.Forall₂ (List.Forall₂ R) rows1 rows2
  adtCtor_inv : ∀ {e1 a2 c id2 args2}, R e1 (.adtCtor a2 c id2 args2) →
    ∃ id1 args1, e1 = .adtCtor (fAdt a2) c id1 args1 ∧ id1.isSome = id2.isSome ∧
      List.Forall₂ R args1 args2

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

private theorem any_field_key_eq_of_forall2 {R : DynExpr → DynExpr → Prop} (k : PString) :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2) fs1 fs2 →
      fs1.any (fun (fk, _) => fk == k) = fs2.any (fun (fk, _) => fk == k)
  | [], [], .nil => rfl
  | (k1, _) :: _, (k2, _) :: _, .cons ⟨hk, _⟩ hrest => by
    dsimp at hk; subst hk
    simp [any_field_key_eq_of_forall2 k hrest]

private def isDynOrdCtor : DynExpr → Bool
  | .lit _ | .tuple _ _ => true
  | _ => false

private theorem isDynOrdCtor_eq_of_rel {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {u1 u2 : DynExpr} (hu : R u1 u2) :
    isDynOrdCtor u1 = isDynOrdCtor u2 := by
  by_cases hs : isDynEqStructCtor u2 = true
  · cases u2 <;> try cases hs
    · rw [hR.lit_inv hu]
    · obtain ⟨_, _, rfl, _, _⟩ := hR.tuple_inv hu; rfl
    · obtain ⟨_, _, rfl, _, _⟩ := hR.record_inv hu; rfl
    · obtain ⟨_, _, rfl, _, _⟩ := hR.rowLit_inv hu; rfl
    · obtain ⟨_, _, rfl, _, _⟩ := hR.tableLit_inv hu; rfl
    · obtain ⟨_, rfl⟩ := hR.refVal_inv hu; rfl
    · obtain ⟨_, rfl⟩ := hR.arrVal_inv hu; rfl
    · obtain ⟨_, _, rfl, _, _⟩ := hR.adtCtor_inv hu; rfl
  · have hs2 : isDynEqStructCtor u2 = false := Bool.eq_false_iff.mpr hs
    have hs1 : isDynEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hs2
    have ho1 : isDynOrdCtor u1 = false := by cases u1 <;> first | rfl | cases hs1
    have ho2 : isDynOrdCtor u2 = false := by cases u2 <;> first | rfl | cases hs2
    rw [ho1, ho2]

private theorem not_ordCtor_valOrderCmpLoop_left (fuel : Nat) {u1 z1 : DynExpr}
    (hno : isDynOrdCtor u1 = false) :
    valOrderCmpLoop (fuel + 1) u1 z1 = .error .domainError := by
  unfold valOrderCmpLoop
  cases u1 <;> first | contradiction | rfl

private theorem not_ordCtor_valOrderCmpLoop_right (fuel : Nat) {u1 z1 : DynExpr}
    (hno : isDynOrdCtor z1 = false) :
    valOrderCmpLoop (fuel + 1) u1 z1 = .error .domainError := by
  unfold valOrderCmpLoop
  cases z1 <;> try contradiction
  all_goals (
    cases u1 with
    | lit l => cases l <;> rfl
    | _ => rfl
  )

theorem valOrderCmpLoop_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) :
    ∀ (fuel : Nat) {u1 u2 z1 z2 : DynExpr},
      R u1 u2 → R z1 z2 →
      valOrderCmpLoop fuel u1 z1 = valOrderCmpLoop fuel u2 z2
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, u1, u2, z1, z2, hu, hz => by
    by_cases hou : isDynOrdCtor u2 = true
    · by_cases hoz : isDynOrdCtor z2 = true
      · unfold valOrderCmpLoop
        cases u2 with
        | lit lu =>
          rw [hR.lit_inv hu]
          cases z2 with
          | lit lz => rw [hR.lit_inv hz]
          | tuple _ _ =>
            obtain ⟨_, _, rfl, _, _⟩ := hR.tuple_inv hz
            cases lu <;> rfl
          | _ => cases hoz
        | tuple _ _ =>
          obtain ⟨_, es1, rfl, _, hes⟩ := hR.tuple_inv hu
          cases z2 with
          | lit lz => rw [hR.lit_inv hz]
          | tuple _ _ =>
            obtain ⟨_, gs1, rfl, _, hgs⟩ := hR.tuple_inv hz
            dsimp only
            rw [hes.length_eq, hgs.length_eq]
            split; · rfl
            exact foldlM_eq_of_forall2 (forall2_zip hes hgs)
              (fun acc (_, _) (_, _) ⟨ha, hb⟩ => by
                rw [valOrderCmpLoop_congr hR fuel ha hb]) Ordering.eq
          | _ => cases hoz
        | _ => cases hou
      · have hoz2 : isDynOrdCtor z2 = false := Bool.eq_false_iff.mpr hoz
        have hoz1 : isDynOrdCtor z1 = false := by rw [isDynOrdCtor_eq_of_rel hR hz]; exact hoz2
        rw [not_ordCtor_valOrderCmpLoop_right fuel hoz1,
            not_ordCtor_valOrderCmpLoop_right fuel hoz2]
    · have hou2 : isDynOrdCtor u2 = false := Bool.eq_false_iff.mpr hou
      have hou1 : isDynOrdCtor u1 = false := by rw [isDynOrdCtor_eq_of_rel hR hu]; exact hou2
      rw [not_ordCtor_valOrderCmpLoop_left fuel hou1,
          not_ordCtor_valOrderCmpLoop_left fuel hou2]

private theorem lit_arg_eq_of_rel {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {a1 a2 : DynExpr} (ha : R a1 a2) :
    (∀ l, a1 = .lit l ↔ a2 = .lit l) := by
  intro l
  constructor
  · intro h1
    subst h1
    by_cases hsa2 : isDynEqStructCtor a2 = true
    · cases a2 <;> try cases hsa2
      · exact (hR.lit_inv ha).symm
      · obtain ⟨_, _, h, _, _⟩ := hR.tuple_inv ha; cases h
      · obtain ⟨_, _, h, _, _⟩ := hR.record_inv ha; cases h
      · obtain ⟨_, _, h, _, _⟩ := hR.rowLit_inv ha; cases h
      · obtain ⟨_, _, h, _, _⟩ := hR.tableLit_inv ha; cases h
      · obtain ⟨_, h⟩ := hR.refVal_inv ha; cases h
      · obtain ⟨_, h⟩ := hR.arrVal_inv ha; cases h
      · obtain ⟨_, _, h, _, _⟩ := hR.adtCtor_inv ha; cases h
    · have hf2 : isDynEqStructCtor a2 = false := Bool.eq_false_iff.mpr hsa2
      have hf1 : isDynEqStructCtor (.lit l) = false := by rw [hR.eqStruct_eq ha]; exact hf2
      cases hf1
  · intro h2
    subst h2
    exact hR.lit_inv ha

private theorem unaryLit_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List DynExpr → Option (Except DynErr DynExpr))
    (hOnlyLit : ∀ e, (∀ l, e ≠ .lit l) → fn [e] = none)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2)
    (hLenNe1 : ∀ xs, xs.length ≠ 1 → fn xs = none) :
    fn args1 = fn args2 := by
  cases hargs with
  | nil => rw [hLenNe1 [] (by simp)]
  | @cons a1 a2 _ _ ha hrest =>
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

private theorem binLit_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List DynExpr → Option (Except DynErr DynExpr))
    (hOnlyLit : ∀ e1 e2, ((∀ l, e1 ≠ .lit l) ∨ (∀ l, e2 ≠ .lit l)) → fn [e1, e2] = none)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2)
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

private theorem triLit_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (fn : List DynExpr → Option (Except DynErr DynExpr))
    (hOnlyLit : ∀ e1 e2 e3,
      ((∀ l, e1 ≠ .lit l) ∨ (∀ l, e2 ≠ .lit l) ∨ (∀ l, e3 ≠ .lit l)) → fn [e1, e2, e3] = none)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2)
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

private theorem binTopBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {f : DynExpr → DynExpr → Except DynErr Bool}
    (hf : ∀ {v1 v2 w1 w2}, R v1 v2 → R w1 w2 → f v1 w1 = f v2 w2)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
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
        rw [hR.isDynVal_eq ha, hR.isDynVal_eq hb, hf ha hb]
      | cons _ _ => rfl

private theorem unaryTopBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {f : DynExpr → Except DynErr Bool}
    (hf : ∀ {v1 v2}, R v1 v2 → f v1 = f v2)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool f args1 = unaryTopBool f args2 := by
  cases hargs with
  | nil => rfl
  | cons ha hrest =>
    cases hrest with
    | nil =>
      dsimp only [unaryTopBool]
      rw [hR.isDynVal_eq ha, hf ha]
    | cons _ _ => rfl

private theorem tag_check_eq {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {u1 u2 : DynExpr} :
    R u1 u2 →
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
    (match u1 with | .record (some _) _ => true | .adtCtor _ _ (some _) _ => true | _ => false) =
      (match u2 with | .record (some _) _ => true | .adtCtor _ _ (some _) _ => true | _ => false) ∧
    (match u1 with | .tableLit (some _) _ _ => true | _ => false) =
      (match u2 with | .tableLit (some _) _ _ => true | _ => false) ∧
    (match u1 with | .rowLit (some _) _ => true | _ => false) =
      (match u2 with | .rowLit (some _) _ => true | _ => false) ∧
    (match u1 with | .arrVal _ => true | _ => false) =
      (match u2 with | .arrVal _ => true | _ => false) ∧
    (match u1 with | .refVal _ => true | _ => false) =
      (match u2 with | .refVal _ => true | _ => false) := by
  intro hu
  by_cases hs : isDynEqStructCtor u2 = true
  · cases u2 <;> try cases hs
    · rw [hR.lit_inv hu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt2 _; obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.tuple_inv hu
      cases opt1 <;> cases opt2 <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt2 _; obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.record_inv hu
      cases opt1 <;> cases opt2 <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt2 _; obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.rowLit_inv hu
      cases opt1 <;> cases opt2 <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i opt2 _ _; obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.tableLit_inv hu
      cases opt1 <;> cases opt2 <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := hR.refVal_inv hu; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := hR.arrVal_inv hu; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i _ _ opt2 _; obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.adtCtor_inv hu
      cases opt1 <;> cases opt2 <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hs2 : isDynEqStructCtor u2 = false := Bool.eq_false_iff.mpr hs
    have hs1 : isDynEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hs2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (refine Eq.trans (b := false) ?_ (Eq.symm ?_)
       · cases u1 <;> first | contradiction | rfl
       · cases u2 <;> first | contradiction | rfl)

private theorem hasField_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ R args1 args2) :
    recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) args1 =
    recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) args2 := by
  cases hargs with
  | nil => rfl
  | @cons u1 u2 _ _ hu hrest =>
    cases hrest with
    | nil =>
      have hn1 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [u1] = none := by
        unfold recStrBool; cases u1 with | record o _ => (cases o <;> rfl) | _ => rfl
      have hn2 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [u2] = none := by
        unfold recStrBool; cases u2 with | record o _ => (cases o <;> rfl) | _ => rfl
      rw [hn1, hn2]
    | @cons k1 k2 _ _ hk hrest2 =>
      cases hrest2 with
      | nil =>
        by_cases hlk : ∃ s, k2 = .lit (.str s)
        · rcases hlk with ⟨s, rfl⟩
          rw [hR.lit_inv hk]
          by_cases hrec : ∃ id2 fs2, u2 = .record (some id2) fs2
          · rcases hrec with ⟨id2, fs2, rfl⟩
            obtain ⟨opt1, fs1, rfl, hopt, hfs⟩ := hR.record_inv hu
            cases opt1 with
            | none => cases hopt
            | some id1 =>
              have hval : isDynValFields fs1 = isDynValFields fs2 :=
                hR.isDynVal_eq hu
              simp only [recStrBool, hval, any_field_key_eq_of_forall2 s hfs]
          · refine Eq.trans (b := none) ?_ (Eq.symm ?_)
            · by_cases hsu2 : isDynEqStructCtor u2 = true
              · cases u2 <;> try cases hsu2
                · rw [hR.lit_inv hu]; rfl
                · obtain ⟨_, _, rfl, _, _⟩ := hR.tuple_inv hu; rfl
                · rename_i opt2 fs2
                  cases opt2 with
                  | none =>
                    obtain ⟨opt1, _, rfl, hopt, _⟩ := hR.record_inv hu
                    cases opt1 with
                    | none => rfl
                    | some _ => cases hopt
                  | some id2 => exact False.elim (hrec ⟨id2, fs2, rfl⟩)
                · obtain ⟨_, _, rfl, _, _⟩ := hR.rowLit_inv hu; rfl
                · obtain ⟨_, _, rfl, _, _⟩ := hR.tableLit_inv hu; rfl
                · obtain ⟨_, rfl⟩ := hR.refVal_inv hu; rfl
                · obtain ⟨_, rfl⟩ := hR.arrVal_inv hu; rfl
                · obtain ⟨_, _, rfl, _, _⟩ := hR.adtCtor_inv hu; rfl
              · have hf2 : isDynEqStructCtor u2 = false := Bool.eq_false_iff.mpr hsu2
                have hf1 : isDynEqStructCtor u1 = false := by rw [hR.eqStruct_eq hu]; exact hf2
                unfold recStrBool
                cases u1 <;> first | contradiction | rfl
            · unfold recStrBool
              cases u2 with
              | record opt2 fs2 =>
                cases opt2 with
                | none => rfl
                | some id2 => exact False.elim (hrec ⟨id2, fs2, rfl⟩)
              | _ => rfl
        · have hnk2 : ∀ s, k2 ≠ .lit (.str s) := fun s h => hlk ⟨s, h⟩
          have hnk1 : ∀ s, k1 ≠ .lit (.str s) := fun s h =>
            hnk2 s ((lit_arg_eq_of_rel hR hk (.str s)).mp h)
          have hn1 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [u1, k1] = none := by
            unfold recStrBool
            cases u1 with
            | record opt1 _ =>
              cases opt1 with
              | none => rfl
              | some _ =>
                cases k1 with
                | lit l => cases l with | str s => exact False.elim (hnk1 s rfl) | _ => rfl
                | _ => rfl
            | _ => rfl
          have hn2 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) [u2, k2] = none := by
            unfold recStrBool
            cases u2 with
            | record opt2 _ =>
              cases opt2 with
              | none => rfl
              | some _ =>
                cases k2 with
                | lit l => cases l with | str s => exact False.elim (hnk2 s rfl) | _ => rfl
                | _ => rfl
            | _ => rfl
          rw [hn1, hn2]
      | @cons c1 c2 tail1 tail2 _ _ =>
        have hn1 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) (u1 :: k1 :: c1 :: tail1) = none := by
          unfold recStrBool
          cases u1 with
          | record opt1 _ =>
            cases opt1 with
            | none => rfl
            | some _ => cases k1 with | lit l => (cases l <;> rfl) | _ => rfl
          | _ => rfl
        have hn2 : recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) (u2 :: k2 :: c2 :: tail2) = none := by
          unfold recStrBool
          cases u2 with
          | record opt2 _ =>
            cases opt2 with
            | none => rfl
            | some _ => cases k2 with | lit l => (cases l <;> rfl) | _ => rfl
          | _ => rfl
        rw [hn1, hn2]

private theorem valLtFn_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 w1 w2 : DynExpr} (hv : R v1 v2) (hw : R w1 w2) :
    valLtFn v1 w1 = valLtFn v2 w2 := by
  dsimp only [valLtFn]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, valOrderCmpLoop_congr hR _ hv hw]

private theorem valGtFn_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {v1 v2 w1 w2 : DynExpr} (hv : R v1 v2) (hw : R w1 w2) :
    valGtFn v1 w1 = valGtFn v2 w2 := by
  dsimp only [valGtFn]
  rw [hR.valDepth_eq hv, hR.valDepth_eq hw, valOrderCmpLoop_congr hR _ hv hw]

private theorem unaryNumNum_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr NumVal)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumNum f args1 = unaryNumNum f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumNum; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumNum; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryNumBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumBool f args1 = unaryNumBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryNumStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryNumStr f args1 = unaryNumStr f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryNumStr; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryNumStr; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrStr f args1 = unaryStrStr f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrStr; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrStr; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrNum_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr NumVal)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrNum f args1 = unaryStrNum f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrNum; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrNum; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryStrBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryStrBool f args1 = unaryStrBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryStrBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryStrBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem unaryBoolBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : Bool → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryBoolBool f args1 = unaryBoolBool f args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold unaryBoolBool; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold unaryBoolBool; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem raiseFieldNotFoundStep_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    raiseFieldNotFoundStep args1 = raiseFieldNotFoundStep args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold raiseFieldNotFoundStep; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold raiseFieldNotFoundStep; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem raiseEqualityFailureStep_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    raiseEqualityFailureStep args1 = raiseEqualityFailureStep args2 :=
  unaryLit_congr hR _
    (fun e hne => by unfold raiseEqualityFailureStep; cases e with | lit l => exact False.elim (hne l rfl) | _ => rfl) hargs
    (fun xs hlen => by unfold raiseEqualityFailureStep; cases xs with | nil => rfl | cons a r => cases r with | nil => exact False.elim (hlen rfl) | cons _ _ => cases a with | lit l => cases l <;> rfl | _ => rfl)

private theorem binNumNum_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr NumVal)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binNumNum f args1 = binNumNum f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumNum; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumNum; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binNumBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binNumBool f args1 = binNumBool f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumBool; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumBool; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binNumStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binNumStr f args1 = binNumStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binNumStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binNumStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binStrStr f args1 = binStrStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrNum_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr NumVal)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binStrNum f args1 = binStrNum f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrNum; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrNum; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem binStrBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    binStrBool f args1 = binStrBool f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold binStrBool; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold binStrBool; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem strNumStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → NumVal → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    strNumStr f args1 = strNumStr f args2 :=
  binLit_congr hR _
    (fun e1 e2 hor => by unfold strNumStr; rcases hor with h1 | h2; (cases e1 with | lit l => exact False.elim (h1 l rfl) | _ => rfl); (cases e1 with | lit l1 => cases l1 <;> (cases e2 with | lit l2 => exact False.elim (h2 l2 rfl) | _ => rfl) | _ => rfl))
    hargs
    (fun xs hlen => by unfold strNumStr; cases xs with | nil => rfl | cons a r1 => cases r1 with | nil => (cases a with | lit l => cases l <;> rfl | _ => rfl) | cons b r2 => cases r2 with | nil => exact False.elim (hlen rfl) | cons _ _ => (cases a with | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl) | _ => rfl))

private theorem triNumBool_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : NumVal → NumVal → NumVal → Except DynErr Bool)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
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

private theorem triStrStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → PString → PString → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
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

private theorem strNumNumStr_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) (f : PString → NumVal → NumVal → Except DynErr PString)
    {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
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

private theorem isFunction_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (isDynFuncVal v)) args1 =
    unaryTopBool (fun v => .ok (isDynFuncVal v)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (hR.isDynFuncVal_eq hv)) hargs

private theorem isBoolean_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .lit (.bool _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .lit (.bool _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).1) hargs

private theorem isNumber_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .lit (.num _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .lit (.num _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.1) hargs

private theorem isString_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .lit (.str _) => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .lit (.str _) => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.1) hargs

private theorem isNothing_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .lit .nothing => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .lit .nothing => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.1) hargs

private theorem isTuple_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .tuple (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .tuple (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.1) hargs

private theorem isObject_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .record (some _) _ => true | .adtCtor _ _ (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .record (some _) _ => true | .adtCtor _ _ (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.2.1) hargs

private theorem isTable_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .tableLit (some _) _ _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .tableLit (some _) _ _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.2.2.1) hargs

private theorem isRow_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .rowLit (some _) _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .rowLit (some _) _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.2.2.2.1) hargs

private theorem isRawArray_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .arrVal _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .arrVal _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.2.2.2.2.1) hargs

private theorem isRef_congr {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R) {args1 args2 : List DynExpr} (hargs : List.Forall₂ R args1 args2) :
    unaryTopBool (fun v => .ok (match v with | .refVal _ => true | _ => false)) args1 =
    unaryTopBool (fun v => .ok (match v with | .refVal _ => true | _ => false)) args2 :=
  unaryTopBool_congr hR (fun hv => congrArg Except.ok (tag_check_eq hR hv).2.2.2.2.2.2.2.2.2) hargs

theorem delta_step_congr_pure {fAdt : Nat → Nat} {R : DynExpr → DynExpr → Prop}
    (hR : PurePrimRel fAdt R)
    (Δ₁ Δ₂ : Adts) (σ₁ σ₂ : DynStore) (p : Prim) {args1 args2 : List DynExpr}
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
    | exact binTopBool_congr hR (fun hv hw => valLtFn_congr hR hv hw) hargs
    | exact binTopBool_congr hR (fun hv hw => valGtFn_congr hR hv hw) hargs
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
def dynExprStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : DynExpr → Bool
  | .bvar _ | .lit _ => true
  | .gvar idx => defPure idx
  | .refVal _ | .arrVal _ => allowLocVals
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => false
  | .primApp p args => !isEffectfulPrim p && dynExprListStoreFreeParam allowLocVals defPure args
  | .lam _ b | .methVal b => dynExprStoreFreeParam allowLocVals defPure b
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .raise x =>
    dynExprStoreFreeParam allowLocVals defPure x
  | .recLam _ bodies _ => dynExprListStoreFreeParam allowLocVals defPure bodies
  | .letrec _ bodies body =>
    dynExprListStoreFreeParam allowLocVals defPure bodies && dynExprStoreFreeParam allowLocVals defPure body
  | .tuple _ es | .adtCtor _ _ _ es => dynExprListStoreFreeParam allowLocVals defPure es
  | .record _ fs | .rowLit _ fs => dynExprFieldsStoreFreeParam allowLocVals defPure fs
  | .recExtend base updates =>
    dynExprStoreFreeParam allowLocVals defPure base && dynExprFieldsStoreFreeParam allowLocVals defPure updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ a b | .seq a b | .refineCast _ a b | .refineCheck _ a b =>
    dynExprStoreFreeParam allowLocVals defPure a && dynExprStoreFreeParam allowLocVals defPure b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c =>
    dynExprStoreFreeParam allowLocVals defPure a &&
    dynExprStoreFreeParam allowLocVals defPure b &&
    dynExprStoreFreeParam allowLocVals defPure c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    dynExprStoreFreeParam allowLocVals defPure tbl && dynExprListStoreFreeParam allowLocVals defPure args
  | .tableLit _ _ rows => dynExprRowsStoreFreeParam allowLocVals defPure rows
  | .cases_ _ scrut branches elseBr =>
    dynExprStoreFreeParam allowLocVals defPure scrut &&
    dynExprBranchesStoreFreeParam allowLocVals defPure branches &&
    dynExprOptStoreFreeParam allowLocVals defPure elseBr

def dynExprListStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List DynExpr → Bool
  | [] => true
  | x :: xs => dynExprStoreFreeParam allowLocVals defPure x && dynExprListStoreFreeParam allowLocVals defPure xs

def dynExprFieldsStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (PString × DynExpr) → Bool
  | [] => true
  | (_, x) :: xs => dynExprStoreFreeParam allowLocVals defPure x && dynExprFieldsStoreFreeParam allowLocVals defPure xs

def dynExprRowsStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (List DynExpr) → Bool
  | [] => true
  | r :: rs => dynExprListStoreFreeParam allowLocVals defPure r && dynExprRowsStoreFreeParam allowLocVals defPure rs

def dynExprBranchesStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : List (Nat × DynExpr) → Bool
  | [] => true
  | (_, b) :: bs => dynExprStoreFreeParam allowLocVals defPure b && dynExprBranchesStoreFreeParam allowLocVals defPure bs

def dynExprOptStoreFreeParam (allowLocVals : Bool) (defPure : Nat → Bool) : Option DynExpr → Bool
  | none => true
  | some e => dynExprStoreFreeParam allowLocVals defPure e
end

abbrev rtDynStoreFree (defPure : Nat → Bool) : DynExpr → Bool :=
  dynExprStoreFreeParam true defPure

mutual
theorem dynExprStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (e : DynExpr), dynExprStoreFreeParam false defPure e = dynExprStoreFreeGiven defPure e
  | .bvar _ | .lit _ | .gvar _ | .refVal _ | .arrVal _
  | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp p args => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven, dynExprListStoreFreeParam_false_eq defPure args]
  | .lam _ b | .methVal b =>
    dynExprStoreFreeParam_false_eq defPure b
  | .tupleGet x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .raise x =>
    dynExprStoreFreeParam_false_eq defPure x
  | .recLam _ bodies _ => dynExprListStoreFreeParam_false_eq defPure bodies
  | .letrec _ bodies body => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprListStoreFreeParam_false_eq defPure bodies, dynExprStoreFreeParam_false_eq defPure body]
  | .tuple _ es | .adtCtor _ _ _ es => dynExprListStoreFreeParam_false_eq defPure es
  | .record _ fs | .rowLit _ fs => dynExprFieldsStoreFreeParam_false_eq defPure fs
  | .recExtend base updates => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure base, dynExprFieldsStoreFreeParam_false_eq defPure updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ a b | .seq a b | .refineCast _ a b | .refineCheck _ a b => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure a, dynExprStoreFreeParam_false_eq defPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure a, dynExprStoreFreeParam_false_eq defPure b,
      dynExprStoreFreeParam_false_eq defPure c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure tbl, dynExprListStoreFreeParam_false_eq defPure args]
  | .tableLit _ _ rows => dynExprRowsStoreFreeParam_false_eq defPure rows
  | .cases_ _ scrut branches elseBr => by
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure scrut,
      dynExprBranchesStoreFreeParam_false_eq defPure branches,
      dynExprOptStoreFreeParam_false_eq defPure elseBr]

theorem dynExprListStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (es : List DynExpr), dynExprListStoreFreeParam false defPure es = dynExprListStoreFreeGiven defPure es
  | [] => rfl
  | x :: xs => by
    simp [dynExprListStoreFreeParam, dynExprListStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure x, dynExprListStoreFreeParam_false_eq defPure xs]

theorem dynExprFieldsStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam false defPure fs = dynExprFieldsStoreFreeGiven defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [dynExprFieldsStoreFreeParam, dynExprFieldsStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure x, dynExprFieldsStoreFreeParam_false_eq defPure xs]

theorem dynExprRowsStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam false defPure rs = dynExprRowsStoreFreeGiven defPure rs
  | [] => rfl
  | r :: rs => by
    simp [dynExprRowsStoreFreeParam, dynExprRowsStoreFreeGiven,
      dynExprListStoreFreeParam_false_eq defPure r, dynExprRowsStoreFreeParam_false_eq defPure rs]

theorem dynExprBranchesStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam false defPure bs = dynExprBranchesStoreFreeGiven defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [dynExprBranchesStoreFreeParam, dynExprBranchesStoreFreeGiven,
      dynExprStoreFreeParam_false_eq defPure b, dynExprBranchesStoreFreeParam_false_eq defPure bs]

theorem dynExprOptStoreFreeParam_false_eq (defPure : Nat → Bool) :
    ∀ (opt : Option DynExpr), dynExprOptStoreFreeParam false defPure opt = dynExprOptStoreFreeGiven defPure opt
  | none => rfl
  | some e => dynExprStoreFreeParam_false_eq defPure e
end

mutual
private theorem dynExprStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (e : DynExpr), dynExprStoreFreeGiven defPure e = true → dynExprStoreFreeParam allowLocVals defPure e = true
  | .bvar _, _ | .lit _, _ => rfl
  | .gvar _, h => h
  | .refVal _, h | .arrVal _, h
  | .allocRef _, h | .allocUninit, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _, h | .rawArrayOf _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => by cases h
  | .primApp _ args, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, h.1, dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure args h.2]
  | .lam _ b, h | .methVal b, h =>
    dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure b h
  | .tupleGet x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x, h | .tableEmptyFromRow x, h | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .raise x, h =>
    dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure x h
  | .recLam _ bodies _, h => dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure bodies h
  | .letrec _ bodies body, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure bodies h.1,
      dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure body h.2]
  | .tuple _ es, h | .adtCtor _ _ _ es, h => dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure es h
  | .record _ fs, h | .rowLit _ fs, h => dynExprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure fs h
  | .recExtend base updates, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure base h.1,
      dynExprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .asTag _ a b, h | .let_ a b, h | .seq a b, h
  | .refineCast _ a b, h | .refineCheck _ a b, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure a h.1,
      dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.2]
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h | .tableRename a b c, h | .if_ a b c, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure a h.1.1,
      dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.1.2,
      dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure c h.2]
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure tbl h.1,
      dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure args h.2]
  | .tableLit _ _ rows, h => dynExprRowsStoreFreeGiven_implies_param_aux allowLocVals defPure rows h
  | .cases_ _ scrut branches elseBr, h => by
    simp only [dynExprStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure scrut h.1.1,
      dynExprBranchesStoreFreeGiven_implies_param_aux allowLocVals defPure branches h.1.2,
      dynExprOptStoreFreeGiven_implies_param_aux allowLocVals defPure elseBr h.2]

private theorem dynExprListStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeGiven defPure es = true → dynExprListStoreFreeParam allowLocVals defPure es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [dynExprListStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprListStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure x h.1,
      dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure xs h.2]

private theorem dynExprFieldsStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeGiven defPure fs = true → dynExprFieldsStoreFreeParam allowLocVals defPure fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [dynExprFieldsStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprFieldsStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure x h.1,
      dynExprFieldsStoreFreeGiven_implies_param_aux allowLocVals defPure xs h.2]

private theorem dynExprRowsStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeGiven defPure rs = true → dynExprRowsStoreFreeParam allowLocVals defPure rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [dynExprRowsStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprRowsStoreFreeParam, dynExprListStoreFreeGiven_implies_param_aux allowLocVals defPure r h.1,
      dynExprRowsStoreFreeGiven_implies_param_aux allowLocVals defPure rs h.2]

private theorem dynExprBranchesStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeGiven defPure bs = true → dynExprBranchesStoreFreeParam allowLocVals defPure bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [dynExprBranchesStoreFreeGiven, Bool.and_eq_true] at h
    simp [dynExprBranchesStoreFreeParam, dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure b h.1,
      dynExprBranchesStoreFreeGiven_implies_param_aux allowLocVals defPure bs h.2]

private theorem dynExprOptStoreFreeGiven_implies_param_aux (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (opt : Option DynExpr),
      dynExprOptStoreFreeGiven defPure opt = true → dynExprOptStoreFreeParam allowLocVals defPure opt = true
  | none, _ => rfl
  | some e, h => dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure e h
end

theorem dynExprStoreFreeGiven_implies_param (allowLocVals : Bool) (defPure : Nat → Bool)
    {e : DynExpr} (h : dynExprStoreFreeGiven defPure e = true) :
    dynExprStoreFreeParam allowLocVals defPure e = true :=
  dynExprStoreFreeGiven_implies_param_aux allowLocVals defPure e h

mutual
theorem dynExprStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e : DynExpr),
      dynExprStoreFreeParam allowLocVals defPure (dynRename Δ ρ e) = dynExprStoreFreeParam allowLocVals defPure e
  | _, .bvar _ | _, .lit _ | _, .gvar _ | _, .refVal _ | _, .arrVal _ | _, .allocUninit => rfl
  | _, .allocRef _ | _, .deref _ | _, .setRef _ _
  | _, .rawArrayLit _ | _, .rawArrayOf _ _ | _, .rawArrayGet _ _ | _, .rawArraySet _ _ _ | _, .rawArrayLen _
  | _, .eqStep _ _ _ _ | _, .tryCatch _ _ => rfl
  | ρ, .primApp p args => by
    simp [dynRename, dynExprStoreFreeParam, dynExprListStoreFreeParam_dynRename allowLocVals defPure Δ ρ args]
  | ρ, .lam _ b | ρ, .methVal b =>
    dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ b
  | ρ, .tupleGet b _ | ρ, .getField b _ | ρ, .getFieldDirect b _
  | ρ, .rowColCount b | ρ, .tableEmpty1 b | ρ, .tableEmptyFromRow b | ρ, .tableLen b | ρ, .tableColCount b | ρ, .tableEmpty b
  | ρ, .isAdt _ b | ρ, .isVariant _ _ b | ρ, .raise b =>
    dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ b
  | ρ, .recLam arities bodies _ =>
    dynExprListStoreFreeParam_dynRenameBodies allowLocVals defPure Δ arities arities.length ρ bodies
  | ρ, .letrec arities bodies body => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprListStoreFreeParam_dynRenameBodies allowLocVals defPure Δ arities arities.length ρ bodies,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ body]
  | ρ, .tuple _ es | ρ, .adtCtor _ _ _ es =>
    dynExprListStoreFreeParam_dynRename allowLocVals defPure Δ ρ es
  | ρ, .record _ fs | ρ, .rowLit _ fs =>
    dynExprFieldsStoreFreeParam_dynRename allowLocVals defPure Δ ρ fs
  | ρ, .recExtend base updates => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ base,
      dynExprFieldsStoreFreeParam_dynRename allowLocVals defPure Δ ρ updates]
  | ρ, .rowLit1 a b | ρ, .rowGet a b | ρ, .rowHas a b | ρ, .rowColNameN a b
  | ρ, .tableColNameN a b | ρ, .tableRowN a b | ρ, .tableAddRow a b | ρ, .tableStack a b | ρ, .tableHConcat a b
  | ρ, .tableDrop a b | ρ, .asTag _ a b | ρ, .seq a b | ρ, .refineCheck _ a b => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ a,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ b]
  | ρ, .let_ a b | ρ, .refineCast _ a b => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ a,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ b]
  | ρ, .tableCell a b c | ρ, .tableCellIndex a b c | ρ, .tableReplaceCol a b c | ρ, .tableRename a b c | ρ, .if_ a b c => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ a,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ b,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ c]
  | ρ, .tableRow tbl args | ρ, .tableSelect tbl args | ρ, .app tbl args => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ tbl,
      dynExprListStoreFreeParam_dynRename allowLocVals defPure Δ ρ args]
  | ρ, .tableLit _ _ rows =>
    dynExprRowsStoreFreeParam_dynRename allowLocVals defPure Δ ρ rows
  | ρ, .cases_ adtId scrut branches elseBr => by
    simp [dynRename, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ scrut,
      dynExprBranchesStoreFreeParam_dynRename allowLocVals defPure Δ adtId ρ branches,
      dynExprOptStoreFreeParam_dynRename allowLocVals defPure Δ ρ elseBr]

theorem dynExprListStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure (dynRenameExprs Δ ρ es) =
        dynExprListStoreFreeParam allowLocVals defPure es
  | [] => rfl
  | x :: xs => by
    simp [dynRenameExprs, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ x,
      dynExprListStoreFreeParam_dynRename allowLocVals defPure Δ ρ xs]

theorem dynExprFieldsStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals defPure (dynRenameFields Δ ρ fs) =
        dynExprFieldsStoreFreeParam allowLocVals defPure fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [dynRenameFields, dynExprFieldsStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ x,
      dynExprFieldsStoreFreeParam_dynRename allowLocVals defPure Δ ρ xs]

theorem dynExprRowsStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure (dynRenameRows Δ ρ rs) =
        dynExprRowsStoreFreeParam allowLocVals defPure rs
  | [] => rfl
  | r :: rs => by
    simp [dynRenameRows, dynExprRowsStoreFreeParam,
      dynExprListStoreFreeParam_dynRename allowLocVals defPure Δ ρ r,
      dynExprRowsStoreFreeParam_dynRename allowLocVals defPure Δ ρ rs]

theorem dynExprBranchesStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs : List (Nat × DynExpr)),
      dynExprBranchesStoreFreeParam allowLocVals defPure (dynRenameBranches Δ adtId ρ bs) =
        dynExprBranchesStoreFreeParam allowLocVals defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [dynRenameBranches, dynExprBranchesStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ b,
      dynExprBranchesStoreFreeParam_dynRename allowLocVals defPure Δ adtId ρ bs]

theorem dynExprOptStoreFreeParam_dynRename (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (opt : Option DynExpr),
      dynExprOptStoreFreeParam allowLocVals defPure (dynRenameOpt Δ ρ opt) =
        dynExprOptStoreFreeParam allowLocVals defPure opt
  | none => rfl
  | some e => dynExprStoreFreeParam_dynRename allowLocVals defPure Δ ρ e

theorem dynExprListStoreFreeParam_dynRenameBodies (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (arities : List Nat) (nRec : Nat) (ρ : Nat → Nat) (bs : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure (dynRenameBodies Δ arities nRec ρ bs) =
        dynExprListStoreFreeParam allowLocVals defPure bs
  | _, _, _, [] => rfl
  | [], nRec, ρ, b :: bs => by
    simp [dynRenameBodies, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ b,
      dynExprListStoreFreeParam_dynRenameBodies allowLocVals defPure Δ [] nRec ρ bs]
  | _ :: ars, nRec, ρ, b :: bs => by
    simp [dynRenameBodies, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynRename allowLocVals defPure Δ _ b,
      dynExprListStoreFreeParam_dynRenameBodies allowLocVals defPure Δ ars nRec ρ bs]
end

private theorem dynLiftN_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} {Δ : Adts}
    (k : Nat) {env : Nat → DynExpr}
    (henv : ∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) :
    ∀ i, dynExprStoreFreeParam allowLocVals defPure (dynLiftN Δ k env i) = true := by
  intro i
  unfold dynLiftN
  split
  · rfl
  · rw [dynExprStoreFreeParam_dynRename]; exact henv (i - k)

mutual
private theorem dynExprStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (e : DynExpr) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprStoreFreeParam allowLocVals defPure e = true →
      dynExprStoreFreeParam allowLocVals defPure (dynSubst Δ env e) = true
  | .bvar i, _, henv, _ => henv i
  | .lit _, _, _, _ => rfl
  | .gvar _, _, _, h => h
  | .refVal _, _, _, h | .arrVal _, _, _, h => h
  | .allocRef _, _, _, h | .allocUninit, _, _, h | .deref _, _, _, h | .setRef _ _, _, _, h
  | .rawArrayLit _, _, _, h | .rawArrayOf _ _, _, _, h | .rawArrayGet _ _, _, _, h | .rawArraySet _ _ _, _, _, h | .rawArrayLen _, _, _, h
  | .eqStep _ _ _ _, _, _, h | .tryCatch _ _, _, _, h => by cases h
  | .primApp _ args, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam, h.1, dynExprListStoreFreeParam_dynSubst_aux allowLocVals defPure Δ args env henv h.2]
  | .lam arity b, env, henv, h =>
    dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b (dynLiftN Δ arity env) (dynLiftN_storeFreeParam arity henv) h
  | .methVal b, env, henv, h =>
    dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b (dynLiftN Δ 1 env) (dynLiftN_storeFreeParam 1 henv) h
  | .tupleGet x _, env, henv, h | .getField x _, env, henv, h | .getFieldDirect x _, env, henv, h
  | .rowColCount x, env, henv, h | .tableEmpty1 x, env, henv, h | .tableEmptyFromRow x, env, henv, h
  | .tableLen x, env, henv, h | .tableColCount x, env, henv, h | .tableEmpty x, env, henv, h
  | .isAdt _ x, env, henv, h | .isVariant _ _ x, env, henv, h | .raise x, env, henv, h =>
    dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ x env henv h
  | .recLam arities bodies _, env, henv, h =>
    dynExprListStoreFreeParam_dynSubstBodies_aux allowLocVals defPure Δ arities arities.length bodies env henv h
  | .letrec arities bodies body, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprListStoreFreeParam_dynSubstBodies_aux allowLocVals defPure Δ arities arities.length bodies env henv h.1,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ body (dynLiftN Δ arities.length env) (dynLiftN_storeFreeParam arities.length henv) h.2]
  | .tuple _ es, env, henv, h | .adtCtor _ _ _ es, env, henv, h =>
    dynExprListStoreFreeParam_dynSubst_aux allowLocVals defPure Δ es env henv h
  | .record _ fs, env, henv, h | .rowLit _ fs, env, henv, h =>
    dynExprFieldsStoreFreeParam_dynSubst_aux allowLocVals defPure Δ fs env henv h
  | .recExtend base updates, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ base env henv h.1,
      dynExprFieldsStoreFreeParam_dynSubst_aux allowLocVals defPure Δ updates env henv h.2]
  | .rowLit1 a b, env, henv, h | .rowGet a b, env, henv, h | .rowHas a b, env, henv, h | .rowColNameN a b, env, henv, h
  | .tableColNameN a b, env, henv, h | .tableRowN a b, env, henv, h | .tableAddRow a b, env, henv, h
  | .tableStack a b, env, henv, h | .tableHConcat a b, env, henv, h
  | .tableDrop a b, env, henv, h | .asTag _ a b, env, henv, h | .seq a b, env, henv, h
  | .refineCheck _ a b, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ a env henv h.1,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b env henv h.2]
  | .let_ a b, env, henv, h | .refineCast _ a b, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ a env henv h.1,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b (dynLiftN Δ 1 env) (dynLiftN_storeFreeParam 1 henv) h.2]
  | .tableCell a b c, env, henv, h | .tableCellIndex a b c, env, henv, h
  | .tableReplaceCol a b c, env, henv, h | .tableRename a b c, env, henv, h | .if_ a b c, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ a env henv h.1.1,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b env henv h.1.2,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ c env henv h.2]
  | .tableRow tbl args, env, henv, h | .tableSelect tbl args, env, henv, h | .app tbl args, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ tbl env henv h.1,
      dynExprListStoreFreeParam_dynSubst_aux allowLocVals defPure Δ args env henv h.2]
  | .tableLit _ _ rows, env, henv, h =>
    dynExprRowsStoreFreeParam_dynSubst_aux allowLocVals defPure Δ rows env henv h
  | .cases_ adtId scrut branches elseBr, env, henv, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubst, dynExprStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ scrut env henv h.1.1,
      dynExprBranchesStoreFreeParam_dynSubst_aux allowLocVals defPure Δ adtId branches env henv h.1.2,
      dynExprOptStoreFreeParam_dynSubst_aux allowLocVals defPure Δ elseBr env henv h.2]

private theorem dynExprListStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (es : List DynExpr) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprListStoreFreeParam allowLocVals defPure es = true →
      dynExprListStoreFreeParam allowLocVals defPure (dynSubstExprs Δ env es) = true
  | [], _, _, _ => rfl
  | x :: xs, env, henv, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstExprs, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ x env henv h.1,
      dynExprListStoreFreeParam_dynSubst_aux allowLocVals defPure Δ xs env henv h.2]

private theorem dynExprFieldsStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (fs : List (PString × DynExpr)) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprFieldsStoreFreeParam allowLocVals defPure fs = true →
      dynExprFieldsStoreFreeParam allowLocVals defPure (dynSubstFields Δ env fs) = true
  | [], _, _, _ => rfl
  | (_, x) :: xs, env, henv, h => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstFields, dynExprFieldsStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ x env henv h.1,
      dynExprFieldsStoreFreeParam_dynSubst_aux allowLocVals defPure Δ xs env henv h.2]

private theorem dynExprRowsStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (rs : List (List DynExpr)) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprRowsStoreFreeParam allowLocVals defPure rs = true →
      dynExprRowsStoreFreeParam allowLocVals defPure (dynSubstRows Δ env rs) = true
  | [], _, _, _ => rfl
  | r :: rs, env, henv, h => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstRows, dynExprRowsStoreFreeParam,
      dynExprListStoreFreeParam_dynSubst_aux allowLocVals defPure Δ r env henv h.1,
      dynExprRowsStoreFreeParam_dynSubst_aux allowLocVals defPure Δ rs env henv h.2]

private theorem dynExprBranchesStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × DynExpr)) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprBranchesStoreFreeParam allowLocVals defPure bs = true →
      dynExprBranchesStoreFreeParam allowLocVals defPure (dynSubstBranches Δ adtId env bs) = true
  | [], _, _, _ => rfl
  | (vIdx, b) :: bs, env, henv, h => by
    simp only [dynExprBranchesStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstBranches, dynExprBranchesStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b
        (dynLiftN Δ (branchArity Δ adtId vIdx) env) (dynLiftN_storeFreeParam (branchArity Δ adtId vIdx) henv) h.1,
      dynExprBranchesStoreFreeParam_dynSubst_aux allowLocVals defPure Δ adtId bs env henv h.2]

private theorem dynExprOptStoreFreeParam_dynSubst_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (opt : Option DynExpr) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprOptStoreFreeParam allowLocVals defPure opt = true →
      dynExprOptStoreFreeParam allowLocVals defPure (dynSubstOpt Δ env opt) = true
  | none, _, _, _ => rfl
  | some e, env, henv, h => dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ e env henv h

private theorem dynExprListStoreFreeParam_dynSubstBodies_aux (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts) :
    ∀ (arities : List Nat) (nRec : Nat) (bs : List DynExpr) (env : Nat → DynExpr),
      (∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true) →
      dynExprListStoreFreeParam allowLocVals defPure bs = true →
      dynExprListStoreFreeParam allowLocVals defPure (dynSubstBodies Δ arities nRec env bs) = true
  | _, _, [], _, _, _ => rfl
  | [], nRec, b :: bs, env, henv, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstBodies, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b (dynLiftN Δ nRec env) (dynLiftN_storeFreeParam nRec henv) h.1,
      dynExprListStoreFreeParam_dynSubstBodies_aux allowLocVals defPure Δ [] nRec bs env henv h.2]
  | ar :: ars, nRec, b :: bs, env, henv, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h
    simp [dynSubstBodies, dynExprListStoreFreeParam,
      dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ b
        (dynLiftN Δ (ar + nRec) env)
        (dynLiftN_storeFreeParam (ar + nRec) henv) h.1,
      dynExprListStoreFreeParam_dynSubstBodies_aux allowLocVals defPure Δ ars nRec bs env henv h.2]
end

theorem dynExprStoreFreeParam_dynSubst (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts)
    {env : Nat → DynExpr} (henv : ∀ i, dynExprStoreFreeParam allowLocVals defPure (env i) = true)
    {e : DynExpr} (he : dynExprStoreFreeParam allowLocVals defPure e = true) :
    dynExprStoreFreeParam allowLocVals defPure (dynSubst Δ env e) = true :=
  dynExprStoreFreeParam_dynSubst_aux allowLocVals defPure Δ e env henv he

theorem dynExprListStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure es = true ↔
      ∀ e ∈ es, dynExprStoreFreeParam allowLocVals defPure e = true
  | [] => by simp [dynExprListStoreFreeParam]
  | x :: xs => by
    simp [dynExprListStoreFreeParam, dynExprListStoreFreeParam_iff_forall allowLocVals defPure xs]

theorem dynExprFieldsStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals defPure fs = true ↔
      ∀ p ∈ fs, dynExprStoreFreeParam allowLocVals defPure p.2 = true
  | [] => by simp [dynExprFieldsStoreFreeParam]
  | (_, x) :: xs => by
    simp [dynExprFieldsStoreFreeParam, dynExprFieldsStoreFreeParam_iff_forall allowLocVals defPure xs]

theorem dynExprRowsStoreFreeParam_iff_forall (allowLocVals : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rs = true ↔
      ∀ r ∈ rs, dynExprListStoreFreeParam allowLocVals defPure r = true
  | [] => by simp [dynExprRowsStoreFreeParam]
  | r :: rs => by
    simp [dynExprRowsStoreFreeParam, dynExprRowsStoreFreeParam_iff_forall allowLocVals defPure rs]

theorem dynExprStoreFreeParam_dynSubstList (allowLocVals : Bool) (defPure : Nat → Bool) (Δ : Adts)
    {vs : List DynExpr} {e : DynExpr}
    (hvs : dynExprListStoreFreeParam allowLocVals defPure vs = true)
    (he : dynExprStoreFreeParam allowLocVals defPure e = true) :
    dynExprStoreFreeParam allowLocVals defPure (dynSubstList Δ vs e) = true := by
  refine dynExprStoreFreeParam_dynSubst allowLocVals defPure Δ ?_ he
  intro i
  unfold dynSubstEnv
  split
  · rename_i hlt
    exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure vs).mp hvs vs[i] (List.getElem_mem hlt)
  · rfl

private theorem mkDynRecLams_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {arities : List Nat} {bodies : List DynExpr}
    (hb : dynExprListStoreFreeParam allowLocVals defPure bodies = true) :
    dynExprListStoreFreeParam allowLocVals defPure (mkDynRecLams arities bodies) = true := by
  rw [dynExprListStoreFreeParam_iff_forall]
  intro e he
  unfold mkDynRecLams at he
  rw [List.mem_map] at he
  rcases he with ⟨_, _, rfl⟩
  exact hb

private theorem lookupDynFieldExpr_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {vfs : List (PString × DynExpr)} {k : PString} {fv : DynExpr}
    (hvfs : dynExprFieldsStoreFreeParam allowLocVals defPure vfs = true)
    (hlook : lookupDynFieldExpr vfs k = some fv) :
    dynExprStoreFreeParam allowLocVals defPure fv = true := by
  induction vfs with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at hvfs
    unfold lookupDynFieldExpr at hlook
    split at hlook
    · cases hlook; exact hvfs.1
    · exact ih hvfs.2 hlook

private theorem findDynCasesBranch_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {branches : List (Nat × DynExpr)} {vIdx : Nat} {body : DynExpr}
    (hbrs : dynExprBranchesStoreFreeParam allowLocVals defPure branches = true)
    (hfind : findDynCasesBranch branches vIdx = some body) :
    dynExprStoreFreeParam allowLocVals defPure body = true := by
  induction branches with
  | nil => cases hfind
  | cons hd tl ih =>
    rcases hd with ⟨vi, b⟩
    simp only [dynExprBranchesStoreFreeParam, Bool.and_eq_true] at hbrs
    unfold findDynCasesBranch at hfind
    split at hfind
    · cases hfind; exact hbrs.1
    · exact ih hbrs.2 hfind

private theorem mergeDynRecExtend_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {vfs uvs : List (PString × DynExpr)}
    (hvfs : dynExprFieldsStoreFreeParam allowLocVals defPure vfs = true)
    (huvs : dynExprFieldsStoreFreeParam allowLocVals defPure uvs = true) :
    dynExprFieldsStoreFreeParam allowLocVals defPure (mergeDynRecExtend vfs uvs) = true := by
  rw [dynExprFieldsStoreFreeParam_iff_forall] at hvfs huvs ⊢
  intro p hp
  unfold mergeDynRecExtend at hp
  rw [List.mem_append] at hp
  rcases hp with hp1 | hp2
  · induction vfs with
    | nil => cases hp1
    | cons hd tl ih =>
      rcases hd with ⟨k, fv⟩
      simp only [replaceDynRecExtendFields, List.mem_cons] at hp1
      rcases hp1 with rfl | htl
      · dsimp only
        cases hlk : lookupDynFieldExpr uvs k with
        | none => exact hvfs (k, fv) List.mem_cons_self
        | some uv =>
          exact lookupDynFieldExpr_storeFreeParam
            ((dynExprFieldsStoreFreeParam_iff_forall allowLocVals defPure uvs).mpr huvs) hlk
      · exact ih (fun q hq => hvfs q (List.mem_cons_of_mem _ hq)) htl
  · induction uvs with
    | nil => cases hp2
    | cons hd tl ih =>
      rcases hd with ⟨k, uv⟩
      unfold appendDynRecExtendFields at hp2
      split at hp2
      · exact ih (fun q hq => huvs q (List.mem_cons_of_mem _ hq)) hp2
      · simp only [List.mem_cons] at hp2
        rcases hp2 with rfl | htl
        · exact huvs (k, uv) List.mem_cons_self
        · exact ih (fun q hq => huvs q (List.mem_cons_of_mem _ hq)) htl

private theorem extractDynGroundVal_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {tag : GroundTag} {s w : DynExpr}
    (hs : dynExprStoreFreeParam allowLocVals defPure s = true)
    (hext : extractDynGroundVal tag s = some w) :
    dynExprStoreFreeParam allowLocVals defPure w = true := by
  cases tag with
  | num => cases s with | lit l => (cases l <;> cases hext; rfl) | _ => cases hext
  | str => cases s with | lit l => (cases l <;> cases hext; rfl) | _ => cases hext
  | bool => cases s with | lit l => (cases l <;> cases hext; rfl) | _ => cases hext
  | nothing => cases s with | lit l => (cases l <;> cases hext; rfl) | _ => cases hext
  | adt0 adtId =>
    cases s with
    | adtCtor a varIdx optId vs =>
      cases optId with
      | none => cases hext
      | some id =>
        dsimp only [extractDynGroundVal] at hext
        by_cases hm : (a == adtId) = true
        · simp only [hm, ↓reduceIte, Option.some.injEq] at hext
          subst hext; exact hs
        · simp [hm] at hext
    | _ => cases hext

private theorem zipWith_fields_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (cols : List PString) (vs : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure vs = true →
      dynExprFieldsStoreFreeParam allowLocVals defPure (List.zipWith Prod.mk cols vs) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cs, _ :: rest, hvs => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hvs
    simp [List.zipWith, dynExprFieldsStoreFreeParam, hvs.1,
      zipWith_fields_storeFreeParam cs rest hvs.2]

private theorem zip_fields_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    (cols : List PString) (vs : List DynExpr)
    (hvs : dynExprListStoreFreeParam allowLocVals defPure vs = true) :
    dynExprFieldsStoreFreeParam allowLocVals defPure (cols.zip vs) = true :=
  zipWith_fields_storeFreeParam cols vs hvs

private theorem projectDynRow_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool}
    {row : List DynExpr} (hr : dynExprListStoreFreeParam allowLocVals defPure row = true) :
    ∀ (js : List Nat) (out : List DynExpr),
      projectDynRow row js = some out →
      dynExprListStoreFreeParam allowLocVals defPure out = true
  | [], _, h => by cases h; rfl
  | j :: js, _, h => by
    unfold projectDynRow at h
    cases hj : row[j]? with
    | none => simp [hj] at h
    | some cell =>
      cases hrest : projectDynRow row js with
      | none => simp [hj, hrest] at h
      | some cells =>
        simp [hj, hrest] at h
        subst h
        simp [dynExprListStoreFreeParam,
          (dynExprListStoreFreeParam_iff_forall allowLocVals defPure row).mp hr cell (List.mem_of_getElem? hj),
          projectDynRow_storeFreeParam hr js cells hrest]

private theorem projectDynRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (rows : List (List DynExpr)) (js : List Nat) (out : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rows = true →
      projectDynRows rows js = some out →
      dynExprRowsStoreFreeParam allowLocVals defPure out = true
  | [], _, _, _, h => by cases h; rfl
  | r :: rs, js, _, hrows, h => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at hrows
    unfold projectDynRows at h
    cases hr : projectDynRow r js with
    | none => simp [hr] at h
    | some r' =>
      cases hrs : projectDynRows rs js with
      | none => simp [hr, hrs] at h
      | some rs' =>
        simp [hr, hrs] at h
        subst h
        simp [dynExprRowsStoreFreeParam, projectDynRow_storeFreeParam hrows.1 js r' hr,
          projectDynRows_storeFreeParam rs js rs' hrows.2 hrs]

private theorem hconcatDynRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (rows1 rows2 out : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rows1 = true →
      dynExprRowsStoreFreeParam allowLocVals defPure rows2 = true →
      hconcatDynRows rows1 rows2 = some out →
      dynExprRowsStoreFreeParam allowLocVals defPure out = true
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | r1 :: rs1, r2 :: rs2, _, h1, h2, h => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at h1 h2
    unfold hconcatDynRows at h
    cases hrest : hconcatDynRows rs1 rs2 with
    | none => simp [hrest] at h
    | some rest =>
      simp [hrest] at h
      subst h
      simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true]
      refine ⟨?_, hconcatDynRows_storeFreeParam rs1 rs2 rest h1.2 h2.2 hrest⟩
      rw [dynExprListStoreFreeParam_iff_forall]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure r1).mp h1.1 x hx1
      · exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure r2).mp h2.1 x hx2

private theorem replaceColInDynRow_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (j : Nat) (v : DynExpr) (row out : List DynExpr),
      dynExprStoreFreeParam allowLocVals defPure v = true →
      dynExprListStoreFreeParam allowLocVals defPure row = true →
      replaceColInDynRow j v row = some out →
      dynExprListStoreFreeParam allowLocVals defPure out = true
  | 0, _, [], _, _, _, h => by cases h
  | _ + 1, _, [], _, _, _, h => by cases h
  | 0, _, _ :: _, _, hv, hrow, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hrow
    cases h
    simp [dynExprListStoreFreeParam, hv, hrow.2]
  | j + 1, v, c :: cs, _, hv, hrow, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at hrow
    unfold replaceColInDynRow at h
    cases hrest : replaceColInDynRow j v cs with
    | none => simp [hrest] at h
    | some cs' =>
      simp [hrest] at h
      subst h
      simp [dynExprListStoreFreeParam, hrow.1, replaceColInDynRow_storeFreeParam j v cs cs' hv hrow.2 hrest]

private theorem replaceColInDynRows_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} (j : Nat) :
    ∀ (rows vRows out : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rows = true →
      dynExprRowsStoreFreeParam allowLocVals defPure vRows = true →
      replaceColInDynRows j rows vRows = some out →
      dynExprRowsStoreFreeParam allowLocVals defPure out = true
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
        simp only [dynExprRowsStoreFreeParam, dynExprListStoreFreeParam, Bool.and_true, Bool.and_eq_true] at hrows hvrows
        unfold replaceColInDynRows at h
        cases hr : replaceColInDynRow j v r with
        | none => simp [hr] at h
        | some r' =>
          cases hrs : replaceColInDynRows j rs vrs with
          | none => simp [hr, hrs] at h
          | some rs' =>
            simp [hr, hrs] at h
            subst h
            simp [dynExprRowsStoreFreeParam, replaceColInDynRow_storeFreeParam j v r r' hvrows.1 hrows.1 hr,
              replaceColInDynRows_storeFreeParam j rs vrs rs' hrows.2 hvrows.2 hrs]

private theorem dropIdxList_storeFreeParam {allowLocVals : Bool} {defPure : Nat → Bool} :
    ∀ (j : Nat) (row : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure row = true →
      dynExprListStoreFreeParam allowLocVals defPure (dropIdxList j row) = true
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => by simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h; exact h.2
  | j + 1, _ :: cs, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h
    simp [dropIdxList, dynExprListStoreFreeParam, h.1, dropIdxList_storeFreeParam j cs h.2]

private def DynArgStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : DynDefs) (σ₀ : DynStore) (a₀ : Nat) (es : List DynExpr) : DynArgStepResult → Prop
  | .allVals => ∀ σ : DynStore, dynStepArgList Δ D σ a₀ es = .allVals
  | .stepped σ₁ a₁ vs e₁ rest =>
    σ₁ = σ₀ ∧
    dynExprListStoreFreeParam allowLocVals defPure (vs ++ e₁ :: rest) = true ∧
    ∀ σ : DynStore, dynStepArgList Δ D σ a₀ es = .stepped σ a₁ vs e₁ rest
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : DynStore, dynStepArgList Δ D σ a₀ es = .errored σ a₁ err optV
  | .stuck => ∀ σ : DynStore, dynStepArgList Δ D σ a₀ es = .stuck

private def DynFieldStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : DynDefs) (σ₀ : DynStore) (a₀ : Nat) (fs : List (PString × DynExpr)) : DynFieldStepResult → Prop
  | .allVals => ∀ σ : DynStore, dynStepFieldList Δ D σ a₀ fs = .allVals
  | .stepped σ₁ a₁ vfs k e₁ rest =>
    σ₁ = σ₀ ∧
    dynExprFieldsStoreFreeParam allowLocVals defPure (vfs ++ (k, e₁) :: rest) = true ∧
    ∀ σ : DynStore, dynStepFieldList Δ D σ a₀ fs = .stepped σ a₁ vfs k e₁ rest
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : DynStore, dynStepFieldList Δ D σ a₀ fs = .errored σ a₁ err optV
  | .stuck => ∀ σ : DynStore, dynStepFieldList Δ D σ a₀ fs = .stuck

private def DynRowStepPureSpec (allowLocVals : Bool) (defPure : Nat → Bool)
    (Δ : Adts) (D : DynDefs) (σ₀ : DynStore) (a₀ : Nat) (rows : List (List DynExpr)) : DynRowStepResult → Prop
  | .allVals => ∀ σ : DynStore, dynStepRowList Δ D σ a₀ rows = .allVals
  | .stepped σ₁ a₁ vrows vs e₁ restCells restRows =>
    σ₁ = σ₀ ∧
    dynExprRowsStoreFreeParam allowLocVals defPure (vrows ++ (vs ++ e₁ :: restCells) :: restRows) = true ∧
    ∀ σ : DynStore, dynStepRowList Δ D σ a₀ rows = .stepped σ a₁ vrows vs e₁ restCells restRows
  | .errored σ₁ a₁ err optV =>
    σ₁ = σ₀ ∧
    ∀ σ : DynStore, dynStepRowList Δ D σ a₀ rows = .errored σ a₁ err optV
  | .stuck => ∀ σ : DynStore, dynStepRowList Δ D σ a₀ rows = .stuck

private theorem dynExprListStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List DynExpr}
    (hx : dynExprListStoreFreeParam allowLocVals defPure xs = true)
    (hy : dynExprListStoreFreeParam allowLocVals defPure ys = true) :
    dynExprListStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [dynExprListStoreFreeParam_iff_forall] at hx hy ⊢
  intro e he
  rw [List.mem_append] at he
  exact he.elim (hx e) (hy e)

private theorem dynExprFieldsStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List (PString × DynExpr)}
    (hx : dynExprFieldsStoreFreeParam allowLocVals defPure xs = true)
    (hy : dynExprFieldsStoreFreeParam allowLocVals defPure ys = true) :
    dynExprFieldsStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [dynExprFieldsStoreFreeParam_iff_forall] at hx hy ⊢
  intro p hp
  rw [List.mem_append] at hp
  exact hp.elim (hx p) (hy p)

private theorem dynExprRowsStoreFreeParam_append {allowLocVals : Bool} {defPure : Nat → Bool}
    {xs ys : List (List DynExpr)}
    (hx : dynExprRowsStoreFreeParam allowLocVals defPure xs = true)
    (hy : dynExprRowsStoreFreeParam allowLocVals defPure ys = true) :
    dynExprRowsStoreFreeParam allowLocVals defPure (xs ++ ys) = true := by
  rw [dynExprRowsStoreFreeParam_iff_forall] at hx hy ⊢
  intro r hr
  rw [List.mem_append] at hr
  exact hr.elim (hx r) (hy r)

set_option maxHeartbeats 800000 in
mutual
theorem dynExprStoreFreeParam_dynStepFn_pure
    (allowLocVals : Bool) (Δ : Adts) {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    (σ₀ : DynStore) (a₀ : Nat) :
    ∀ (e : DynExpr),
      dynExprStoreFreeParam allowLocVals defPure e = true →
      match dynStepFn Δ D σ₀ a₀ e with
      | none => ∀ σ : DynStore, dynStepFn Δ D σ a₀ e = none
      | some (σ₁, a₁, out) =>
        σ₁ = σ₀ ∧
        (∀ e₁, out = .step e₁ → dynExprStoreFreeParam allowLocVals defPure e₁ = true) ∧
        (∀ σ : DynStore, dynStepFn Δ D σ a₀ e = some (σ, a₁, out))
  | .bvar _, _ | .lit _, _ | .lam _ _, _ | .recLam _ _ _, _ | .methVal _, _
  | .refVal _, _ | .arrVal _, _ =>
    fun _ => rfl
  | .allocRef _, h | .allocUninit, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _, h | .rawArrayOf _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .eqStep _ _ _ _, h | .tryCatch _ _, h => by cases h
  | .gvar i, h => by
    obtain ⟨body, hd, hbody⟩ := hDefs i h
    simp [dynStepFn, hd, dynExprStoreFreeGiven_implies_param allowLocVals defPure hbody]
  | .letrec arities bodies body, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    simp [dynStepFn, dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ (mkDynRecLams_storeFreeParam h.1) h.2]
  | .tuple optId es, h => by
    unfold dynStepFn
    have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ es h
    cases hs : dynStepArgList Δ D σ₀ a₀ es with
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
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | tuple optId vs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValList vs = true
          · simp only [hcond, ↓reduceIte]
            cases hget : vs[idx]? with
            | none => dsimp only; exact fun _ => by simp
            | some v =>
              dsimp only
              refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
              cases heq
              exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure vs).mp h v (List.mem_of_getElem? hget)
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .record optId fs, h => by
    unfold dynStepFn
    have ih := dynExprFieldsStoreFreeParam_dynStepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ fs h
    cases hs : dynStepFieldList Δ D σ₀ a₀ fs with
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
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal base = true
    · simp only [hv, ↓reduceIte]
      have ih := dynExprFieldsStoreFreeParam_dynStepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ updates h.2
      cases hs : dynStepFieldList Δ D σ₀ a₀ updates with
      | allVals =>
        rw [hs] at ih
        cases base with
        | record optId vfs =>
          cases optId with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isDynValFields vfs = true
            · simp only [hcond, ↓reduceIte]
              exact ⟨by simp, fun _ heq => by cases heq; exact mergeDynRecExtend_storeFreeParam h.1 h.2,
                fun σ => by simp [ih σ]⟩
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ uvs k e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hsf],
          fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ base h.1
      cases hs : dynStepFn Δ D σ₀ a₀ base with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2],
            fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .getField x k, h => by
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | record optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some id =>
          by_cases hcond : isDynValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            cases hlk : lookupDynFieldExpr vfs k with
            | none => dsimp only; exact fun _ => by simp
            | some fv =>
              have hfv := lookupDynFieldExpr_storeFreeParam h hlk
              cases fv <;> dsimp only
              case methVal fnBody =>
                refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                cases heq
                unfold bindDynMethodSelf
                exact dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ
                  (by simp [dynExprListStoreFreeParam, dynExprStoreFreeParam]; exact h) hfv
              all_goals exact ⟨by simp, fun _ heq => by cases heq; exact hfv, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .getFieldDirect x k, h => by
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      cases x with
      | record optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            cases hlk : lookupDynFieldExpr vfs k with
            | none => dsimp only; exact fun _ => by simp
            | some fv =>
              have hfv := lookupDynFieldExpr_storeFreeParam h hlk
              cases fv <;> dsimp only
              case methVal _ => exact fun _ => by simp
              all_goals exact ⟨by simp, fun _ heq => by cases heq; exact hfv, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowLit optId fs, h => by
    unfold dynStepFn
    have ih := dynExprFieldsStoreFreeParam_dynStepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ fs h
    cases hs : dynStepFieldList Δ D σ₀ a₀ fs with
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
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isDynVal val = true
      · simp only [hvv, ↓reduceIte]
        cases col with
        | lit l =>
          cases l with
          | str s => exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, dynExprFieldsStoreFreeParam, h.2], fun _ => by simp⟩
          | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.2
        cases hs : dynStepFn Δ D σ₀ a₀ val with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.1
      cases hs : dynStepFn Δ D σ₀ a₀ col with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowGet row col, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal col = true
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
                by_cases hcond : isDynValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  cases hlk : lookupDynFieldExpr vfs k with
                  | none => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | some fv =>
                    dsimp only
                    exact ⟨by simp, fun _ heq => by cases heq; exact lookupDynFieldExpr_storeFreeParam h.1 hlk, fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : dynStepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : dynStepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowHas row col, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isDynVal col = true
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
                by_cases hcond : isDynValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : dynStepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : dynStepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowColCount row, h => by
    unfold dynStepFn
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h
      cases hs : dynStepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .rowColNameN row idx, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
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
                by_cases hcond : isDynValFields vfs = true
                · simp only [hcond, ↓reduceIte]
                  cases hrc : evalDynRowColNameN vfs nv with
                  | ok _ => dsimp only; exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : dynStepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.1
      cases hs : dynStepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableLit optId cols rows, h => by
    unfold dynStepFn
    have ih := dynExprRowsStoreFreeParam_dynStepRowList_pure allowLocVals Δ hDefs σ₀ a₀ rows h
    cases hs : dynStepRowList Δ D σ₀ a₀ rows with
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
  | .tableEmpty1 col, h => by
    unfold dynStepFn
    by_cases hvc : isDynVal col = true
    · simp only [hvc, ↓reduceIte]
      cases col with
      | lit l =>
        cases l with
        | str _ => exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
        | _ => exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h
      cases hs : dynStepFn Δ D σ₀ a₀ col with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableEmptyFromRow row, h => by
    unfold dynStepFn
    by_cases hvr : isDynVal row = true
    · simp only [hvr, ↓reduceIte]
      cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValFields vfs = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h
      cases hs : dynStepFn Δ D σ₀ a₀ row with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableLen tbl, h => by
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableColCount tbl, h => by
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableColNameN tbl idx, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                by_cases hcond : isDynValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases hc : evalTableColNameN cols nv with
                  | ok _ => dsimp only; exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : dynStepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRowN tbl idx, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvi : isDynVal idx = true
      · simp only [hvi, ↓reduceIte]
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                by_cases hcond : isDynValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalDynTableRowN cols rows nv with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outFs =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalDynTableRowN at hr
                    cases hci : checkExactIndex nv rows.length with
                    | error _ => simp [hci] at hr
                    | ok i =>
                      simp only [hci] at hr
                      cases hri : rows[i]? with
                      | none => simp [hri] at hr
                      | some r =>
                        simp [hri] at hr; subst hr
                        exact zip_fields_storeFreeParam cols r
                          ((dynExprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1 r (List.mem_of_getElem? hri))
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ idx h.2
        cases hs : dynStepFn Δ D σ₀ a₀ idx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableCell tbl rowIdx col, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isDynVal col = true
        · simp only [hvc, ↓reduceIte]
          cases tbl with
          | tableLit optId cols rows =>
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
                      by_cases hcond : isDynValRows rows = true
                      · simp only [hcond, ↓reduceIte]
                        cases hc : evalDynTableCell cols rows nv k with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok cell =>
                          dsimp only
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalDynTableCell at hc
                          cases hci : checkExactIndex nv rows.length with
                          | error _ => simp [hci] at hc
                          | ok i =>
                            simp only [hci] at hc
                            cases hri : rows[i]? with
                            | none =>
                              rw [hri] at hc
                              cases hfj : findColIdx cols k <;> (rw [hfj] at hc; cases hc)
                            | some r =>
                              cases hfj : findColIdx cols k with
                              | none => simp [hri, hfj] at hc
                              | some j =>
                                simp only [hri, hfj] at hc
                                cases hrj : r[j]? with
                                | none => simp [hrj] at hc
                                | some c =>
                                  simp [hrj] at hc; subst hc
                                  have hr := (dynExprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1.1 r (List.mem_of_getElem? hri)
                                  exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure r).mp hr _ (List.mem_of_getElem? hrj)
                      · simp only [hcond]
                        exact fun _ => by simp
                    | _ => exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
          cases hs : dynStepFn Δ D σ₀ a₀ col with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ rowIdx h.1.2
        cases hs : dynStepFn Δ D σ₀ a₀ rowIdx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableCellIndex tbl rowIdx colIdx, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal rowIdx = true
      · simp only [hvr, ↓reduceIte]
        by_cases hvc : isDynVal colIdx = true
        · simp only [hvc, ↓reduceIte]
          cases tbl with
          | tableLit optId cols rows =>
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
                      by_cases hcond : isDynValRows rows = true
                      · simp only [hcond, ↓reduceIte]
                        cases hc : evalDynTableCellIndex cols rows rnv cnv with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok cell =>
                          dsimp only
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalDynTableCellIndex at hc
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
                                  have hr := (dynExprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1.1 r (List.mem_of_getElem? hri)
                                  exact (dynExprListStoreFreeParam_iff_forall allowLocVals defPure r).mp hr _ (List.mem_of_getElem? hrj)
                      · simp only [hcond]
                        exact fun _ => by simp
                    | _ => exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ colIdx h.2
          cases hs : dynStepFn Δ D σ₀ a₀ colIdx with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ rowIdx h.1.2
        cases hs : dynStepFn Δ D σ₀ a₀ rowIdx with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRow tbl args, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
      cases hs : dynStepArgList Δ D σ₀ a₀ args with
      | allVals =>
        rw [hs] at ih
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isDynValRows rows = true
            · simp only [hcond, ↓reduceIte]
              cases hr : evalDynTableRow cols args with
              | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [ih σ]⟩
              | ok outFs =>
                dsimp only
                refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                cases heq
                unfold evalDynTableRow at hr
                split at hr
                · cases hr; exact zip_fields_storeFreeParam cols args h.2
                · cases hr
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableEmpty tbl, h => by
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      cases tbl with
      | tableLit optId _ rows =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValRows rows = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; rfl, fun _ => by simp⟩
          · simp only [hcond]
            exact fun _ => by simp
      | _ => exact fun _ => by simp
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableAddRow tbl row, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvr : isDynVal row = true
      · simp only [hvr, ↓reduceIte]
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => exact fun _ => by simp
          | some _ =>
            cases row with
            | rowLit optId2 vfs =>
              cases optId2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isDynValRows rows && isDynValFields vfs) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalDynTableAddRow cols rows vfs with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalDynTableAddRow at hr
                    split at hr
                    · cases hr
                      refine dynExprRowsStoreFreeParam_append h.1 ?_
                      simp only [dynExprRowsStoreFreeParam, Bool.and_true]
                      rw [dynExprListStoreFreeParam_iff_forall]
                      intro x hx
                      rw [List.mem_map] at hx
                      rcases hx with ⟨p, hp, rfl⟩
                      exact (dynExprFieldsStoreFreeParam_iff_forall allowLocVals defPure vfs).mp h.2 p hp
                    · cases hr
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ row h.2
        cases hs : dynStepFn Δ D σ₀ a₀ row with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableStack t1 t2, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isDynVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 with
        | tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases t2 with
            | tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalDynTableStack cols1 rows1 cols2 rows2 with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalDynTableStack at hr
                    cases hne : (cols1.length != cols2.length)
                    · simp only [hne] at hr
                      cases hci : evalTableColIdxs cols2 cols1 with
                      | none => simp [hci] at hr
                      | some perm =>
                        simp only [hci] at hr
                        cases hpr : projectDynRows rows2 perm with
                        | none => simp [hpr] at hr
                        | some rows2' =>
                          simp [hpr] at hr; subst hr
                          exact dynExprRowsStoreFreeParam_append h.1 (projectDynRows_storeFreeParam rows2 perm rows2' h.2 hpr)
                    · simp [hne] at hr
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ t2 h.2
        cases hs : dynStepFn Δ D σ₀ a₀ t2 with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ t1 h.1
      cases hs : dynStepFn Δ D σ₀ a₀ t1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableHConcat t1 t2, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv1 : isDynVal t1 = true
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : isDynVal t2 = true
      · simp only [hv2, ↓reduceIte]
        cases t1 with
        | tableLit opt1 cols1 rows1 =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases t2 with
            | tableLit opt2 cols2 rows2 =>
              cases opt2 with
              | none => exact fun _ => by simp
              | some _ =>
                by_cases hcond : (isDynValRows rows1 && isDynValRows rows2) = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalDynTableHConcat cols1 rows1 cols2 rows2 with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok outRows =>
                    dsimp only
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalDynTableHConcat at hr
                    split at hr
                    · cases hr
                    · cases hhc : hconcatDynRows rows1 rows2 with
                      | none => simp [hhc] at hr
                      | some rs =>
                        simp [hhc] at hr; subst hr
                        exact hconcatDynRows_storeFreeParam rows1 rows2 rs h.1 h.2 hhc
                · simp only [hcond]
                  exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ t2 h.2
        cases hs : dynStepFn Δ D σ₀ a₀ t2 with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ t1 h.1
      cases hs : dynStepFn Δ D σ₀ a₀ t1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableReplaceCol tbl col valsTbl, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        by_cases hvv : isDynVal valsTbl = true
        · simp only [hvv, ↓reduceIte]
          cases tbl with
          | tableLit opt1 cols rows =>
            cases opt1 with
            | none => exact fun _ => by simp
            | some _ =>
              cases col with
              | lit lc =>
                cases lc with
                | str k =>
                  cases valsTbl with
                  | tableLit opt2 vCols vRows =>
                    cases opt2 with
                    | none => exact fun _ => by simp
                    | some _ =>
                      by_cases hcond : (isDynValRows rows && isDynValRows vRows) = true
                      · simp only [hcond, ↓reduceIte]
                        cases hr : evalDynTableReplaceCol cols rows k vCols vRows with
                        | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                        | ok outRows =>
                          dsimp only
                          refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                          cases heq
                          unfold evalDynTableReplaceCol at hr
                          cases hci : findColIdx cols k with
                          | none => simp [hci] at hr
                          | some j =>
                            simp only [hci] at hr
                            split at hr
                            · cases hr
                            · cases hrc : replaceColInDynRows j rows vRows with
                              | none => simp [hrc] at hr
                              | some rs' =>
                                simp [hrc] at hr; subst hr
                                exact replaceColInDynRows_storeFreeParam j rows vRows rs' h.1.1 h.2 hrc
                      · simp only [hcond]
                        exact fun _ => by simp
                  | _ => exact fun _ => by simp
                | _ => exact fun _ => by simp
              | _ => exact fun _ => by simp
          | _ => exact fun _ => by simp
        · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
          have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ valsTbl h.2
          cases hs : dynStepFn Δ D σ₀ a₀ valsTbl with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.1.2
        cases hs : dynStepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableDrop tbl col, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvc : isDynVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit opt1 cols rows =>
          cases opt1 with
          | none => exact fun _ => by simp
          | some _ =>
            cases col with
            | lit lc =>
              cases lc with
              | str k =>
                by_cases hcond : isDynValRows rows = true
                · simp only [hcond, ↓reduceIte]
                  cases hr : evalDynTableDrop cols rows k with
                  | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
                  | ok pair =>
                    dsimp only
                    rcases pair with ⟨outCols, outRows⟩
                    refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
                    cases heq
                    unfold evalDynTableDrop at hr
                    cases hci : findColIdx cols k with
                    | none => simp [hci] at hr
                    | some j =>
                      simp [hci] at hr; obtain ⟨_, rfl⟩ := hr
                      dsimp only [dynExprStoreFreeParam]
                      rw [dynExprRowsStoreFreeParam_iff_forall]
                      intro r' hr'
                      rw [List.mem_map] at hr'
                      rcases hr' with ⟨r, hrMem, rfl⟩
                      exact dropIdxList_storeFreeParam j r
                        ((dynExprRowsStoreFreeParam_iff_forall allowLocVals defPure rows).mp h.1 r hrMem)
                · simp only [hcond]
                  exact fun _ => by simp
              | _ => exact fun _ => by simp
            | _ => exact fun _ => by simp
        | _ => exact fun _ => by simp
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ col h.2
        cases hs : dynStepFn Δ D σ₀ a₀ col with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableRename tbl oldCol newCol, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      by_cases hvo : isDynVal oldCol = true
      · simp only [hvo, ↓reduceIte]
        by_cases hvn : isDynVal newCol = true
        · simp only [hvn, ↓reduceIte]
          cases tbl with
          | tableLit opt1 cols rows =>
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
                      by_cases hcond : isDynValRows rows = true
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
          have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ newCol h.2
          cases hs : dynStepFn Δ D σ₀ a₀ newCol with
          | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
          | some res =>
            rcases res with ⟨σ₁, a₁, out⟩
            rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
            cases out <;> dsimp only
            · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, h.1.2, hout _ rfl], fun σ => by simp [hσ σ]⟩
            · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ oldCol h.1.2
        cases hs : dynStepFn Δ D σ₀ a₀ oldCol with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1.1, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .tableSelect tbl colsExprs, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvt : isDynVal tbl = true
    · simp only [hvt, ↓reduceIte]
      have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ colsExprs h.2
      cases hs : dynStepArgList Δ D σ₀ a₀ colsExprs with
      | allVals =>
        rw [hs] at ih
        cases tbl with
        | tableLit opt1 cols rows =>
          cases opt1 with
          | none => exact fun σ => by simp [ih σ]
          | some _ =>
            by_cases hcond : isDynValRows rows = true
            · simp only [hcond, ↓reduceIte]
              cases hr : evalDynTableSelect cols rows colsExprs with
              | error _ => dsimp only; exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [ih σ]⟩
              | ok pair =>
                dsimp only
                rcases pair with ⟨outCols, outRows⟩
                refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                cases heq
                unfold evalDynTableSelect at hr
                cases hstr : extractDynStrList colsExprs with
                | none => simp [hstr] at hr
                | some cs =>
                  simp only [hstr] at hr
                  split at hr
                  · cases hr
                  · cases hci : evalTableColIdxs cols cs with
                    | none => simp [hci] at hr
                    | some idxs =>
                      simp only [hci] at hr
                      cases hpr : projectDynRows rows idxs with
                      | none => simp [hpr] at hr
                      | some rs' =>
                        simp [hpr] at hr; obtain ⟨_, rfl⟩ := hr
                        exact projectDynRows_storeFreeParam rows idxs rs' h.1 hpr
            · simp only [hcond]
              exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ tbl h.1
      cases hs : dynStepFn Δ D σ₀ a₀ tbl with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .adtCtor adtId varIdx optId args, h => by
    unfold dynStepFn
    have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h
    cases hs : dynStepArgList Δ D σ₀ a₀ args with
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
  | .cases_ adtId scrut branches elseBr, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvs : isDynVal scrut = true
    · simp only [hvs, ↓reduceIte]
      cases scrut with
      | adtCtor _ varIdx optId vs =>
        cases optId with
        | none => exact fun _ => by simp
        | some _ =>
          by_cases hcond : isDynValList vs = true
          · simp only [hcond, ↓reduceIte]
            cases hfb : findDynCasesBranch branches varIdx with
            | some body =>
              dsimp only
              refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
              cases heq
              exact dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ h.1.1 (findDynCasesBranch_storeFreeParam h.1.2 hfb)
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
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ scrut h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ scrut with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .isAdt adtId x, h => by
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp [hv, dynExprStoreFreeParam]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .isVariant adtId varIdx x, h => by
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp [hv, dynExprStoreFreeParam]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .asTag tag s elseE, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal s = true
    · simp only [hv, ↓reduceIte]
      cases hext : extractDynGroundVal tag s with
      | some w =>
        exact ⟨by simp, fun _ heq => by cases heq; exact extractDynGroundVal_storeFreeParam h.1 hext, fun _ => by simp⟩
      | none =>
        exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ s h.1
      cases hs : dynStepFn Δ D σ₀ a₀ s with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .app fn args, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvf : isDynVal fn = true
    · simp only [hvf, ↓reduceIte]
      have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
      cases hs : dynStepArgList Δ D σ₀ a₀ args with
      | allVals =>
        rw [hs] at ih
        cases fn with
        | lam arity body =>
          by_cases hcond : (args.length == arity) = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun _ heq => by cases heq; exact dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ h.2 h.1,
              fun σ => by simp [ih σ]⟩
          · simp only [hcond]
            exact fun σ => by simp [ih σ]
        | recLam arities bodies idx =>
          by_cases hcond1 : (arities.length == bodies.length) = true
          · simp only [hcond1, ↓reduceIte]
            cases har : arities[idx]? with
            | none => dsimp only; exact fun σ => by simp [ih σ]
            | some arity =>
              cases hbod : bodies[idx]? with
              | none => dsimp only; exact fun σ => by simp [ih σ]
              | some fbody =>
                dsimp only
                by_cases hcond2 : (args.length == arity) = true
                · simp only [hcond2, ↓reduceIte]
                  refine ⟨by simp, fun _ heq => ?_, fun σ => by simp [ih σ]⟩
                  cases heq
                  have hfbody := (dynExprListStoreFreeParam_iff_forall allowLocVals defPure bodies).mp h.1 fbody (List.mem_of_getElem? hbod)
                  exact dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ
                    (dynExprListStoreFreeParam_append h.2 (mkDynRecLams_storeFreeParam h.1)) hfbody
                · simp only [hcond2]
                  exact fun σ => by simp [ih σ]
          · simp only [hcond1]
            exact fun σ => by simp [ih σ]
        | _ => exact fun σ => by simp [ih σ]
      | stepped σ₁ a₁ vs e' rest =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
      | stuck =>
        rw [hs] at ih; exact fun σ => by simp [ih σ]
    · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ fn h.1
      cases hs : dynStepFn Δ D σ₀ a₀ fn with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .primApp p args, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold dynStepFn
    have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ args h.2
    cases hs : dynStepArgList Δ D σ₀ a₀ args with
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
      exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hsf], fun σ => by simp [hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
      exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    | stuck =>
      rw [hs] at ih; exact fun σ => by simp [ih σ]
  | .let_ val body, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal val = true
    · simp only [hv, ↓reduceIte]
      refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
      cases heq
      exact dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ (by simp [dynExprListStoreFreeParam, h.1]) h.2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.1
      cases hs : dynStepFn Δ D σ₀ a₀ val with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .if_ cond tBr eBr, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal cond = true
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
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ cond h.1.1
      cases hs : dynStepFn Δ D σ₀ a₀ cond with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.1.2, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .seq e1 e2, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal e1 = true
    · simp only [hv, ↓reduceIte]
      exact ⟨by simp, fun _ heq => by cases heq; exact h.2, fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ e1 h.1
      cases hs : dynStepFn Δ D σ₀ a₀ e1 with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .raise x, h => by
    unfold dynStepFn
    by_cases hv : isDynVal x = true
    · simp only [hv, ↓reduceIte]
      exact ⟨by simp, (fun _ heq => nomatch heq), fun _ => by simp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ x h
      cases hs : dynStepFn Δ D σ₀ a₀ x with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; dsimp only [dynExprStoreFreeParam]; exact hout _ rfl, fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .refineCast lbl val cond, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hv : isDynVal val = true
    · simp only [hv, ↓reduceIte]
      refine ⟨by simp, fun _ heq => ?_, fun _ => by simp⟩
      cases heq
      simp only [dynExprStoreFreeParam, Bool.and_eq_true]
      exact ⟨h.1, dynExprStoreFreeParam_dynSubstList allowLocVals defPure Δ (by simp [dynExprListStoreFreeParam, h.1]) h.2⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ val h.1
      cases hs : dynStepFn Δ D σ₀ a₀ val with
      | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out <;> dsimp only
        · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, hout _ rfl, h.2], fun σ => by simp [hσ σ]⟩
        · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
  | .refineCheck lbl v cond, h => by
    simp only [dynExprStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFn
    by_cases hvv : isDynVal v = true
    · simp only [hvv, ↓reduceIte]
      by_cases hvc : isDynVal cond = true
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
        have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ cond h.2
        cases hs : dynStepFn Δ D σ₀ a₀ cond with
        | none => rw [hs] at ih; dsimp only; intro σ; simp [ih σ]
        | some res =>
          rcases res with ⟨σ₁, a₁, out⟩
          rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
          cases out <;> dsimp only
          · exact ⟨by simp, fun _ heq => by cases heq; simp [dynExprStoreFreeParam, h.1, hout _ rfl], fun σ => by simp [hσ σ]⟩
          · exact ⟨by simp, (fun _ heq => nomatch heq), fun σ => by simp [hσ σ]⟩
    · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
      exact fun _ => by simp

theorem dynExprListStoreFreeParam_dynStepArgList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    (σ₀ : DynStore) (a₀ : Nat) :
    ∀ (es : List DynExpr),
      dynExprListStoreFreeParam allowLocVals defPure es = true →
      DynArgStepPureSpec allowLocVals defPure Δ D σ₀ a₀ es (dynStepArgList Δ D σ₀ a₀ es)
  | [], _ => fun _ => rfl
  | e :: rest, h => by
    simp only [dynExprListStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepArgList
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte]
      have ih := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ rest h.2
      cases hs : dynStepArgList Δ D σ₀ a₀ rest with
      | allVals => rw [hs] at ih; intro σ; simp [dynStepArgList, hv, ih σ]
      | stepped σ₁ a₁ vs e' rest' =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [dynExprListStoreFreeParam, h.1, hsf], fun σ => by simp [dynStepArgList, hv, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [dynStepArgList, hv, hσ σ]⟩
      | stuck =>
        rw [hs] at ih; intro σ; simp [dynStepArgList, hv, ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ e h.1
      cases hs : dynStepFn Δ D σ₀ a₀ e with
      | none => rw [hs] at ih; intro σ; simp [dynStepArgList, hv, ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step e' =>
          exact ⟨by simp, by simp [dynExprListStoreFreeParam, hout e' rfl, h.2],
            fun σ => by simp [dynStepArgList, hv, hσ σ]⟩
        | err err optV =>
          exact ⟨by simp, fun σ => by simp [dynStepArgList, hv, hσ σ]⟩

theorem dynExprFieldsStoreFreeParam_dynStepFieldList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    (σ₀ : DynStore) (a₀ : Nat) :
    ∀ (fs : List (PString × DynExpr)),
      dynExprFieldsStoreFreeParam allowLocVals defPure fs = true →
      DynFieldStepPureSpec allowLocVals defPure Δ D σ₀ a₀ fs (dynStepFieldList Δ D σ₀ a₀ fs)
  | [], _ => fun _ => rfl
  | (k, e) :: rest, h => by
    simp only [dynExprFieldsStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepFieldList
    by_cases hv : isDynVal e = true
    · simp only [hv, ↓reduceIte]
      have ih := dynExprFieldsStoreFreeParam_dynStepFieldList_pure allowLocVals Δ hDefs σ₀ a₀ rest h.2
      cases hs : dynStepFieldList Δ D σ₀ a₀ rest with
      | allVals => rw [hs] at ih; intro σ; simp [dynStepFieldList, hv, ih σ]
      | stepped σ₁ a₁ vfs fk e' rest' =>
        rw [hs] at ih; rcases ih with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [dynExprFieldsStoreFreeParam, h.1, hsf], fun σ => by simp [dynStepFieldList, hv, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hs] at ih; rcases ih with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [dynStepFieldList, hv, hσ σ]⟩
      | stuck =>
        rw [hs] at ih; intro σ; simp [dynStepFieldList, hv, ih σ]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ih := dynExprStoreFreeParam_dynStepFn_pure allowLocVals Δ hDefs σ₀ a₀ e h.1
      cases hs : dynStepFn Δ D σ₀ a₀ e with
      | none => rw [hs] at ih; intro σ; simp [dynStepFieldList, hv, ih σ]
      | some res =>
        rcases res with ⟨σ₁, a₁, out⟩
        rw [hs] at ih; rcases ih with ⟨rfl, hout, hσ⟩
        cases out with
        | step e' =>
          exact ⟨by simp, by simp [dynExprFieldsStoreFreeParam, hout e' rfl, h.2],
            fun σ => by simp [dynStepFieldList, hv, hσ σ]⟩
        | err err optV =>
          exact ⟨by simp, fun σ => by simp [dynStepFieldList, hv, hσ σ]⟩

theorem dynExprRowsStoreFreeParam_dynStepRowList_pure
    (allowLocVals : Bool) (Δ : Adts) {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    (σ₀ : DynStore) (a₀ : Nat) :
    ∀ (rows : List (List DynExpr)),
      dynExprRowsStoreFreeParam allowLocVals defPure rows = true →
      DynRowStepPureSpec allowLocVals defPure Δ D σ₀ a₀ rows (dynStepRowList Δ D σ₀ a₀ rows)
  | [], _ => fun _ => rfl
  | r :: rs, h => by
    simp only [dynExprRowsStoreFreeParam, Bool.and_eq_true] at h
    unfold dynStepRowList
    have ihr := dynExprListStoreFreeParam_dynStepArgList_pure allowLocVals Δ hDefs σ₀ a₀ r h.1
    cases hsr : dynStepArgList Δ D σ₀ a₀ r with
    | allVals =>
      rw [hsr] at ihr
      have ihs := dynExprRowsStoreFreeParam_dynStepRowList_pure allowLocVals Δ hDefs σ₀ a₀ rs h.2
      cases hss : dynStepRowList Δ D σ₀ a₀ rs with
      | allVals => rw [hss] at ihs; intro σ; simp [dynStepRowList, ihr σ, ihs σ]
      | stepped σ₁ a₁ vrows vs e' restCells restRows =>
        rw [hss] at ihs; rcases ihs with ⟨rfl, hsf, hσ⟩
        exact ⟨by simp, by simp [dynExprRowsStoreFreeParam, h.1, hsf],
          fun σ => by simp [dynStepRowList, ihr σ, hσ σ]⟩
      | errored σ₁ a₁ err optV =>
        rw [hss] at ihs; rcases ihs with ⟨rfl, hσ⟩
        exact ⟨by simp, fun σ => by simp [dynStepRowList, ihr σ, hσ σ]⟩
      | stuck =>
        rw [hss] at ihs; intro σ; simp [dynStepRowList, ihr σ, ihs σ]
    | stepped σ₁ a₁ vs e' restCells =>
      rw [hsr] at ihr; rcases ihr with ⟨rfl, hsf, hσ⟩
      exact ⟨by simp, by simp [dynExprRowsStoreFreeParam, hsf, h.2],
        fun σ => by simp [dynStepRowList, hσ σ]⟩
    | errored σ₁ a₁ err optV =>
      rw [hsr] at ihr; rcases ihr with ⟨rfl, hσ⟩
      exact ⟨by simp, fun σ => by simp [dynStepRowList, hσ σ]⟩
    | stuck =>
      rw [hsr] at ihr; intro σ; simp [dynStepRowList, ihr σ]
end

theorem dynExprStoreFreeGiven_dynStepFn_pure
    {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {σ₀ σ₁ : DynStore} {a₀ a₁ : Nat} {e : DynExpr} {out : DynStepOutcome}
    (he : dynExprStoreFreeGiven defPure e = true)
    (hstep : dynStepFn Δ D σ₀ a₀ e = some (σ₁, a₁, out)) :
    σ₁ = σ₀ ∧
    (∀ e₁, out = .step e₁ → dynExprStoreFreeGiven defPure e₁ = true) ∧
    (∀ σ : DynStore, dynStepFn Δ D σ a₀ e = some (σ, a₁, out)) := by
  have he' : dynExprStoreFreeParam false defPure e = true := by
    rw [dynExprStoreFreeParam_false_eq]; exact he
  have hp := dynExprStoreFreeParam_dynStepFn_pure false Δ hDefs σ₀ a₀ e he'
  rw [hstep] at hp
  rcases hp with ⟨hσ, hout, hall⟩
  refine ⟨hσ, fun e₁ he₁ => ?_, hall⟩
  rw [← dynExprStoreFreeParam_false_eq]
  exact hout e₁ he₁

theorem rtDynStoreFree_dynStepFn_pure
    {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {σ₀ σ₁ : DynStore} {a₀ a₁ : Nat} {e : DynExpr} {out : DynStepOutcome}
    (he : rtDynStoreFree defPure e = true)
    (hstep : dynStepFn Δ D σ₀ a₀ e = some (σ₁, a₁, out)) :
    σ₁ = σ₀ ∧
    (∀ e₁, out = .step e₁ → rtDynStoreFree defPure e₁ = true) ∧
    (∀ σ : DynStore, dynStepFn Δ D σ a₀ e = some (σ, a₁, out)) := by
  have hp := dynExprStoreFreeParam_dynStepFn_pure true Δ hDefs σ₀ a₀ e he
  rw [hstep] at hp
  exact hp

theorem dynStepFnStar_to_pureRed_of_rtDynStoreFree
    {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {σ₀ σ₁ : DynStore} {a₀ a₁ : Nat} {e v : DynExpr}
    (he : rtDynStoreFree defPure e = true)
    (hstar : DynStepFnStar Δ D σ₀ a₀ e σ₁ a₁ v) :
    σ₁ = σ₀ ∧ PureRed Δ D a₀ e a₁ v := by
  induction hstar with
  | refl _ alloc e0 =>
    exact ⟨by simp, .refl alloc e0⟩
  | head hnv hstep _ ih =>
    obtain ⟨rfl, hout, hall⟩ := rtDynStoreFree_dynStepFn_pure hDefs he hstep
    obtain ⟨rfl, hred⟩ := ih (hout _ rfl)
    exact ⟨by simp, .head hnv hall hred⟩

theorem dynStepFnStar_to_pureRed_of_storeFree
    {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {σ₀ σ₁ : DynStore} {a₀ a₁ : Nat} {e v : DynExpr}
    (he : dynExprStoreFreeGiven defPure e = true)
    (hstar : DynStepFnStar Δ D σ₀ a₀ e σ₁ a₁ v) :
    σ₁ = σ₀ ∧ PureRed Δ D a₀ e a₁ v :=
  dynStepFnStar_to_pureRed_of_rtDynStoreFree hDefs (dynExprStoreFreeGiven_implies_param true defPure he) hstar

end StaticPyretVerify
