import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Prim
import StaticPyret.Semantics

namespace StaticPyret

inductive ArgStepResult where
  | allVals : ArgStepResult
  | stepped : Nat → List Expr → Expr → List Expr → ArgStepResult
  | errored : Nat → DynErr → ArgStepResult
  | stuck   : ArgStepResult
  deriving Repr, BEq, Inhabited

inductive FieldStepResult where
  | allVals : FieldStepResult
  | stepped : Nat → List (String × Expr) → String → Expr → List (String × Expr) → FieldStepResult
  | errored : Nat → DynErr → FieldStepResult
  | stuck   : FieldStepResult
  deriving Repr, BEq, Inhabited

mutual
def stepFn (Δ : Adts) (D : Defs) (alloc : Nat) : Expr → Option (Nat × StepOutcome)
  | .bvar _ => none
  | .gvar i =>
    match D[i]? with
    | some d => some (alloc, .step d.body)
    | none => none
  | .lit _ => none
  | .lam _ _ => none
  | .recLam _ _ _ _ => none
  | .methVal _ _ _ => none
  | .tyLam _ => none
  | .letrec sig bodies body =>
    some (alloc, .step (substList Δ (mkRecLams sig bodies) body))
  | .fold muTy e =>
    if isVal e then none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.fold muTy e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .unfold e =>
    if isVal e then
      match e with
      | .fold _ v =>
        if isVal v then some (alloc, .step v) else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.unfold e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tyApp e argTy =>
    if isVal e then
      match e with
      | .tyLam body => some (alloc, .step (substTyExpr0 argTy body))
      | .recLam sig bodies idx tyArgs =>
        match sig[idx]? with
        | some (ar, _, _) =>
          if tyArgs.length < ar then
            some (alloc, .step (.recLam sig bodies idx (tyArgs ++ [argTy])))
          else none
        | none => none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.tyApp e' argTy))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tuple optId es =>
    match stepArgList Δ D alloc es with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.tuple (some alloc) es))
      | some _ => none
    | .stepped alloc' vs e' rest => some (alloc', .step (.tuple optId (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .tupleGet e idx =>
    if isVal e then
      match e with
      | .tuple (some _) vs =>
        if isValList vs then
          match vs[idx]? with
          | some v => some (alloc, .step v)
          | none => none
        else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.tupleGet e' idx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .record optId fs =>
    match stepFieldList Δ D alloc fs with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.record (some alloc) fs))
      | some _ => none
    | .stepped alloc' vfs k e' rest => some (alloc', .step (.record optId (vfs ++ (k, e') :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .getField e k =>
    if isVal e then
      match e with
      | .record (some id) vfs =>
        if isValFields vfs then
          match lookupFieldExpr vfs k with
          | some (.methVal selfTy ps body) =>
            some (alloc, .step (bindMethodSelf Δ D (.record (some id) vfs) selfTy ps body))
          | some fv => some (alloc, .step fv)
          | none => some (alloc, .err .fieldNotFound)
        else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.getField e' k))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .adtCtor adtId varIdx tyArgs optId args =>
    match stepArgList Δ D alloc args with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.adtCtor adtId varIdx tyArgs (some alloc) args))
      | some _ => none
    | .stepped alloc' vs e' rest =>
      some (alloc', .step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    if isVal scrut then
      match scrut with
      | .adtCtor _ varIdx _ (some _) vs =>
        if isValList vs then
          match findCasesBranch branches varIdx with
          | some body => some (alloc, .step (substList Δ vs body))
          | none =>
            match elseBr with
            | some elseE => some (alloc, .step elseE)
            | none => none
        else none
      | _ => none
    else
      match stepFn Δ D alloc scrut with
      | some (alloc', .step scrut') =>
        some (alloc', .step (.cases_ adtId tyArgs retTy scrut' branches elseBr))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .isAdt adtId e =>
    if isVal e then
      some (alloc, .step (.lit (.bool (isAdtMatch adtId e))))
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.isAdt adtId e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .isVariant adtId varIdx e =>
    if isVal e then
      some (alloc, .step (.lit (.bool (isVariantMatch adtId varIdx e))))
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.isVariant adtId varIdx e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .app fn args =>
    if isVal fn then
      match stepArgList Δ D alloc args with
      | .allVals =>
        match fn with
        | .lam ps body =>
          if args.length == ps.length then
            some (alloc, .step (substList Δ args body))
          else none
        | .recLam sig bodies idx tyArgs =>
          if sig.length == bodies.length then
            match sig[idx]?, bodies[idx]? with
            | some (ar, ps, _), some fbody =>
              if tyArgs.length == ar && args.length == ps.length then
                some (alloc, .step (substList Δ (args ++ mkRecLams sig bodies) (applyTyArgsExpr ar tyArgs fbody)))
              else none
            | _, _ => none
          else none
        | _ => none
      | .stepped alloc' vs e' rest => some (alloc', .step (.app fn (vs ++ e' :: rest)))
      | .errored alloc' err => some (alloc', .err err)
      | .stuck => none
    else
      match stepFn Δ D alloc fn with
      | some (alloc', .step fn') => some (alloc', .step (.app fn' args))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .primApp p args =>
    match stepArgList Δ D alloc args with
    | .allVals =>
      match δ_step Δ p args with
      | some (.ok v') => some (alloc, .step v')
      | some (.error err) => some (alloc, .err err)
      | none => none
    | .stepped alloc' vs e' rest => some (alloc', .step (.primApp p (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .let_ ty val body =>
    if isVal val then
      some (alloc, .step (substList Δ [val] body))
    else
      match stepFn Δ D alloc val with
      | some (alloc', .step val') => some (alloc', .step (.let_ ty val' body))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .if_ cond tBr eBr =>
    if isVal cond then
      match cond with
      | .lit (.bool true) => some (alloc, .step tBr)
      | .lit (.bool false) => some (alloc, .step eBr)
      | _ => none
    else
      match stepFn Δ D alloc cond with
      | some (alloc', .step cond') => some (alloc', .step (.if_ cond' tBr eBr))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .seq e1 e2 =>
    if isVal e1 then
      some (alloc, .step e2)
    else
      match stepFn Δ D alloc e1 with
      | some (alloc', .step e1') => some (alloc', .step (.seq e1' e2))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .sub e T =>
    if isVal e then
      some (alloc, .step e)
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.sub e' T))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .raise e =>
    if isVal e then
      some (alloc, .err .userRaise)
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.raise e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none

def stepArgList (Δ : Adts) (D : Defs) (alloc : Nat) : List Expr → ArgStepResult
  | [] => .allVals
  | e :: es =>
    if isVal e then
      match stepArgList Δ D alloc es with
      | .allVals => .allVals
      | .stepped alloc' vs e' rest => .stepped alloc' (e :: vs) e' rest
      | .errored alloc' err => .errored alloc' err
      | .stuck => .stuck
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => .stepped alloc' [] e' es
      | some (alloc', .err err) => .errored alloc' err
      | none => .stuck

def stepFieldList (Δ : Adts) (D : Defs) (alloc : Nat) : List (String × Expr) → FieldStepResult
  | [] => .allVals
  | (k, e) :: fs =>
    if isVal e then
      match stepFieldList Δ D alloc fs with
      | .allVals => .allVals
      | .stepped alloc' vfs fk e' rest => .stepped alloc' ((k, e) :: vfs) fk e' rest
      | .errored alloc' err => .errored alloc' err
      | .stuck => .stuck
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => .stepped alloc' [] k e' fs
      | some (alloc', .err err) => .errored alloc' err
      | none => .stuck
end

theorem isValList_to_forall : ∀ {vs : List Expr}, isValList vs = true → ∀ v ∈ vs, isVal v = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp [isValList] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isValList_to_forall h.2 _ hrest

theorem forall_to_isValList : ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) → isValList vs = true
  | [], _ => rfl
  | v :: vs, hall => by
    simp [isValList, hall v List.mem_cons_self,
      forall_to_isValList (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem isValFields_to_forall :
    ∀ {vfs : List (String × Expr)}, isValFields vfs = true → ∀ p ∈ vfs, isVal p.2 = true
  | [], _, _, hm => by cases hm
  | (_, _) :: _, h, _, hm => by
    simp [isValFields] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isValFields_to_forall h.2 _ hrest

theorem forall_to_isValFields :
    ∀ {vfs : List (String × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) → isValFields vfs = true
  | [], _ => rfl
  | (k, v) :: vfs, hall => by
    simp [isValFields, hall (k, v) List.mem_cons_self,
      forall_to_isValFields (fun p hp => hall p (List.mem_cons_of_mem _ hp))]

private def ArgStepSpec (Δ : Adts) (D : Defs) (alloc : Nat) (es : List Expr) : ArgStepResult → Prop
  | .allVals => ∀ v ∈ es, isVal v = true
  | .stepped alloc' vs e' rest =>
    ∃ e0, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D alloc e0 alloc' (.step e')
  | .errored alloc' err =>
    ∃ vs e0 rest, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D alloc e0 alloc' (.err err)
  | .stuck => True

private def FieldStepSpec (Δ : Adts) (D : Defs) (alloc : Nat) (fs : List (String × Expr)) :
    FieldStepResult → Prop
  | .allVals => ∀ p ∈ fs, isVal p.2 = true
  | .stepped alloc' vfs k e' rest =>
    ∃ e0, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D alloc e0 alloc' (.step e')
  | .errored alloc' err =>
    ∃ vfs k e0 rest, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D alloc e0 alloc' (.err err)
  | .stuck => True

mutual
theorem stepFn_sound_main {Δ : Adts} {D : Defs} :
    ∀ {alloc : Nat} {e : Expr} {alloc' : Nat} {out : StepOutcome},
      stepFn Δ D alloc e = some (alloc', out) → Step Δ D alloc e alloc' out
  | _, .bvar _, _, _, h => by simp [stepFn] at h
  | _, .gvar i, _, _, h => by
    unfold stepFn at h
    cases hd : D[i]? with
    | none => simp [hd] at h
    | some d => simp [hd] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_gvar hd
  | _, .lit _, _, _, h => by simp [stepFn] at h
  | _, .lam _ _, _, _, h => by simp [stepFn] at h
  | _, .recLam _ _ _ _, _, _, h => by simp [stepFn] at h
  | _, .methVal _ _ _, _, _, h => by simp [stepFn] at h
  | _, .tyLam _, _, _, h => by simp [stepFn] at h
  | _, .letrec _ _ _, _, _, h => by
    unfold stepFn at h; cases h; exact .s_letrec
  | alloc, .fold muTy e, _, _, h => by
    unfold stepFn at h
    split at h
    · cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_fold_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_fold_err (stepFn_sound_main hs)
  | alloc, .unfold e, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | fold muTy v =>
        simp only at h
        split at h
        · rename_i hv
          cases h
          exact .s_unfold_val hv
        · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_unfold_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_unfold_err (stepFn_sound_main hs)
  | alloc, .tyApp e argTy, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | tyLam body =>
        cases h; exact .s_tyApp_tyLam
      | recLam sig bodies idx tyArgs =>
        simp only at h
        cases hsig : sig[idx]? with
        | none => simp [hsig] at h
        | some entry =>
          rcases entry with ⟨ar, ps, rt⟩
          simp only [hsig] at h
          split at h
          · rename_i hlt
            cases h
            exact .s_tyApp_recLam hsig hlt
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tyApp_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tyApp_err (stepFn_sound_main hs)
  | alloc, .tuple optId es, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc es
    cases hres : stepArgList Δ D alloc es with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_tuple_alloc hspec
      | some _ => cases h
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .tupleGet e idx, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | tuple optId vs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvl
            cases hget : vs[idx]? with
            | none => simp [hget] at h
            | some v =>
              simp [hget] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_tupleGet_val (isValList_to_forall hvl) hget
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tupleGet_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tupleGet_err (stepFn_sound_main hs)
  | alloc, .record optId fs, _, _, h => by
    unfold stepFn at h
    have hspec := stepFieldList_spec Δ D alloc fs
    cases hres : stepFieldList Δ D alloc fs with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_record_alloc hspec
      | some _ => cases h
    | stepped a1 vfs k e' rest =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_step hvfs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨vfs, k, e0, rest, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_err hvfs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .getField e k, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | record optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            have hvfs := isValFields_to_forall hvf
            cases hlk : lookupFieldExpr vfs k with
            | none =>
              simp [hlk] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_getField_missing hvfs hlk
            | some fv =>
              simp only [hlk] at h
              cases fv with
              | methVal selfTy ps body =>
                cases h
                exact .s_getField_meth hvfs hlk
              | _ =>
                cases h
                exact .s_getField_val hvfs hlk (fun _ _ _ hc => by cases hc)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_getField_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_getField_err (stepFn_sound_main hs)
  | alloc, .adtCtor adtId varIdx tyArgs optId args, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc args
    cases hres : stepArgList Δ D alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_adtCtor_alloc hspec
      | some _ => cases h
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .cases_ adtId tyArgs retTy scrut branches elseBr, _, _, h => by
    unfold stepFn at h
    split at h
    · cases scrut with
      | adtCtor cAdtId varIdx cTyArgs optId vs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvl
            have hvs := isValList_to_forall hvl
            cases hbr : findCasesBranch branches varIdx with
            | some body =>
              simp [hbr] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_cases_match hvs hbr
            | none =>
              simp only [hbr] at h
              cases elseBr with
              | none => cases h
              | some elseE =>
                cases h
                exact .s_cases_else hvs hbr
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc scrut with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outS⟩
        cases outS with
        | step scrut' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_cases_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_cases_err (stepFn_sound_main hs)
  | alloc, .isAdt adtId e, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isAdt_val hv
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isAdt_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isAdt_err (stepFn_sound_main hs)
  | alloc, .isVariant adtId varIdx e, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isVariant_val hv
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isVariant_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isVariant_err (stepFn_sound_main hs)
  | alloc, .app fn args, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvFn
      have hspec := stepArgList_spec Δ D alloc args
      cases hres : stepArgList Δ D alloc args with
      | allVals =>
        rw [hres] at h hspec
        cases fn with
        | lam ps body =>
          simp only at h
          split at h
          · rename_i hlenB
            cases h
            exact .s_app_lam hspec (LawfulBEq.eq_of_beq hlenB)
          · cases h
        | recLam sig bodies idx tyArgs =>
          simp only at h
          split at h
          · rename_i hlenSB
            cases hsig : sig[idx]? with
            | none => simp [hsig] at h
            | some entry =>
              rcases entry with ⟨ar, ps, rt⟩
              cases hbody : bodies[idx]? with
              | none => simp [hsig, hbody] at h
              | some fbody =>
                simp only [hsig, hbody] at h
                split at h
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  cases h
                  exact .s_app_recLam hspec (LawfulBEq.eq_of_beq hlenSB) hsig hbody hcond.1 hcond.2
                · cases h
          · cases h
        | _ => cases h
      | stepped a1 vs e' rest =>
        rw [hres] at h hspec
        obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_step hvFn hvs hs0
      | errored a1 err =>
        rw [hres] at h hspec
        obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_err hvFn hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : stepFn Δ D alloc fn with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outFn⟩
        cases outFn with
        | step fn' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_app_fn_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_app_fn_err (stepFn_sound_main hs)
  | alloc, .primApp p args, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc args
    cases hres : stepArgList Δ D alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases hδ : δ_step Δ p args with
      | none => simp [hδ] at h
      | some r =>
        cases r with
        | ok v' =>
          simp [hδ] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_prim_ok hspec hδ
        | error err =>
          simp [hδ] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_prim_err hspec hδ
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .let_ ty val body, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_let_val hv
    · cases hs : stepFn Δ D alloc val with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outV⟩
        cases outV with
        | step val' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_let_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_let_err (stepFn_sound_main hs)
  | alloc, .if_ cond tBr eBr, _, _, h => by
    unfold stepFn at h
    split at h
    · cases cond with
      | lit l =>
        cases l with
        | bool b =>
          cases b with
          | true => cases h; exact .s_if_true
          | false => cases h; exact .s_if_false
        | _ => cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc cond with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outC⟩
        cases outC with
        | step cond' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_if_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_if_err (stepFn_sound_main hs)
  | alloc, .seq e1 e2, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_seq_val hv
    · cases hs : stepFn Δ D alloc e1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out1⟩
        cases out1 with
        | step e1' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_seq_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_seq_err (stepFn_sound_main hs)
  | alloc, .sub e0 T, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_sub_val hv
    · cases hs : stepFn Δ D alloc e0 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out0⟩
        cases out0 with
        | step e0' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_sub_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_sub_err (stepFn_sound_main hs)
  | alloc, .raise e0, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_raise_val hv
    · cases hs : stepFn Δ D alloc e0 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out0⟩
        cases out0 with
        | step e0' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_raise_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_raise_err (stepFn_sound_main hs)

theorem stepArgList_spec (Δ : Adts) (D : Defs) (alloc : Nat) :
    ∀ (es : List Expr), ArgStepSpec Δ D alloc es (stepArgList Δ D alloc es)
  | [] => fun _ hv => by cases hv
  | e :: rest => by
    unfold stepArgList
    split
    · rename_i hvE
      have hspec := stepArgList_spec Δ D alloc rest
      cases hres : stepArgList Δ D alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec v hmem
      | stepped alloc' vs e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | errored alloc' err =>
        rw [hres] at hspec
        obtain ⟨vs, e0, rest', rfl, hvs, hs0⟩ := hspec
        refine ⟨e :: vs, e0, rest', rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | stuck => trivial
    · cases hs : stepFn Δ D alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hv => by cases hv), stepFn_sound_main hs⟩
        | err err =>
          exact ⟨[], e, rest, rfl, (fun _ hv => by cases hv), stepFn_sound_main hs⟩

theorem stepFieldList_spec (Δ : Adts) (D : Defs) (alloc : Nat) :
    ∀ (fs : List (String × Expr)), FieldStepSpec Δ D alloc fs (stepFieldList Δ D alloc fs)
  | [] => fun _ hp => by cases hp
  | (k, e) :: rest => by
    unfold stepFieldList
    split
    · rename_i hvE
      have hspec := stepFieldList_spec Δ D alloc rest
      cases hres : stepFieldList Δ D alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec p hmem
      | stepped alloc' vfs fk e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | errored alloc' err =>
        rw [hres] at hspec
        obtain ⟨vfs, fk, e0, rest', rfl, hvfs, hs0⟩ := hspec
        refine ⟨(k, e) :: vfs, fk, e0, rest', rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | stuck => trivial
    · cases hs : stepFn Δ D alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hp => by cases hp), stepFn_sound_main hs⟩
        | err err =>
          exact ⟨[], k, e, rest, rfl, (fun _ hp => by cases hp), stepFn_sound_main hs⟩
end

theorem stepFn_sound {Δ : Adts} {D : Defs} {alloc alloc' : Nat} {e : Expr} {out : StepOutcome}
    (h : stepFn Δ D alloc e = some (alloc', out)) : Step Δ D alloc e alloc' out :=
  stepFn_sound_main h

inductive EvalResult where
  | val       : Expr → EvalResult
  | dynErr    : DynErr → EvalResult
  | outOfFuel : EvalResult
  | stuck     : EvalResult
  deriving Repr, BEq, Inhabited

def evalSteps : Nat → Adts → Defs → Nat → Expr → EvalResult
  | 0, _, _, _, e =>
    if isVal e then .val e else .outOfFuel
  | fuel + 1, Δ, D, alloc, e =>
    if isVal e then .val e
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => evalSteps fuel Δ D alloc' e'
      | some (_, .err err) => .dynErr err
      | none => .stuck

end StaticPyret
