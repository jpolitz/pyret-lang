import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Prim
import StaticPyret.Semantics

namespace StaticPyret

inductive ArgStepResult where
  | allVals : ArgStepResult
  | stepped : List Expr → Expr → List Expr → ArgStepResult
  | errored : DynErr → ArgStepResult
  | stuck   : ArgStepResult
  deriving Repr, BEq, Inhabited

mutual
def stepFn (Δ : Defs) : Expr → Option StepOutcome
  | .bvar _ => none
  | .gvar i =>
    match Δ[i]? with
    | some d => some (.step d.body)
    | none => none
  | .lit _ => none
  | .lam _ _ => none
  | .recLam _ _ _ => none
  | .letrec sig bodies body =>
    some (.step (substList (mkRecLams sig bodies) body))
  | .app fn args =>
    if isVal fn then
      match stepArgList Δ args with
      | .allVals =>
        match fn with
        | .lam ps body =>
          if args.length == ps.length then
            some (.step (substList args body))
          else none
        | .recLam sig bodies idx =>
          if sig.length == bodies.length then
            match sig[idx]?, bodies[idx]? with
            | some (ps, _), some fbody =>
              if args.length == ps.length then
                some (.step (substList (args ++ mkRecLams sig bodies) fbody))
              else none
            | _, _ => none
          else none
        | _ => none
      | .stepped vs e' rest => some (.step (.app fn (vs ++ e' :: rest)))
      | .errored err => some (.err err)
      | .stuck => none
    else
      match stepFn Δ fn with
      | some (.step fn') => some (.step (.app fn' args))
      | some (.err err) => some (.err err)
      | none => none
  | .primApp p args =>
    match stepArgList Δ args with
    | .allVals =>
      match δ_step p args with
      | some (.ok v') => some (.step v')
      | some (.error err) => some (.err err)
      | none => none
    | .stepped vs e' rest => some (.step (.primApp p (vs ++ e' :: rest)))
    | .errored err => some (.err err)
    | .stuck => none
  | .let_ ty val body =>
    if isVal val then
      some (.step (substList [val] body))
    else
      match stepFn Δ val with
      | some (.step val') => some (.step (.let_ ty val' body))
      | some (.err err) => some (.err err)
      | none => none
  | .if_ cond tBr eBr =>
    if isVal cond then
      match cond with
      | .lit (.bool true) => some (.step tBr)
      | .lit (.bool false) => some (.step eBr)
      | _ => none
    else
      match stepFn Δ cond with
      | some (.step cond') => some (.step (.if_ cond' tBr eBr))
      | some (.err err) => some (.err err)
      | none => none
  | .seq e1 e2 =>
    if isVal e1 then
      some (.step e2)
    else
      match stepFn Δ e1 with
      | some (.step e1') => some (.step (.seq e1' e2))
      | some (.err err) => some (.err err)
      | none => none
  | .sub e T =>
    if isVal e then
      some (.step e)
    else
      match stepFn Δ e with
      | some (.step e') => some (.step (.sub e' T))
      | some (.err err) => some (.err err)
      | none => none
  | .raise e =>
    if isVal e then
      some (.err .userRaise)
    else
      match stepFn Δ e with
      | some (.step e') => some (.step (.raise e'))
      | some (.err err) => some (.err err)
      | none => none
termination_by e => sizeOf e

def stepArgList (Δ : Defs) : List Expr → ArgStepResult
  | [] => .allVals
  | e :: es =>
    if isVal e then
      match stepArgList Δ es with
      | .allVals => .allVals
      | .stepped vs e' rest => .stepped (e :: vs) e' rest
      | .errored err => .errored err
      | .stuck => .stuck
    else
      match stepFn Δ e with
      | some (.step e') => .stepped [] e' es
      | some (.err err) => .errored err
      | none => .stuck
termination_by es => sizeOf es
end

private def ArgStepSpec (Δ : Defs) (es : List Expr) : ArgStepResult → Prop
  | .allVals => ∀ v ∈ es, isVal v = true
  | .stepped vs e' rest =>
    ∃ e0, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ e0 (.step e')
  | .errored err =>
    ∃ vs e0 rest, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ e0 (.err err)
  | .stuck => True

private theorem stepFn_sound_aux (Δ : Defs) :
    ∀ n : Nat,
      (∀ e out, sizeOf e ≤ n → stepFn Δ e = some out → Step Δ e out) ∧
      (∀ es, sizeOf es ≤ n → ArgStepSpec Δ es (stepArgList Δ es))
  | 0 =>
    ⟨fun e _ hsz _ => by cases e <;> simp +arith at hsz,
     fun es hsz => by
       cases es with
       | nil =>
         unfold stepArgList ArgStepSpec
         intro _ hv; cases hv
       | cons _ _ => simp +arith at hsz⟩
  | n + 1 => by
    obtain ⟨ihE, ihArgs⟩ := stepFn_sound_aux Δ n
    refine ⟨?_, ?_⟩
    · intro e out hsz h
      cases e with
      | bvar _ => simp [stepFn] at h
      | gvar i =>
        unfold stepFn at h
        cases hd : Δ[i]? with
        | none => simp [hd] at h
        | some d =>
          simp [hd] at h
          cases h
          exact .s_gvar hd
      | lit _ => simp [stepFn] at h
      | lam _ _ => simp [stepFn] at h
      | recLam _ _ _ => simp [stepFn] at h
      | letrec sig bodies body =>
        unfold stepFn at h
        cases h
        exact .s_letrec
      | app fn args =>
        unfold stepFn at h
        have hsFn : sizeOf fn ≤ n := by simp +arith at hsz; omega
        have hsArgs : sizeOf args ≤ n := by simp +arith at hsz; omega
        split at h
        · rename_i hvFn
          have hspec := ihArgs args hsArgs
          cases hres : stepArgList Δ args with
          | allVals =>
            rw [hres] at h hspec
            simp only at h
            cases fn with
            | lam ps body =>
              simp only at h
              split at h
              · rename_i hlenB
                cases h
                exact .s_app_lam hspec (LawfulBEq.eq_of_beq hlenB)
              · cases h
            | recLam sig bodies idx =>
              simp only at h
              split at h
              · rename_i hlenSB
                cases hsig : sig[idx]? with
                | none => simp [hsig] at h
                | some pr =>
                  rcases pr with ⟨ps, rt⟩
                  cases hbody : bodies[idx]? with
                  | none => simp [hsig, hbody] at h
                  | some fbody =>
                    simp [hsig, hbody] at h
                    obtain ⟨hlenArgs, rfl⟩ := h
                    exact .s_app_recLam hspec
                      (LawfulBEq.eq_of_beq hlenSB) hsig hbody hlenArgs
              · cases h
            | _ => simp at h
          | stepped vs e' rest =>
            rw [hres] at h hspec
            cases h
            obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
            exact .s_app_arg_step hvFn hvs hs0
          | errored err =>
            rw [hres] at h hspec
            cases h
            obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
            exact .s_app_arg_err hvFn hvs hs0
          | stuck =>
            rw [hres] at h
            cases h
        · cases hs : stepFn Δ fn with
          | none => simp [hs] at h
          | some outFn =>
            cases outFn with
            | step fn' =>
              simp [hs] at h
              cases h
              exact .s_app_fn_step (ihE fn (.step fn') hsFn hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_app_fn_err (ihE fn (.err err) hsFn hs)
      | primApp p args =>
        unfold stepFn at h
        have hsArgs : sizeOf args ≤ n := by simp +arith at hsz; omega
        have hspec := ihArgs args hsArgs
        cases hres : stepArgList Δ args with
        | allVals =>
          rw [hres] at h hspec
          simp only at h
          cases hδ : δ_step p args with
          | none => simp [hδ] at h
          | some r =>
            cases r with
            | ok v' =>
              simp [hδ] at h
              cases h
              exact .s_prim_ok hspec hδ
            | error err =>
              simp [hδ] at h
              cases h
              exact .s_prim_err hspec hδ
        | stepped vs e' rest =>
          rw [hres] at h hspec
          cases h
          obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
          exact .s_prim_arg_step hvs hs0
        | errored err =>
          rw [hres] at h hspec
          cases h
          obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
          exact .s_prim_arg_err hvs hs0
        | stuck =>
          rw [hres] at h
          cases h
      | let_ ty val body =>
        unfold stepFn at h
        have hsVal : sizeOf val ≤ n := by simp +arith at hsz; omega
        split at h
        · rename_i hv
          cases h
          exact .s_let_val hv
        · cases hs : stepFn Δ val with
          | none => simp [hs] at h
          | some outVal =>
            cases outVal with
            | step val' =>
              simp [hs] at h
              cases h
              exact .s_let_step (ihE val (.step val') hsVal hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_let_err (ihE val (.err err) hsVal hs)
      | if_ cond tBr eBr =>
        unfold stepFn at h
        have hsCond : sizeOf cond ≤ n := by simp +arith at hsz; omega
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
        · cases hs : stepFn Δ cond with
          | none => simp [hs] at h
          | some outC =>
            cases outC with
            | step cond' =>
              simp [hs] at h
              cases h
              exact .s_if_step (ihE cond (.step cond') hsCond hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_if_err (ihE cond (.err err) hsCond hs)
      | seq e1 e2 =>
        unfold stepFn at h
        have hs1 : sizeOf e1 ≤ n := by simp +arith at hsz; omega
        split at h
        · rename_i hv
          cases h
          exact .s_seq_val hv
        · cases hs : stepFn Δ e1 with
          | none => simp [hs] at h
          | some out1 =>
            cases out1 with
            | step e1' =>
              simp [hs] at h
              cases h
              exact .s_seq_step (ihE e1 (.step e1') hs1 hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_seq_err (ihE e1 (.err err) hs1 hs)
      | sub e0 T =>
        unfold stepFn at h
        have hs0 : sizeOf e0 ≤ n := by simp +arith at hsz; omega
        split at h
        · rename_i hv
          cases h
          exact .s_sub_val hv
        · cases hs : stepFn Δ e0 with
          | none => simp [hs] at h
          | some out0 =>
            cases out0 with
            | step e0' =>
              simp [hs] at h
              cases h
              exact .s_sub_step (ihE e0 (.step e0') hs0 hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_sub_err (ihE e0 (.err err) hs0 hs)
      | raise e0 =>
        unfold stepFn at h
        have hs0 : sizeOf e0 ≤ n := by simp +arith at hsz; omega
        split at h
        · rename_i hv
          cases h
          exact .s_raise_val hv
        · cases hs : stepFn Δ e0 with
          | none => simp [hs] at h
          | some out0 =>
            cases out0 with
            | step e0' =>
              simp [hs] at h
              cases h
              exact .s_raise_step (ihE e0 (.step e0') hs0 hs)
            | err err =>
              simp [hs] at h
              cases h
              exact .s_raise_err (ihE e0 (.err err) hs0 hs)
    · intro es hsz
      cases es with
      | nil =>
        unfold stepArgList ArgStepSpec
        intro _ hv; cases hv
      | cons e rest =>
        unfold stepArgList
        have hsE : sizeOf e ≤ n := by simp +arith at hsz; omega
        have hsRest : sizeOf rest ≤ n := by simp +arith at hsz; omega
        split
        · rename_i hvE
          have hspec := ihArgs rest hsRest
          cases hres : stepArgList Δ rest with
          | allVals =>
            rw [hres] at hspec
            unfold ArgStepSpec at hspec ⊢
            intro v hv
            cases List.mem_cons.mp hv with
            | inl heq => subst heq; exact hvE
            | inr hmem => exact hspec v hmem
          | stepped vs e' rest' =>
            rw [hres] at hspec
            obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
            refine ⟨e0, rfl, ?_, hs0⟩
            intro v hv
            cases List.mem_cons.mp hv with
            | inl heq => subst heq; exact hvE
            | inr hmem => exact hvs v hmem
          | errored err =>
            rw [hres] at hspec
            obtain ⟨vs, e0, rest', rfl, hvs, hs0⟩ := hspec
            refine ⟨e :: vs, e0, rest', rfl, ?_, hs0⟩
            intro v hv
            cases List.mem_cons.mp hv with
            | inl heq => subst heq; exact hvE
            | inr hmem => exact hvs v hmem
          | stuck => trivial
        · cases hs : stepFn Δ e with
          | none => trivial
          | some outE =>
            cases outE with
            | step e' =>
              exact ⟨e, rfl, (fun _ hv => by cases hv), ihE e (.step e') hsE hs⟩
            | err err =>
              exact ⟨[], e, rest, rfl, (fun _ hv => by cases hv), ihE e (.err err) hsE hs⟩

theorem stepFn_sound {Δ : Defs} {e : Expr} {out : StepOutcome}
    (h : stepFn Δ e = some out) : Step Δ e out :=
  (stepFn_sound_aux Δ (sizeOf e)).1 e out (Nat.le_refl _) h

inductive EvalResult where
  | val       : Expr → EvalResult
  | dynErr    : DynErr → EvalResult
  | outOfFuel : EvalResult
  | stuck     : EvalResult
  deriving Repr, BEq, Inhabited

def evalSteps : Nat → Defs → Expr → EvalResult
  | 0, _, e =>
    if isVal e then .val e else .outOfFuel
  | fuel + 1, Δ, e =>
    if isVal e then .val e
    else
      match stepFn Δ e with
      | some (.step e') => evalSteps fuel Δ e'
      | some (.err err) => .dynErr err
      | none => .stuck

end StaticPyret
