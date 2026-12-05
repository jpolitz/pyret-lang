import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Prim

namespace StaticPyret

def liftRen (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else k + ρ (i - k)

mutual
def rename (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (rename (liftRen ps.length ρ) body)
  | .recLam sig bodies idx => .recLam sig (renameBodies sig sig.length ρ bodies) idx
  | .letrec sig bodies body =>
    .letrec sig (renameBodies sig sig.length ρ bodies) (rename (liftRen sig.length ρ) body)
  | .app fn args => .app (rename ρ fn) (renameExprs ρ args)
  | .primApp p args => .primApp p (renameExprs ρ args)
  | .let_ ty val body => .let_ ty (rename ρ val) (rename (liftRen 1 ρ) body)
  | .if_ c t e => .if_ (rename ρ c) (rename ρ t) (rename ρ e)
  | .seq e1 e2 => .seq (rename ρ e1) (rename ρ e2)
  | .sub e ty => .sub (rename ρ e) ty
  | .raise e => .raise (rename ρ e)

def renameExprs (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => rename ρ e :: renameExprs ρ es

def renameBodies (sig : List (List Ty × Ty)) (nRec : Nat) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => rename (liftRen nRec ρ) b :: renameBodies [] nRec ρ bs
    | s :: ss => rename (liftRen (s.1.length + nRec) ρ) b :: renameBodies ss nRec ρ bs
end

def liftN (k : Nat) (σ : Nat → Expr) (i : Nat) : Expr :=
  if i < k then .bvar i else rename (fun j => j + k) (σ (i - k))

mutual
def subst (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (subst (liftN ps.length σ) body)
  | .recLam sig bodies idx => .recLam sig (substBodies sig sig.length σ bodies) idx
  | .letrec sig bodies body =>
    .letrec sig (substBodies sig sig.length σ bodies) (subst (liftN sig.length σ) body)
  | .app fn args => .app (subst σ fn) (substExprs σ args)
  | .primApp p args => .primApp p (substExprs σ args)
  | .let_ ty val body => .let_ ty (subst σ val) (subst (liftN 1 σ) body)
  | .if_ c t e => .if_ (subst σ c) (subst σ t) (subst σ e)
  | .seq e1 e2 => .seq (subst σ e1) (subst σ e2)
  | .sub e ty => .sub (subst σ e) ty
  | .raise e => .raise (subst σ e)

def substExprs (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => subst σ e :: substExprs σ es

def substBodies (sig : List (List Ty × Ty)) (nRec : Nat) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => subst (liftN nRec σ) b :: substBodies [] nRec σ bs
    | s :: ss => subst (liftN (s.1.length + nRec) σ) b :: substBodies ss nRec σ bs
end

def substEnv (vs : List Expr) (i : Nat) : Expr :=
  if h : i < vs.length then vs[i] else .bvar (i - vs.length)

def substList (vs : List Expr) (e : Expr) : Expr :=
  subst (substEnv vs) e

def mkRecLams (sig : List (List Ty × Ty)) (bodies : List Expr) : List Expr :=
  (List.range sig.length).map (.recLam sig bodies)

inductive StepOutcome where
  | step : Expr → StepOutcome
  | err  : DynErr → StepOutcome
  deriving Repr, BEq, Inhabited

inductive Step (Δ : Defs) : Expr → StepOutcome → Prop where
  | s_gvar {i d} :
      Δ[i]? = some d →
      Step Δ (.gvar i) (.step d.body)
  | s_letrec {sig bodies body} :
      Step Δ (.letrec sig bodies body) (.step (substList (mkRecLams sig bodies) body))
  | s_app_fn_step {fn fn' args} :
      Step Δ fn (.step fn') →
      Step Δ (.app fn args) (.step (.app fn' args))
  | s_app_fn_err {fn args err} :
      Step Δ fn (.err err) →
      Step Δ (.app fn args) (.err err)
  | s_app_arg_step {fn vs e e' rest} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ e (.step e') →
      Step Δ (.app fn (vs ++ e :: rest)) (.step (.app fn (vs ++ e' :: rest)))
  | s_app_arg_err {fn vs e rest err} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ e (.err err) →
      Step Δ (.app fn (vs ++ e :: rest)) (.err err)
  | s_app_lam {ps body vs} :
      (∀ v ∈ vs, isVal v = true) →
      vs.length = ps.length →
      Step Δ (.app (.lam ps body) vs) (.step (substList vs body))
  | s_app_recLam {sig bodies idx ps rt fbody vs} :
      (∀ v ∈ vs, isVal v = true) →
      sig.length = bodies.length →
      sig[idx]? = some (ps, rt) →
      bodies[idx]? = some fbody →
      vs.length = ps.length →
      Step Δ (.app (.recLam sig bodies idx) vs)
        (.step (substList (vs ++ mkRecLams sig bodies) fbody))
  | s_prim_arg_step {p vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ e (.step e') →
      Step Δ (.primApp p (vs ++ e :: rest)) (.step (.primApp p (vs ++ e' :: rest)))
  | s_prim_arg_err {p vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ e (.err err) →
      Step Δ (.primApp p (vs ++ e :: rest)) (.err err)
  | s_prim_ok {p vs v'} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step p vs = some (.ok v') →
      Step Δ (.primApp p vs) (.step v')
  | s_prim_err {p vs err} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step p vs = some (.error err) →
      Step Δ (.primApp p vs) (.err err)
  | s_let_step {ty val val' body} :
      Step Δ val (.step val') →
      Step Δ (.let_ ty val body) (.step (.let_ ty val' body))
  | s_let_err {ty val body err} :
      Step Δ val (.err err) →
      Step Δ (.let_ ty val body) (.err err)
  | s_let_val {ty v body} :
      isVal v = true →
      Step Δ (.let_ ty v body) (.step (substList [v] body))
  | s_if_step {cond cond' tBr eBr} :
      Step Δ cond (.step cond') →
      Step Δ (.if_ cond tBr eBr) (.step (.if_ cond' tBr eBr))
  | s_if_err {cond tBr eBr err} :
      Step Δ cond (.err err) →
      Step Δ (.if_ cond tBr eBr) (.err err)
  | s_if_true {tBr eBr} :
      Step Δ (.if_ (.lit (.bool true)) tBr eBr) (.step tBr)
  | s_if_false {tBr eBr} :
      Step Δ (.if_ (.lit (.bool false)) tBr eBr) (.step eBr)
  | s_seq_step {e1 e1' e2} :
      Step Δ e1 (.step e1') →
      Step Δ (.seq e1 e2) (.step (.seq e1' e2))
  | s_seq_err {e1 e2 err} :
      Step Δ e1 (.err err) →
      Step Δ (.seq e1 e2) (.err err)
  | s_seq_val {v e2} :
      isVal v = true →
      Step Δ (.seq v e2) (.step e2)
  | s_sub_step {e e' T} :
      Step Δ e (.step e') →
      Step Δ (.sub e T) (.step (.sub e' T))
  | s_sub_err {e T err} :
      Step Δ e (.err err) →
      Step Δ (.sub e T) (.err err)
  | s_sub_val {v T} :
      isVal v = true →
      Step Δ (.sub v T) (.step v)
  | s_raise_step {e e'} :
      Step Δ e (.step e') →
      Step Δ (.raise e) (.step (.raise e'))
  | s_raise_err {e err} :
      Step Δ e (.err err) →
      Step Δ (.raise e) (.err err)
  | s_raise_val {v} :
      isVal v = true →
      Step Δ (.raise v) (.err .userRaise)

end StaticPyret
