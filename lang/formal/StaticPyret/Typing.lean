import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim

namespace StaticPyret

def sigArrows (sig : List (List Ty × Ty)) : List Ty :=
  sig.map (fun p => Ty.arrow p.1 p.2)

mutual
inductive HasType (Δ : Defs) : List Ty → Expr → Ty → Prop where
  | t_bvar {Γ i t} :
      Γ[i]? = some t →
      HasType Δ Γ (.bvar i) t
  | t_gvar {Γ i d} :
      Δ[i]? = some d →
      HasType Δ Γ (.gvar i) d.ty
  | t_lit_num {Γ nv} :
      HasType Δ Γ (.lit (.num nv)) .num
  | t_lit_str {Γ s} :
      HasType Δ Γ (.lit (.str s)) .str
  | t_lit_bool {Γ b} :
      HasType Δ Γ (.lit (.bool b)) .bool
  | t_lit_nothing {Γ} :
      HasType Δ Γ (.lit .nothing) .nothing
  | t_lam {Γ paramTys body retTy} :
      HasType Δ (paramTys ++ Γ) body retTy →
      HasType Δ Γ (.lam paramTys body) (.arrow paramTys retTy)
  | t_recLam {Γ sig bodies idx ps rt} :
      sig.length = bodies.length →
      sig[idx]? = some (ps, rt) →
      HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies →
      HasType Δ Γ (.recLam sig bodies idx) (.arrow ps rt)
  | t_letrec {Γ sig bodies body T} :
      sig.length = bodies.length →
      HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies →
      HasType Δ (sigArrows sig ++ Γ) body T →
      HasType Δ Γ (.letrec sig bodies body) T
  | t_app {Γ fn args paramTys retTy} :
      HasType Δ Γ fn (.arrow paramTys retTy) →
      HasTypeArgs Δ Γ args paramTys →
      HasType Δ Γ (.app fn args) retTy
  | t_primApp {Γ p args paramTys retTy} :
      δ_ty p = (paramTys, retTy) →
      HasTypeArgs Δ Γ args paramTys →
      HasType Δ Γ (.primApp p args) retTy
  | t_let {Γ ty val body resTy} :
      HasType Δ Γ val ty →
      HasType Δ (ty :: Γ) body resTy →
      HasType Δ Γ (.let_ ty val body) resTy
  | t_if {Γ cond tBr eBr T} :
      HasType Δ Γ cond .bool →
      HasType Δ Γ tBr T →
      HasType Δ Γ eBr T →
      HasType Δ Γ (.if_ cond tBr eBr) T
  | t_seq {Γ e1 e2 T1 T2} :
      HasType Δ Γ e1 T1 →
      HasType Δ Γ e2 T2 →
      HasType Δ Γ (.seq e1 e2) T2
  | t_sub {Γ e S T} :
      HasType Δ Γ e S →
      Sub S T →
      HasType Δ Γ (.sub e T) T
  | t_raise {Γ e} :
      HasType Δ Γ e .top →
      HasType Δ Γ (.raise e) .bot
  | t_subsumption {Γ e S T} :
      HasType Δ Γ e S →
      Sub S T →
      HasType Δ Γ e T

inductive HasTypeArgs (Δ : Defs) : List Ty → List Expr → List Ty → Prop where
  | nil {Γ} : HasTypeArgs Δ Γ [] []
  | cons {Γ e es t ts} :
      HasType Δ Γ e t →
      HasTypeArgs Δ Γ es ts →
      HasTypeArgs Δ Γ (e :: es) (t :: ts)

inductive HasTypeBodies (Δ : Defs) : List Ty → List (List Ty × Ty) → List Expr → Prop where
  | nil {Γ} : HasTypeBodies Δ Γ [] []
  | cons {Γ s ss b bs} :
      HasType Δ (s.1 ++ Γ) b s.2 →
      HasTypeBodies Δ Γ ss bs →
      HasTypeBodies Δ Γ (s :: ss) (b :: bs)
end

theorem hasTypeArgs_to_forall2 {Δ : Defs} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty}, HasTypeArgs Δ Γ es ts → List.Forall₂ (HasType Δ Γ) es ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons he hs => .cons he (hasTypeArgs_to_forall2 hs)

theorem forall2_to_hasTypeArgs {Δ : Defs} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty}, List.Forall₂ (HasType Δ Γ) es ts → HasTypeArgs Δ Γ es ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons he hs => .cons he (forall2_to_hasTypeArgs hs)

def WfDefs (Δ : Defs) : Prop :=
  ∀ d ∈ Δ, isVal d.body = true ∧ HasType Δ [] d.body d.ty

def WfProgram (p : Program) : Prop :=
  WfDefs p.defs ∧ HasType p.defs [] p.main p.mainTy

end StaticPyret
