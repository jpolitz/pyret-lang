import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim

namespace StaticPyret

def distinctStrings : List String → Bool
  | [] => true
  | s :: ss => !(ss.contains s) && distinctStrings ss

def noSurfaceMethList : List Ty → Bool
  | [] => true
  | t :: ts => noSurfaceMeth t && noSurfaceMethList ts

mutual
def WfTy (Δ : Adts) (tvars : Nat) : Ty → Bool
  | .num | .str | .bool | .nothing | .top | .bot => true
  | .tvar i => i < tvars
  | .arrow ps r => WfTyList Δ tvars ps && WfTy Δ tvars r
  | .meth s ps r => WfTy Δ tvars s && WfTyList Δ tvars ps && WfTy Δ tvars r
  | .forall_ b => WfTy Δ (tvars + 1) b
  | .mu b => WfTy Δ (tvars + 1) b
  | .tuple ts => WfTyList Δ tvars ts
  | .record fs => distinctStrings (fs.map Prod.fst) && WfTyFields Δ tvars fs
  | .data id args =>
    (match Δ[id]? with
     | some adt => args.map Prod.fst == adt.variances
     | none => false) &&
    WfTyVars Δ tvars args
  | .union a b => WfTy Δ tvars a && WfTy Δ tvars b

def WfTyList (Δ : Adts) (tvars : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => WfTy Δ tvars t && WfTyList Δ tvars ts

def WfTyFields (Δ : Adts) (tvars : Nat) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: rest => WfTy Δ tvars t && WfTyFields Δ tvars rest

def WfTyVars (Δ : Adts) (tvars : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => WfTy Δ tvars t && WfTyVars Δ tvars rest
end

def checkFieldVariances (vars : List Variance) (ft : Ty) : Bool :=
  (List.range vars.length).all (fun i =>
    match vars[i]? with
    | some vr => checkVariance true vr i ft
    | none => true)

def checkVariantWf (Δ : Adts) (vars : List Variance) (vd : VariantDecl) : Bool :=
  distinctStrings (vd.fields.map Prod.fst) &&
  (!vd.isSingleton || vd.fields.isEmpty) &&
  vd.fields.all (fun (_, ft) =>
    WfTy Δ vars.length ft &&
    noSurfaceMeth ft &&
    checkFieldVariances vars ft)

def checkAdtWf (Δ : Adts) (adt : AdtDecl) : Bool :=
  distinctStrings (adt.variants.map (·.name)) &&
  adt.variants.all (checkVariantWf Δ adt.variances)

def checkWfAdts (Δ : Adts) : Bool :=
  Δ.all (checkAdtWf Δ)

def WfAdts (Δ : Adts) : Prop :=
  checkWfAdts Δ = true

abbrev RecSig := Nat × List Ty × Ty

def sigRecTys (sig : List RecSig) : List Ty :=
  sig.map (fun (ar, ps, rt) => wrapForall ar (.arrow ps rt))

def applyForallArgs : List Ty → Ty → Option Ty
  | [], t => some t
  | a :: as_, .forall_ b => applyForallArgs as_ (substTy0 a b)
  | _ :: _, _ => none

def branchesCoverAll (numVars : Nat) (branches : List (Nat × Expr)) : Bool :=
  (List.range numVars).all (fun vIdx => branches.any (fun b => b.1 == vIdx))

def instantiateVariantFields (vdecl : VariantDecl) (tyArgs : List Ty) : List Ty :=
  vdecl.fields.map (fun (_, ft) => substTyList tyArgs ft)

mutual
inductive HasType (Δ : Adts) (D : Defs) : Nat → List Ty → Expr → Ty → Prop where
  | t_bvar {tvars Γ i t} :
      Γ[i]? = some t →
      HasType Δ D tvars Γ (.bvar i) t
  | t_gvar {tvars Γ i d} :
      D[i]? = some d →
      tvarFreeFrom 0 d.ty = true →
      HasType Δ D tvars Γ (.gvar i) d.ty
  | t_lit_num {tvars Γ nv} :
      HasType Δ D tvars Γ (.lit (.num nv)) .num
  | t_lit_str {tvars Γ s} :
      HasType Δ D tvars Γ (.lit (.str s)) .str
  | t_lit_bool {tvars Γ b} :
      HasType Δ D tvars Γ (.lit (.bool b)) .bool
  | t_lit_nothing {tvars Γ} :
      HasType Δ D tvars Γ (.lit .nothing) .nothing
  | t_lam {tvars Γ paramTys body retTy} :
      HasType Δ D tvars (paramTys ++ Γ) body retTy →
      HasType Δ D tvars Γ (.lam paramTys body) (.arrow paramTys retTy)
  | t_recLam {tvars Γ sig bodies idx tyArgs ar ps rt resTy} :
      sig.length = bodies.length →
      sig[idx]? = some (ar, ps, rt) →
      WfTyList Δ tvars tyArgs = true →
      noSurfaceMethList tyArgs = true →
      applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) = some resTy →
      HasTypeBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies →
      HasType Δ D tvars Γ (.recLam sig bodies idx tyArgs) resTy
  | t_letrec {tvars Γ sig bodies body T} :
      sig.length = bodies.length →
      HasTypeBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies →
      HasType Δ D tvars (sigRecTys sig ++ Γ) body T →
      HasType Δ D tvars Γ (.letrec sig bodies body) T
  | t_methVal {tvars Γ selfTy ps body retTy} :
      WfTy Δ tvars selfTy = true →
      WfTyList Δ tvars ps = true →
      HasType Δ D tvars (ps ++ [selfTy] ++ Γ) body retTy →
      HasType Δ D tvars Γ (.methVal selfTy ps body) (.meth selfTy ps retTy)
  | t_tyLam {tvars Γ body bodyTy} :
      isPolySafe body = true →
      HasType Δ D (tvars + 1) (Γ.map (shiftTy 1)) body bodyTy →
      HasType Δ D tvars Γ (.tyLam body) (.forall_ bodyTy)
  | t_tyApp {tvars Γ e bodyTy argTy} :
      HasType Δ D tvars Γ e (.forall_ bodyTy) →
      WfTy Δ tvars argTy = true →
      noSurfaceMeth argTy = true →
      HasType Δ D tvars Γ (.tyApp e argTy) (substTy0 argTy bodyTy)
  | t_fold {tvars Γ body e} :
      WfTy Δ tvars (.mu body) = true →
      HasType Δ D tvars Γ e (substTy0 (.mu body) body) →
      HasType Δ D tvars Γ (.fold (.mu body) e) (.mu body)
  | t_unfold {tvars Γ body e} :
      HasType Δ D tvars Γ e (.mu body) →
      HasType Δ D tvars Γ (.unfold e) (substTy0 (.mu body) body)
  | t_tuple {tvars Γ alloc es ts} :
      HasTypeArgs Δ D tvars Γ es ts →
      HasType Δ D tvars Γ (.tuple alloc es) (.tuple ts)
  | t_tupleGet {tvars Γ e idx ts t} :
      HasType Δ D tvars Γ e (.tuple ts) →
      ts[idx]? = some t →
      HasType Δ D tvars Γ (.tupleGet e idx) t
  | t_record {tvars Γ alloc fs fts} :
      distinctStrings (fs.map Prod.fst) = true →
      HasTypeFields Δ D tvars Γ fs fts →
      HasType Δ D tvars Γ (.record alloc fs) (.record fts)
  | t_getField {tvars Γ e k fts t} :
      HasType Δ D tvars Γ e (.record fts) →
      lookupField fts k = some t →
      noSurfaceMeth t = true →
      HasType Δ D tvars Γ (.getField e k) t
  | t_adtCtor {tvars Γ adtId varIdx tyArgs alloc args adt vdecl} :
      Δ[adtId]? = some adt →
      adt.variants[varIdx]? = some vdecl →
      tyArgs.length = adt.variances.length →
      WfTyList Δ tvars tyArgs = true →
      noSurfaceMethList tyArgs = true →
      HasTypeArgs Δ D tvars Γ args (instantiateVariantFields vdecl tyArgs) →
      HasType Δ D tvars Γ (.adtCtor adtId varIdx tyArgs alloc args) (.data adtId (adt.variances.zip tyArgs))
  | t_cases_exhaustive {tvars Γ adtId tyArgs retTy scrut branches adt} :
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      WfTyList Δ tvars tyArgs = true →
      noSurfaceMethList tyArgs = true →
      WfTy Δ tvars retTy = true →
      HasType Δ D tvars Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy branches →
      branchesCoverAll adt.variants.length branches = true →
      HasType Δ D tvars Γ (.cases_ adtId tyArgs retTy scrut branches none) retTy
  | t_cases_else {tvars Γ adtId tyArgs retTy scrut branches elseE adt} :
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      WfTyList Δ tvars tyArgs = true →
      noSurfaceMethList tyArgs = true →
      WfTy Δ tvars retTy = true →
      HasType Δ D tvars Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy branches →
      HasType Δ D tvars Γ elseE retTy →
      HasType Δ D tvars Γ (.cases_ adtId tyArgs retTy scrut branches (some elseE)) retTy
  | t_isAdt {tvars Γ adtId e} :
      adtId < Δ.length →
      HasType Δ D tvars Γ e .top →
      HasType Δ D tvars Γ (.isAdt adtId e) .bool
  | t_isVariant {tvars Γ adtId varIdx e adt} :
      Δ[adtId]? = some adt →
      varIdx < adt.variants.length →
      HasType Δ D tvars Γ e .top →
      HasType Δ D tvars Γ (.isVariant adtId varIdx e) .bool
  | t_app {tvars Γ fn args paramTys retTy} :
      HasType Δ D tvars Γ fn (.arrow paramTys retTy) →
      HasTypeArgs Δ D tvars Γ args paramTys →
      HasType Δ D tvars Γ (.app fn args) retTy
  | t_primApp {tvars Γ p args paramTys retTy} :
      δ_ty p = (paramTys, retTy) →
      HasTypeArgs Δ D tvars Γ args paramTys →
      HasType Δ D tvars Γ (.primApp p args) retTy
  | t_let {tvars Γ ty val body resTy} :
      HasType Δ D tvars Γ val ty →
      HasType Δ D tvars (ty :: Γ) body resTy →
      HasType Δ D tvars Γ (.let_ ty val body) resTy
  | t_if {tvars Γ cond tBr eBr T} :
      HasType Δ D tvars Γ cond .bool →
      HasType Δ D tvars Γ tBr T →
      HasType Δ D tvars Γ eBr T →
      HasType Δ D tvars Γ (.if_ cond tBr eBr) T
  | t_seq {tvars Γ e1 e2 T1 T2} :
      HasType Δ D tvars Γ e1 T1 →
      HasType Δ D tvars Γ e2 T2 →
      HasType Δ D tvars Γ (.seq e1 e2) T2
  | t_sub {tvars Γ e S T} :
      HasType Δ D tvars Γ e S →
      Sub S T →
      HasType Δ D tvars Γ (.sub e T) T
  | t_raise {tvars Γ e} :
      HasType Δ D tvars Γ e .top →
      HasType Δ D tvars Γ (.raise e) .bot
  | t_subsumption {tvars Γ e S T} :
      HasType Δ D tvars Γ e S →
      Sub S T →
      HasType Δ D tvars Γ e T

inductive HasTypeArgs (Δ : Adts) (D : Defs) : Nat → List Ty → List Expr → List Ty → Prop where
  | nil {tvars Γ} : HasTypeArgs Δ D tvars Γ [] []
  | cons {tvars Γ e es t ts} :
      HasType Δ D tvars Γ e t →
      HasTypeArgs Δ D tvars Γ es ts →
      HasTypeArgs Δ D tvars Γ (e :: es) (t :: ts)

inductive HasTypeFields (Δ : Adts) (D : Defs) :
    Nat → List Ty → List (String × Expr) → List (String × Ty) → Prop where
  | nil {tvars Γ} : HasTypeFields Δ D tvars Γ [] []
  | cons {tvars Γ k e fs t fts} :
      HasType Δ D tvars Γ e t →
      HasTypeFields Δ D tvars Γ fs fts →
      HasTypeFields Δ D tvars Γ ((k, e) :: fs) ((k, t) :: fts)

inductive HasTypeBodies (Δ : Adts) (D : Defs) :
    Nat → List Ty → List RecSig → List Expr → Prop where
  | nil {tvars Γ_rec} : HasTypeBodies Δ D tvars Γ_rec [] []
  | cons {tvars Γ_rec ar ps rt ss b bs} :
      HasType Δ D (tvars + ar) (ps ++ Γ_rec.map (shiftTy ar)) b rt →
      HasTypeBodies Δ D tvars Γ_rec ss bs →
      HasTypeBodies Δ D tvars Γ_rec ((ar, ps, rt) :: ss) (b :: bs)

inductive HasTypeBranches (Δ : Adts) (D : Defs) :
    Nat → List Ty → AdtDecl → List Ty → Ty → List (Nat × Expr) → Prop where
  | nil {tvars Γ adt tyArgs retTy} :
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy []
  | cons {tvars Γ adt tyArgs retTy vIdx body rest vdecl} :
      adt.variants[vIdx]? = some vdecl →
      HasType Δ D tvars (instantiateVariantFields vdecl tyArgs ++ Γ) body retTy →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy rest →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy ((vIdx, body) :: rest)
end

theorem t_getField_meth {Δ : Adts} {D : Defs} {tvars : Nat} {Γ : List Ty}
    {e : Expr} {k : String} {fts : List (String × Ty)} {selfTy : Ty} {ps : List Ty} {r : Ty}
    (he : HasType Δ D tvars Γ e (.record fts))
    (hlk : lookupField fts k = some (.meth selfTy ps r))
    (hvself : ValidSelf (.record fts) selfTy) :
    HasType Δ D tvars Γ (.getField e k) (.arrow ps r) := by
  have hrf : SubRecFields fts [(k, .arrow ps r)] := by
    rcases hvself with hdir | ⟨muBody, hmu, hunf⟩
    · exact .cons_erase_direct hlk .sub_refl hdir .sub_refl .nil
    · exact .cons_erase_mu hlk .sub_refl hmu hunf .sub_refl .nil
  have he' : HasType Δ D tvars Γ e (.record [(k, .arrow ps r)]) :=
    .t_subsumption he (.sub_record hrf)
  have hlk' : lookupField [(k, .arrow ps r)] k = some (.arrow ps r) := by
    simp [lookupField]
  exact .t_getField he' hlk' rfl

def WfDefs (Δ : Adts) (D : Defs) : Prop :=
  ∀ d ∈ D,
    isVal d.body = true ∧
    tvarFreeFrom 0 d.ty = true ∧
    WfTy Δ 0 d.ty = true ∧
    HasType Δ D 0 [] d.body d.ty

def WfProgram (p : Program) : Prop :=
  WfAdts p.adts ∧
  WfDefs p.adts p.defs ∧
  HasType p.adts p.defs 0 [] p.main p.mainTy

end StaticPyret
