import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker

namespace StaticPyret

def renameTySig (ρ : Nat → Nat) : List RecSig → List RecSig
  | [] => []
  | (ar, ps, rt) :: ss =>
    (ar, renameTyList (liftTyRen ar ρ) ps, renameTy (liftTyRen ar ρ) rt) :: renameTySig ρ ss

mutual
def renameTyExpr (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (renameTyList ρ ps) (renameTyExpr ρ body)
  | .recLam sig bodies idx tyArgs =>
    .recLam (renameTySig ρ sig) (renameTyBodies sig ρ bodies) idx (renameTyList ρ tyArgs)
  | .letrec sig bodies body =>
    .letrec (renameTySig ρ sig) (renameTyBodies sig ρ bodies) (renameTyExpr ρ body)
  | .methVal selfTy ps body =>
    .methVal (renameTy ρ selfTy) (renameTyList ρ ps) (renameTyExpr ρ body)
  | .tyLam body => .tyLam (renameTyExpr (liftTyRen 1 ρ) body)
  | .tyApp e argTy => .tyApp (renameTyExpr ρ e) (renameTy ρ argTy)
  | .fold muTy e => .fold (renameTy ρ muTy) (renameTyExpr ρ e)
  | .unfold e => .unfold (renameTyExpr ρ e)
  | .tuple alloc es => .tuple alloc (renameTyExprList ρ es)
  | .tupleGet e idx => .tupleGet (renameTyExpr ρ e) idx
  | .record alloc fs => .record alloc (renameTyExprFields ρ fs)
  | .getField e k => .getField (renameTyExpr ρ e) k
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (renameTyList ρ tyArgs) alloc (renameTyExprList ρ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (renameTyList ρ tyArgs) (renameTy ρ retTy) (renameTyExpr ρ scrut)
      (renameTyExprBranches ρ branches) (renameTyExprOpt ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (renameTyExpr ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (renameTyExpr ρ e)
  | .app fn args => .app (renameTyExpr ρ fn) (renameTyExprList ρ args)
  | .primApp p args => .primApp p (renameTyExprList ρ args)
  | .let_ ty val body => .let_ (renameTy ρ ty) (renameTyExpr ρ val) (renameTyExpr ρ body)
  | .if_ c t e => .if_ (renameTyExpr ρ c) (renameTyExpr ρ t) (renameTyExpr ρ e)
  | .seq e1 e2 => .seq (renameTyExpr ρ e1) (renameTyExpr ρ e2)
  | .sub e ty => .sub (renameTyExpr ρ e) (renameTy ρ ty)
  | .raise e => .raise (renameTyExpr ρ e)

def renameTyExprList (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => renameTyExpr ρ e :: renameTyExprList ρ es

def renameTyExprFields (ρ : Nat → Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, e) :: fs => (k, renameTyExpr ρ e) :: renameTyExprFields ρ fs

def renameTyExprBranches (ρ : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs => (vIdx, renameTyExpr ρ b) :: renameTyExprBranches ρ bs

def renameTyExprOpt (ρ : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (renameTyExpr ρ e)

def renameTyBodies (sig : List RecSig) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => renameTyExpr ρ b :: renameTyBodies [] ρ bs
    | (ar, _, _) :: ss => renameTyExpr (liftTyRen ar ρ) b :: renameTyBodies ss ρ bs
end

def shiftTyExpr (n : Nat) (e : Expr) : Expr :=
  renameTyExpr (fun i => i + n) e

def substTySig (σ : Nat → Ty) : List RecSig → List RecSig
  | [] => []
  | (ar, ps, rt) :: ss =>
    (ar, substTyListMap (liftTySubst ar σ) ps, substTy (liftTySubst ar σ) rt) :: substTySig σ ss

mutual
def substTyExpr (σ : Nat → Ty) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (substTyListMap σ ps) (substTyExpr σ body)
  | .recLam sig bodies idx tyArgs =>
    .recLam (substTySig σ sig) (substTyBodies sig σ bodies) idx (substTyListMap σ tyArgs)
  | .letrec sig bodies body =>
    .letrec (substTySig σ sig) (substTyBodies sig σ bodies) (substTyExpr σ body)
  | .methVal selfTy ps body =>
    .methVal (substTy σ selfTy) (substTyListMap σ ps) (substTyExpr σ body)
  | .tyLam body => .tyLam (substTyExpr (liftTySubst 1 σ) body)
  | .tyApp e argTy => .tyApp (substTyExpr σ e) (substTy σ argTy)
  | .fold muTy e => .fold (substTy σ muTy) (substTyExpr σ e)
  | .unfold e => .unfold (substTyExpr σ e)
  | .tuple alloc es => .tuple alloc (substTyExprList σ es)
  | .tupleGet e idx => .tupleGet (substTyExpr σ e) idx
  | .record alloc fs => .record alloc (substTyExprFields σ fs)
  | .getField e k => .getField (substTyExpr σ e) k
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (substTyListMap σ tyArgs) alloc (substTyExprList σ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (substTyListMap σ tyArgs) (substTy σ retTy) (substTyExpr σ scrut)
      (substTyExprBranches σ branches) (substTyExprOpt σ elseBr)
  | .isAdt adtId e => .isAdt adtId (substTyExpr σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (substTyExpr σ e)
  | .app fn args => .app (substTyExpr σ fn) (substTyExprList σ args)
  | .primApp p args => .primApp p (substTyExprList σ args)
  | .let_ ty val body => .let_ (substTy σ ty) (substTyExpr σ val) (substTyExpr σ body)
  | .if_ c t e => .if_ (substTyExpr σ c) (substTyExpr σ t) (substTyExpr σ e)
  | .seq e1 e2 => .seq (substTyExpr σ e1) (substTyExpr σ e2)
  | .sub e ty => .sub (substTyExpr σ e) (substTy σ ty)
  | .raise e => .raise (substTyExpr σ e)

def substTyExprList (σ : Nat → Ty) : List Expr → List Expr
  | [] => []
  | e :: es => substTyExpr σ e :: substTyExprList σ es

def substTyExprFields (σ : Nat → Ty) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, e) :: fs => (k, substTyExpr σ e) :: substTyExprFields σ fs

def substTyExprBranches (σ : Nat → Ty) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs => (vIdx, substTyExpr σ b) :: substTyExprBranches σ bs

def substTyExprOpt (σ : Nat → Ty) : Option Expr → Option Expr
  | none => none
  | some e => some (substTyExpr σ e)

def substTyBodies (sig : List RecSig) (σ : Nat → Ty) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => substTyExpr σ b :: substTyBodies [] σ bs
    | (ar, _, _) :: ss => substTyExpr (liftTySubst ar σ) b :: substTyBodies ss σ bs
end

def substTyEnv0 (u : Ty) : Nat → Ty :=
  fun i => match [u][i]? with | some v => v | none => .tvar (i - [u].length)

def substTyExpr0 (u : Ty) (e : Expr) : Expr :=
  substTyExpr (substTyEnv0 u) e

def applyTyArgsExpr : Nat → List Ty → Expr → Expr
  | k + 1, a :: as_, e =>
    applyTyArgsExpr k as_ (substTyExpr (liftTySubst k (substTyEnv0 a)) e)
  | _, _, e => e

def branchArity (Δ : Adts) (adtId varIdx : Nat) : Nat :=
  match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
  | some vd => vd.fields.length
  | none => 0

def liftRen (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else k + ρ (i - k)

mutual
def rename (Δ : Adts) (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (rename Δ (liftRen ps.length ρ) body)
  | .recLam sig bodies idx tyArgs =>
    .recLam sig (renameBodies Δ sig sig.length ρ bodies) idx tyArgs
  | .letrec sig bodies body =>
    .letrec sig (renameBodies Δ sig sig.length ρ bodies) (rename Δ (liftRen sig.length ρ) body)
  | .methVal selfTy ps body =>
    .methVal selfTy ps (rename Δ (liftRen (ps.length + 1) ρ) body)
  | .tyLam body => .tyLam (rename Δ ρ body)
  | .tyApp e argTy => .tyApp (rename Δ ρ e) argTy
  | .fold muTy e => .fold muTy (rename Δ ρ e)
  | .unfold e => .unfold (rename Δ ρ e)
  | .tuple alloc es => .tuple alloc (renameExprs Δ ρ es)
  | .tupleGet e idx => .tupleGet (rename Δ ρ e) idx
  | .record alloc fs => .record alloc (renameFields Δ ρ fs)
  | .getField e k => .getField (rename Δ ρ e) k
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (renameExprs Δ ρ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (rename Δ ρ scrut)
      (renameBranches Δ adtId ρ branches) (renameOpt Δ ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (rename Δ ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (rename Δ ρ e)
  | .app fn args => .app (rename Δ ρ fn) (renameExprs Δ ρ args)
  | .primApp p args => .primApp p (renameExprs Δ ρ args)
  | .let_ ty val body => .let_ ty (rename Δ ρ val) (rename Δ (liftRen 1 ρ) body)
  | .if_ c t e => .if_ (rename Δ ρ c) (rename Δ ρ t) (rename Δ ρ e)
  | .seq e1 e2 => .seq (rename Δ ρ e1) (rename Δ ρ e2)
  | .sub e ty => .sub (rename Δ ρ e) ty
  | .raise e => .raise (rename Δ ρ e)

def renameExprs (Δ : Adts) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => rename Δ ρ e :: renameExprs Δ ρ es

def renameFields (Δ : Adts) (ρ : Nat → Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, e) :: fs => (k, rename Δ ρ e) :: renameFields Δ ρ fs

def renameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, rename Δ (liftRen (branchArity Δ adtId vIdx) ρ) b) :: renameBranches Δ adtId ρ bs

def renameOpt (Δ : Adts) (ρ : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (rename Δ ρ e)

def renameBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => rename Δ (liftRen nRec ρ) b :: renameBodies Δ [] nRec ρ bs
    | (_, ps, _) :: ss => rename Δ (liftRen (ps.length + nRec) ρ) b :: renameBodies Δ ss nRec ρ bs
end

def liftN (Δ : Adts) (k : Nat) (σ : Nat → Expr) (i : Nat) : Expr :=
  if i < k then .bvar i else rename Δ (fun j => j + k) (σ (i - k))

def shiftTySubstEnv (n : Nat) (σ : Nat → Expr) (i : Nat) : Expr :=
  shiftTyExpr n (σ i)

mutual
def subst (Δ : Adts) (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (subst Δ (liftN Δ ps.length σ) body)
  | .recLam sig bodies idx tyArgs =>
    .recLam sig (substBodies Δ sig sig.length σ bodies) idx tyArgs
  | .letrec sig bodies body =>
    .letrec sig (substBodies Δ sig sig.length σ bodies) (subst Δ (liftN Δ sig.length σ) body)
  | .methVal selfTy ps body =>
    .methVal selfTy ps (subst Δ (liftN Δ (ps.length + 1) σ) body)
  | .tyLam body => .tyLam (subst Δ (shiftTySubstEnv 1 σ) body)
  | .tyApp e argTy => .tyApp (subst Δ σ e) argTy
  | .fold muTy e => .fold muTy (subst Δ σ e)
  | .unfold e => .unfold (subst Δ σ e)
  | .tuple alloc es => .tuple alloc (substExprs Δ σ es)
  | .tupleGet e idx => .tupleGet (subst Δ σ e) idx
  | .record alloc fs => .record alloc (substFields Δ σ fs)
  | .getField e k => .getField (subst Δ σ e) k
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (substExprs Δ σ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (subst Δ σ scrut)
      (substBranches Δ adtId σ branches) (substOpt Δ σ elseBr)
  | .isAdt adtId e => .isAdt adtId (subst Δ σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (subst Δ σ e)
  | .app fn args => .app (subst Δ σ fn) (substExprs Δ σ args)
  | .primApp p args => .primApp p (substExprs Δ σ args)
  | .let_ ty val body => .let_ ty (subst Δ σ val) (subst Δ (liftN Δ 1 σ) body)
  | .if_ c t e => .if_ (subst Δ σ c) (subst Δ σ t) (subst Δ σ e)
  | .seq e1 e2 => .seq (subst Δ σ e1) (subst Δ σ e2)
  | .sub e ty => .sub (subst Δ σ e) ty
  | .raise e => .raise (subst Δ σ e)

def substExprs (Δ : Adts) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => subst Δ σ e :: substExprs Δ σ es

def substFields (Δ : Adts) (σ : Nat → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, e) :: fs => (k, subst Δ σ e) :: substFields Δ σ fs

def substBranches (Δ : Adts) (adtId : Nat) (σ : Nat → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, subst Δ (liftN Δ (branchArity Δ adtId vIdx) σ) b) :: substBranches Δ adtId σ bs

def substOpt (Δ : Adts) (σ : Nat → Expr) : Option Expr → Option Expr
  | none => none
  | some e => some (subst Δ σ e)

def substBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => subst Δ (liftN Δ nRec σ) b :: substBodies Δ [] nRec σ bs
    | (ar, ps, _) :: ss =>
      subst Δ (liftN Δ (ps.length + nRec) (shiftTySubstEnv ar σ)) b :: substBodies Δ ss nRec σ bs
end

def substEnv (vs : List Expr) (i : Nat) : Expr :=
  if h : i < vs.length then vs[i] else .bvar (i - vs.length)

def substList (Δ : Adts) (vs : List Expr) (e : Expr) : Expr :=
  subst Δ (substEnv vs) e

def mkRecLams (sig : List RecSig) (bodies : List Expr) : List Expr :=
  (List.range sig.length).map (fun idx => .recLam sig bodies idx [])

def lookupFieldExpr : List (String × Expr) → String → Option Expr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupFieldExpr rest k

def findCasesBranch : List (Nat × Expr) → Nat → Option Expr
  | [], _ => none
  | (vIdx, body) :: rest, target =>
    if vIdx == target then some body else findCasesBranch rest target

def findMuBody (Δ : Adts) (recTy selfTy : Ty) : List Ty → Option Ty
  | [] => none
  | b :: rest =>
    if WfTy Δ 0 (.mu b) &&
       subCheck subCheckFuel (.mu b) selfTy &&
       subCheck subCheckFuel recTy (substTy0 (.mu b) b) then
      some (.mu b)
    else
      findMuBody Δ recTy selfTy rest

def substSelf (Δ : Adts) (selfVal : Expr) (arity : Nat) (body : Expr) : Expr :=
  subst Δ (liftN Δ arity (substEnv [selfVal])) body

def bindMethodSelf (Δ : Adts) (D : Defs) (recVal : Expr) (selfTy : Ty) (ps : List Ty) (body : Expr) : Expr :=
  match synthExpr Δ D 0 [] recVal with
  | .ok recTy =>
    if subCheck subCheckFuel recTy selfTy then
      .lam ps (substSelf Δ recVal ps.length body)
    else
      match findMuBody Δ recTy selfTy (extractMuBodies selfTy) with
      | some muTy => .lam ps (substSelf Δ (.fold muTy recVal) ps.length body)
      | none => .lam ps (.raise (.lit (.str "incompatible-self")))
  | .error _ =>
    .lam ps (.raise (.lit (.str "incompatible-self")))

def isAdtMatch (adtId : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a _ _ (some _) _ => a == adtId
  | _ => false

def isVariantMatch (adtId varIdx : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a c _ (some _) _ => a == adtId && c == varIdx
  | _ => false

inductive StepOutcome where
  | step : Expr → StepOutcome
  | err  : DynErr → StepOutcome
  deriving Repr, BEq, Inhabited

inductive Step (Δ : Adts) (D : Defs) : Nat → Expr → Nat → StepOutcome → Prop where
  | s_gvar {alloc i d} :
      D[i]? = some d →
      Step Δ D alloc (.gvar i) alloc (.step d.body)
  | s_letrec {alloc sig bodies body} :
      Step Δ D alloc (.letrec sig bodies body) alloc (.step (substList Δ (mkRecLams sig bodies) body))
  | s_fold_step {alloc alloc' muTy e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.fold muTy e) alloc' (.step (.fold muTy e'))
  | s_fold_err {alloc alloc' muTy e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.fold muTy e) alloc' (.err err)
  | s_unfold_step {alloc alloc' e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.unfold e) alloc' (.step (.unfold e'))
  | s_unfold_err {alloc alloc' e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.unfold e) alloc' (.err err)
  | s_unfold_val {alloc muTy v} :
      isVal v = true →
      Step Δ D alloc (.unfold (.fold muTy v)) alloc (.step v)
  | s_tyApp_step {alloc alloc' e e' argTy} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tyApp e argTy) alloc' (.step (.tyApp e' argTy))
  | s_tyApp_err {alloc alloc' e argTy err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tyApp e argTy) alloc' (.err err)
  | s_tyApp_tyLam {alloc body argTy} :
      Step Δ D alloc (.tyApp (.tyLam body) argTy) alloc (.step (substTyExpr0 argTy body))
  | s_tyApp_recLam {alloc sig bodies idx tyArgs argTy ar ps rt} :
      sig[idx]? = some (ar, ps, rt) →
      tyArgs.length < ar →
      Step Δ D alloc (.tyApp (.recLam sig bodies idx tyArgs) argTy)
        alloc (.step (.recLam sig bodies idx (tyArgs ++ [argTy])))
  | s_tuple_elem_step {alloc alloc' optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tuple optId (vs ++ e :: rest)) alloc' (.step (.tuple optId (vs ++ e' :: rest)))
  | s_tuple_elem_err {alloc alloc' optId vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tuple optId (vs ++ e :: rest)) alloc' (.err err)
  | s_tuple_alloc {alloc vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc (.tuple none vs) (alloc + 1) (.step (.tuple (some alloc) vs))
  | s_tupleGet_step {alloc alloc' e e' idx} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tupleGet e idx) alloc' (.step (.tupleGet e' idx))
  | s_tupleGet_err {alloc alloc' e idx err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tupleGet e idx) alloc' (.err err)
  | s_tupleGet_val {alloc id vs idx v} :
      (∀ x ∈ vs, isVal x = true) →
      vs[idx]? = some v →
      Step Δ D alloc (.tupleGet (.tuple (some id) vs) idx) alloc (.step v)
  | s_record_field_step {alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.record optId (vfs ++ (k, e) :: rest))
        alloc' (.step (.record optId (vfs ++ (k, e') :: rest)))
  | s_record_field_err {alloc alloc' optId vfs k e rest err} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.record optId (vfs ++ (k, e) :: rest)) alloc' (.err err)
  | s_record_alloc {alloc vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.record none vfs) (alloc + 1) (.step (.record (some alloc) vfs))
  | s_getField_step {alloc alloc' e e' k} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.getField e k) alloc' (.step (.getField e' k))
  | s_getField_err {alloc alloc' e k err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.getField e k) alloc' (.err err)
  | s_getField_meth {alloc id vfs k selfTy ps body} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some (.methVal selfTy ps body) →
      Step Δ D alloc (.getField (.record (some id) vfs) k)
        alloc (.step (bindMethodSelf Δ D (.record (some id) vfs) selfTy ps body))
  | s_getField_val {alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      (∀ selfTy ps body, fv ≠ .methVal selfTy ps body) →
      Step Δ D alloc (.getField (.record (some id) vfs) k) alloc (.step fv)
  | s_getField_missing {alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = none →
      Step Δ D alloc (.getField (.record (some id) vfs) k) alloc (.err .fieldNotFound)
  | s_adtCtor_arg_step {alloc alloc' adtId varIdx tyArgs optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest))
        alloc' (.step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)))
  | s_adtCtor_arg_err {alloc alloc' adtId varIdx tyArgs optId vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest)) alloc' (.err err)
  | s_adtCtor_alloc {alloc adtId varIdx tyArgs vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs none vs)
        (alloc + 1) (.step (.adtCtor adtId varIdx tyArgs (some alloc) vs))
  | s_cases_step {alloc alloc' adtId tyArgs retTy scrut scrut' branches elseBr} :
      Step Δ D alloc scrut alloc' (.step scrut') →
      Step Δ D alloc (.cases_ adtId tyArgs retTy scrut branches elseBr)
        alloc' (.step (.cases_ adtId tyArgs retTy scrut' branches elseBr))
  | s_cases_err {alloc alloc' adtId tyArgs retTy scrut branches elseBr err} :
      Step Δ D alloc scrut alloc' (.err err) →
      Step Δ D alloc (.cases_ adtId tyArgs retTy scrut branches elseBr) alloc' (.err err)
  | s_cases_match {alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseBr body} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = some body →
      Step Δ D alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr)
        alloc (.step (substList Δ vs body))
  | s_cases_else {alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseE} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = none →
      Step Δ D alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches (some elseE))
        alloc (.step elseE)
  | s_isAdt_step {alloc alloc' adtId e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.isAdt adtId e) alloc' (.step (.isAdt adtId e'))
  | s_isAdt_err {alloc alloc' adtId e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.isAdt adtId e) alloc' (.err err)
  | s_isAdt_val {alloc adtId v} :
      isVal v = true →
      Step Δ D alloc (.isAdt adtId v) alloc (.step (.lit (.bool (isAdtMatch adtId v))))
  | s_isVariant_step {alloc alloc' adtId varIdx e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.isVariant adtId varIdx e) alloc' (.step (.isVariant adtId varIdx e'))
  | s_isVariant_err {alloc alloc' adtId varIdx e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.isVariant adtId varIdx e) alloc' (.err err)
  | s_isVariant_val {alloc adtId varIdx v} :
      isVal v = true →
      Step Δ D alloc (.isVariant adtId varIdx v) alloc (.step (.lit (.bool (isVariantMatch adtId varIdx v))))
  | s_app_fn_step {alloc alloc' fn fn' args} :
      Step Δ D alloc fn alloc' (.step fn') →
      Step Δ D alloc (.app fn args) alloc' (.step (.app fn' args))
  | s_app_fn_err {alloc alloc' fn args err} :
      Step Δ D alloc fn alloc' (.err err) →
      Step Δ D alloc (.app fn args) alloc' (.err err)
  | s_app_arg_step {alloc alloc' fn vs e e' rest} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.app fn (vs ++ e :: rest)) alloc' (.step (.app fn (vs ++ e' :: rest)))
  | s_app_arg_err {alloc alloc' fn vs e rest err} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.app fn (vs ++ e :: rest)) alloc' (.err err)
  | s_app_lam {alloc ps body vs} :
      (∀ v ∈ vs, isVal v = true) →
      vs.length = ps.length →
      Step Δ D alloc (.app (.lam ps body) vs) alloc (.step (substList Δ vs body))
  | s_app_recLam {alloc sig bodies idx tyArgs ar ps rt fbody vs} :
      (∀ v ∈ vs, isVal v = true) →
      sig.length = bodies.length →
      sig[idx]? = some (ar, ps, rt) →
      bodies[idx]? = some fbody →
      tyArgs.length = ar →
      vs.length = ps.length →
      Step Δ D alloc (.app (.recLam sig bodies idx tyArgs) vs)
        alloc (.step (substList Δ (vs ++ mkRecLams sig bodies) (applyTyArgsExpr ar tyArgs fbody)))
  | s_prim_arg_step {alloc alloc' p vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.primApp p (vs ++ e :: rest)) alloc' (.step (.primApp p (vs ++ e' :: rest)))
  | s_prim_arg_err {alloc alloc' p vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.primApp p (vs ++ e :: rest)) alloc' (.err err)
  | s_prim_ok {alloc p vs v'} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ p vs = some (.ok v') →
      Step Δ D alloc (.primApp p vs) alloc (.step v')
  | s_prim_err {alloc p vs err} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ p vs = some (.error err) →
      Step Δ D alloc (.primApp p vs) alloc (.err err)
  | s_let_step {alloc alloc' ty val val' body} :
      Step Δ D alloc val alloc' (.step val') →
      Step Δ D alloc (.let_ ty val body) alloc' (.step (.let_ ty val' body))
  | s_let_err {alloc alloc' ty val body err} :
      Step Δ D alloc val alloc' (.err err) →
      Step Δ D alloc (.let_ ty val body) alloc' (.err err)
  | s_let_val {alloc ty v body} :
      isVal v = true →
      Step Δ D alloc (.let_ ty v body) alloc (.step (substList Δ [v] body))
  | s_if_step {alloc alloc' cond cond' tBr eBr} :
      Step Δ D alloc cond alloc' (.step cond') →
      Step Δ D alloc (.if_ cond tBr eBr) alloc' (.step (.if_ cond' tBr eBr))
  | s_if_err {alloc alloc' cond tBr eBr err} :
      Step Δ D alloc cond alloc' (.err err) →
      Step Δ D alloc (.if_ cond tBr eBr) alloc' (.err err)
  | s_if_true {alloc tBr eBr} :
      Step Δ D alloc (.if_ (.lit (.bool true)) tBr eBr) alloc (.step tBr)
  | s_if_false {alloc tBr eBr} :
      Step Δ D alloc (.if_ (.lit (.bool false)) tBr eBr) alloc (.step eBr)
  | s_seq_step {alloc alloc' e1 e1' e2} :
      Step Δ D alloc e1 alloc' (.step e1') →
      Step Δ D alloc (.seq e1 e2) alloc' (.step (.seq e1' e2))
  | s_seq_err {alloc alloc' e1 e2 err} :
      Step Δ D alloc e1 alloc' (.err err) →
      Step Δ D alloc (.seq e1 e2) alloc' (.err err)
  | s_seq_val {alloc v e2} :
      isVal v = true →
      Step Δ D alloc (.seq v e2) alloc (.step e2)
  | s_sub_step {alloc alloc' e e' T} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.sub e T) alloc' (.step (.sub e' T))
  | s_sub_err {alloc alloc' e T err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.sub e T) alloc' (.err err)
  | s_sub_val {alloc v T} :
      isVal v = true →
      Step Δ D alloc (.sub v T) alloc (.step v)
  | s_raise_step {alloc alloc' e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.raise e) alloc' (.step (.raise e'))
  | s_raise_err {alloc alloc' e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.raise e) alloc' (.err err)
  | s_raise_val {alloc v} :
      isVal v = true →
      Step Δ D alloc (.raise v) alloc (.err .userRaise)

end StaticPyret
