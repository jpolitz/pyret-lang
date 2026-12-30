import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker
import StaticPyret.Semantics
import StaticPyret.Eval

namespace StaticPyret

class RefineSubstInv [RI : RefineTypeInv] : Prop where
  cast_renameAll : ∀ {Δ rId cond} (ρT ρK ρR : Nat → Nat),
    RI.castCond Δ rId cond → RI.castCond Δ rId (renameAllExpr ρT ρK ρR cond)
  cast_substAll : ∀ {Δ rId cond} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
    RI.castCond Δ rId cond → RI.castCond Δ rId (substAllExpr σT σK σR cond)
  cast_rename : ∀ {Δ rId cond} (ρ : Nat → Nat),
    RI.castCond Δ rId cond → RI.castCond Δ rId (rename Δ (liftRen 1 ρ) cond)
  cast_subst : ∀ {Δ rId cond} (σ : Nat → Expr),
    RI.castCond Δ rId cond → RI.castCond Δ rId (subst Δ (liftN Δ 1 σ) cond)
  check_renameAll : ∀ {Δ rId v cond} (ρT ρK ρR : Nat → Nat),
    RI.checkCond Δ rId v cond → RI.checkCond Δ rId (renameAllExpr ρT ρK ρR v) (renameAllExpr ρT ρK ρR cond)
  check_substAll : ∀ {Δ rId v cond} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
    RI.checkCond Δ rId v cond → RI.checkCond Δ rId (substAllExpr σT σK σR v) (substAllExpr σT σK σR cond)
  check_rename : ∀ {Δ rId v cond} (ρ : Nat → Nat),
    RI.checkCond Δ rId v cond → RI.checkCond Δ rId (rename Δ ρ v) (rename Δ ρ cond)
  check_subst : ∀ {Δ rId v cond} (σ : Nat → Expr),
    RI.checkCond Δ rId v cond → RI.checkCond Δ rId (subst Δ σ v) (subst Δ σ cond)
  val_renameAll : ∀ {Δ rId v} (ρT ρK ρR : Nat → Nat),
    RI.valWitness Δ rId v → RI.valWitness Δ rId (renameAllExpr ρT ρK ρR v)
  val_substAll : ∀ {Δ rId v} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
    RI.valWitness Δ rId v → RI.valWitness Δ rId (substAllExpr σT σK σR v)
  val_rename : ∀ {Δ rId v} (ρ : Nat → Nat),
    RI.valWitness Δ rId v → RI.valWitness Δ rId (rename Δ ρ v)
  val_subst : ∀ {Δ rId v} (σ : Nat → Expr),
    RI.valWitness Δ rId v → RI.valWitness Δ rId (subst Δ σ v)

theorem trivialRefineSubstInv : @RefineSubstInv trivialRefineInv :=
  let _ : RefineTypeInv := trivialRefineInv
  { cast_renameAll := fun _ _ _ _ => trivial
    cast_substAll := fun _ _ _ _ => trivial
    cast_rename := fun _ _ => trivial
    cast_subst := fun _ _ => trivial
    check_renameAll := fun _ _ _ _ => trivial
    check_substAll := fun _ _ _ _ => trivial
    check_rename := fun _ _ => trivial
    check_subst := fun _ _ => trivial
    val_renameAll := fun _ _ _ _ => trivial
    val_substAll := fun _ _ _ _ => trivial
    val_rename := fun _ _ => trivial
    val_subst := fun _ _ => trivial }

class ValidStepRefineInv (Δ : Adts) (D : Defs) [RI : RefineTypeInv] : Prop where
  cast_to_check : ∀ {ST rId unfolded v cond},
    isVal v = true →
    HasType Δ D ST 0 [] [] [] v unfolded →
    HasType Δ D ST 0 [] [] [unfolded] cond .bool →
    RI.castCond Δ rId cond →
    RI.checkCond Δ rId v (substList Δ [v] cond)
  check_step : ∀ {ST ST' σ σ' alloc alloc' rId v cond cond'},
    isVal v = true →
    HasType Δ D ST 0 [] [] [] cond .bool →
    RI.checkCond Δ rId v cond →
    Step Δ D σ alloc cond σ' alloc' (.step cond') →
    HasType Δ D ST' 0 [] [] [] cond' .bool →
    RI.checkCond Δ rId v cond'
  check_true : ∀ {rId v},
    isVal v = true →
    RI.checkCond Δ rId v (.lit (.bool true)) →
    RI.valWitness Δ rId v

theorem trivialValidStepRefineInv (Δ : Adts) (D : Defs) : @ValidStepRefineInv Δ D trivialRefineInv :=
  let _ : RefineTypeInv := trivialRefineInv
  { cast_to_check := fun _ _ _ _ => trivial
    check_step := fun _ _ _ _ _ => trivial
    check_true := fun _ _ => trivial }

set_option linter.unusedSectionVars false
variable [RI : RefineTypeInv] [RSI : RefineSubstInv]

theorem noSurfaceMethList_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMethList (renameAllList ρT ρK ρR ts) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [noSurfaceMethList] at h
    simp [renameAllList, noSurfaceMethList, noSurfaceMeth_renameAll, h.1,
      noSurfaceMethList_renameAll ρT ρK ρR h.2]

theorem noSurfaceMethList_substAll {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hT : ∀ i, noSurfaceMeth (σT i) = true) :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMethList (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [noSurfaceMethList] at h
    simp [substAllList, noSurfaceMethList, noSurfaceMeth_substAll σK σR hT h.1,
      noSurfaceMethList_substAll σK σR hT h.2]

theorem renameAllList_eq_map (ρT ρK ρR : Nat → Nat) :
    ∀ (ts : List Ty), renameAllList ρT ρK ρR ts = ts.map (renameAll ρT ρK ρR)
  | [] => rfl
  | t :: ts => congrArg (renameAll ρT ρK ρR t :: ·) (renameAllList_eq_map ρT ρK ρR ts)

theorem substAllList_eq_map (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (ts : List Ty), substAllList σT σK σR ts = ts.map (substAll σT σK σR)
  | [] => rfl
  | t :: ts => congrArg (substAll σT σK σR t :: ·) (substAllList_eq_map σT σK σR ts)

theorem renameAllFields_fst (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)), (renameAllFields ρT ρK ρR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameAllFields_fst ρT ρK ρR fs)

theorem substAllFields_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Ty)), (substAllFields σT σK σR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substAllFields_fst σT σK σR fs)

theorem zip_renameAllList (ρT ρK ρR : Nat → Nat) :
    ∀ (vs : List Variance) (ts : List Ty),
      vs.zip (renameAllList ρT ρK ρR ts) = renameAllVarList ρT ρK ρR (vs.zip ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts => congrArg ((v, renameAll ρT ρK ρR t) :: ·) (zip_renameAllList ρT ρK ρR vs ts)

theorem zip_substAllList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (vs : List Variance) (ts : List Ty),
      vs.zip (substAllList σT σK σR ts) = substAllVarList σT σK σR (vs.zip ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts => congrArg ((v, substAll σT σK σR t) :: ·) (zip_substAllList σT σK σR vs ts)

theorem renameAllList_length (ρT ρK ρR : Nat → Nat) (ts : List Ty) :
    (renameAllList ρT ρK ρR ts).length = ts.length := by
  rw [renameAllList_eq_map, List.length_map]

theorem substAllList_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ts : List Ty) :
    (substAllList σT σK σR ts).length = ts.length := by
  rw [substAllList_eq_map, List.length_map]

theorem renameAllExprList_length (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List Expr), (renameAllExprList ρT ρK ρR es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (renameAllExprList_length ρT ρK ρR es)

theorem substAllExprList_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List Expr), (substAllExprList σT σK σR es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (substAllExprList_length σT σK σR es)

theorem renameAllExprFields_fst (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)), (renameAllExprFields ρT ρK ρR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameAllExprFields_fst ρT ρK ρR fs)

theorem substAllExprFields_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Expr)), (substAllExprFields σT σK σR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substAllExprFields_fst σT σK σR fs)

theorem branchesCoverAll_renameAllExpr (numVars : Nat) (ρT ρK ρR : Nat → Nat)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (renameAllExprBranches ρT ρK ρR branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (renameAllExprBranches ρT ρK ρR bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [renameAllExprBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

theorem branchesCoverAll_substAllExpr (numVars : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (substAllExprBranches σT σK σR branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (substAllExprBranches σT σK σR bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [substAllExprBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

theorem renameAllSig_length (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig), (renameAllSig ρT ρK ρR sig).length = sig.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (renameAllSig_length ρT ρK ρR ss)

theorem substAllSig_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (sig : List RecSig), (substAllSig σT σK σR sig).length = sig.length
  | [] => rfl
  | _ :: ss => congrArg (· + 1) (substAllSig_length σT σK σR ss)

theorem renameAllBodies_length (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig) (bs : List Expr), (renameAllBodies sig ρT ρK ρR bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (renameAllBodies_length ρT ρK ρR [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (renameAllBodies_length ρT ρK ρR ss bs)

theorem substAllBodies_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (sig : List RecSig) (bs : List Expr), (substAllBodies sig σT σK σR bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (substAllBodies_length σT σK σR [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (substAllBodies_length σT σK σR ss bs)

theorem renameAllSig_get (ρT ρK ρR : Nat → Nat) :
    ∀ {sig : List RecSig} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      sig[idx]? = some (pbs, ps, rt) →
      let (ρT', ρK', ρR') := liftAllRenBinders ρT ρK ρR pbs
      (renameAllSig ρT ρK ρR sig)[idx]? =
        some (renamePolyBinders ρK pbs, renameAllList ρT' ρK' ρR' ps, renameAll ρT' ρK' ρR' rt)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _, h => by cases h; rfl
  | _ :: ss, _ + 1, _, _, _, h => renameAllSig_get (sig := ss) ρT ρK ρR h

theorem substAllSig_get (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {sig : List RecSig} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      sig[idx]? = some (pbs, ps, rt) →
      let (σT', σK', σR') := liftAllSubstBinders σT σK σR pbs
      (substAllSig σT σK σR sig)[idx]? =
        some (substPolyBinders σK pbs, substAllList σT' σK' σR' ps, substAll σT' σK' σR' rt)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _, h => by cases h; rfl
  | _ :: ss, _ + 1, _, _, _, h => substAllSig_get (sig := ss) σT σK σR h

theorem isPolySafe_renameAllExpr :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr), isPolySafe (renameAllExpr ρT ρK ρR e) = isPolySafe e
  | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _ | _, _, _, .methVal _ _ => rfl
  | ρT, ρK, ρR, .tyLam e => isPolySafe_renameAllExpr (liftTyRen 1 ρT) ρK ρR e
  | ρT, ρK, ρR, .keyLam _ e => isPolySafe_renameAllExpr ρT (liftTyRen 1 ρK) ρR e
  | ρT, ρK, ρR, .rowLam _ e => isPolySafe_renameAllExpr ρT ρK (liftTyRen 1 ρR) e
  | ρT, ρK, ρR, .fold _ e => isPolySafe_renameAllExpr ρT ρK ρR e
  | ρT, ρK, ρR, .sub e _ => isPolySafe_renameAllExpr ρT ρK ρR e
  | _, _, _, .adtCtor _ _ _ _ [] => rfl
  | _, _, _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .letrec _ _ _
  | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _ | _, _, _, .rowApp _ _ | _, _, _, .unfold _
  | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _
  | _, _, _, .rowHas _ _ | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _
  | _, _, _, .tableLit _ _ _ _ | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _
  | _, _, _, .tableLen _ | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _
  | _, _, _, .tableRowN _ _ | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _
  | _, _, _, .tableRow _ _ | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _
  | _, _, _, .tableStack _ _ | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _
  | _, _, _, .tableDrop _ _ | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _
  | _, _, _, .refVal _ | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _ | _, _, _, .rawArrayGet _ _
  | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _ | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _
  | _, _, _, .app _ _ | _, _, _, .primApp _ _ | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _
  | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => rfl

theorem isPolySafe_substAllExpr :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e : Expr),
      isPolySafe (substAllExpr σT σK σR e) = isPolySafe e
  | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _ | _, _, _, .methVal _ _ => rfl
  | σT, σK, σR, .tyLam e =>
    isPolySafe_substAllExpr (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) e
  | σT, σK, σR, .keyLam _ e =>
    isPolySafe_substAllExpr (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) e
  | σT, σK, σR, .rowLam _ e =>
    isPolySafe_substAllExpr (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) e
  | σT, σK, σR, .fold _ e => isPolySafe_substAllExpr σT σK σR e
  | σT, σK, σR, .sub e _ => isPolySafe_substAllExpr σT σK σR e
  | _, _, _, .adtCtor _ _ _ _ [] => rfl
  | _, _, _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .letrec _ _ _
  | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _ | _, _, _, .rowApp _ _ | _, _, _, .unfold _
  | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _
  | _, _, _, .rowHas _ _ | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _
  | _, _, _, .tableLit _ _ _ _ | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _
  | _, _, _, .tableLen _ | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _
  | _, _, _, .tableRowN _ _ | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _
  | _, _, _, .tableRow _ _ | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _
  | _, _, _, .tableStack _ _ | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _
  | _, _, _, .tableDrop _ _ | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _
  | _, _, _, .refVal _ | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _ | _, _, _, .rawArrayGet _ _
  | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _ | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _
  | _, _, _, .app _ _ | _, _, _, .primApp _ _ | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _
  | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => rfl

theorem wfAdts_variant_field_props {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl} {fnm : PString} {ft : Ty}
    (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants) (hf : (fnm, ft) ∈ vdecl.fields) :
    WfTy Δ adt.variances.length [] [] ft = true ∧
    noSurfaceMeth ft = true ∧
    (∀ k (hk : k < adt.variances.length), checkVariance true adt.variances[k] k ft = true) := by
  have h1 : checkAdtWf Δ adt = true := List.all_eq_true.mp hwf adt hadt
  simp only [checkAdtWf, Bool.and_eq_true] at h1
  have h2 : checkVariantWf Δ adt.variances vdecl = true := List.all_eq_true.mp h1.1.2 vdecl hvar
  simp only [checkVariantWf, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.mp h2.2 (fnm, ft) hf
  simp only [Bool.and_eq_true] at h3
  refine ⟨h3.1.1, h3.1.2, ?_⟩
  intro k hk
  have hmem : k ∈ List.range adt.variances.length := List.mem_range.mpr hk
  have h4 := List.all_eq_true.mp h3.2 k hmem
  simp [List.getElem?_eq_getElem hk] at h4
  exact h4

theorem renameAll_substTyList_of_freeFrom (ρT ρK ρR : Nat → Nat) {tyArgs : List Ty} {ft : Ty}
    (hfree : freeFrom tyArgs.length 0 0 ft = true) :
    renameAll ρT ρK ρR (substTyList tyArgs ft) = substTyList (renameAllList ρT ρK ρR tyArgs) ft := by
  unfold substTyList substTy
  rw [renameAll_substAll]
  apply substAll_eq_of_freeFrom hfree
  · intro i hi
    have hi' : i < (renameAllList ρT ρK ρR tyArgs).length := by rw [renameAllList_length]; exact hi
    rw [renameAllList_eq_map] at hi' ⊢
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro _ h; exact absurd h (Nat.not_lt_zero _)

theorem substAll_substTyList_of_freeFrom (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    {tyArgs : List Ty} {ft : Ty}
    (hfree : freeFrom tyArgs.length 0 0 ft = true) :
    substAll σT σK σR (substTyList tyArgs ft) = substTyList (substAllList σT σK σR tyArgs) ft := by
  unfold substTyList substTy
  rw [substAll_substAll]
  apply substAll_eq_of_freeFrom hfree
  · intro i hi
    have hi' : i < (substAllList σT σK σR tyArgs).length := by rw [substAllList_length]; exact hi
    rw [substAllList_eq_map] at hi' ⊢
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro _ h; exact absurd h (Nat.not_lt_zero _)

theorem instantiateVariantFields_renameAll {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty} (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants)
    (hlen : tyArgs.length = adt.variances.length) (ρT ρK ρR : Nat → Nat) :
    (instantiateVariantFields vdecl tyArgs).map (renameAll ρT ρK ρR) =
      instantiateVariantFields vdecl (renameAllList ρT ρK ρR tyArgs) := by
  unfold instantiateVariantFields
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨fnm, ft⟩
  have hprop := wfAdts_variant_field_props hwf hadt hvar hp
  have hfree : freeFrom tyArgs.length 0 0 ft = true := hlen ▸ wfTy_to_freeFrom hprop.1
  exact renameAll_substTyList_of_freeFrom ρT ρK ρR hfree

theorem instantiateVariantFields_substAll {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty} (hwf : WfAdts Δ) (hadt : adt ∈ Δ) (hvar : vdecl ∈ adt.variants)
    (hlen : tyArgs.length = adt.variances.length)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    (instantiateVariantFields vdecl tyArgs).map (substAll σT σK σR) =
      instantiateVariantFields vdecl (substAllList σT σK σR tyArgs) := by
  unfold instantiateVariantFields
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨fnm, ft⟩
  have hprop := wfAdts_variant_field_props hwf hadt hvar hp
  have hfree : freeFrom tyArgs.length 0 0 ft = true := hlen ▸ wfTy_to_freeFrom hprop.1
  exact substAll_substTyList_of_freeFrom σT σK σR hfree

private theorem δ_ty_closed (p : Prim) :
    (∀ t ∈ (δ_ty p).1, freeFrom 0 0 0 t = true) ∧
    freeFrom 0 0 0 (δ_ty p).2 = true ∧
    SepTy [] [] (δ_ty p).2 = true := by
  refine ⟨?_, ?_, ?_⟩
  · cases p <;> intro t ht <;> simp [δ_ty] at ht <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl

theorem sepSchema_hconcat_static_any {ΓK ΓR : List (List ColKey)}
    {s1 : Schema} {es2 : List (ColKey × Ty)} {ord2 : Bool}
    (hs1 : SepSchema ΓK ΓR s1 = true)
    (hs2 : SepSchema ΓK ΓR (.mk es2 .closed ord2) = true)
    (hap : es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) = true) :
    SepSchema ΓK ΓR (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)) = true := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
    have hnm1 : noSurfaceMethKeyFields es1 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.2
    have hkf1 : SepKeyFields ΓK ΓR es1 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.2
    have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
    have hnm2 : noSurfaceMethKeyFields es2 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.2
    have hkf2 : SepKeyFields ΓK ΓR es2 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.2
    have hpw_all : pairwiseKeyApart ΓK ((es1 ++ es2).map Prod.fst) = true := by
      rw [List.map_append]
      refine pairwiseKeyApart_append hpw1 hpw2 ?_
      intro x hx y hy
      obtain ⟨⟨kx, tx⟩, hpx, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
      have hka := List.all_eq_true.mp hap (ky, ty) hpy
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
      rw [keyApart_symm]
      exact hka.1 (kx, tx) hpx
    have hnm_all : noSurfaceMethKeyFields (es1 ++ es2) = true := by
      rw [noSurfaceMethKeyFields_append]; simp [hnm1, hnm2]
    have hkf_all : SepKeyFields ΓK ΓR (es1 ++ es2) = true := by
      rw [sepKeyFields_append]; simp [hkf1, hkf2]
    cases tl1 with
    | closed =>
      simp only [Schema.entries, Schema.tail, SepSchema, SepRowTail, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hpw_all, hnm_all⟩, hkf_all⟩, trivial⟩, trivial⟩
    | slush u =>
      have hord1 : !ord1 = true := by simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.2
      have hord1_f : ord1 = false := by cases ord1 <;> simp at hord1 ⊢
      subst hord1_f
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, Bool.false_and, Bool.and_eq_true] at hs1 ⊢
      exact ⟨⟨⟨⟨hpw_all, hnm_all⟩, hkf_all⟩, hs1.1.2⟩, rfl⟩
    | rvar r =>
      have hord1 : !ord1 = true := by simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.2.1
      have hord1_f : ord1 = false := by cases ord1 <;> simp at hord1 ⊢
      subst hord1_f
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, SepRowTail, Bool.false_and, Bool.and_eq_true, List.all_eq_true] at hs1 ⊢
      refine ⟨⟨⟨⟨hpw_all, hnm_all⟩, hkf_all⟩, trivial⟩, rfl, ?_⟩
      intro p hp
      cases List.mem_append.mp hp with
      | inl hp1 => exact hs1.2.2 p hp1
      | inr hp2 =>
        have hka := List.all_eq_true.mp hap p hp2
        simp only [KeyApartFromSchema, Schema.tail, Bool.and_eq_true] at hka
        exact hka.2

theorem hasTypeFields_fst_eq {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts → fs.map Prod.fst = fts.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons _ hrest => congrArg _ (hasTypeFields_fst_eq hrest)

theorem hasType_sepTy {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ e T →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      SepTy ΓK ΓR T = true := by
  intro tvars ΓK ΓR Γ e T ht
  have hrec := @HasType.rec Δ D ST RI
    (fun _ ΓK ΓR Γ _ T _ => WfKeyCtx ΓK = true → SepTyList ΓK ΓR Γ = true → SepTy ΓK ΓR T = true)
    (fun _ ΓK ΓR Γ _ ts _ => WfKeyCtx ΓK = true → SepTyList ΓK ΓR Γ = true → SepTyList ΓK ΓR ts = true)
    (fun _ ΓK ΓR Γ _ fts _ => WfKeyCtx ΓK = true → SepTyList ΓK ΓR Γ = true → SepTyFields ΓK ΓR fts = true)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_bvar => intro _ _ _ _ _ _ hget _ hsΓ; exact sepTy_of_getElem hsΓ hget
  case t_gvar => intro _ _ _ _ _ _ _ _ hs _ _; exact sepTy_from_empty hs
  case t_lit_num => intros; rfl
  case t_lit_str => intros; rfl
  case t_lit_bool => intros; rfl
  case t_lit_nothing => intros; rfl
  case t_lam =>
    intro _ _ _ _ _ _ _ hsepP _ _ ih hwfK hsΓ
    simp [SepTy, hsepP, ih hwfK (sepTyList_append hsepP hsΓ)]
  case t_recLam => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsepRes _ _ _ _ _ _; exact hsepRes
  case t_letrec =>
    intro _ _ _ _ _ _ _ _ _ hsepSig _ _ _ _ ihBody hwfK hsΓ
    exact ihBody hwfK (sepTyList_append hsepSig hsΓ)
  case t_methVal =>
    intro _ ΓK0 ΓR0 Γ0 selfTy _ _ hsepS _ _ hcall _ ih hwfK hsΓ
    have hsΓ' : SepTyList ΓK0 ΓR0 (selfTy :: Γ0) = true := by simp [SepTyList, hsepS, hsΓ]
    simp [SepTy, hsepS, ih hwfK hsΓ', hcall]
  case t_tyLam =>
    intro _ _ _ _ _ _ _ _ ih hwfK hsΓ
    exact ih hwfK (sepTyList_map_shiftTy 1 hsΓ)
  case t_tyApp =>
    intro _ _ _ _ _ _ _ _ hsepA _ hnmA ihe hwfK hsΓ
    exact sepTy_substTy0 hwfK hsepA hnmA (ihe hwfK hsΓ)
  case t_keyLam =>
    intro _ _ _ _ avoid _ _ _ _ _ ih hwfK hsΓ
    exact ih (wfKeyCtx_enterKey avoid hwfK) (sepTyList_map_shiftKey1 avoid hsΓ)
  case t_keyApp =>
    intro _ _ _ _ _ _ _ _ _ _ hap ihe hwfK hsΓ
    exact sepTy_substAll (allSubstValid_substKey0 hwfK hap) (ihe hwfK hsΓ)
  case t_rowLam =>
    intro _ _ _ _ avoid _ _ _ _ _ ih hwfK hsΓ
    exact ih hwfK (sepTyList_map_shiftRow1 avoid hsΓ)
  case t_rowApp =>
    intro _ _ _ _ _ _ _ _ _ hsepSch _ _ hap ihe hwfK hsΓ
    exact sepTy_substAll (allSubstValid_substRow0 hwfK hsepSch hap) (ihe hwfK hsΓ)
  case t_fold => intro _ _ _ _ _ _ hsepM _ _ _ _ _; exact hsepM
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe hwfK hsΓ
    have hm := ihe hwfK hsΓ
    exact sepTy_substTy0 hwfK hm rfl hm
  case t_tuple => intro _ _ _ _ _ _ _ _ ihArgs hwfK hsΓ; exact ihArgs hwfK hsΓ
  case t_tupleGet =>
    intro _ _ _ _ _ _ _ _ _ hget ihe hwfK hsΓ
    exact sepTy_of_getElem (ihe hwfK hsΓ) hget
  case t_record => intro _ _ _ _ _ _ _ _ _ ihFs hwfK hsΓ; exact ihFs hwfK hsΓ
  case t_record_val => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihFs hwfK hsΓ; exact ihFs hwfK hsΓ
  case t_getField =>
    intro _ _ _ _ _ _ _ _ _ hlk _ ihe hwfK hsΓ
    exact sepTy_of_lookupField (ihe hwfK hsΓ) hlk
  case t_getFieldDirect =>
    intro _ _ _ _ _ _ _ _ _ hlk _ ihe hwfK hsΓ
    exact sepTy_of_lookupField (ihe hwfK hsΓ) hlk
  case t_getField_meth =>
    intro _ _ _ _ _ _ _ _ _ _ hlk _ ihe hwfK hsΓ
    have hm := sepTy_of_lookupField (ihe hwfK hsΓ) hlk
    simp [SepTy] at hm
    exact hm.1.2
  case t_getField_open =>
    intro _ ΓK0 ΓR0 _ _ _ s _ hsepS _ hlk _ _ _ _
    have hkf : SepKeyFields ΓK0 ΓR0 s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.2
    exact sepTy_of_lookupColKey hkf hlk
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihBase ihUpds hwfK hsΓ
    exact sepTyFields_recExtend (ihBase hwfK hsΓ) (ihUpds hwfK hsΓ)
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ _ hsepS _ _ _ _ _ _ _
    exact sepSchema_withOrdered hsepS
  case t_instFields =>
    intro _ _ _ _ _ _ _ _ _ _ _ happ _ ihe hwfK hsΓ
    exact sepTyFields_applyInstFieldTysRel hwfK (ihe hwfK hsΓ) happ
  case t_rowLit =>
    intro _ ΓK0 ΓR0 _ _ _ fts hdist hnm hfs ihFs hwfK hsΓ
    have hsepF := ihFs hwfK hsΓ
    rw [hasTypeFields_fst_eq hfs] at hdist
    have hmapFst : (fts.map (fun (k, t) => (ColKey.lit k, t))).map Prod.fst = (fts.map Prod.fst).map ColKey.lit := by
      simp [List.map_map]
    have hkf : ∀ {l : List (PString × Ty)}, SepTyFields ΓK0 ΓR0 l = true →
        SepKeyFields ΓK0 ΓR0 (l.map (fun (k, t) => (.lit k, t))) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [SepTyFields] at hl; simp [SepKeyFields, hl.1, ih hl.2]
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    rw [hmapFst, noSurfaceMethKeyFields_map_lit]
    exact ⟨⟨⟨⟨distinctStrings_to_pairwiseLit ΓK0 hdist, hnm⟩, hkf hsepF⟩, trivial⟩, trivial⟩
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm _ _ _ ihVal hwfK hsΓ
    simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnm, ihVal hwfK hsΓ]
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm _ _ _ ihVal hwfK hsΓ
    simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnm, ihVal hwfK hsΓ]
  case t_rowGet_static =>
    intro _ ΓK0 ΓR0 _ _ _ s _ _ hsepS hlk _ _ _ _ _ _
    have hkf : SepKeyFields ΓK0 ΓR0 s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.2
    exact sepTy_of_lookupColKey hkf hlk
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow _ hwfK hsΓ
    have hr := ihRow hwfK hsΓ
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hr
    exact hr.1.2.1
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihRow _ hwfK hsΓ
    have hr := ihRow hwfK hsΓ
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hr
    exact hr.1.2.1
  case t_rowHas => intros; rfl
  case t_rowColCount => intros; rfl
  case t_rowColNameN => intros; rfl
  case t_tableLit =>
    intro _ ΓK0 ΓR0 _ _ cols _ _ colTys hdist hlen hsepC _ hnmC _ _ _ _
    have hfst : ∀ {cs : List PString} {ts : List Ty}, cs.length = ts.length →
        ((cs.zip ts).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cs.map ColKey.lit := by
      intro cs ts hl
      induction cs generalizing ts with
      | nil => rfl
      | cons _ _ ih => cases ts with | nil => cases hl | cons _ _ => simp [ih (Nat.succ.inj hl)]
    have hnmZ : ∀ {cs : List PString} {ts : List Ty}, noSurfaceMethList ts = true →
        noSurfaceMethKeyFields ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
      intro cs ts hn
      induction cs generalizing ts with
      | nil => rfl
      | cons _ _ ih => cases ts with | nil => rfl | cons _ _ => simp [noSurfaceMethList] at hn; simp [noSurfaceMethKeyFields, hn.1, ih hn.2]
    have hkfZ : ∀ {cs : List PString} {ts : List Ty}, SepTyList ΓK0 ΓR0 ts = true →
        SepKeyFields ΓK0 ΓR0 ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
      intro cs ts hs
      induction cs generalizing ts with
      | nil => rfl
      | cons _ _ ih => cases ts with | nil => rfl | cons _ _ => simp [SepTyList] at hs; simp [SepKeyFields, hs.1, ih hs.2]
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    rw [hfst hlen]
    exact ⟨⟨⟨⟨distinctStrings_to_pairwiseLit ΓK0 hdist, hnmZ hnmC⟩, hkfZ hsepC⟩, trivial⟩, trivial⟩
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV _ hnmV _ _ _ _
    simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hsepV, hnmV]
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV _ hnmV _ _ _ _
    simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hsepV, hnmV]
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ _ ihRow hwfK hsΓ
    exact sepSchema_withOrdered (ihRow hwfK hsΓ)
  case t_tableLen => intros; rfl
  case t_tableColCount => intros; rfl
  case t_tableColNameN => intros; rfl
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl _ hwfK hsΓ
    exact sepSchema_withOrdered (ihTbl hwfK hsΓ)
  case t_tableCell_static =>
    intro _ ΓK0 ΓR0 _ _ _ _ s _ _ hsepS hlk _ _ _ _ _ _ _ _
    have hkf : SepKeyFields ΓK0 ΓR0 s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.2
    exact sepTy_of_lookupColKey hkf hlk
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl _ _ hwfK hsΓ
    have hr := ihTbl hwfK hsΓ
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hr
    exact hr.1.2.1
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl _ _ hwfK hsΓ
    have hr := ihTbl hwfK hsΓ
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hr
    exact hr.1.2.1
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl _ _ hwfK hsΓ
    have hr := ihTbl hwfK hsΓ
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hr
    exact hr.1.2.1
  case t_tableRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl _ hwfK hsΓ
    exact sepSchema_withOrdered (ihTbl hwfK hsΓ)
  case t_tableEmpty => intro _ _ _ _ _ _ _ ihTbl hwfK hsΓ; exact ihTbl hwfK hsΓ
  case t_tableAddRow => intro _ _ _ _ _ _ _ _ _ ihTbl _ hwfK hsΓ; exact ihTbl hwfK hsΓ
  case t_tableStack => intro _ _ _ _ _ _ _ _ _ ih1 _ hwfK hsΓ; exact ih1 hwfK hsΓ
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ hsep1 hsep2 hap _ _ _ _ _ _
    exact sepSchema_hconcat_static_any hsep1 hsep2 hap
  case t_tableHConcat_slush => intro _ _ _ _ _ _ _ _ hsep1 _ _ _ _ _ _; exact hsep1
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsepS _ hnmV _ _ _ _ _ ihVals hwfK hsΓ
    have hv := ihVals hwfK hsΓ
    simp only [SepTy, SepSchema, SepKeyFields, Bool.and_eq_true] at hv
    exact sepSchema_replaceCol hsepS hv.1.1.2.1 hnmV
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ _ _ _ _ _
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hsepU, hnmU⟩, rfl⟩
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ hsepS _ _ _ _ _ _ _
    exact sepSchema_dropCol hsepS
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU _ _ _ _ _ _
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hsepU, hnmU⟩, rfl⟩
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS _ hap _ _ _ _ _ _ hwfK _
    exact sepSchema_renameCol hwfK hsepS hap
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ _ _ _ _ _
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hsepU, hnmU⟩, rfl⟩
  case t_tableSelect_static =>
    intro _ ΓK0 ΓR0 _ _ _ s _ _ hsepS _ hpw hsel _ _ _ _ _ _
    have hnm_es : noSurfaceMethKeyFields s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.2
    have hkf_es : SepKeyFields ΓK0 ΓR0 s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.2
    obtain ⟨hfst_out, hnm_out, hkf_out⟩ := sepSchema_selectLookup hnm_es hkf_es hsel
    simp [SepTy, SepSchema, SepRowTail, hfst_out, hpw, hnm_out, hkf_out]
  case t_tableSelect_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ _ _ _
    simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hsepU, hnmU⟩, rfl⟩
  case t_refVal => intro _ _ _ _ _ _ _ hs _ _ _ _; exact sepTy_from_empty hs
  case t_allocRef => intro _ _ _ _ _ _ hsepT _ _ _ _ _ _; exact hsepT
  case t_allocUninit => intro _ _ _ _ _ hsepT _ _ _ _; exact hsepT
  case t_deref => intro _ _ _ _ _ _ _ ihe hwfK hsΓ; exact ihe hwfK hsΓ
  case t_setRef => intros; rfl
  case t_arrVal => intro _ _ _ _ _ _ _ hs _ _ _ _; exact sepTy_from_empty hs
  case t_rawArrayLit => intro _ _ _ _ _ _ hsepT _ _ _ _ _ _; exact hsepT
  case t_rawArrayOf => intro _ _ _ _ _ _ _ hsepT _ _ _ _ _ _ _ _; exact hsepT
  case t_rawArrayGet => intro _ _ _ _ _ _ _ _ _ iha _ hwfK hsΓ; exact iha hwfK hsΓ
  case t_rawArraySet => intro _ _ _ _ _ _ _ _ _ _ _ iha _ _ hwfK hsΓ; exact iha hwfK hsΓ
  case t_rawArrayLen => intros; rfl
  case t_adtCtor =>
    intro _ ΓK0 ΓR0 _ _ _ tyArgs _ _ adt _ _ _ _ hsepA _ _ _ _ _ _
    have hzip : ∀ (vs : List Variance) {ts : List Ty}, SepTyList ΓK0 ΓR0 ts = true →
        SepTyVars ΓK0 ΓR0 (vs.zip ts) = true := by
      intro vs
      induction vs with
      | nil => intros; rfl
      | cons _ rest ih =>
        intro ts hs
        cases ts with
        | nil => rfl
        | cons _ _ => simp [SepTyList] at hs; simp [SepTyVars, hs.1, ih hs.2]
    exact hzip adt.variances hsepA
  case t_cases_exhaustive => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsepR _ _ _ _ _ _ _ _; exact hsepR
  case t_cases_else => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsepR _ _ _ _ _ _ _ _ _; exact hsepR
  case t_isAdt => intros; rfl
  case t_isVariant => intros; rfl
  case t_asTag => intro _ _ _ _ tag _ _ _ _ _ _ _ _ _; cases tag <;> rfl
  case t_app =>
    intro _ _ _ _ _ _ _ _ _ _ ihFn _ hwfK hsΓ
    have hf := ihFn hwfK hsΓ
    simp [SepTy] at hf
    exact hf.2
  case t_primApp =>
    intro _ _ _ _ p _ _ retTy _ hδ _ _ _ _
    have hp := (δ_ty_closed p).2.2
    have heq : (δ_ty p).2 = retTy := by rw [hδ]
    rw [heq] at hp
    exact sepTy_from_empty hp
  case t_structEq2 => intros; rfl
  case t_structWithin3 => intros; rfl
  case t_eqStep => intros; rfl
  case t_let =>
    intro _ _ _ _ ty _ _ _ hsepT _ _ _ _ ihBody hwfK hsΓ
    exact ihBody hwfK (by simp [SepTyList, hsepT, hsΓ])
  case t_if => intro _ _ _ _ _ _ _ _ _ _ _ _ iht _ hwfK hsΓ; exact iht hwfK hsΓ
  case t_seq => intro _ _ _ _ _ _ _ _ _ _ _ ih2 hwfK hsΓ; exact ih2 hwfK hsΓ
  case t_sub =>
    intro _ _ _ _ _ _ _ _ _ hsub _ _ _
    exact (sepSub_sepTy hsub).2
  case t_tryCatch => intro _ _ _ _ _ _ _ _ _ ihb _ hwfK hsΓ; exact ihb hwfK hsΓ
  case t_raise => intros; rfl
  case t_refineCast => intro _ _ _ _ _ _ _ _ _ _ _ hsepT _ _ _ _ _ _ _ _; exact hsepT
  case t_refineCheck => intro _ _ _ _ _ _ _ _ _ _ _ _ hsepT _ _ _ _ _ _ _ _; exact hsepT
  case t_refine_val => intro _ _ _ _ _ _ _ _ _ _ hsepT _ _ _ _ _ _; exact hsepT
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ hsub _ _ _
    exact (sepSub_sepTy hsub).2
  case nil => intros; rfl
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes hwfK hsΓ
    simp [SepTyList, ihe hwfK hsΓ, ihes hwfK hsΓ]
  case nil => intros; rfl
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs hwfK hsΓ
    simp [SepTyFields, ihe hwfK hsΓ, ihfs hwfK hsΓ]
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  exact ht

theorem hasTypeFields_sepTy {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      SepTyFields ΓK ΓR fts = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons he hrest, hwfK, hsΓ => by
    simp [SepTyFields, hasType_sepTy he hwfK hsΓ, hasTypeFields_sepTy hrest hwfK hsΓ]

theorem sepSchemaSub_of_same_entries {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {es1 es2 : List (ColKey × Ty)} {tl : RowTail}
    (hs1 : SepSchema ΓK ΓR (.mk es1 tl false) = true)
    (hs2 : SepSchema ΓK ΓR (.mk es2 tl false) = true)
    (hmem12 : ∀ p ∈ es1, p ∈ es2)
    (hmem21 : ∀ p ∈ es2, p ∈ es1) :
    SepSchemaSub ΓK ΓR (.mk es1 tl false) (.mk es2 tl false) := by
  have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
  have hkf2 : SepKeyFields ΓK ΓR es2 = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.2
  have hpres : ∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true :=
    fun p hp => isSome_lookupColKey_of_mem (hmem12 p hp)
  have hkl : ∀ {rem : List (ColKey × Ty)},
      (∀ p ∈ rem, p ∈ es2) → SepKeyFields ΓK ΓR rem = true → SepKeyLookup ΓK ΓR es1 rem := by
    intro rem hsub hkrem
    induction rem with
    | nil => exact .nil
    | cons p rest ih =>
      rcases p with ⟨k2, t2⟩
      simp [SepKeyFields] at hkrem
      have hp1 : (k2, t2) ∈ es1 := hmem21 (k2, t2) (hsub (k2, t2) List.mem_cons_self)
      have hlk1 : lookupColKey es1 k2 = some t2 := lookupColKey_of_mem_pairwise hwfK hpw1 hp1
      exact .cons hlk1 (.sep_refl hkrem.1)
        (ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hkrem.2)
  have hd : ∀ {u2 : Ty} {rem : List (ColKey × Ty)},
      (∀ p ∈ rem, p ∈ es1) → SepSlushDropped ΓK ΓR es1 es2 u2 rem := by
    intro u2 rem hsub
    induction rem with
    | nil => exact .nil
    | cons p rest ih =>
      rcases p with ⟨k1, t0⟩
      exact .cons_present (hpres (k1, t0) (hsub (k1, t0) List.mem_cons_self))
        (ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)))
  cases tl with
  | closed => exact .unordered_closed hs1 hs2 hpres (hkl (fun _ hp => hp) hkf2)
  | rvar r => exact .unordered_rvar hs1 hs2 hpres (hkl (fun _ hp => hp) hkf2)
  | slush u =>
    have hu : SepTy ΓK ΓR u = true := by
      simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs1; exact hs1.1.2.1
    exact .unordered_slush hs1 hs2 (hkl (fun _ hp => hp) hkf2) (hd (fun _ hp => hp)) (.slush (.sep_refl hu))

theorem sepSchemaSub_swap_append {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {xs ys zs : List (ColKey × Ty)} {tl : RowTail}
    (hs1 : SepSchema ΓK ΓR (.mk ((xs ++ ys) ++ zs) tl false) = true)
    (hs2 : SepSchema ΓK ΓR (.mk ((xs ++ zs) ++ ys) tl false) = true) :
    SepSchemaSub ΓK ΓR (.mk ((xs ++ ys) ++ zs) tl false) (.mk ((xs ++ zs) ++ ys) tl false) := by
  refine sepSchemaSub_of_same_entries hwfK hs1 hs2 ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hxy | hz
    · rcases List.mem_append.mp hxy with hx | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hy
    · exact List.mem_append_left _ (List.mem_append_right _ hz)
  · intro p hp
    rcases List.mem_append.mp hp with hxz | hy
    · rcases List.mem_append.mp hxz with hx | hz
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hz
    · exact List.mem_append_left _ (List.mem_append_right _ hy)

def TyRenValid (tvars tvars' : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ i < tvars, ρ i < tvars'

theorem tyRenValid_lift {tvars tvars' : Nat} {ρ : Nat → Nat} (k : Nat)
    (hρ : TyRenValid tvars tvars' ρ) :
    TyRenValid (tvars + k) (tvars' + k) (liftTyRen k ρ) := by
  intro i hi
  unfold liftTyRen
  split
  · omega
  · have hik : i - k < tvars := by omega
    have hlt := hρ (i - k) hik
    omega

structure FullRenValid (tvars tvars' : Nat) (ΓK ΓR ΓK' ΓR' : List (List ColKey))
    (ρT ρK ρR : Nat → Nat) : Prop where
  wfK'   : WfKeyCtx ΓK' = true
  tyRen  : TyRenValid tvars tvars' ρT
  keyRen : TyRenValid ΓK.length ΓK'.length ρK
  rowRen : TyRenValid ΓR.length ΓR'.length ρR
  allRen : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR

theorem fullRenValid_liftTy {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR) :
    FullRenValid (tvars + 1) (tvars' + 1) ΓK ΓR ΓK' ΓR' (liftTyRen 1 ρT) ρK ρR :=
  ⟨hv.wfK', tyRenValid_lift 1 hv.tyRen, hv.keyRen, hv.rowRen, hv.allRen⟩

theorem fullRenValid_liftKey {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (av : List ColKey)
    (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR) :
    FullRenValid tvars tvars'
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      ((shiftKeyList 1 (renameColKeyList ρK av)) :: ΓK'.map (shiftKeyList 1)) (ΓR'.map (shiftKeyList 1))
      ρT (liftTyRen 1 ρK) ρR := by
  refine ⟨wfKeyCtx_enterKey (renameColKeyList ρK av) hv.wfK', hv.tyRen, ?_, ?_,
    allRenValid_liftKey av hv.allRen⟩
  · simpa using tyRenValid_lift 1 hv.keyRen
  · simpa using hv.rowRen

theorem fullRenValid_liftRow {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (av : List ColKey)
    (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR) :
    FullRenValid tvars tvars' ΓK (av :: ΓR) ΓK' (renameColKeyList ρK av :: ΓR')
      ρT ρK (liftTyRen 1 ρR) := by
  refine ⟨hv.wfK', hv.tyRen, hv.keyRen, ?_, allRenValid_liftRow av hv.allRen⟩
  simpa using tyRenValid_lift 1 hv.rowRen

theorem shiftAll_renameAll_100 (ρT ρK ρR : Nat → Nat) (t : Ty) :
    shiftAll 1 0 0 (renameAll ρT ρK ρR t) = renameAll (liftTyRen 1 ρT) ρK ρR (shiftAll 1 0 0 t) := by
  unfold shiftAll
  rw [renameAll_comp, renameAll_comp]
  refine renameAll_ext (fun i => ?_) (fun _ => rfl) (fun _ => rfl) t
  have hge : ¬ (i + 1 < 1) := by omega
  simp [liftTyRen, hge]; omega

theorem shiftAll_renameAll_010 (ρT ρK ρR : Nat → Nat) (t : Ty) :
    shiftAll 0 1 0 (renameAll ρT ρK ρR t) = renameAll ρT (liftTyRen 1 ρK) ρR (shiftAll 0 1 0 t) := by
  unfold shiftAll
  rw [renameAll_comp, renameAll_comp]
  refine renameAll_ext (fun _ => rfl) (fun i => ?_) (fun _ => rfl) t
  have hge : ¬ (i + 1 < 1) := by omega
  simp [liftTyRen, hge]; omega

theorem shiftAll_renameAll_001 (ρT ρK ρR : Nat → Nat) (t : Ty) :
    shiftAll 0 0 1 (renameAll ρT ρK ρR t) = renameAll ρT ρK (liftTyRen 1 ρR) (shiftAll 0 0 1 t) := by
  unfold shiftAll
  rw [renameAll_comp, renameAll_comp]
  refine renameAll_ext (fun _ => rfl) (fun _ => rfl) (fun i => ?_) t
  have hge : ¬ (i + 1 < 1) := by omega
  simp [liftTyRen, hge]; omega

theorem renameAll_wrapPolyBinders :
    ∀ (pbs : List PolyBinder) (ρT ρK ρR : Nat → Nat) (u : Ty),
      let (ρT', ρK', ρR') := liftAllRenBinders ρT ρK ρR pbs
      renameAll ρT ρK ρR (wrapPolyBinders pbs u) =
        wrapPolyBinders (renamePolyBinders ρK pbs) (renameAll ρT' ρK' ρR' u)
  | [], _, _, _, _ => rfl
  | .ty :: bs, ρT, ρK, ρR, u => by
    simp only [wrapPolyBinders, renamePolyBinders, liftAllRenBinders, renameAll]
    exact congrArg Ty.forall_ (renameAll_wrapPolyBinders bs (liftTyRen 1 ρT) ρK ρR u)
  | .key av :: bs, ρT, ρK, ρR, u => by
    simp only [wrapPolyBinders, renamePolyBinders, liftAllRenBinders, renameAll]
    exact congrArg (Ty.forallKey _) (renameAll_wrapPolyBinders bs ρT (liftTyRen 1 ρK) ρR u)
  | .row av :: bs, ρT, ρK, ρR, u => by
    simp only [wrapPolyBinders, renamePolyBinders, liftAllRenBinders, renameAll]
    exact congrArg (Ty.forallRow _) (renameAll_wrapPolyBinders bs ρT ρK (liftTyRen 1 ρR) u)

theorem sigRecTys_renameAllSig (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig), sigRecTys (renameAllSig ρT ρK ρR sig) = (sigRecTys sig).map (renameAll ρT ρK ρR)
  | [] => rfl
  | (pbs, ps, rt) :: ss => by
    have hw := renameAll_wrapPolyBinders pbs ρT ρK ρR (.arrow ps rt)
    rcases hlift : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    rw [hlift] at hw
    simp only [renameAll] at hw
    simp only [renameAllSig, hlift, sigRecTys, List.map_cons, hw]
    exact congrArg _ (sigRecTys_renameAllSig ρT ρK ρR ss)

theorem checkPolyBindersWf_rename :
    ∀ {pbs : List PolyBinder} {nk nk' : Nat} {ρK : Nat → Nat},
      TyRenValid nk nk' ρK →
      checkPolyBindersWf nk pbs = true →
      checkPolyBindersWf nk' (renamePolyBinders ρK pbs) = true
  | [], _, _, _, _, _ => rfl
  | .ty :: bs, _, _, _, hρ, h => checkPolyBindersWf_rename (pbs := bs) hρ h
  | .key av :: bs, _, _, _, hρ, h => by
    simp [checkPolyBindersWf] at h
    rw [wfColKeyList_eq_freeColKeyList] at h
    simp [renamePolyBinders, checkPolyBindersWf, wfColKeyList_eq_freeColKeyList,
      freeColKeyList_rename hρ h.1, checkPolyBindersWf_rename (tyRenValid_lift 1 hρ) h.2]
  | .row av :: bs, _, _, _, hρ, h => by
    simp [checkPolyBindersWf] at h
    rw [wfColKeyList_eq_freeColKeyList] at h
    simp [renamePolyBinders, checkPolyBindersWf, wfColKeyList_eq_freeColKeyList,
      freeColKeyList_rename hρ h.1, checkPolyBindersWf_rename hρ h.2]

theorem enterPolyBinders_renameAll (pbs : List PolyBinder) :
    ∀ {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      (Γ : List Ty) {ρT ρK ρR : Nat → Nat},
      FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
      let (tvars1, ΓK1, ΓR1, Γ1) := enterPolyBinders tvars ΓK ΓR Γ pbs
      let (tvars1', ΓK1', ΓR1', Γ1') := enterPolyBinders tvars' ΓK' ΓR'
        (Γ.map (renameAll ρT ρK ρR)) (renamePolyBinders ρK pbs)
      let (ρT1, ρK1, ρR1) := liftAllRenBinders ρT ρK ρR pbs
      FullRenValid tvars1 tvars1' ΓK1 ΓR1 ΓK1' ΓR1' ρT1 ρK1 ρR1 ∧
      Γ1' = Γ1.map (renameAll ρT1 ρK1 ρR1) := by
  induction pbs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hv; exact ⟨hv, rfl⟩
  | cons b bs ih =>
    intro tvars tvars' ΓK ΓR ΓK' ΓR' Γ ρT ρK ρR hv
    cases b with
    | ty =>
      simp only [enterPolyBinders, renamePolyBinders, liftAllRenBinders]
      have hmap : (Γ.map (renameAll ρT ρK ρR)).map (shiftAll 1 0 0) =
          (Γ.map (shiftAll 1 0 0)).map (renameAll (liftTyRen 1 ρT) ρK ρR) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_renameAll_100 ρT ρK ρR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 1 0 0)) (fullRenValid_liftTy hv)
    | key av =>
      simp only [enterPolyBinders, renamePolyBinders, liftAllRenBinders]
      have hmap : (Γ.map (renameAll ρT ρK ρR)).map (shiftAll 0 1 0) =
          (Γ.map (shiftAll 0 1 0)).map (renameAll ρT (liftTyRen 1 ρK) ρR) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_renameAll_010 ρT ρK ρR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 0 1 0)) (fullRenValid_liftKey av hv)
    | row av =>
      simp only [enterPolyBinders, renamePolyBinders, liftAllRenBinders]
      have hmap : (Γ.map (renameAll ρT ρK ρR)).map (shiftAll 0 0 1) =
          (Γ.map (shiftAll 0 0 1)).map (renameAll ρT ρK (liftTyRen 1 ρR)) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_renameAll_001 ρT ρK ρR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 0 0 1)) (fullRenValid_liftRow av hv)

theorem applyPolyArgsRel_renameAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR) :
    ∀ {args : List PolyArg} {u res : Ty},
      applyPolyArgsRel tvars ΓK ΓR args u = some res →
      applyPolyArgsRel tvars' ΓK' ΓR' (renamePolyArgs ρT ρK ρR args) (renameAll ρT ρK ρR u) =
        some (renameAll ρT ρK ρR res)
  | [], _, _, h => by simp [applyPolyArgsRel] at h; subst h; rfl
  | arg :: rest, u, _, h => by
    cases arg with
    | ty argTy =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hs' := sepTy_renameAll (ρT := ρT) hv.allRen hc.1.1
        have hf' := freeFrom_renameAll hc.1.2 hv.tyRen hv.keyRen hv.rowRen
        have hn' : noSurfaceMeth (renameAll ρT ρK ρR argTy) = true := by
          rw [noSurfaceMeth_renameAll]; exact hc.2
        simp only [renamePolyArgs, renameAll, applyPolyArgsRel, hs', hf', hn', Bool.and_self, ↓reduceIte,
          ← renameAll_substTy0]
        exact applyPolyArgsRel_renameAll hv h
      · cases h
    | key k =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      rename_i av b
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hwk' : WfColKey ΓK'.length (renameColKey ρK k) = true := by
          rw [wfColKey_eq_freeColKey] at hc ⊢
          exact freeColKey_rename hv.keyRen hc.1
        have hap' : (renameColKeyList ρK av).all (KeyApart ΓK' (renameColKey ρK k)) = true := by
          have hall := hc.2
          clear h hc
          induction av with
          | nil => rfl
          | cons ak aks ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hall
            simp only [renameColKeyList, List.all_cons, Bool.and_eq_true]
            exact ⟨hv.allRen.2.1 k ak hall.1, ih hall.2⟩
        simp only [renamePolyArgs, renameAll, applyPolyArgsRel, hwk', hap', Bool.and_self, ↓reduceIte,
          ← renameAll_substKey0]
        exact applyPolyArgsRel_renameAll hv h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      rename_i av b
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hs' := sepSchema_renameAll (ρT := ρT) hv.allRen hc.1.1.1
        have hf' := freeFromSchema_renameAll hc.1.1.2 hv.tyRen hv.keyRen hv.rowRen
        have hord' : (renameAllSchema ρT ρK ρR sch).ordered = false := by
          rcases sch with ⟨_, _, ord⟩
          have ho := hc.1.2
          cases ord <;> simp [renameAllSchema, Schema.ordered] at ho ⊢
        have hap' : (renameColKeyList ρK av).all
            (fun ak => KeyApartFromSchema ΓK' ΓR' ak (renameAllSchema ρT ρK ρR sch)) = true := by
          have hall := hc.2
          clear h hc
          induction av with
          | nil => rfl
          | cons ak aks ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hall
            simp only [renameColKeyList, List.all_cons, Bool.and_eq_true]
            exact ⟨keyApartFromSchema_renameAll hv.allRen hall.1, ih hall.2⟩
        simp only [renamePolyArgs, renameAll, applyPolyArgsRel, hs', hf', hord', hap',
          Bool.not_false, Bool.and_self, ↓reduceIte, ← renameAll_substRow0]
        exact applyPolyArgsRel_renameAll hv h
      · cases h

private theorem recExtendFields_renameAll (ρT ρK ρR : Nat → Nat)
    (baseFs updTys : List (PString × Ty)) :
    renameAllFields ρT ρK ρR (recExtendFields baseFs updTys) =
      recExtendFields (renameAllFields ρT ρK ρR baseFs) (renameAllFields ρT ρK ρR updTys) := by
  have hrep : ∀ (l : List (PString × Ty)),
      renameAllFields ρT ρK ρR (replaceRecordFields updTys l) =
        replaceRecordFields (renameAllFields ρT ρK ρR updTys) (renameAllFields ρT ρK ρR l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, t⟩
      simp only [replaceRecordFields, renameAllFields, lookupField_renameAllFields]
      cases lookupField updTys k <;> simp [renameAllFields, ih]
  have happ : ∀ (l : List (PString × Ty)),
      renameAllFields ρT ρK ρR (appendNewRecordFields baseFs l) =
        appendNewRecordFields (renameAllFields ρT ρK ρR baseFs) (renameAllFields ρT ρK ρR l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, u⟩
      simp only [appendNewRecordFields, renameAllFields, lookupField_renameAllFields]
      cases lookupField baseFs k <;> simp [renameAllFields, ih]
  have hmrg : ∀ (a b : List (PString × Ty)),
      renameAllFields ρT ρK ρR (a ++ b) = renameAllFields ρT ρK ρR a ++ renameAllFields ρT ρK ρR b := by
    intro a b; induction a with | nil => rfl | cons _ _ ih => simp [renameAllFields, ih]
  rw [recExtendFields, hmrg, hrep, happ]; rfl

private theorem validSelfSep_renameAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    (ρT : Nat → Nat) {ρK ρR : Nat → Nat} (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR)
    {recTy selfTy : Ty} (h : ValidSelfSep ΓK ΓR recTy selfTy) :
    ValidSelfSep ΓK' ΓR' (renameAll ρT ρK ρR recTy) (renameAll ρT ρK ρR selfTy) := by
  rcases h with hdir | ⟨muBody, hmu, hunf⟩
  · exact Or.inl (sepSub_renameAll hdir ρT ρK ρR hv)
  · have hmu' := sepSub_renameAll hmu ρT ρK ρR hv
    have hunf' := sepSub_renameAll hunf ρT ρK ρR hv
    rw [renameAll_substTy0] at hunf'
    exact Or.inr ⟨renameAll (liftTyRen 1 ρT) ρK ρR muBody, hmu', hunf'⟩

mutual
private theorem tyEq_refl : ∀ (t : Ty), tyEq t t = true
  | .num => by simp [tyEq]
  | .str => by simp [tyEq]
  | .bool => by simp [tyEq]
  | .nothing => by simp [tyEq]
  | .top => by simp [tyEq]
  | .bot => by simp [tyEq]
  | .singStr k => by simp [tyEq]
  | .tvar i => by simp [tyEq]
  | .arrow ps r => by simp [tyEq, tyEqList_refl ps, tyEq_refl r]
  | .meth s fn => by simp [tyEq, tyEq_refl s, tyEq_refl fn]
  | .forall_ b => by simp [tyEq, tyEq_refl b]
  | .forallKey av b => by simp [tyEq, tyEq_refl b]
  | .forallRow av b => by simp [tyEq, tyEq_refl b]
  | .mu b => by simp [tyEq, tyEq_refl b]
  | .tuple ts => by simp [tyEq, tyEqList_refl ts]
  | .ref t => by simp [tyEq, tyEq_refl t]
  | .rawArray t => by simp [tyEq, tyEq_refl t]
  | .record fs => by simp [tyEq, tyEqFields_refl fs]
  | .openRec s => by simp [tyEq, schemaEq_refl s]
  | .table s => by simp [tyEq, schemaEq_refl s]
  | .row s => by simp [tyEq, schemaEq_refl s]
  | .data id as_ => by simp [tyEq, tyEqVarList_refl as_]
  | .refine id as_ va u => by simp [tyEq, tyEqVarList_refl as_, tyEq_refl u]
  | .union a b => by simp [tyEq, tyEq_refl a, tyEq_refl b]

private theorem rowTailEq_refl : ∀ (tl : RowTail), rowTailEq tl tl = true
  | .closed => by simp [rowTailEq]
  | .slush t => by simp [rowTailEq, tyEq_refl t]
  | .rvar i => by simp [rowTailEq]

private theorem schemaEq_refl : ∀ (s : Schema), schemaEq s s = true
  | .mk es tl ord => by simp [schemaEq, rowTailEq_refl tl, tyEqKeyFields_refl es]

private theorem tyEqKeyFields_refl : ∀ (es : List (ColKey × Ty)), tyEqKeyFields es es = true
  | [] => by simp [tyEqKeyFields]
  | (k, t) :: rest => by simp [tyEqKeyFields, tyEq_refl t, tyEqKeyFields_refl rest]

private theorem tyEqList_refl : ∀ (ts : List Ty), tyEqList ts ts = true
  | [] => by simp [tyEqList]
  | t :: rest => by simp [tyEqList, tyEq_refl t, tyEqList_refl rest]

private theorem tyEqFields_refl : ∀ (fs : List (PString × Ty)), tyEqFields fs fs = true
  | [] => by simp [tyEqFields]
  | (k, t) :: rest => by simp [tyEqFields, tyEq_refl t, tyEqFields_refl rest]

private theorem tyEqVarList_refl : ∀ (vs : List (Variance × Ty)), tyEqVarList vs vs = true
  | [] => by simp [tyEqVarList]
  | (v, t) :: rest => by simp [tyEqVarList, tyEq_refl t, tyEqVarList_refl rest]
end

private theorem renameFieldInsts_fst (ρT ρK ρR : Nat → Nat) :
    ∀ (insts : List FieldPolyInst), (renameFieldInsts ρT ρK ρR insts).map Prod.fst = insts.map Prod.fst
  | [] => rfl
  | (k, _, _) :: rest => congrArg (k :: ·) (renameFieldInsts_fst ρT ρK ρR rest)

private theorem checkInstTargetsInRecord_renameAll (ρT ρK ρR : Nat → Nat) (fts : List (PString × Ty)) :
    ∀ (insts : List FieldPolyInst),
      checkInstTargetsInRecord (renameAllFields ρT ρK ρR fts) (renameFieldInsts ρT ρK ρR insts) =
        checkInstTargetsInRecord fts insts
  | [] => rfl
  | (k, _, _) :: rest => by
    simp only [renameFieldInsts, checkInstTargetsInRecord, lookupField_renameAllFields]
    cases lookupField fts k <;> simp [checkInstTargetsInRecord_renameAll ρT ρK ρR fts rest]

private theorem lookupFieldInst_renameFieldInsts (ρT ρK ρR : Nat → Nat) :
    ∀ (insts : List FieldPolyInst) (k : PString),
      lookupFieldInst (renameFieldInsts ρT ρK ρR insts) k =
        match lookupFieldInst insts k with
        | some (pArgs, ps) => some (renamePolyArgs ρT ρK ρR pArgs, renameAllList ρT ρK ρR ps)
        | none => none
  | [], _ => rfl
  | (k', pArgs, ps) :: rest, k => by
    simp only [renameFieldInsts, lookupFieldInst]
    split
    · rfl
    · exact lookupFieldInst_renameFieldInsts ρT ρK ρR rest k

private theorem instOneFieldTyRel_renameAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR)
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (h : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft') :
    instOneFieldTyRel tvars' ΓK' ΓR' (renamePolyArgs ρT ρK ρR pArgs)
      (renameAllList ρT ρK ρR ps) (renameAll ρT ρK ρR ft) = some (renameAll ρT ρK ρR ft') := by
  rcases instOneFieldTyRel_inv h with ⟨selfTy, fnTy, retTy, rfl, rfl, happ⟩ | ⟨retTy, hnm, rfl, happ⟩
  · have happ' := applyPolyArgsRel_renameAll hv happ
    simp only [renameAll, instOneFieldTyRel, happ', tyEqList_refl, ↓reduceIte]
  · have hnm' : noSurfaceMeth (renameAll ρT ρK ρR ft) = true := by
      rw [noSurfaceMeth_renameAll]; exact hnm
    have happ' := applyPolyArgsRel_renameAll hv happ
    rw [instOneFieldTyRel_of_noSurfaceMeth _ _ _ _ _ hnm']
    simp only [renameAll] at happ' ⊢
    rw [happ']
    simp [tyEqList_refl]

private theorem applyInstFieldTysRel_renameAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {ρT ρK ρR : Nat → Nat} (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR)
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      applyInstFieldTysRel tvars' ΓK' ΓR' (renameFieldInsts ρT ρK ρR insts)
        (renameAllFields ρT ρK ρR fts) = some (renameAllFields ρT ρK ρR outFts)
  | [], _, h => by simp [applyInstFieldTysRel] at h; subst h; rfl
  | (k, ft) :: rest, _, h => by
    simp only [applyInstFieldTysRel] at h
    cases hr : applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      dsimp only at h
      have ihr := applyInstFieldTysRel_renameAll hv hr
      simp only [renameAllFields, applyInstFieldTysRel, ihr, lookupFieldInst_renameFieldInsts]
      cases hlk : lookupFieldInst insts k with
      | none =>
        rw [hlk] at h
        cases h
        rfl
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h ⊢
        cases hi : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          cases h
          rw [instOneFieldTyRel_renameAll hv hi]
          rfl

private theorem openOverrideFields_renameAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    (ρT : Nat → Nat) {ρK ρR : Nat → Nat} (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR)
    {sObj : Schema} :
    ∀ {updTys : List (PString × Ty)},
      OpenOverrideFields ΓK ΓR sObj updTys →
      OpenOverrideFields ΓK' ΓR' (renameAllSchema ρT ρK ρR sObj) (renameAllFields ρT ρK ρR updTys)
  | [], .nil => .nil
  | (k, _) :: _, .cons_val (tDecl := tDecl) hlk hnm hsub hrest => by
    have hlk' : lookupColKey (renameAllSchema ρT ρK ρR sObj).entries (.lit k) =
        some (renameAll ρT ρK ρR tDecl) := by
      rcases sObj with ⟨es, tl, ord⟩
      dsimp only [Schema.entries] at hlk
      have h0 := lookupColKey_renameAllKeyFields (ρT := ρT) (ρR := ρR) hv.1 es (.lit k)
      simp [renameAllSchema, Schema.entries, renameColKey, hlk] at h0 ⊢
      exact h0
    exact .cons_val hlk' (by rw [noSurfaceMeth_renameAll]; exact hnm)
      (sepSub_renameAll hsub ρT ρK ρR hv) (openOverrideFields_renameAll ρT hv hrest)
  | (k, .meth _ _) :: _, .cons_meth (tDecl := tDecl) hlk hvself hsub hrest => by
    have hlk' : lookupColKey (renameAllSchema ρT ρK ρR sObj).entries (.lit k) =
        some (renameAll ρT ρK ρR tDecl) := by
      rcases sObj with ⟨es, tl, ord⟩
      dsimp only [Schema.entries] at hlk
      have h0 := lookupColKey_renameAllKeyFields (ρT := ρT) (ρR := ρR) hv.1 es (.lit k)
      simp [renameAllSchema, Schema.entries, renameColKey, hlk] at h0 ⊢
      exact h0
    exact .cons_meth hlk' (validSelfSep_renameAll ρT hv hvself)
      (sepSub_renameAll hsub ρT ρK ρR hv) (openOverrideFields_renameAll ρT hv hrest)

private theorem replaceColEntries_renameAll {ρT ρK ρR : Nat → Nat}
    (hinj : ∀ i j, ρK i = ρK j → i = j) (k : ColKey) (vTy : Ty) :
    ∀ (es : List (ColKey × Ty)),
      renameAllKeyFields ρT ρK ρR (replaceColEntries k vTy es) =
        replaceColEntries (renameColKey ρK k) (renameAll ρT ρK ρR vTy) (renameAllKeyFields ρT ρK ρR es)
  | [] => rfl
  | (ek, et) :: rest => by
    simp only [replaceColEntries, renameAllKeyFields, renameColKey_beq_of_inj hinj ek k]
    split <;> simp [renameAllKeyFields, replaceColEntries_renameAll hinj k vTy rest]

private theorem dropColEntries_renameAll {ρT ρK ρR : Nat → Nat}
    (hinj : ∀ i j, ρK i = ρK j → i = j) (k : ColKey) :
    ∀ (es : List (ColKey × Ty)),
      renameAllKeyFields ρT ρK ρR (dropColEntries k es) =
        dropColEntries (renameColKey ρK k) (renameAllKeyFields ρT ρK ρR es)
  | [] => rfl
  | (ek, et) :: rest => by
    simp only [dropColEntries, renameAllKeyFields, renameColKey_beq_of_inj hinj ek k]
    split <;> simp [renameAllKeyFields, dropColEntries_renameAll hinj k rest]

private theorem renameColEntries_renameAll {ρT ρK ρR : Nat → Nat}
    (hinj : ∀ i j, ρK i = ρK j → i = j) (kOld kNew : ColKey) :
    ∀ (es : List (ColKey × Ty)),
      renameAllKeyFields ρT ρK ρR (renameColEntries kOld kNew es) =
        renameColEntries (renameColKey ρK kOld) (renameColKey ρK kNew) (renameAllKeyFields ρT ρK ρR es)
  | [] => rfl
  | (ek, et) :: rest => by
    simp only [renameColEntries, renameAllKeyFields, renameColKey_beq_of_inj hinj ek kOld]
    split <;> simp [renameAllKeyFields, renameColEntries_renameAll hinj kOld kNew rest]

private theorem selectLookupCols_renameAll {ρT ρK ρR : Nat → Nat}
    (hinj : ∀ i j, ρK i = ρK j → i = j) (es : List (ColKey × Ty)) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols es ks = some outEs →
      selectLookupCols (renameAllKeyFields ρT ρK ρR es) (renameColKeyList ρK ks) =
        some (renameAllKeyFields ρT ρK ρR outEs)
  | [], _, h => by simp [selectLookupCols] at h; subst h; rfl
  | k :: ks, _, h => by
    simp only [selectLookupCols] at h
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at h
    | some t =>
      cases hrest : selectLookupCols es ks with
      | none => simp [hlk, hrest] at h
      | some rest =>
        simp [hlk, hrest] at h; subst h
        simp [renameColKeyList, selectLookupCols, lookupColKey_renameAllKeyFields hinj es k, hlk,
          selectLookupCols_renameAll hinj es hrest, renameAllKeyFields]

private theorem zip_lit_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (cols : List PString) (ts : List Ty),
      renameAllKeyFields ρT ρK ρR ((cols.zip ts).map (fun (c, t) => (.lit c, t))) =
        (cols.zip (renameAllList ρT ρK ρR ts)).map (fun (c, t) => (.lit c, t))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, t :: ts => by
    simp [renameAllList, renameAllKeyFields, renameColKey, zip_lit_renameAll ρT ρK ρR cs ts]

private theorem lookupFieldExpr_mapVal (f : Expr → Expr) :
    ∀ (vfs : List (PString × Expr)) (k : PString),
      lookupFieldExpr (vfs.map (fun (s, e) => (s, f e))) k = (lookupFieldExpr vfs k).map f
  | [], _ => rfl
  | (k', v) :: rest, k => by
    simp only [List.map_cons, lookupFieldExpr]
    split
    · rfl
    · exact lookupFieldExpr_mapVal f rest k

private theorem pickRecordFields_mapVal (f : Expr → Expr) (vfs : List (PString × Expr)) :
    ∀ (ks : List PString) {act : List (PString × Expr)},
      pickRecordFields vfs ks = some act →
      pickRecordFields (vfs.map (fun (s, e) => (s, f e))) ks = some (act.map (fun (s, e) => (s, f e)))
  | [], _, h => by simp [pickRecordFields] at h; subst h; rfl
  | k :: ks, _, h => by
    simp only [pickRecordFields] at h ⊢
    cases hlk : lookupFieldExpr vfs k with
    | none => simp [hlk] at h
    | some v =>
      cases hrest : pickRecordFields vfs ks with
      | none => simp [hlk, hrest] at h
      | some rest =>
        simp [hlk, hrest] at h; subst h
        rw [lookupFieldExpr_mapVal f vfs k, hlk, Option.map_some,
          pickRecordFields_mapVal f vfs ks hrest]
        rfl

private theorem renameAllFields_fst_eq (ρT ρK ρR : Nat → Nat) :
    ∀ (fts : List (PString × Ty)), (renameAllFields ρT ρK ρR fts).map Prod.fst = fts.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => congrArg (k :: ·) (renameAllFields_fst_eq ρT ρK ρR rest)

private theorem renameAllExprFields_eq_map (ρT ρK ρR : Nat → Nat) :
    ∀ (vfs : List (PString × Expr)),
      renameAllExprFields ρT ρK ρR vfs = vfs.map (fun (k, e) => (k, renameAllExpr ρT ρK ρR e))
  | [] => rfl
  | (k, e) :: rest => congrArg ((k, renameAllExpr ρT ρK ρR e) :: ·) (renameAllExprFields_eq_map ρT ρK ρR rest)

mutual
private theorem isVal_renameAllExpr (ρT ρK ρR : Nat → Nat) :
    ∀ {e : Expr}, isVal e = true → isVal (renameAllExpr ρT ρK ρR e) = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _
  | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _ | .refVal _, _ | .arrVal _, _ => rfl
  | .fold _ inner, h => isVal_renameAllExpr ρT ρK ρR (e := inner) (by simpa [isVal] using h)
  | .tuple (some _) es, h => isValList_renameAllExprList ρT ρK ρR (by simpa [isVal] using h)
  | .record (some _) fs, h => isValFields_renameAllExprFields ρT ρK ρR (by simpa [isVal] using h)
  | .rowLit (some _) fs, h => isValFields_renameAllExprFields ρT ρK ρR (by simpa [isVal] using h)
  | .tableLit (some _) _ _ rs, h => isValRows_renameAllExprRows ρT ρK ρR (by simpa [isVal] using h)
  | .adtCtor _ _ _ (some _) es, h => isValList_renameAllExprList ρT ρK ρR (by simpa [isVal] using h)
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h | .keyApp _ _, h | .rowApp _ _, h
  | .unfold _, h | .tuple none _, h | .tupleGet _ _, h | .record none _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit none _, h | .rowLit1 _ _, h | .rowGet _ _, h
  | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h | .tableLit none _ _ _, h
  | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h
  | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ none _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h
  | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h | .tryCatch _ _, h | .raise _, h
  | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => by simp [isVal] at h

private theorem isValList_renameAllExprList (ρT ρK ρR : Nat → Nat) :
    ∀ {es : List Expr}, isValList es = true → isValList (renameAllExprList ρT ρK ρR es) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValList] at h
    simp [renameAllExprList, isValList, isVal_renameAllExpr ρT ρK ρR h.1, isValList_renameAllExprList ρT ρK ρR h.2]

private theorem isValFields_renameAllExprFields (ρT ρK ρR : Nat → Nat) :
    ∀ {fs : List (PString × Expr)}, isValFields fs = true → isValFields (renameAllExprFields ρT ρK ρR fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [isValFields] at h
    simp [renameAllExprFields, isValFields, isVal_renameAllExpr ρT ρK ρR h.1, isValFields_renameAllExprFields ρT ρK ρR h.2]

private theorem isValRows_renameAllExprRows (ρT ρK ρR : Nat → Nat) :
    ∀ {rs : List (List Expr)}, isValRows rs = true → isValRows (renameAllExprRows ρT ρK ρR rs) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValRows] at h
    simp [renameAllExprRows, isValRows, isValList_renameAllExprList ρT ρK ρR h.1, isValRows_renameAllExprRows ρT ρK ρR h.2]
end

private theorem substAllFields_fst_eq (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fts : List (PString × Ty)), (substAllFields σT σK σR fts).map Prod.fst = fts.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => congrArg (k :: ·) (substAllFields_fst_eq σT σK σR rest)

private theorem substAllExprFields_eq_map (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (vfs : List (PString × Expr)),
      substAllExprFields σT σK σR vfs = vfs.map (fun (k, e) => (k, substAllExpr σT σK σR e))
  | [] => rfl
  | (k, e) :: rest => congrArg ((k, substAllExpr σT σK σR e) :: ·) (substAllExprFields_eq_map σT σK σR rest)

mutual
private theorem isVal_substAllExpr (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {e : Expr}, isVal e = true → isVal (substAllExpr σT σK σR e) = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _
  | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _ | .refVal _, _ | .arrVal _, _ => rfl
  | .fold _ inner, h => isVal_substAllExpr σT σK σR (e := inner) (by simpa [isVal] using h)
  | .tuple (some _) es, h => isValList_substAllExprList σT σK σR (by simpa [isVal] using h)
  | .record (some _) fs, h => isValFields_substAllExprFields σT σK σR (by simpa [isVal] using h)
  | .rowLit (some _) fs, h => isValFields_substAllExprFields σT σK σR (by simpa [isVal] using h)
  | .tableLit (some _) _ _ rs, h => isValRows_substAllExprRows σT σK σR (by simpa [isVal] using h)
  | .adtCtor _ _ _ (some _) es, h => isValList_substAllExprList σT σK σR (by simpa [isVal] using h)
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h | .keyApp _ _, h | .rowApp _ _, h
  | .unfold _, h | .tuple none _, h | .tupleGet _ _, h | .record none _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit none _, h | .rowLit1 _ _, h | .rowGet _ _, h
  | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h | .tableLit none _ _ _, h
  | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h
  | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ none _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h
  | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h | .tryCatch _ _, h | .raise _, h
  | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => by simp [isVal] at h

private theorem isValList_substAllExprList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {es : List Expr}, isValList es = true → isValList (substAllExprList σT σK σR es) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValList] at h
    simp [substAllExprList, isValList, isVal_substAllExpr σT σK σR h.1, isValList_substAllExprList σT σK σR h.2]

private theorem isValFields_substAllExprFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {fs : List (PString × Expr)}, isValFields fs = true → isValFields (substAllExprFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [isValFields] at h
    simp [substAllExprFields, isValFields, isVal_substAllExpr σT σK σR h.1, isValFields_substAllExprFields σT σK σR h.2]

private theorem isValRows_substAllExprRows (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {rs : List (List Expr)}, isValRows rs = true → isValRows (substAllExprRows σT σK σR rs) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValRows] at h
    simp [substAllExprRows, isValRows, isValList_substAllExprList σT σK σR h.1, isValRows_substAllExprRows σT σK σR h.2]
end

private theorem noWrapperBVar_renameAllExpr :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr), noWrapperBVar (renameAllExpr ρT ρK ρR e) = noWrapperBVar e
  | _, _, _, .bvar _ => rfl
  | ρT, ρK, ρR, .fold _ e => noWrapperBVar_renameAllExpr ρT ρK ρR e
  | ρT, ρK, ρR, .tyLam e => noWrapperBVar_renameAllExpr (liftTyRen 1 ρT) ρK ρR e
  | ρT, ρK, ρR, .keyLam _ e => noWrapperBVar_renameAllExpr ρT (liftTyRen 1 ρK) ρR e
  | ρT, ρK, ρR, .rowLam _ e => noWrapperBVar_renameAllExpr ρT ρK (liftTyRen 1 ρR) e
  | _, _, _, .gvar _ | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _
  | _, _, _, .letrec _ _ _ | _, _, _, .methVal _ _ | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _
  | _, _, _, .rowApp _ _ | _, _, _, .unfold _ | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _ | _, _, _, .rowHas _ _
  | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _ | _, _, _, .tableLit _ _ _ _
  | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _ | _, _, _, .tableLen _
  | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _ | _, _, _, .tableRowN _ _
  | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _ | _, _, _, .tableRow _ _
  | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _ | _, _, _, .tableStack _ _
  | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _ | _, _, _, .tableDrop _ _
  | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _ | _, _, _, .refVal _
  | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _
  | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .adtCtor _ _ _ _ _ | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _
  | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _ | _, _, _, .app _ _ | _, _, _, .primApp _ _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _ | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _
  | _, _, _, .sub _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => rfl

private theorem noWrapperBVarFields_renameAllExprFields (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)), noWrapperBVarFields (renameAllExprFields ρT ρK ρR fs) = noWrapperBVarFields fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [renameAllExprFields, noWrapperBVarFields, noWrapperBVar_renameAllExpr ρT ρK ρR e,
      noWrapperBVarFields_renameAllExprFields ρT ρK ρR fs]

private theorem isFuncOrMeth_renameAllExpr :
    ∀ (ρT ρK ρR : Nat → Nat) (e : Expr),
      isFuncVal (renameAllExpr ρT ρK ρR e) = isFuncVal e ∧
      isMethVal (renameAllExpr ρT ρK ρR e) = isMethVal e
  | ρT, ρK, ρR, .fold _ e => isFuncOrMeth_renameAllExpr ρT ρK ρR e
  | ρT, ρK, ρR, .tyLam e => isFuncOrMeth_renameAllExpr (liftTyRen 1 ρT) ρK ρR e
  | ρT, ρK, ρR, .keyLam _ e => isFuncOrMeth_renameAllExpr ρT (liftTyRen 1 ρK) ρR e
  | ρT, ρK, ρR, .rowLam _ e => isFuncOrMeth_renameAllExpr ρT ρK (liftTyRen 1 ρR) e
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _
  | _, _, _, .letrec _ _ _ | _, _, _, .methVal _ _ | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _
  | _, _, _, .rowApp _ _ | _, _, _, .unfold _ | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _ | _, _, _, .rowHas _ _
  | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _ | _, _, _, .tableLit _ _ _ _
  | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _ | _, _, _, .tableLen _
  | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _ | _, _, _, .tableRowN _ _
  | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _ | _, _, _, .tableRow _ _
  | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _ | _, _, _, .tableStack _ _
  | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _ | _, _, _, .tableDrop _ _
  | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _ | _, _, _, .refVal _
  | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _
  | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .adtCtor _ _ _ _ _ | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _
  | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _ | _, _, _, .app _ _ | _, _, _, .primApp _ _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _ | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _
  | _, _, _, .sub _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => ⟨rfl, rfl⟩

private theorem filterTypedRecordVals_renameAllExprFields (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      filterTypedRecordVals (renameAllExprFields ρT ρK ρR fs) =
        renameAllExprList ρT ρK ρR (filterTypedRecordVals fs)
  | [] => rfl
  | (_, e) :: rest => by
    obtain ⟨hf, hm⟩ := isFuncOrMeth_renameAllExpr ρT ρK ρR e
    simp only [renameAllExprFields, filterTypedRecordVals, hf, hm]
    split <;> simp [renameAllExprList, filterTypedRecordVals_renameAllExprFields ρT ρK ρR rest]

private theorem noWrapperBVar_substAllExpr :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e : Expr),
      noWrapperBVar (substAllExpr σT σK σR e) = noWrapperBVar e
  | _, _, _, .bvar _ => rfl
  | σT, σK, σR, .fold _ e => noWrapperBVar_substAllExpr σT σK σR e
  | σT, σK, σR, .tyLam e =>
    noWrapperBVar_substAllExpr (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) e
  | σT, σK, σR, .keyLam _ e =>
    noWrapperBVar_substAllExpr (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) e
  | σT, σK, σR, .rowLam _ e =>
    noWrapperBVar_substAllExpr (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) e
  | _, _, _, .gvar _ | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _
  | _, _, _, .letrec _ _ _ | _, _, _, .methVal _ _ | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _
  | _, _, _, .rowApp _ _ | _, _, _, .unfold _ | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _ | _, _, _, .rowHas _ _
  | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _ | _, _, _, .tableLit _ _ _ _
  | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _ | _, _, _, .tableLen _
  | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _ | _, _, _, .tableRowN _ _
  | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _ | _, _, _, .tableRow _ _
  | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _ | _, _, _, .tableStack _ _
  | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _ | _, _, _, .tableDrop _ _
  | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _ | _, _, _, .refVal _
  | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _
  | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .adtCtor _ _ _ _ _ | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _
  | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _ | _, _, _, .app _ _ | _, _, _, .primApp _ _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _ | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _
  | _, _, _, .sub _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => rfl

private theorem noWrapperBVarFields_substAllExprFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Expr)), noWrapperBVarFields (substAllExprFields σT σK σR fs) = noWrapperBVarFields fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [substAllExprFields, noWrapperBVarFields, noWrapperBVar_substAllExpr σT σK σR e,
      noWrapperBVarFields_substAllExprFields σT σK σR fs]

private theorem isFuncOrMeth_substAllExpr :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e : Expr),
      isFuncVal (substAllExpr σT σK σR e) = isFuncVal e ∧
      isMethVal (substAllExpr σT σK σR e) = isMethVal e
  | σT, σK, σR, .fold _ e => isFuncOrMeth_substAllExpr σT σK σR e
  | σT, σK, σR, .tyLam e =>
    isFuncOrMeth_substAllExpr (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) e
  | σT, σK, σR, .keyLam _ e =>
    isFuncOrMeth_substAllExpr (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) e
  | σT, σK, σR, .rowLam _ e =>
    isFuncOrMeth_substAllExpr (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) e
  | _, _, _, .bvar _ | _, _, _, .gvar _ | _, _, _, .lit _ | _, _, _, .lam _ _ | _, _, _, .recLam _ _ _ _
  | _, _, _, .letrec _ _ _ | _, _, _, .methVal _ _ | _, _, _, .tyApp _ _ | _, _, _, .keyApp _ _
  | _, _, _, .rowApp _ _ | _, _, _, .unfold _ | _, _, _, .tuple _ _ | _, _, _, .tupleGet _ _
  | _, _, _, .record _ _ | _, _, _, .recExtend _ _ | _, _, _, .instFields _ _ | _, _, _, .getField _ _ | _, _, _, .getFieldDirect _ _
  | _, _, _, .rowLit _ _ | _, _, _, .rowLit1 _ _ | _, _, _, .rowGet _ _ | _, _, _, .rowHas _ _
  | _, _, _, .rowColCount _ | _, _, _, .rowColNameN _ _ | _, _, _, .tableLit _ _ _ _
  | _, _, _, .tableEmpty1 _ _ | _, _, _, .tableEmptyFromRow _ | _, _, _, .tableLen _
  | _, _, _, .tableColCount _ | _, _, _, .tableColNameN _ _ | _, _, _, .tableRowN _ _
  | _, _, _, .tableCell _ _ _ | _, _, _, .tableCellIndex _ _ _ | _, _, _, .tableRow _ _
  | _, _, _, .tableEmpty _ | _, _, _, .tableAddRow _ _ | _, _, _, .tableStack _ _
  | _, _, _, .tableHConcat _ _ | _, _, _, .tableReplaceCol _ _ _ | _, _, _, .tableDrop _ _
  | _, _, _, .tableRename _ _ _ | _, _, _, .tableSelect _ _ | _, _, _, .refVal _
  | _, _, _, .allocRef _ _ | _, _, _, .allocUninit _ | _, _, _, .deref _ | _, _, _, .setRef _ _
  | _, _, _, .arrVal _ | _, _, _, .rawArrayLit _ _ | _, _, _, .rawArrayOf _ _ _
  | _, _, _, .rawArrayGet _ _ | _, _, _, .rawArraySet _ _ _ | _, _, _, .rawArrayLen _
  | _, _, _, .adtCtor _ _ _ _ _ | _, _, _, .cases_ _ _ _ _ _ _ | _, _, _, .isAdt _ _
  | _, _, _, .isVariant _ _ _ | _, _, _, .asTag _ _ _ | _, _, _, .app _ _ | _, _, _, .primApp _ _
  | _, _, _, .eqStep _ _ _ _ | _, _, _, .let_ _ _ _ | _, _, _, .if_ _ _ _ | _, _, _, .seq _ _
  | _, _, _, .sub _ _ | _, _, _, .tryCatch _ _ | _, _, _, .raise _
  | _, _, _, .refineCast _ _ _ _ | _, _, _, .refineCheck _ _ _ _ => ⟨rfl, rfl⟩

private theorem filterTypedRecordVals_substAllExprFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Expr)),
      filterTypedRecordVals (substAllExprFields σT σK σR fs) =
        substAllExprList σT σK σR (filterTypedRecordVals fs)
  | [] => rfl
  | (_, e) :: rest => by
    obtain ⟨hf, hm⟩ := isFuncOrMeth_substAllExpr σT σK σR e
    simp only [substAllExprFields, filterTypedRecordVals, hf, hm]
    split <;> simp [substAllExprList, filterTypedRecordVals_substAllExprFields σT σK σR rest]

theorem typing_renameAll {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {Γ : List Ty}
    {e : Expr} {T : Ty} {ρT ρK ρR : Nat → Nat}
    (hwfAdts : WfAdts Δ)
    (ht : HasType Δ D ST tvars ΓK ΓR Γ e T)
    (hv : FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR) :
    HasType Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
      (renameAllExpr ρT ρK ρR e) (renameAll ρT ρK ρR T) := by
  revert tvars' ΓK' ΓR' ρT ρK ρR
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasType Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
          (renameAllExpr ρT ρK ρR e) (renameAll ρT ρK ρR T))
    (fun tvars ΓK ΓR Γ es ts _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeArgs Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
          (renameAllExprList ρT ρK ρR es) (ts.map (renameAll ρT ρK ρR)))
    (fun tvars ΓK ΓR Γ fs fts _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeFields Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
          (renameAllExprFields ρT ρK ρR fs) (renameAllFields ρT ρK ρR fts))
    (fun tvars ΓK ΓR Γ rows colTys _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeRows Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
          (renameAllExprRows ρT ρK ρR rows) (renameAllList ρT ρK ρR colTys))
    (fun tvars ΓK ΓR Γ es ks _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeSelectCols Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR))
          (renameAllExprList ρT ρK ρR es) (renameColKeyList ρK ks))
    (fun tvars ΓK ΓR Γ_rec ss bs _ =>
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeBodies Δ D ST tvars' ΓK' ΓR' (Γ_rec.map (renameAll ρT ρK ρR))
          (renameAllSig ρT ρK ρR ss) (renameAllBodies ss ρT ρK ρR bs))
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      tyArgs.length = adt.variances.length →
      adt ∈ Δ →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
        FullRenValid tvars tvars' ΓK ΓR ΓK' ΓR' ρT ρK ρR →
        HasTypeBranches Δ D ST tvars' ΓK' ΓR' (Γ.map (renameAll ρT ρK ρR)) adt
          (renameAllList ρT ρK ρR tyArgs) (renameAll ρT ρK ρR retTy)
          (renameAllExprBranches ρT ρK ρR branches))
  apply hrec
  case t_bvar =>
    intro _ _ _ _ _ _ hi _ _ _ _ _ _ _
    exact .t_bvar (by simp [hi])
  case t_gvar =>
    intro _ _ _ _ _ _ hd hfree hsep _ _ _ ρT ρK ρR _
    rw [renameAll_closed hfree ρT ρK ρR]
    exact .t_gvar hd hfree hsep
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam =>
    intro _ _ _ _ paramTys _ _ hsepP hfP _ ih _ _ _ ρT ρK ρR hv
    have hb := ih hv
    rw [List.map_append, ← renameAllList_eq_map] at hb
    exact .t_lam (sepTyList_renameAll hv.allRen hsepP)
      (freeFromList_renameAll hfP hv.tyRen hv.keyRen hv.rowRen) hb
  case t_recLam =>
    intro _ _ _ _ sig bodies idx pArgs pbs ps rt resTy hlen hidx hsepSig hfSig hsepRes hfRes happ _ ihBodies tvars' ΓK' ΓR' ρT ρK ρR hv
    have hlen' : (renameAllSig ρT ρK ρR sig).length = (renameAllBodies sig ρT ρK ρR bodies).length := by
      rw [renameAllSig_length, renameAllBodies_length]; exact hlen
    have hidx' := renameAllSig_get ρT ρK ρR hidx
    rcases hlift : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    rw [hlift] at hidx'
    have hw := renameAll_wrapPolyBinders pbs ρT ρK ρR (.arrow ps rt)
    rw [hlift] at hw
    simp only [renameAll] at hw
    have happ' := applyPolyArgsRel_renameAll hv happ
    rw [hw] at happ'
    have hb := ihBodies hv
    rw [List.map_append, ← sigRecTys_renameAllSig] at hb
    have hsepSig' : SepTyList ΓK' ΓR' (sigRecTys (renameAllSig ρT ρK ρR sig)) = true := by
      rw [sigRecTys_renameAllSig, ← renameAllList_eq_map]
      exact sepTyList_renameAll hv.allRen hsepSig
    have hfSig' : freeFromList tvars' ΓK'.length ΓR'.length (sigRecTys (renameAllSig ρT ρK ρR sig)) = true := by
      rw [sigRecTys_renameAllSig, ← renameAllList_eq_map]
      exact freeFromList_renameAll hfSig hv.tyRen hv.keyRen hv.rowRen
    exact .t_recLam hlen' hidx' hsepSig' hfSig'
      (sepTy_renameAll hv.allRen hsepRes)
      (freeFrom_renameAll hfRes hv.tyRen hv.keyRen hv.rowRen) happ' hb
  case t_letrec =>
    intro _ _ _ _ sig bodies _ _ hlen hsepSig hfSig _ _ ihBodies ihBody tvars' ΓK' ΓR' ρT ρK ρR hv
    have hlen' : (renameAllSig ρT ρK ρR sig).length = (renameAllBodies sig ρT ρK ρR bodies).length := by
      rw [renameAllSig_length, renameAllBodies_length]; exact hlen
    have hb := ihBodies hv
    have hbody := ihBody hv
    rw [List.map_append, ← sigRecTys_renameAllSig] at hb hbody
    have hsepSig' : SepTyList ΓK' ΓR' (sigRecTys (renameAllSig ρT ρK ρR sig)) = true := by
      rw [sigRecTys_renameAllSig, ← renameAllList_eq_map]
      exact sepTyList_renameAll hv.allRen hsepSig
    have hfSig' : freeFromList tvars' ΓK'.length ΓR'.length (sigRecTys (renameAllSig ρT ρK ρR sig)) = true := by
      rw [sigRecTys_renameAllSig, ← renameAllList_eq_map]
      exact freeFromList_renameAll hfSig hv.tyRen hv.keyRen hv.rowRen
    exact .t_letrec hlen' hsepSig' hfSig' hb hbody
  case t_methVal =>
    intro _ _ _ _ selfTy _ _ hsepS hvalS hfS hcall _ ih _ _ _ ρT ρK ρR hv
    have hb := ih hv
    rw [List.map_cons] at hb
    exact .t_methVal (sepTy_renameAll hv.allRen hsepS)
      (by rw [validMethSelfTy_renameAll]; exact hvalS)
      (freeFrom_renameAll hfS hv.tyRen hv.keyRen hv.rowRen)
      (by rw [isCallableMethFnTy_renameAll]; exact hcall) hb
  case t_tyLam =>
    intro _ _ _ Γ0 body _ hps _ ih _ _ _ ρT ρK ρR hv
    have hb := ih (fullRenValid_liftTy hv)
    have hmap : (Γ0.map (shiftAll 1 0 0)).map (renameAll (liftTyRen 1 ρT) ρK ρR) =
        (Γ0.map (renameAll ρT ρK ρR)).map (shiftAll 1 0 0) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_renameAll_100 ρT ρK ρR t).symm)
    rw [hmap] at hb
    exact .t_tyLam (by rw [isPolySafe_renameAllExpr]; exact hps) hb
  case t_tyApp =>
    intro _ _ _ _ _ _ argTy _ hsepA hfA hnmA ihe _ _ _ ρT ρK ρR hv
    rw [renameAll_substTy0]
    exact .t_tyApp (ihe hv) (sepTy_renameAll hv.allRen hsepA)
      (freeFrom_renameAll hfA hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmA)
  case t_keyLam =>
    intro _ _ _ Γ0 avoid body _ hps hwav _ ih _ ΓK' _ ρT ρK ρR hv
    have hb := ih (fullRenValid_liftKey avoid hv)
    have hmap : (Γ0.map (shiftAll 0 1 0)).map (renameAll ρT (liftTyRen 1 ρK) ρR) =
        (Γ0.map (renameAll ρT ρK ρR)).map (shiftAll 0 1 0) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_renameAll_010 ρT ρK ρR t).symm)
    rw [hmap] at hb
    have hwav' : WfColKeyList ΓK'.length (renameColKeyList ρK avoid) = true := by
      rw [wfColKeyList_eq_freeColKeyList] at hwav ⊢
      exact freeColKeyList_rename hv.keyRen hwav
    exact .t_keyLam (by rw [isPolySafe_renameAllExpr]; exact hps) hwav' hb
  case t_keyApp =>
    intro _ _ _ _ _ avoid _ k he hwk hap ihe _ ΓK' _ _ ρK _ hv
    rw [renameAll_substKey0]
    have hwk' : WfColKey ΓK'.length (renameColKey ρK k) = true := by
      rw [wfColKey_eq_freeColKey] at hwk ⊢
      exact freeColKey_rename hv.keyRen hwk
    have hap' : (renameColKeyList ρK avoid).all (KeyApart ΓK' (renameColKey ρK k)) = true := by
      clear he ihe
      induction avoid with
      | nil => rfl
      | cons ak aks ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hap
        simp only [renameColKeyList, List.all_cons, Bool.and_eq_true]
        exact ⟨hv.allRen.2.1 k ak hap.1, ih hap.2⟩
    exact .t_keyApp (ihe hv) hwk' hap'
  case t_rowLam =>
    intro _ _ _ Γ0 avoid body _ hps hwav _ ih _ ΓK' _ ρT ρK ρR hv
    have hb := ih (fullRenValid_liftRow avoid hv)
    have hmap : (Γ0.map (shiftAll 0 0 1)).map (renameAll ρT ρK (liftTyRen 1 ρR)) =
        (Γ0.map (renameAll ρT ρK ρR)).map (shiftAll 0 0 1) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_renameAll_001 ρT ρK ρR t).symm)
    rw [hmap] at hb
    have hwav' : WfColKeyList ΓK'.length (renameColKeyList ρK avoid) = true := by
      rw [wfColKeyList_eq_freeColKeyList] at hwav ⊢
      exact freeColKeyList_rename hv.keyRen hwav
    exact .t_rowLam (by rw [isPolySafe_renameAllExpr]; exact hps) hwav' hb
  case t_rowApp =>
    intro _ _ _ _ _ avoid _ sch he hsepSch hfSch hord hap ihe _ ΓK' ΓR' ρT ρK ρR hv
    rw [renameAll_substRow0]
    have hord' : (renameAllSchema ρT ρK ρR sch).ordered = false := by cases sch; exact hord
    have hap' : (renameColKeyList ρK avoid).all
        (fun ak => KeyApartFromSchema ΓK' ΓR' ak (renameAllSchema ρT ρK ρR sch)) = true := by
      clear he ihe
      induction avoid with
      | nil => rfl
      | cons ak aks ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hap
        simp only [renameColKeyList, List.all_cons, Bool.and_eq_true]
        exact ⟨keyApartFromSchema_renameAll hv.allRen hap.1, ih hap.2⟩
    exact .t_rowApp (ihe hv) (sepSchema_renameAll hv.allRen hsepSch)
      (freeFromSchema_renameAll hfSch hv.tyRen hv.keyRen hv.rowRen) hord' hap'
  case t_fold =>
    intro _ _ _ _ body _ hsepM hfM _ ihe _ _ _ ρT ρK ρR hv
    have he' := ihe hv
    rw [renameAll_substTy0] at he'
    exact .t_fold (sepTy_renameAll (t := .mu body) hv.allRen hsepM)
      (freeFrom_renameAll (t := .mu body) hfM hv.tyRen hv.keyRen hv.rowRen) he'
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe _ _ _ _ _ _ hv
    rw [renameAll_substTy0]
    exact .t_unfold (ihe hv)
  case t_tuple =>
    intro _ _ _ _ _ _ ts _ ihArgs _ _ _ ρT ρK ρR hv
    have ha := ihArgs hv
    rw [← renameAllList_eq_map ρT ρK ρR ts] at ha
    exact .t_tuple ha
  case t_tupleGet =>
    intro _ _ _ _ _ idx ts t _ hget ihe _ _ _ ρT ρK ρR hv
    have hget' : (renameAllList ρT ρK ρR ts)[idx]? = some (renameAll ρT ρK ρR t) := by
      rw [renameAllList_eq_map]; simp [hget]
    exact .t_tupleGet (ihe hv) hget'
  case t_record =>
    intro _ _ _ _ _ fs _ hdist _ ihFs _ _ _ ρT ρK ρR hv
    exact .t_record (by rw [renameAllExprFields_fst]; exact hdist) (ihFs hv)
  case t_record_val =>
    intro _ _ _ _ _ vfs vfsAct fts hval hnw hdV hdF hpick _ _ ihTop ihFs _ _ _ ρT ρK ρR hv
    have hpick' : pickRecordFields (renameAllExprFields ρT ρK ρR vfs) ((renameAllFields ρT ρK ρR fts).map Prod.fst) =
        some (renameAllExprFields ρT ρK ρR vfsAct) := by
      rw [renameAllFields_fst_eq, renameAllExprFields_eq_map ρT ρK ρR vfs, renameAllExprFields_eq_map ρT ρK ρR vfsAct]
      exact pickRecordFields_mapVal (renameAllExpr ρT ρK ρR) vfs (fts.map Prod.fst) hpick
    have htop' := ihTop hv
    rw [List.map_replicate] at htop'
    change HasTypeArgs _ _ _ _ _ _ _ (renameAllExprList ρT ρK ρR (filterTypedRecordVals vfs))
      (List.replicate (filterTypedRecordVals vfs).length .top) at htop'
    rw [← renameAllExprList_length ρT ρK ρR (filterTypedRecordVals vfs),
      ← filterTypedRecordVals_renameAllExprFields ρT ρK ρR vfs] at htop'
    exact .t_record_val (isValFields_renameAllExprFields ρT ρK ρR hval)
      (by rw [noWrapperBVarFields_renameAllExprFields]; exact hnw)
      (by rw [renameAllExprFields_fst]; exact hdV)
      (by rw [renameAllFields_fst_eq]; exact hdF)
      hpick' htop' (ihFs hv)
  case t_getField =>
    intro _ _ _ _ _ k fts t _ hlk hnm ihe _ _ _ ρT ρK ρR hv
    have hlk' : lookupField (renameAllFields ρT ρK ρR fts) k = some (renameAll ρT ρK ρR t) := by
      rw [lookupField_renameAllFields, hlk]; rfl
    exact .t_getField (ihe hv) hlk' (by rw [noSurfaceMeth_renameAll]; exact hnm)
  case t_getFieldDirect =>
    intro _ _ _ _ _ k fts t _ hlk hnm ihe _ _ _ ρT ρK ρR hv
    have hlk' : lookupField (renameAllFields ρT ρK ρR fts) k = some (renameAll ρT ρK ρR t) := by
      rw [lookupField_renameAllFields, hlk]; rfl
    exact .t_getFieldDirect (ihe hv) hlk' (by rw [nonMethFieldTy_renameAll]; exact hnm)
  case t_getField_meth =>
    intro _ _ _ _ _ k fts selfTy fnTy _ hlk hvself ihe _ _ _ ρT ρK ρR hv
    have hlk' : lookupField (renameAllFields ρT ρK ρR fts) k =
        some (.meth (renameAll ρT ρK ρR selfTy) (renameAll ρT ρK ρR fnTy)) := by
      rw [lookupField_renameAllFields, hlk]; rfl
    exact .t_getField_meth (ihe hv) hlk' (validSelfSep_renameAll ρT hv.allRen hvself)
  case t_getField_open =>
    intro _ _ _ _ _ k s t hsepS _ hlk hnm ihe _ _ _ ρT ρK ρR hv
    have hlk' : lookupColKey (renameAllSchema ρT ρK ρR s).entries (.lit k) =
        some (renameAll ρT ρK ρR t) := by
      rcases s with ⟨es, tl, ord⟩
      dsimp only [Schema.entries] at hlk
      have h0 := lookupColKey_renameAllKeyFields (ρT := ρT) (ρR := ρR) hv.allRen.1 es (.lit k)
      simp [renameAllSchema, Schema.entries, renameColKey, hlk] at h0 ⊢
      exact h0
    exact .t_getField_open (sepSchema_renameAll hv.allRen hsepS) (ihe hv) hlk'
      (by rw [noSurfaceMeth_renameAll]; exact hnm)
  case t_recExtend_rec =>
    intro _ _ _ _ _ updates baseFs updTys hdistU _ _ ihBase ihUpds _ _ _ ρT ρK ρR hv
    simp only [renameAll, renameAllExpr, recExtendFields_renameAll]
    exact .t_recExtend_rec (by rw [renameAllExprFields_fst]; exact hdistU) (ihBase hv) (ihUpds hv)
  case t_recExtend_open =>
    intro _ _ _ _ _ updates s updTys hdist hsepS hovr _ _ ihBase ihUpds _ _ _ ρT ρK ρR hv
    simp only [renameAll, renameAllSchema_withOrdered, renameAllExpr]
    have hovr' := openOverrideFields_renameAll ρT hv.allRen hovr
    rw [renameAllSchema_withOrdered] at hovr'
    exact .t_recExtend_open (by rw [renameAllExprFields_fst]; exact hdist)
      (sepSchema_renameAll hv.allRen hsepS) hovr' (ihBase hv) (ihUpds hv)
  case t_instFields =>
    intro _ _ _ _ _ insts fts outFts hdistF hdistI htgt happ _ ihe _ _ _ ρT ρK ρR hv
    exact .t_instFields
      (by rw [renameAllFields_fst_eq]; exact hdistF)
      (by rw [renameFieldInsts_fst]; exact hdistI)
      (by rw [checkInstTargetsInRecord_renameAll]; exact htgt)
      (applyInstFieldTysRel_renameAll hv happ)
      (ihe hv)
  case t_rowLit =>
    intro _ _ _ _ alloc fs _ hdist hnm _ ihFs _ _ _ ρT ρK ρR hv
    simp only [renameAll, renameAllSchema, renameAllRowTail, ← renameAllFields_map_lit, renameAllExpr]
    exact .t_rowLit (alloc := alloc) (by rw [renameAllExprFields_fst]; exact hdist)
      (by rw [noSurfaceMethFields_renameAll]; exact hnm) (ihFs hv)
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm _ _ ihCol ihVal _ _ _ _ _ _ hv
    exact .t_rowLit1_static (by rw [noSurfaceMeth_renameAll]; exact hnm) (ihCol hv) (ihVal hv)
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm _ _ ihCol ihVal _ _ _ _ _ _ hv
    exact .t_rowLit1_slush (by rw [noSurfaceMeth_renameAll]; exact hnm) (ihCol hv) (ihVal hv)
  case t_rowGet_static =>
    intro _ _ _ _ _ _ s k t hsepS hlk _ _ ihRow ihCol _ _ _ ρT ρK ρR hv
    have hlk' : lookupColKey (renameAllSchema ρT ρK ρR s).entries (renameColKey ρK k) =
        some (renameAll ρT ρK ρR t) := by
      cases s
      simp only [renameAllSchema, Schema.entries] at hlk ⊢
      rw [lookupColKey_renameAllKeyFields hv.allRen.1 _ k, hlk]; rfl
    exact .t_rowGet_static (sepSchema_renameAll hv.allRen hsepS) hlk' (ihRow hv) (ihCol hv)
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol _ _ _ _ _ _ hv
    exact .t_rowGet_slush (ihRow hv) (ihCol hv)
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ hap _ _ ihRow ihCol _ _ _ _ _ _ hv
    exact .t_rowGet_slush_apart (keyApartFromSchema_renameAll hv.allRen hap) (ihRow hv) (ihCol hv)
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol _ _ _ _ _ _ hv
    exact .t_rowHas (ihRow hv) (ihCol hv)
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow _ _ _ _ _ _ hv
    exact .t_rowColCount (ihRow hv)
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihIdx _ _ _ _ _ _ hv
    exact .t_rowColNameN (ihRow hv) (ihIdx hv)
  case t_tableLit =>
    intro _ _ _ _ _ cols _ _ colTys hdist hlen hsepC hfC hnmC _ ihRows _ _ _ ρT ρK ρR hv
    simp only [renameAll, renameAllSchema, renameAllRowTail, zip_lit_renameAll, renameAllExpr]
    exact .t_tableLit hdist (by rw [renameAllList_length]; exact hlen)
      (sepTyList_renameAll hv.allRen hsepC)
      (freeFromList_renameAll hfC hv.tyRen hv.keyRen hv.rowRen)
      (noSurfaceMethList_renameAll ρT ρK ρR hnmC) (ihRows hv)
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV hfV hnmV _ ihCol _ _ _ _ _ _ hv
    exact .t_tableEmpty1_static (sepTy_renameAll hv.allRen hsepV)
      (freeFrom_renameAll hfV hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmV) (ihCol hv)
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV hfV hnmV _ ihCol _ _ _ _ _ _ hv
    exact .t_tableEmpty1_slush (sepTy_renameAll hv.allRen hsepV)
      (freeFrom_renameAll hfV hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmV) (ihCol hv)
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ s _ ihRow _ _ _ _ _ _ hv
    simp only [renameAll, renameAllSchema_withOrdered, renameAllExpr]
    exact .t_tableEmptyFromRow (ihRow hv)
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl _ _ _ _ _ _ hv
    exact .t_tableLen (ihTbl hv)
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl _ _ _ _ _ _ hv
    exact .t_tableColCount (ihTbl hv)
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx _ _ _ _ _ _ hv
    exact .t_tableColNameN (ihTbl hv) (ihIdx hv)
  case t_tableRowN =>
    intro _ _ _ _ _ _ s _ _ ihTbl ihIdx _ _ _ _ _ _ hv
    simp only [renameAll, renameAllSchema_withOrdered, renameAllExpr]
    exact .t_tableRowN (ihTbl hv) (ihIdx hv)
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ s k t hsepS hlk _ _ _ ihTbl ihRIdx ihCol _ _ _ ρT ρK ρR hv
    have hlk' : lookupColKey (renameAllSchema ρT ρK ρR s).entries (renameColKey ρK k) =
        some (renameAll ρT ρK ρR t) := by
      cases s
      simp only [renameAllSchema, Schema.entries] at hlk ⊢
      rw [lookupColKey_renameAllKeyFields hv.allRen.1 _ k, hlk]; rfl
    exact .t_tableCell_static (sepSchema_renameAll hv.allRen hsepS) hlk' (ihTbl hv) (ihRIdx hv) (ihCol hv)
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol _ _ _ _ _ _ hv
    exact .t_tableCell_slush (ihTbl hv) (ihRIdx hv) (ihCol hv)
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ hap _ _ _ ihTbl ihRIdx ihCol _ _ _ _ _ _ hv
    exact .t_tableCell_slush_apart (keyApartFromSchema_renameAll hv.allRen hap) (ihTbl hv) (ihRIdx hv) (ihCol hv)
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCIdx _ _ _ _ _ _ hv
    exact .t_tableCellIndex (ihTbl hv) (ihRIdx hv) (ihCIdx hv)
  case t_tableRow =>
    intro _ _ _ _ _ _ es _ _ ihTbl ihArgs _ _ _ ρT ρK ρR hv
    have ha := ihArgs hv
    rw [← renameAllList_eq_map ρT ρK ρR (es.map Prod.snd), ← renameAllKeyFields_snd ρT ρK ρR es] at ha
    exact .t_tableRow (ihTbl hv) ha
  case t_tableEmpty =>
    intro _ _ _ _ _ _ _ ihTbl _ _ _ _ _ _ hv
    exact .t_tableEmpty (ihTbl hv)
  case t_tableAddRow =>
    intro _ _ _ _ _ _ s _ _ ihTbl ihRow _ _ _ ρT ρK ρR hv
    have hr := ihRow hv
    simp only [renameAll, renameAllSchema_withOrdered] at hr
    exact .t_tableAddRow (ihTbl hv) hr
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 _ _ _ _ _ _ hv
    exact .t_tableStack (ih1 hv) (ih2 hv)
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ s1 es2 ord2 hsep1 hsep2 hap _ he2 ih1 ih2 _ ΓK' ΓR' ρT ρK ρR hv
    have hent1 : (renameAllSchema ρT ρK ρR s1).entries = renameAllKeyFields ρT ρK ρR s1.entries := by
      cases s1; rfl
    have htl1 : (renameAllSchema ρT ρK ρR s1).tail = renameAllRowTail ρT ρK ρR s1.tail := by
      cases s1; rfl
    have hord1 : (renameAllSchema ρT ρK ρR s1).ordered = s1.ordered := by
      cases s1; rfl
    have hap' : (renameAllKeyFields ρT ρK ρR es2).all
        (fun (k2, _) => KeyApartFromSchema ΓK' ΓR' k2 (renameAllSchema ρT ρK ρR s1)) = true := by
      have hall := hap
      clear hsep2 hap he2 ih1 ih2
      induction es2 with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨k2, t2⟩
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp only [renameAllKeyFields, List.all_cons, Bool.and_eq_true]
        exact ⟨keyApartFromSchema_renameAll hv.allRen hall.1, ih hall.2⟩
    simp only [renameAll, renameAllSchema, renameAllKeyFields_append, renameAllExpr, ← hent1, ← htl1, ← hord1]
    exact .t_tableHConcat_static (sepSchema_renameAll hv.allRen hsep1)
      (sepSchema_renameAll hv.allRen hsep2) hap' (ih1 hv) (ih2 hv)
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ hsep1 _ _ ih1 ih2 _ _ _ _ _ _ hv
    exact .t_tableHConcat_slush (sepSchema_renameAll hv.allRen hsep1) (ih1 hv) (ih2 hv)
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ s k _ _ _ hsepS his hnmV _ _ _ ihTbl ihCol ihVals _ _ _ ρT ρK ρR hv
    have hent : (renameAllSchema ρT ρK ρR s).entries = renameAllKeyFields ρT ρK ρR s.entries := by cases s; rfl
    have htl : (renameAllSchema ρT ρK ρR s).tail = renameAllRowTail ρT ρK ρR s.tail := by cases s; rfl
    have hord : (renameAllSchema ρT ρK ρR s).ordered = s.ordered := by cases s; rfl
    have his' : (lookupColKey (renameAllSchema ρT ρK ρR s).entries (renameColKey ρK k)).isSome = true := by
      rw [hent]; exact isSome_lookupColKey_renameAll hv.allRen.1 his
    simp only [renameAll, renameAllSchema, replaceColEntries_renameAll hv.allRen.1, renameAllExpr,
      ← hent, ← htl, ← hord]
    exact .t_tableReplaceCol_static (sepSchema_renameAll hv.allRen hsepS) his'
      (by rw [noSurfaceMeth_renameAll]; exact hnmV) (ihTbl hv) (ihCol hv) (ihVals hv)
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihCol ihVals _ _ _ _ _ _ hv
    exact .t_tableReplaceCol_slush (sepTy_renameAll hv.allRen hsepU)
      (by rw [noSurfaceMeth_renameAll]; exact hnmU) (ihTbl hv) (ihCol hv) (ihVals hv)
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ s k hsepS his _ _ ihTbl ihCol _ _ _ ρT ρK ρR hv
    have hent : (renameAllSchema ρT ρK ρR s).entries = renameAllKeyFields ρT ρK ρR s.entries := by cases s; rfl
    have htl : (renameAllSchema ρT ρK ρR s).tail = renameAllRowTail ρT ρK ρR s.tail := by cases s; rfl
    have hord : (renameAllSchema ρT ρK ρR s).ordered = s.ordered := by cases s; rfl
    have his' : (lookupColKey (renameAllSchema ρT ρK ρR s).entries (renameColKey ρK k)).isSome = true := by
      rw [hent]; exact isSome_lookupColKey_renameAll hv.allRen.1 his
    simp only [renameAll, renameAllSchema, dropColEntries_renameAll hv.allRen.1, renameAllExpr,
      ← hent, ← htl, ← hord]
    exact .t_tableDrop_static (sepSchema_renameAll hv.allRen hsepS) his' (ihTbl hv) (ihCol hv)
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU _ _ ihTbl ihCol _ _ _ _ _ _ hv
    exact .t_tableDrop_slush (sepTy_renameAll hv.allRen hsepU)
      (by rw [noSurfaceMeth_renameAll]; exact hnmU) (ihTbl hv) (ihCol hv)
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ s kOld kNew hsepS his hap _ _ _ ihTbl ihOld ihNew _ _ _ ρT ρK ρR hv
    have hent : (renameAllSchema ρT ρK ρR s).entries = renameAllKeyFields ρT ρK ρR s.entries := by cases s; rfl
    have htl : (renameAllSchema ρT ρK ρR s).tail = renameAllRowTail ρT ρK ρR s.tail := by cases s; rfl
    have hord : (renameAllSchema ρT ρK ρR s).ordered = s.ordered := by cases s; rfl
    have his' : (lookupColKey (renameAllSchema ρT ρK ρR s).entries (renameColKey ρK kOld)).isSome = true := by
      rw [hent]; exact isSome_lookupColKey_renameAll hv.allRen.1 his
    simp only [renameAll, renameAllSchema, renameColEntries_renameAll hv.allRen.1, renameAllExpr,
      ← hent, ← htl, ← hord]
    exact .t_tableRename_static (sepSchema_renameAll hv.allRen hsepS) his'
      (keyApartFromSchema_renameAll hv.allRen hap) (ihTbl hv) (ihOld hv) (ihNew hv)
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihOld ihNew _ _ _ _ _ _ hv
    exact .t_tableRename_slush (sepTy_renameAll hv.allRen hsepU)
      (by rw [noSurfaceMeth_renameAll]; exact hnmU) (ihTbl hv) (ihOld hv) (ihNew hv)
  case t_tableSelect_static =>
    intro _ _ _ _ _ colsExprs s ks outEs hsepS hne hpw hsel _ _ ihTbl ihCols _ ΓK' _ ρT ρK ρR hv
    have hne' : renameAllExprList ρT ρK ρR colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [renameAllExprList]
    have hpw' : pairwiseKeyApart ΓK' (renameColKeyList ρK ks) = true := by
      rw [renameColKeyList_eq_map]
      exact pairwiseKeyApart_map hv.allRen.2.1 hpw
    have hent : (renameAllSchema ρT ρK ρR s).entries = renameAllKeyFields ρT ρK ρR s.entries := by cases s; rfl
    have hsel' : selectLookupCols (renameAllSchema ρT ρK ρR s).entries (renameColKeyList ρK ks) =
        some (renameAllKeyFields ρT ρK ρR outEs) := by
      rw [hent]; exact selectLookupCols_renameAll hv.allRen.1 s.entries hsel
    exact .t_tableSelect_static (sepSchema_renameAll hv.allRen hsepS) hne' hpw' hsel' (ihTbl hv) (ihCols hv)
  case t_tableSelect_slush =>
    intro _ _ _ _ _ colsExprs _ hne hsepU hnmU _ _ ihTbl ihCols _ _ _ ρT ρK ρR hv
    have hne' : renameAllExprList ρT ρK ρR colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [renameAllExprList]
    have hc := ihCols hv
    have hrep : (List.replicate colsExprs.length Ty.str).map (renameAll ρT ρK ρR) =
        List.replicate (renameAllExprList ρT ρK ρR colsExprs).length Ty.str := by
      rw [renameAllExprList_length, List.map_replicate]; rfl
    rw [hrep] at hc
    exact .t_tableSelect_slush hne' (sepTy_renameAll hv.allRen hsepU)
      (by rw [noSurfaceMeth_renameAll]; exact hnmU) (ihTbl hv) hc
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ ρT ρK ρR _
    simp only [renameAll, renameAllExpr, renameAll_closed hf ρT ρK ρR]
    exact .t_refVal hloc hsep hf hnm
  case t_allocRef =>
    intro _ _ _ _ _ _ hsepT hfT hnmT _ ih _ _ _ ρT ρK ρR hv
    exact .t_allocRef (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmT) (ih hv)
  case t_allocUninit =>
    intro _ _ _ _ _ hsepT hfT hnmT _ _ _ ρT ρK ρR hv
    exact .t_allocUninit (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmT)
  case t_deref =>
    intro _ _ _ _ _ _ _ ihe _ _ _ _ _ _ hv
    exact .t_deref (ihe hv)
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ihr ihv _ _ _ _ _ _ hv
    exact .t_setRef (ihr hv) (ihv hv)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ ρT ρK ρR _
    simp only [renameAll, renameAllExpr, renameAll_closed hf ρT ρK ρR]
    exact .t_arrVal hloc hsep hf hnm
  case t_rawArrayLit =>
    intro _ _ _ _ elemTy elems hsepT hfT hnmT _ ihArgs _ _ _ ρT ρK ρR hv
    have ha := ihArgs hv
    rw [List.map_replicate, ← renameAllExprList_length ρT ρK ρR elems] at ha
    exact .t_rawArrayLit (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmT) ha
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ hsepT hfT hnmT _ _ ihI ihC _ _ _ ρT ρK ρR hv
    exact .t_rawArrayOf (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (by rw [noSurfaceMeth_renameAll]; exact hnmT) (ihI hv) (ihC hv)
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ iha ihi _ _ _ _ _ _ hv
    exact .t_rawArrayGet (iha hv) (ihi hv)
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ iha ihi ihv _ _ _ _ _ _ hv
    exact .t_rawArraySet (iha hv) (ihi hv) (ihv hv)
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha _ _ _ _ _ _ hv
    exact .t_rawArrayLen (iha hv)
  case t_adtCtor =>
    intro _ _ _ _ _ _ tyArgs _ _ adt vdecl hadt hvar hlen hsepA hfA hnmA _ ihArgs _ _ _ ρT ρK ρR hv
    have ha := ihArgs hv
    rw [instantiateVariantFields_renameAll hwfAdts (List.mem_of_getElem? hadt) (List.mem_of_getElem? hvar) hlen] at ha
    simp only [renameAll, renameAllExpr, ← zip_renameAllList]
    exact .t_adtCtor hadt hvar (by rw [renameAllList_length]; exact hlen)
      (sepTyList_renameAll hv.allRen hsepA)
      (freeFromList_renameAll hfA hv.tyRen hv.keyRen hv.rowRen)
      (noSurfaceMethList_renameAll ρT ρK ρR hnmA) ha
  case t_cases_exhaustive =>
    intro _ _ _ _ _ tyArgs _ _ branches adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ hcov ihScrut ihBrs _ _ _ ρT ρK ρR hv
    have hs := ihScrut hv
    simp only [renameAll, ← zip_renameAllList] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hv
    exact .t_cases_exhaustive hadt (by rw [renameAllList_length]; exact hlen)
      (sepTyList_renameAll hv.allRen hsepA)
      (freeFromList_renameAll hfA hv.tyRen hv.keyRen hv.rowRen)
      (noSurfaceMethList_renameAll ρT ρK ρR hnmA)
      (sepTy_renameAll hv.allRen hsepR)
      (freeFrom_renameAll hfR hv.tyRen hv.keyRen hv.rowRen)
      hs hbrs (by rw [branchesCoverAll_renameAllExpr]; exact hcov)
  case t_cases_else =>
    intro _ _ _ _ _ tyArgs _ _ _ _ adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ _ ihScrut ihBrs ihElse _ _ _ ρT ρK ρR hv
    have hs := ihScrut hv
    simp only [renameAll, ← zip_renameAllList] at hs
    have hbrs := ihBrs hlen (List.mem_of_getElem? hadt) hv
    exact .t_cases_else hadt (by rw [renameAllList_length]; exact hlen)
      (sepTyList_renameAll hv.allRen hsepA)
      (freeFromList_renameAll hfA hv.tyRen hv.keyRen hv.rowRen)
      (noSurfaceMethList_renameAll ρT ρK ρR hnmA)
      (sepTy_renameAll hv.allRen hsepR)
      (freeFrom_renameAll hfR hv.tyRen hv.keyRen hv.rowRen)
      hs hbrs (ihElse hv)
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ihe _ _ _ _ _ _ hv
    exact .t_isAdt hlt (ihe hv)
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ hadt hlt _ ihe _ _ _ _ _ _ hv
    exact .t_isVariant hadt hlt (ihe hv)
  case t_asTag =>
    intro _ _ _ _ tag _ _ hvalid _ _ ihs ihe _ _ _ ρT ρK ρR hv
    have htag : renameAll ρT ρK ρR tag.toTy = tag.toTy := by cases tag <;> rfl
    rw [htag]
    have ie := ihe hv
    rw [htag] at ie
    exact .t_asTag hvalid (ihs hv) ie
  case t_app =>
    intro _ _ _ _ _ _ paramTys _ _ _ ihFn ihArgs _ _ _ ρT ρK ρR hv
    have ha := ihArgs hv
    rw [← renameAllList_eq_map ρT ρK ρR paramTys] at ha
    exact .t_app (ihFn hv) ha
  case t_primApp =>
    intro _ _ _ _ p _ paramTys retTy hns hδ _ ihArgs _ _ _ ρT ρK ρR hv
    have hp := δ_ty_closed p
    have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
    have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
    have ha := ihArgs hv
    have hmapP : paramTys.map (renameAll ρT ρK ρR) = paramTys := by
      calc paramTys.map (renameAll ρT ρK ρR)
        _ = paramTys.map id := List.map_congr_left (fun t ht => renameAll_closed (hp.1 t (hp1 ▸ ht)) ρT ρK ρR)
        _ = paramTys := List.map_id _
    rw [hmapP] at ha
    rw [renameAll_closed (hp2 ▸ hp.2.1) ρT ρK ρR]
    exact .t_primApp hns hδ ha
  case t_structEq2 =>
    intro _ _ _ _ _ isNow _ _ t1 t2 heq2 hnoh hnm1 hnm2 _ _ ih1 ih2 _ _ _ ρT ρK ρR hv
    have hnoh' : (noEqualsHook Δ isNow (renameAll ρT ρK ρR t1) || noEqualsHook Δ isNow (renameAll ρT ρK ρR t2)) = true := by
      simp only [Bool.or_eq_true] at hnoh ⊢
      exact hnoh.imp (noEqualsHook_renameAll ρT ρK ρR) (noEqualsHook_renameAll ρT ρK ρR)
    exact .t_structEq2 heq2 hnoh'
      (by rw [noSurfaceMeth_renameAll]; exact hnm1)
      (by rw [noSurfaceMeth_renameAll]; exact hnm2)
      (ih1 hv) (ih2 hv)
  case t_structWithin3 =>
    intro _ _ _ _ _ isNow _ _ _ t1 t2 heq3 hnoh hnm1 hnm2 _ _ _ ihTol ih1 ih2 _ _ _ ρT ρK ρR hv
    have hnoh' : (noEqualsHook Δ isNow (renameAll ρT ρK ρR t1) || noEqualsHook Δ isNow (renameAll ρT ρK ρR t2)) = true := by
      simp only [Bool.or_eq_true] at hnoh ⊢
      exact hnoh.imp (noEqualsHook_renameAll ρT ρK ρR) (noEqualsHook_renameAll ρT ρK ρR)
    exact .t_structWithin3 heq3 hnoh'
      (by rw [noSurfaceMeth_renameAll]; exact hnm1)
      (by rw [noSurfaceMeth_renameAll]; exact hnm2)
      (ihTol hv) (ih1 hv) (ih2 hv)
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ hstep _ ihArgs _ _ _ _ _ _ hv
    exact .t_eqStep hstep (ihArgs hv)
  case t_let =>
    intro _ _ _ _ _ _ _ _ hsepT hfT _ _ ihVal ihBody _ _ _ _ _ _ hv
    exact .t_let (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen) (ihVal hv) (ihBody hv)
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihc iht ihe _ _ _ _ _ _ hv
    exact .t_if (ihc hv) (iht hv) (ihe hv)
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 _ _ _ _ _ _ hv
    exact .t_seq (ih1 hv) (ih2 hv)
  case t_sub =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih _ _ _ ρT ρK ρR hv
    exact .t_sub (ih hv) (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (contextualSub_renameAll hsub ρT ρK ρR hv.allRen)
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ihb ihh _ _ _ _ _ _ hv
    exact .t_tryCatch (ihb hv) (ihh hv)
  case t_raise =>
    intro _ _ _ _ _ _ ih _ _ _ _ _ _ hv
    exact .t_raise (ih hv)
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ hsepT hfT _ _ hri ihVal ihCond _ _ _ ρT ρK ρR hv
    exact .t_refineCast (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen) (ihVal hv) (ihCond hv)
      (RefineSubstInv.cast_renameAll ρT ρK ρR hri)
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ _ hri ihVal ihCond _ _ _ ρT ρK ρR hv
    exact .t_refineCheck (isVal_renameAllExpr ρT ρK ρR hv0) (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen) (ihVal hv) (ihCond hv)
      (RefineSubstInv.check_renameAll ρT ρK ρR hri)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ hri ihVal _ _ _ ρT ρK ρR hv
    exact .t_refine_val (isVal_renameAllExpr ρT ρK ρR hv0) (sepTy_renameAll hv.allRen hsepT)
      (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen) (ihVal hv)
      (RefineSubstInv.val_renameAll ρT ρK ρR hri)
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih _ _ _ ρT ρK ρR hv
    exact .t_subsumption (ih hv) (freeFrom_renameAll hfT hv.tyRen hv.keyRen hv.rowRen)
      (contextualSub_renameAll hsub ρT ρK ρR hv.allRen)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes _ _ _ _ _ _ hv
    exact .cons (ihe hv) (ihes hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs _ _ _ _ _ _ hv
    exact .cons (ihe hv) (ihfs hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ colTys _ _ ihr ihrs _ _ _ ρT ρK ρR hv
    have hr := ihr hv
    rw [← renameAllList_eq_map ρT ρK ρR colTys] at hr
    exact .cons hr (ihrs hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihks _ _ _ _ _ _ hv
    exact .cons (ihe hv) (ihks hv)
  case nil => intros; exact .nil
  case cons =>
    intro tvars0 ΓK0 ΓR0 Γ_rec pbs ps rt _ b _ hpb _ _ ihb ihbs tvars' ΓK' ΓR' ρT ρK ρR hv
    have henter := enterPolyBinders_renameAll pbs Γ_rec hv
    rcases h1 : enterPolyBinders tvars0 ΓK0 ΓR0 Γ_rec pbs with ⟨tvars1, ΓK1, ΓR1, Γ_rec1⟩
    rcases h2 : enterPolyBinders tvars' ΓK' ΓR' (Γ_rec.map (renameAll ρT ρK ρR)) (renamePolyBinders ρK pbs) with
      ⟨tvars1', ΓK1', ΓR1', Γ_rec1'⟩
    rcases h3 : liftAllRenBinders ρT ρK ρR pbs with ⟨ρT1, ρK1, ρR1⟩
    rw [h1, h2, h3] at henter
    rw [h1] at ihb
    have hb := ihb henter.1
    rw [List.map_append, ← renameAllList_eq_map, ← henter.2] at hb
    refine .cons (checkPolyBindersWf_rename hv.keyRen hpb) ?_ (ihbs hv)
    simp only [h3, h2]
    exact hb
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ adt tyArgs _ _ _ _ vdecl hvar _ _ ihb ihr hlen hadtMem _ _ _ ρT ρK ρR hv
    have hb := ihb hv
    rw [List.map_append, instantiateVariantFields_renameAll hwfAdts hadtMem (List.mem_of_getElem? hvar) hlen] at hb
    exact .cons hvar hb (ihr hlen hadtMem hv)
  exact ht

structure FullSubstValid (tvars tvars' : Nat) (ΓK ΓR ΓK' ΓR' : List (List ColKey))
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Prop where
  wfK      : WfKeyCtx ΓK = true
  allSubst : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR
  tyFree   : ∀ i < tvars, freeFrom tvars' ΓK'.length ΓR'.length (σT i) = true
  keyFree  : ∀ i < ΓK.length, freeColKey ΓK'.length (σK i) = true
  rowFree  : ∀ i < ΓR.length, freeFromSchema tvars' ΓK'.length ΓR'.length (σR i) = true

theorem fullSubstValid_liftTy {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR) :
    FullSubstValid (tvars + 1) (tvars' + 1) ΓK ΓR ΓK' ΓR'
      (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) := by
  refine ⟨hv.wfK, allSubstValid_liftTy hv.allSubst, ?_, hv.keyFree, ?_⟩
  · intro i hi
    unfold liftTySubstAll
    split
    · simp [freeFrom]; omega
    · have hik : i - 1 < tvars := by omega
      simpa using freeFrom_shiftAll (dt := 1) (dk := 0) (dr := 0) (hv.tyFree (i - 1) hik)
  · intro i hi
    unfold liftRowSubstAll
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    simpa using freeFromSchema_shiftSchemaAll (dt := 1) (dk := 0) (dr := 0) (hv.rowFree i hi)

theorem fullSubstValid_liftKey {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema} (av : List ColKey)
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR) :
    FullSubstValid tvars tvars'
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      ((shiftKeyList 1 (substColKeyList σK av)) :: ΓK'.map (shiftKeyList 1)) (ΓR'.map (shiftKeyList 1))
      (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) := by
  refine ⟨wfKeyCtx_enterKey av hv.wfK, allSubstValid_liftKey av hv.allSubst, ?_, ?_, ?_⟩
  · intro i hi
    unfold liftTySubstAll
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    simpa using freeFrom_shiftAll (dt := 0) (dk := 1) (dr := 0) (hv.tyFree i hi)
  · intro i hi
    simp only [List.length_cons, List.length_map] at hi ⊢
    unfold liftKeySubstAll
    split
    · simp [freeColKey]; omega
    · have hik : i - 1 < ΓK.length := by omega
      exact freeColKey_rename (fun _ hlt => by omega) (hv.keyFree (i - 1) hik)
  · intro i hi
    simp only [List.length_map] at hi
    unfold liftRowSubstAll
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    simpa using freeFromSchema_shiftSchemaAll (dt := 0) (dk := 1) (dr := 0) (hv.rowFree i hi)

theorem fullSubstValid_liftRow {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema} (av : List ColKey)
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR) :
    FullSubstValid tvars tvars' ΓK (av :: ΓR) ΓK' (substColKeyList σK av :: ΓR')
      (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) := by
  refine ⟨hv.wfK, allSubstValid_liftRow av hv.allSubst, ?_, hv.keyFree, ?_⟩
  · intro i hi
    unfold liftTySubstAll
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    simpa using freeFrom_shiftAll (dt := 0) (dk := 0) (dr := 1) (hv.tyFree i hi)
  · intro i hi
    simp only [List.length_cons] at hi ⊢
    unfold liftRowSubstAll
    split
    · simp [freeFromSchema, freeFromKeyFields, freeFromRowTail]; omega
    · have hik : i - 1 < ΓR.length := by omega
      simpa using freeFromSchema_shiftSchemaAll (dt := 0) (dk := 0) (dr := 1) (hv.rowFree (i - 1) hik)

theorem shiftAll_substAll_100 (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (t : Ty) :
    shiftAll 1 0 0 (substAll σT σK σR t) =
      substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) (shiftAll 1 0 0 t) := by
  unfold shiftAll
  rw [renameAll_substAll, substAll_renameAll]
  refine substAll_ext (fun i => ?_) (fun i => by cases σK i <;> rfl) (fun i => ?_) t
  · have hge : ¬ (i + 1 < 1) := by omega
    simp [liftTySubstAll, hge, shiftAll]
  · simp [liftRowSubstAll, shiftSchemaAll]

theorem shiftAll_substAll_010 (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (t : Ty) :
    shiftAll 0 1 0 (substAll σT σK σR t) =
      substAll (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) (shiftAll 0 1 0 t) := by
  unfold shiftAll
  rw [renameAll_substAll, substAll_renameAll]
  refine substAll_ext
    (fun i => by simp [liftTySubstAll, shiftAll])
    (fun i => by
      have hge : ¬ (i + 1 < 1) := by omega
      simp [liftKeySubstAll, hge, shiftKey])
    (fun i => by simp [liftRowSubstAll, shiftSchemaAll]) t

theorem shiftAll_substAll_001 (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (t : Ty) :
    shiftAll 0 0 1 (substAll σT σK σR t) =
      substAll (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) (shiftAll 0 0 1 t) := by
  unfold shiftAll
  rw [renameAll_substAll, substAll_renameAll]
  refine substAll_ext
    (fun i => by simp [liftTySubstAll, shiftAll])
    (fun i => by cases σK i <;> rfl)
    (fun i => by
      have hge : ¬ (i + 1 < 1) := by omega
      simp [liftRowSubstAll, hge, shiftSchemaAll]) t

theorem substAll_wrapPolyBinders :
    ∀ (pbs : List PolyBinder) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (u : Ty),
      let (σT', σK', σR') := liftAllSubstBinders σT σK σR pbs
      substAll σT σK σR (wrapPolyBinders pbs u) =
        wrapPolyBinders (substPolyBinders σK pbs) (substAll σT' σK' σR' u)
  | [], _, _, _, _ => rfl
  | .ty :: bs, σT, σK, σR, u => by
    simp only [wrapPolyBinders, substPolyBinders, liftAllSubstBinders, substAll]
    exact congrArg Ty.forall_
      (substAll_wrapPolyBinders bs (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) u)
  | .key av :: bs, σT, σK, σR, u => by
    simp only [wrapPolyBinders, substPolyBinders, liftAllSubstBinders, substAll]
    exact congrArg (Ty.forallKey _)
      (substAll_wrapPolyBinders bs (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) u)
  | .row av :: bs, σT, σK, σR, u => by
    simp only [wrapPolyBinders, substPolyBinders, liftAllSubstBinders, substAll]
    exact congrArg (Ty.forallRow _)
      (substAll_wrapPolyBinders bs (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) u)

theorem sigRecTys_substAllSig (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (sig : List RecSig), sigRecTys (substAllSig σT σK σR sig) = (sigRecTys sig).map (substAll σT σK σR)
  | [] => rfl
  | (pbs, ps, rt) :: ss => by
    have hw := substAll_wrapPolyBinders pbs σT σK σR (.arrow ps rt)
    rcases hlift : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlift] at hw
    simp only [substAll] at hw
    simp only [substAllSig, hlift, sigRecTys, List.map_cons, hw]
    exact congrArg _ (sigRecTys_substAllSig σT σK σR ss)

theorem checkPolyBindersWf_subst :
    ∀ {pbs : List PolyBinder} {nk nk' : Nat} {σK : Nat → ColKey},
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      checkPolyBindersWf nk pbs = true →
      checkPolyBindersWf nk' (substPolyBinders σK pbs) = true
  | [], _, _, _, _, _ => rfl
  | .ty :: bs, _, _, _, hσ, h => checkPolyBindersWf_subst (pbs := bs) hσ h
  | .key av :: bs, nk, nk', σK, hσ, h => by
    simp [checkPolyBindersWf] at h
    rw [wfColKeyList_eq_freeColKeyList] at h
    have hlift : ∀ i < nk + 1, freeColKey (nk' + 1) (liftKeySubstAll 1 σK i) = true := by
      intro i hi
      unfold liftKeySubstAll
      split
      · simp [freeColKey]; omega
      · have hik : i - 1 < nk := by omega
        exact freeColKey_rename (fun _ hlt => by omega) (hσ (i - 1) hik)
    simp [substPolyBinders, checkPolyBindersWf, wfColKeyList_eq_freeColKeyList,
      freeColKeyList_subst hσ h.1, checkPolyBindersWf_subst hlift h.2]
  | .row av :: bs, _, _, _, hσ, h => by
    simp [checkPolyBindersWf] at h
    rw [wfColKeyList_eq_freeColKeyList] at h
    simp [substPolyBinders, checkPolyBindersWf, wfColKeyList_eq_freeColKeyList,
      freeColKeyList_subst hσ h.1, checkPolyBindersWf_subst hσ h.2]

theorem enterPolyBinders_substAll (pbs : List PolyBinder) :
    ∀ {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      (Γ : List Ty) {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
      let (tvars1, ΓK1, ΓR1, Γ1) := enterPolyBinders tvars ΓK ΓR Γ pbs
      let (tvars1', ΓK1', ΓR1', Γ1') := enterPolyBinders tvars' ΓK' ΓR'
        (Γ.map (substAll σT σK σR)) (substPolyBinders σK pbs)
      let (σT1, σK1, σR1) := liftAllSubstBinders σT σK σR pbs
      FullSubstValid tvars1 tvars1' ΓK1 ΓR1 ΓK1' ΓR1' σT1 σK1 σR1 ∧
      Γ1' = Γ1.map (substAll σT1 σK1 σR1) := by
  induction pbs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hv; exact ⟨hv, rfl⟩
  | cons b bs ih =>
    intro tvars tvars' ΓK ΓR ΓK' ΓR' Γ σT σK σR hv
    cases b with
    | ty =>
      simp only [enterPolyBinders, substPolyBinders, liftAllSubstBinders]
      have hmap : (Γ.map (substAll σT σK σR)).map (shiftAll 1 0 0) =
          (Γ.map (shiftAll 1 0 0)).map (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR)) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_substAll_100 σT σK σR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 1 0 0)) (fullSubstValid_liftTy hv)
    | key av =>
      simp only [enterPolyBinders, substPolyBinders, liftAllSubstBinders]
      have hmap : (Γ.map (substAll σT σK σR)).map (shiftAll 0 1 0) =
          (Γ.map (shiftAll 0 1 0)).map (substAll (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR)) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_substAll_010 σT σK σR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 0 1 0)) (fullSubstValid_liftKey av hv)
    | row av =>
      simp only [enterPolyBinders, substPolyBinders, liftAllSubstBinders]
      have hmap : (Γ.map (substAll σT σK σR)).map (shiftAll 0 0 1) =
          (Γ.map (shiftAll 0 0 1)).map (substAll (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR)) := by
        simp only [List.map_map]; exact List.map_congr_left (fun t _ => shiftAll_substAll_001 σT σK σR t)
      rw [hmap]
      exact ih (Γ.map (shiftAll 0 0 1)) (fullSubstValid_liftRow av hv)

theorem keyApartFromSchema_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) {k : ColKey} {s : Schema}
    (h : KeyApartFromSchema ΓK ΓR k s = true) :
    KeyApartFromSchema ΓK' ΓR' (substColKey σK k) (substAllSchema σT σK σR s) = true := by
  cases s with
  | mk es tl ord =>
    simp only [KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true] at h
    have hes' : ∀ p ∈ substAllKeyFields σT σK σR es, KeyApart ΓK' (substColKey σK k) p.1 = true := by
      intro p hp
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ substAllKeyFields σT σK σR l →
          ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          rcases hd with ⟨k0, t0⟩
          cases List.mem_cons.mp hm with
          | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
          | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨⟨k0, t0⟩, hp0, heqk⟩ := hmem hp
      rw [heqk]
      exact hv.2.2.1 k k0 (h.1 (k0, t0) hp0)
    cases tl with
    | closed =>
      simp only [substAllSchema, KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true]
      exact ⟨hes', trivial⟩
    | slush _ => cases h.2
    | rvar r =>
      have hr := hv.2.2.2.2.2 r k h.2
      cases hsr : σR r with
      | mk res rtl rord =>
        rw [hsr] at hr
        simp only [KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true] at hr
        simp only [substAllSchema, hsr, KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true]
        refine ⟨?_, hr.2⟩
        intro p hp
        cases List.mem_append.mp hp with
        | inl hp1 => exact hes' p hp1
        | inr hp2 => exact hr.1 p hp2

theorem applyPolyArgsRel_substAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR) :
    ∀ {args : List PolyArg} {u res : Ty},
      applyPolyArgsRel tvars ΓK ΓR args u = some res →
      applyPolyArgsRel tvars' ΓK' ΓR' (substPolyArgs σT σK σR args) (substAll σT σK σR u) =
        some (substAll σT σK σR res)
  | [], _, _, h => by simp [applyPolyArgsRel] at h; subst h; rfl
  | arg :: rest, u, _, h => by
    cases arg with
    | ty argTy =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hs' := sepTy_substAll hv.allSubst hc.1.1
        have hf' := freeFrom_substAll hc.1.2 hv.tyFree hv.keyFree hv.rowFree
        have hn' := noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hc.2
        simp only [substPolyArgs, substAll, applyPolyArgsRel, hs', hf', hn', Bool.and_self, ↓reduceIte,
          ← substAll_substTy0 σT σK σR hv.allSubst.2.2.2.1]
        exact applyPolyArgsRel_substAll hv h
      · cases h
    | key k =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      rename_i av b
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hwk' : WfColKey ΓK'.length (substColKey σK k) = true := by
          rw [wfColKey_eq_freeColKey] at hc ⊢
          exact freeColKey_subst hv.keyFree hc.1
        have hap' : (substColKeyList σK av).all (KeyApart ΓK' (substColKey σK k)) = true := by
          have hall := hc.2
          clear h hc
          induction av with
          | nil => rfl
          | cons ak aks ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hall
            simp only [substColKeyList, List.all_cons, Bool.and_eq_true]
            exact ⟨hv.allSubst.2.2.1 k ak hall.1, ih hall.2⟩
        simp only [substPolyArgs, substAll, applyPolyArgsRel, hwk', hap', Bool.and_self, ↓reduceIte,
          ← substAll_substKey0 σT σK σR hv.allSubst.2.2.2.1]
        exact applyPolyArgsRel_substAll hv h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      rename_i av b
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hs' := sepSchema_substAll hv.allSubst hc.1.1.1
        have hf' := freeFromSchema_substAll hc.1.1.2 hv.tyFree hv.keyFree hv.rowFree
        have hord' : (substAllSchema σT σK σR sch).ordered = false := by
          rcases sch with ⟨es, tl, ord⟩
          have ho := hc.1.2
          cases ord <;> simp [Schema.ordered] at ho
          cases tl with
          | closed => rfl
          | slush _ => rfl
          | rvar r => cases hsr : σR r; simp [substAllSchema, hsr, Schema.ordered]
        have hap' : (substColKeyList σK av).all
            (fun ak => KeyApartFromSchema ΓK' ΓR' ak (substAllSchema σT σK σR sch)) = true := by
          have hall := hc.2
          clear h hc
          induction av with
          | nil => rfl
          | cons ak aks ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hall
            simp only [substColKeyList, List.all_cons, Bool.and_eq_true]
            exact ⟨keyApartFromSchema_substAll hv.allSubst hall.1, ih hall.2⟩
        simp only [substPolyArgs, substAll, applyPolyArgsRel, hs', hf', hord', hap',
          Bool.not_false, Bool.and_self, ↓reduceIte, ← substAll_substRow0 σT σK σR hv.allSubst.2.2.2.1]
        exact applyPolyArgsRel_substAll hv h
      · cases h

private theorem recExtendFields_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (baseFs updTys : List (PString × Ty)) :
    substAllFields σT σK σR (recExtendFields baseFs updTys) =
      recExtendFields (substAllFields σT σK σR baseFs) (substAllFields σT σK σR updTys) := by
  have hrep : ∀ (l : List (PString × Ty)),
      substAllFields σT σK σR (replaceRecordFields updTys l) =
        replaceRecordFields (substAllFields σT σK σR updTys) (substAllFields σT σK σR l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, t⟩
      simp only [replaceRecordFields, substAllFields, lookupField_substAllFields]
      cases lookupField updTys k <;> simp [substAllFields, ih]
  have happ : ∀ (l : List (PString × Ty)),
      substAllFields σT σK σR (appendNewRecordFields baseFs l) =
        appendNewRecordFields (substAllFields σT σK σR baseFs) (substAllFields σT σK σR l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, u⟩
      simp only [appendNewRecordFields, substAllFields, lookupField_substAllFields]
      cases lookupField baseFs k <;> simp [substAllFields, ih]
  have hmrg : ∀ (a b : List (PString × Ty)),
      substAllFields σT σK σR (a ++ b) = substAllFields σT σK σR a ++ substAllFields σT σK σR b := by
    intro a b; induction a with | nil => rfl | cons _ _ ih => simp [substAllFields, ih]
  rw [recExtendFields, hmrg, hrep, happ]; rfl

private theorem isMethTy_substAll {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hT : ∀ i, noSurfaceMeth (σT i) = true) :
    ∀ (t : Ty), isMethTy (substAll σT σK σR t) = isMethTy t
  | .tvar i => by
    have hi := hT i
    dsimp only [substAll]
    cases hσ : σT i <;> rw [hσ] at hi <;> first | rfl | cases hi
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot
  | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .mu _ | .tuple _ | .ref _ | .rawArray _ | .record _ | .openRec _
  | .table _ | .row _ | .data _ _ | .refine _ _ _ _ | .union _ _ => rfl

private theorem pairwise_ne_substColKey {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (_hwfK : WfKeyCtx ΓK = true)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {es : List (ColKey × Ty)} {k : ColKey}
    (hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true)
    (his : (lookupColKey es k).isSome = true) :
    ∀ (ek : ColKey), ek ∈ es.map Prod.fst →
      (substColKey σK ek == substColKey σK k) = (ek == k) := by
  have hk_mem : k ∈ es.map Prod.fst := by
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at his
    | some t => exact List.mem_map.mpr ⟨(k, t), lookupColKey_mem hlk, rfl⟩
  have hka_of_ne : ∀ {l : List ColKey}, pairwiseKeyApart ΓK l = true →
      k ∈ l → ∀ ek ∈ l, ek ≠ k → KeyApart ΓK ek k = true := by
    intro l hpl hkm ek hekm hne
    induction l with
    | nil => cases hkm
    | cons hd rest ih =>
      simp only [pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hpl
      cases List.mem_cons.mp hkm with
      | inl hhd =>
        subst hhd
        cases List.mem_cons.mp hekm with
        | inl heq => exact absurd heq hne
        | inr hrest => rw [keyApart_symm]; exact hpl.1 ek hrest
      | inr hkr =>
        cases List.mem_cons.mp hekm with
        | inl hhd => subst hhd; exact hpl.1 k hkr
        | inr her => exact ih hpl.2 hkr her
  intro ek hek
  by_cases heq : ek = k
  · subst heq; simp
  · have hka := hka_of_ne hpw hk_mem ek hek heq
    have hne' : substColKey σK ek ≠ substColKey σK k := keyApart_ne hv.1 (hv.2.2.1 ek k hka)
    have hb1 : (substColKey σK ek == substColKey σK k) = false := by
      cases h : (substColKey σK ek == substColKey σK k)
      · rfl
      · exact False.elim (hne' (LawfulBEq.eq_of_beq h))
    have hb2 : (ek == k) = false := by
      cases h : (ek == k)
      · rfl
      · exact False.elim (heq (LawfulBEq.eq_of_beq h))
    rw [hb1, hb2]

private theorem replaceColEntries_not_in {ΓK' : List (List ColKey)} (hwfK' : WfKeyCtx ΓK' = true)
    (target : ColKey) (vTy : Ty) :
    ∀ {res : List (ColKey × Ty)},
      (∀ p ∈ res, KeyApart ΓK' target p.1 = true) →
      replaceColEntries target vTy res = res
  | [], _ => rfl
  | (ek, et) :: rest, hall => by
    have hne : ek ≠ target := fun h => keyApart_ne hwfK' (hall (ek, et) List.mem_cons_self) h.symm
    have hb : (ek == target) = false := by
      cases h : (ek == target)
      · rfl
      · exact False.elim (hne (LawfulBEq.eq_of_beq h))
    simp [replaceColEntries, hb, replaceColEntries_not_in hwfK' target vTy
      (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem dropColEntries_not_in {ΓK' : List (List ColKey)} (hwfK' : WfKeyCtx ΓK' = true)
    (target : ColKey) :
    ∀ {res : List (ColKey × Ty)},
      (∀ p ∈ res, KeyApart ΓK' target p.1 = true) →
      dropColEntries target res = res
  | [], _ => rfl
  | (ek, et) :: rest, hall => by
    have hne : ek ≠ target := fun h => keyApart_ne hwfK' (hall (ek, et) List.mem_cons_self) h.symm
    have hb : (ek == target) = false := by
      cases h : (ek == target)
      · rfl
      · exact False.elim (hne (LawfulBEq.eq_of_beq h))
    simp [dropColEntries, hb, dropColEntries_not_in hwfK' target
      (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem renameColEntries_not_in {ΓK' : List (List ColKey)} (hwfK' : WfKeyCtx ΓK' = true)
    (kOld kNew : ColKey) :
    ∀ {res : List (ColKey × Ty)},
      (∀ p ∈ res, KeyApart ΓK' kOld p.1 = true) →
      renameColEntries kOld kNew res = res
  | [], _ => rfl
  | (ek, et) :: rest, hall => by
    have hne : ek ≠ kOld := fun h => keyApart_ne hwfK' (hall (ek, et) List.mem_cons_self) h.symm
    have hb : (ek == kOld) = false := by
      cases h : (ek == kOld)
      · rfl
      · exact False.elim (hne (LawfulBEq.eq_of_beq h))
    simp [renameColEntries, hb, renameColEntries_not_in hwfK' kOld kNew
      (fun q hq => hall q (List.mem_cons_of_mem _ hq))]

private theorem replaceColEntries_substAll_schema {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hwfK : WfKeyCtx ΓK = true)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {s : Schema} {k : ColKey} {vTy : Ty}
    (hsepS : SepSchema ΓK ΓR s = true)
    (his : (lookupColKey s.entries k).isSome = true) :
    let s' := substAllSchema σT σK σR s
    substAllSchema σT σK σR (.mk (replaceColEntries k vTy s.entries) s.tail s.ordered) =
      .mk (replaceColEntries (substColKey σK k) (substAll σT σK σR vTy) s'.entries) s'.tail s'.ordered := by
  rcases s with ⟨es, tl, ord⟩
  have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
  have hbeq := pairwise_ne_substColKey hwfK hv hpw his
  have hrep_es : ∀ {l : List (ColKey × Ty)}, (∀ p ∈ l, p ∈ es) →
      substAllKeyFields σT σK σR (replaceColEntries k vTy l) =
        replaceColEntries (substColKey σK k) (substAll σT σK σR vTy) (substAllKeyFields σT σK σR l) := by
    intro l hsub
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ek, et⟩
      have hek : ek ∈ es.map Prod.fst := List.mem_map.mpr ⟨(ek, et), hsub (ek, et) List.mem_cons_self, rfl⟩
      simp only [replaceColEntries, substAllKeyFields, hbeq ek hek]
      split <;> simp [substAllKeyFields, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]
  have hrep0 := hrep_es (fun _ hp => hp)
  have hrep_app : ∀ (a b : List (ColKey × Ty)),
      replaceColEntries (substColKey σK k) (substAll σT σK σR vTy) (a ++ b) =
        replaceColEntries (substColKey σK k) (substAll σT σK σR vTy) a ++
        replaceColEntries (substColKey σK k) (substAll σT σK σR vTy) b := by
    intro a b; induction a with | nil => rfl | cons p rest ih => rcases p with ⟨ek, et⟩; simp only [List.cons_append, replaceColEntries]; split <;> simp [ih]
  cases tl with
  | closed => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hrep0]
  | slush u => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hrep0]
  | rvar r =>
    have hr_ap : RowApart ΓR r k = true := by
      simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hsepS
      cases hlk : lookupColKey es k with
      | none => simp [Schema.entries, hlk] at his
      | some t0 => exact hsepS.2.2 (k, t0) (lookupColKey_mem hlk)
    have hka := hv.2.2.2.2.2 r k hr_ap
    cases hsr : σR r with
    | mk res rtl rord =>
      rw [hsr] at hka
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
      dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]
      rw [hsr]
      dsimp only [Schema.entries, Schema.tail, Schema.ordered]
      rw [hrep0, hrep_app, replaceColEntries_not_in hv.1 _ _ hka.1]

private theorem dropColEntries_substAll_schema {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hwfK : WfKeyCtx ΓK = true)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {s : Schema} {k : ColKey}
    (hsepS : SepSchema ΓK ΓR s = true)
    (his : (lookupColKey s.entries k).isSome = true) :
    let s' := substAllSchema σT σK σR s
    substAllSchema σT σK σR (.mk (dropColEntries k s.entries) s.tail s.ordered) =
      .mk (dropColEntries (substColKey σK k) s'.entries) s'.tail s'.ordered := by
  rcases s with ⟨es, tl, ord⟩
  have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
  have hbeq := pairwise_ne_substColKey hwfK hv hpw his
  have hdrop_es : ∀ {l : List (ColKey × Ty)}, (∀ p ∈ l, p ∈ es) →
      substAllKeyFields σT σK σR (dropColEntries k l) =
        dropColEntries (substColKey σK k) (substAllKeyFields σT σK σR l) := by
    intro l hsub
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ek, et⟩
      have hek : ek ∈ es.map Prod.fst := List.mem_map.mpr ⟨(ek, et), hsub (ek, et) List.mem_cons_self, rfl⟩
      simp only [dropColEntries, substAllKeyFields, hbeq ek hek]
      split <;> simp [substAllKeyFields, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]
  have hdrop0 := hdrop_es (fun _ hp => hp)
  have hdrop_app : ∀ (a b : List (ColKey × Ty)),
      dropColEntries (substColKey σK k) (a ++ b) =
        dropColEntries (substColKey σK k) a ++ dropColEntries (substColKey σK k) b := by
    intro a b; induction a with | nil => rfl | cons p rest ih => rcases p with ⟨ek, et⟩; simp only [List.cons_append, dropColEntries]; split <;> simp [ih]
  cases tl with
  | closed => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hdrop0]
  | slush u => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hdrop0]
  | rvar r =>
    have hr_ap : RowApart ΓR r k = true := by
      simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hsepS
      cases hlk : lookupColKey es k with
      | none => simp [Schema.entries, hlk] at his
      | some t0 => exact hsepS.2.2 (k, t0) (lookupColKey_mem hlk)
    have hka := hv.2.2.2.2.2 r k hr_ap
    cases hsr : σR r with
    | mk res rtl rord =>
      rw [hsr] at hka
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
      dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]
      rw [hsr]
      dsimp only [Schema.entries, Schema.tail, Schema.ordered]
      rw [hdrop0, hdrop_app, dropColEntries_not_in hv.1 _ hka.1]

private theorem renameColEntries_substAll_schema {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hwfK : WfKeyCtx ΓK = true)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {s : Schema} {kOld kNew : ColKey}
    (hsepS : SepSchema ΓK ΓR s = true)
    (his : (lookupColKey s.entries kOld).isSome = true) :
    let s' := substAllSchema σT σK σR s
    substAllSchema σT σK σR (.mk (renameColEntries kOld kNew s.entries) s.tail s.ordered) =
      .mk (renameColEntries (substColKey σK kOld) (substColKey σK kNew) s'.entries) s'.tail s'.ordered := by
  rcases s with ⟨es, tl, ord⟩
  have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
  have hbeq := pairwise_ne_substColKey hwfK hv hpw his
  have hren_es : ∀ {l : List (ColKey × Ty)}, (∀ p ∈ l, p ∈ es) →
      substAllKeyFields σT σK σR (renameColEntries kOld kNew l) =
        renameColEntries (substColKey σK kOld) (substColKey σK kNew) (substAllKeyFields σT σK σR l) := by
    intro l hsub
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ek, et⟩
      have hek : ek ∈ es.map Prod.fst := List.mem_map.mpr ⟨(ek, et), hsub (ek, et) List.mem_cons_self, rfl⟩
      simp only [renameColEntries, substAllKeyFields, hbeq ek hek]
      split <;> simp [substAllKeyFields, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]
  have hren0 := hren_es (fun _ hp => hp)
  have hren_app : ∀ (a b : List (ColKey × Ty)),
      renameColEntries (substColKey σK kOld) (substColKey σK kNew) (a ++ b) =
        renameColEntries (substColKey σK kOld) (substColKey σK kNew) a ++
        renameColEntries (substColKey σK kOld) (substColKey σK kNew) b := by
    intro a b; induction a with | nil => rfl | cons p rest ih => rcases p with ⟨ek, et⟩; simp only [List.cons_append, renameColEntries]; split <;> simp [ih]
  cases tl with
  | closed => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hren0]
  | slush u => dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]; rw [hren0]
  | rvar r =>
    have hr_ap : RowApart ΓR r kOld = true := by
      simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hsepS
      cases hlk : lookupColKey es kOld with
      | none => simp [Schema.entries, hlk] at his
      | some t0 => exact hsepS.2.2 (kOld, t0) (lookupColKey_mem hlk)
    have hka := hv.2.2.2.2.2 r kOld hr_ap
    cases hsr : σR r with
    | mk res rtl rord =>
      rw [hsr] at hka
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
      dsimp only [substAllSchema, Schema.entries, Schema.tail, Schema.ordered]
      rw [hsr]
      dsimp only [Schema.entries, Schema.tail, Schema.ordered]
      rw [hren0, hren_app, renameColEntries_not_in hv.1 _ _ hka.1]

private theorem lookupColKey_substAllSchema_some {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {s : Schema} {k : ColKey} {t : Ty}
    (hsepS : SepSchema ΓK ΓR s = true)
    (hlk : lookupColKey s.entries k = some t) :
    lookupColKey (substAllSchema σT σK σR s).entries (substColKey σK k) = some (substAll σT σK σR t) := by
  rcases s with ⟨es, tl, ord⟩
  have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
  have hlk0 := lookupColKey_substAll_some hv hpw hlk
  cases tl with
  | closed => exact hlk0
  | slush _ => exact hlk0
  | rvar r =>
    cases hsr : σR r
    simp only [substAllSchema, hsr, Schema.entries, lookupColKey_append, hlk0]

private theorem substAllSchema_withOrdered_false
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (s : Schema),
      substAllSchema σT σK σR (s.withOrdered false) = (substAllSchema σT σK σR s).withOrdered false
  | .mk _ .closed _ => rfl
  | .mk _ (.slush _) _ => rfl
  | .mk _ (.rvar r) _ => by cases h : σR r; simp [substAllSchema, Schema.withOrdered, h]

private theorem validSelfSep_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {recTy selfTy : Ty} (h : ValidSelfSep ΓK ΓR recTy selfTy) :
    ValidSelfSep ΓK' ΓR' (substAll σT σK σR recTy) (substAll σT σK σR selfTy) := by
  rcases h with hdir | ⟨muBody, hmu, hunf⟩
  · exact Or.inl (sepSub_substAll hdir σT σK σR hv)
  · have hmu' := sepSub_substAll hmu σT σK σR hv
    have hunf' := sepSub_substAll hunf σT σK σR hv
    rw [substAll_substTy0 _ _ _ hv.2.2.2.1] at hunf'
    exact Or.inr ⟨_, hmu', hunf'⟩

private theorem substFieldInsts_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (insts : List FieldPolyInst), (substFieldInsts σT σK σR insts).map Prod.fst = insts.map Prod.fst
  | [] => rfl
  | (k, _, _) :: rest => congrArg (k :: ·) (substFieldInsts_fst σT σK σR rest)

private theorem checkInstTargetsInRecord_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (fts : List (PString × Ty)) :
    ∀ (insts : List FieldPolyInst),
      checkInstTargetsInRecord (substAllFields σT σK σR fts) (substFieldInsts σT σK σR insts) =
        checkInstTargetsInRecord fts insts
  | [] => rfl
  | (k, _, _) :: rest => by
    simp only [substFieldInsts, checkInstTargetsInRecord, lookupField_substAllFields]
    cases lookupField fts k <;> simp [checkInstTargetsInRecord_substAll σT σK σR fts rest]

private theorem lookupFieldInst_substFieldInsts (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (insts : List FieldPolyInst) (k : PString),
      lookupFieldInst (substFieldInsts σT σK σR insts) k =
        match lookupFieldInst insts k with
        | some (pArgs, ps) => some (substPolyArgs σT σK σR pArgs, substAllList σT σK σR ps)
        | none => none
  | [], _ => rfl
  | (k', pArgs, ps) :: rest, k => by
    simp only [substFieldInsts, lookupFieldInst]
    split
    · rfl
    · exact lookupFieldInst_substFieldInsts σT σK σR rest k

private theorem instOneFieldTyRel_substAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR)
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (h : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft') :
    instOneFieldTyRel tvars' ΓK' ΓR' (substPolyArgs σT σK σR pArgs)
      (substAllList σT σK σR ps) (substAll σT σK σR ft) = some (substAll σT σK σR ft') := by
  rcases instOneFieldTyRel_inv h with ⟨selfTy, fnTy, retTy, rfl, rfl, happ⟩ | ⟨retTy, hnm, rfl, happ⟩
  · have happ' := applyPolyArgsRel_substAll hv happ
    simp only [substAll, instOneFieldTyRel, happ', tyEqList_refl, ↓reduceIte]
  · have hnm' : noSurfaceMeth (substAll σT σK σR ft) = true :=
      noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm
    have happ' := applyPolyArgsRel_substAll hv happ
    rw [instOneFieldTyRel_of_noSurfaceMeth _ _ _ _ _ hnm']
    simp only [substAll] at happ' ⊢
    rw [happ']
    simp [tyEqList_refl]

private theorem applyInstFieldTysRel_substAll {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR)
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      applyInstFieldTysRel tvars' ΓK' ΓR' (substFieldInsts σT σK σR insts)
        (substAllFields σT σK σR fts) = some (substAllFields σT σK σR outFts)
  | [], _, h => by simp [applyInstFieldTysRel] at h; subst h; rfl
  | (k, ft) :: rest, _, h => by
    simp only [applyInstFieldTysRel] at h
    cases hr : applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      dsimp only at h
      have ihr := applyInstFieldTysRel_substAll hv hr
      simp only [substAllFields, applyInstFieldTysRel, ihr, lookupFieldInst_substFieldInsts]
      cases hlk : lookupFieldInst insts k with
      | none =>
        rw [hlk] at h
        cases h
        rfl
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h ⊢
        cases hi : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          cases h
          rw [instOneFieldTyRel_substAll hv hi]
          rfl

private theorem openOverrideFields_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {sObj : Schema} (hsepObj : SepSchema ΓK ΓR sObj = true) :
    ∀ {updTys : List (PString × Ty)},
      OpenOverrideFields ΓK ΓR sObj updTys →
      OpenOverrideFields ΓK' ΓR' (substAllSchema σT σK σR sObj) (substAllFields σT σK σR updTys)
  | [], .nil => .nil
  | (k, _) :: _, .cons_val (tDecl := tDecl) hlk hnm hsub hrest => by
    have hlk' : lookupColKey (substAllSchema σT σK σR sObj).entries (.lit k) =
        some (substAll σT σK σR tDecl) := by
      simpa [substColKey] using lookupColKey_substAllSchema_some hv hsepObj hlk
    exact .cons_val hlk' (noSurfaceMeth_substAll σK σR (fun i => (hv.2.1 i).2) hnm)
      (sepSub_substAll hsub σT σK σR hv) (openOverrideFields_substAll hv hsepObj hrest)
  | (k, .meth _ _) :: _, .cons_meth (tDecl := tDecl) hlk hvself hsub hrest => by
    have hlk' : lookupColKey (substAllSchema σT σK σR sObj).entries (.lit k) =
        some (substAll σT σK σR tDecl) := by
      simpa [substColKey] using lookupColKey_substAllSchema_some hv hsepObj hlk
    exact .cons_meth hlk' (validSelfSep_substAll hv hvself)
      (sepSub_substAll hsub σT σK σR hv) (openOverrideFields_substAll hv hsepObj hrest)

private theorem selectLookupCols_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {s : Schema} (hsepS : SepSchema ΓK ΓR s = true) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols s.entries ks = some outEs →
      selectLookupCols (substAllSchema σT σK σR s).entries (substColKeyList σK ks) =
        some (substAllKeyFields σT σK σR outEs)
  | [], _, h => by simp [selectLookupCols] at h; subst h; rfl
  | k :: ks, _, h => by
    simp only [selectLookupCols] at h
    cases hlk : lookupColKey s.entries k with
    | none => simp [hlk] at h
    | some t =>
      cases hrest : selectLookupCols s.entries ks with
      | none => simp [hlk, hrest] at h
      | some rest =>
        simp [hlk, hrest] at h; subst h
        simp [substColKeyList, selectLookupCols, lookupColKey_substAllSchema_some hv hsepS hlk,
          selectLookupCols_substAll hv hsepS hrest, substAllKeyFields]

private theorem zip_lit_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (cols : List PString) (ts : List Ty),
      substAllKeyFields σT σK σR ((cols.zip ts).map (fun (c, t) => (.lit c, t))) =
        (cols.zip (substAllList σT σK σR ts)).map (fun (c, t) => (.lit c, t))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, t :: ts => by
    simp [substAllList, substAllKeyFields, substColKey, zip_lit_substAll σT σK σR cs ts]

theorem typing_substAll {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars tvars' : Nat} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {Γ : List Ty}
    {e : Expr} {T : Ty} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hwfAdts : WfAdts Δ)
    (ht : HasType Δ D ST tvars ΓK ΓR Γ e T)
    (hfΓ : freeFromList tvars ΓK.length ΓR.length Γ = true)
    (hv : FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR) :
    HasType Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
      (substAllExpr σT σK σR e) (substAll σT σK σR T) := by
  suffices hmain : freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasType Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExpr σT σK σR e) (substAll σT σK σR T) from hmain hfΓ hv
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasType Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExpr σT σK σR e) (substAll σT σK σR T))
    (fun tvars ΓK ΓR Γ es ts _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeArgs Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExprList σT σK σR es) (ts.map (substAll σT σK σR)))
    (fun tvars ΓK ΓR Γ fs fts _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeFields Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExprFields σT σK σR fs) (substAllFields σT σK σR fts))
    (fun tvars ΓK ΓR Γ rows colTys _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeRows Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExprRows σT σK σR rows) (substAllList σT σK σR colTys))
    (fun tvars ΓK ΓR Γ es ks _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeSelectCols Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR))
          (substAllExprList σT σK σR es) (substColKeyList σK ks))
    (fun tvars ΓK ΓR Γ_rec ss bs _ =>
      freeFromList tvars ΓK.length ΓR.length Γ_rec = true →
      freeFromList tvars ΓK.length ΓR.length (sigRecTys ss) = true →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeBodies Δ D ST tvars' ΓK' ΓR' (Γ_rec.map (substAll σT σK σR))
          (substAllSig σT σK σR ss) (substAllBodies ss σT σK σR bs))
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      tyArgs.length = adt.variances.length →
      adt ∈ Δ →
      ∀ {tvars' : Nat} {ΓK' ΓR' : List (List ColKey)}
        {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
        FullSubstValid tvars tvars' ΓK ΓR ΓK' ΓR' σT σK σR →
        HasTypeBranches Δ D ST tvars' ΓK' ΓR' (Γ.map (substAll σT σK σR)) adt
          (substAllList σT σK σR tyArgs) (substAll σT σK σR retTy)
          (substAllExprBranches σT σK σR branches))
  apply hrec
  case t_bvar =>
    intro _ _ _ _ _ _ hi _ _ _ _ _ _ _ _
    exact .t_bvar (by simp [hi])
  case t_gvar =>
    intro _ _ _ _ _ _ hd hfree hsep _ _ _ _ σT σK σR _
    rw [substAll_closed hfree σT σK σR]
    exact .t_gvar hd hfree hsep
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam =>
    intro _ _ _ _ paramTys _ _ hsepP hfP _ ih hfΓ _ _ _ _ _ _ hv
    have hb := ih (freeFromList_append hfP hfΓ) hv
    rw [List.map_append, ← substAllList_eq_map] at hb
    exact .t_lam (sepTyList_substAll hv.allSubst hsepP)
      (freeFromList_substAll hfP hv.tyFree hv.keyFree hv.rowFree) hb
  case t_recLam =>
    intro _ _ _ _ sig bodies idx pArgs pbs ps rt resTy hlen hidx hsepSig hfSig hsepRes hfRes happ _ ihBodies hfΓ tvars' ΓK' ΓR' σT σK σR hv
    have hlen' : (substAllSig σT σK σR sig).length = (substAllBodies sig σT σK σR bodies).length := by
      rw [substAllSig_length, substAllBodies_length]; exact hlen
    have hidx' := substAllSig_get σT σK σR hidx
    rcases hlift : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlift] at hidx'
    have hw := substAll_wrapPolyBinders pbs σT σK σR (.arrow ps rt)
    rw [hlift] at hw
    simp only [substAll] at hw
    have happ' := applyPolyArgsRel_substAll hv happ
    rw [hw] at happ'
    have hb := ihBodies (freeFromList_append hfSig hfΓ) hfSig hv
    rw [List.map_append, ← sigRecTys_substAllSig] at hb
    have hsepSig' : SepTyList ΓK' ΓR' (sigRecTys (substAllSig σT σK σR sig)) = true := by
      rw [sigRecTys_substAllSig, ← substAllList_eq_map]
      exact sepTyList_substAll hv.allSubst hsepSig
    have hfSig' : freeFromList tvars' ΓK'.length ΓR'.length (sigRecTys (substAllSig σT σK σR sig)) = true := by
      rw [sigRecTys_substAllSig, ← substAllList_eq_map]
      exact freeFromList_substAll hfSig hv.tyFree hv.keyFree hv.rowFree
    exact .t_recLam hlen' hidx' hsepSig' hfSig'
      (sepTy_substAll hv.allSubst hsepRes)
      (freeFrom_substAll hfRes hv.tyFree hv.keyFree hv.rowFree) happ' hb
  case t_letrec =>
    intro _ _ _ _ sig bodies _ _ hlen hsepSig hfSig _ _ ihBodies ihBody hfΓ tvars' ΓK' ΓR' σT σK σR hv
    have hlen' : (substAllSig σT σK σR sig).length = (substAllBodies sig σT σK σR bodies).length := by
      rw [substAllSig_length, substAllBodies_length]; exact hlen
    have hfRec := freeFromList_append hfSig hfΓ
    have hb := ihBodies hfRec hfSig hv
    have hbody := ihBody hfRec hv
    rw [List.map_append, ← sigRecTys_substAllSig] at hb hbody
    have hsepSig' : SepTyList ΓK' ΓR' (sigRecTys (substAllSig σT σK σR sig)) = true := by
      rw [sigRecTys_substAllSig, ← substAllList_eq_map]
      exact sepTyList_substAll hv.allSubst hsepSig
    have hfSig' : freeFromList tvars' ΓK'.length ΓR'.length (sigRecTys (substAllSig σT σK σR sig)) = true := by
      rw [sigRecTys_substAllSig, ← substAllList_eq_map]
      exact freeFromList_substAll hfSig hv.tyFree hv.keyFree hv.rowFree
    exact .t_letrec hlen' hsepSig' hfSig' hb hbody
  case t_methVal =>
    intro tvars0 ΓK0 ΓR0 Γ0 selfTy _ _ hsepS hvalS hfS hcall _ ih hfΓ _ _ _ σT σK σR hv
    have hfΓ' : freeFromList tvars0 ΓK0.length ΓR0.length (selfTy :: Γ0) = true := by
      simp [freeFromList, hfS, hfΓ]
    have hb := ih hfΓ' hv
    rw [List.map_cons] at hb
    exact .t_methVal (sepTy_substAll hv.allSubst hsepS)
      (validMethSelfTy_substAll σT σK σR hvalS)
      (freeFrom_substAll hfS hv.tyFree hv.keyFree hv.rowFree)
      (isCallableMethFnTy_substAll σT σK σR hcall) hb
  case t_tyLam =>
    intro _ _ _ Γ0 _ _ hps _ ih hfΓ _ _ _ σT σK σR hv
    have hb := ih (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfΓ)
      (fullSubstValid_liftTy hv)
    have hmap : (Γ0.map (shiftAll 1 0 0)).map (substAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR)) =
        (Γ0.map (substAll σT σK σR)).map (shiftAll 1 0 0) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_substAll_100 σT σK σR t).symm)
    rw [hmap] at hb
    exact .t_tyLam (by rw [isPolySafe_substAllExpr]; exact hps) hb
  case t_tyApp =>
    intro _ _ _ _ _ _ argTy _ hsepA hfA hnmA ihe hfΓ _ _ _ σT σK σR hv
    rw [substAll_substTy0 σT σK σR hv.allSubst.2.2.2.1]
    exact .t_tyApp (ihe hfΓ hv) (sepTy_substAll hv.allSubst hsepA)
      (freeFrom_substAll hfA hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmA)
  case t_keyLam =>
    intro tvars0 ΓK0 ΓR0 Γ0 avoid _ _ hps hwav _ ih hfΓ _ ΓK' _ σT σK σR hv
    have hfΓ' : freeFromList tvars0 ((shiftKeyList 1 avoid :: ΓK0.map (shiftKeyList 1)).length)
        ((ΓR0.map (shiftKeyList 1)).length) (Γ0.map (shiftAll 0 1 0)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfΓ
    have hb := ih hfΓ' (fullSubstValid_liftKey avoid hv)
    have hmap : (Γ0.map (shiftAll 0 1 0)).map
          (substAll (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR)) =
        (Γ0.map (substAll σT σK σR)).map (shiftAll 0 1 0) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_substAll_010 σT σK σR t).symm)
    rw [hmap] at hb
    have hwav' : WfColKeyList ΓK'.length (substColKeyList σK avoid) = true := by
      rw [wfColKeyList_eq_freeColKeyList] at hwav ⊢
      exact freeColKeyList_subst hv.keyFree hwav
    exact .t_keyLam (by rw [isPolySafe_substAllExpr]; exact hps) hwav' hb
  case t_keyApp =>
    intro _ _ _ _ _ avoid _ k he hwk hap ihe hfΓ _ ΓK' _ σT σK σR hv
    rw [substAll_substKey0 σT σK σR hv.allSubst.2.2.2.1]
    have hwk' : WfColKey ΓK'.length (substColKey σK k) = true := by
      rw [wfColKey_eq_freeColKey] at hwk ⊢
      exact freeColKey_subst hv.keyFree hwk
    have hap' : (substColKeyList σK avoid).all (KeyApart ΓK' (substColKey σK k)) = true := by
      clear he ihe
      induction avoid with
      | nil => rfl
      | cons ak aks ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hap
        simp only [substColKeyList, List.all_cons, Bool.and_eq_true]
        exact ⟨hv.allSubst.2.2.1 k ak hap.1, ih hap.2⟩
    exact .t_keyApp (ihe hfΓ hv) hwk' hap'
  case t_rowLam =>
    intro tvars0 ΓK0 ΓR0 Γ0 avoid _ _ hps hwav _ ih hfΓ _ ΓK' _ σT σK σR hv
    have hfΓ' : freeFromList tvars0 ΓK0.length ((avoid :: ΓR0).length) (Γ0.map (shiftAll 0 0 1)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfΓ
    have hb := ih hfΓ' (fullSubstValid_liftRow avoid hv)
    have hmap : (Γ0.map (shiftAll 0 0 1)).map (substAll (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR)) =
        (Γ0.map (substAll σT σK σR)).map (shiftAll 0 0 1) := by
      simp only [List.map_map]; exact List.map_congr_left (fun t _ => (shiftAll_substAll_001 σT σK σR t).symm)
    rw [hmap] at hb
    have hwav' : WfColKeyList ΓK'.length (substColKeyList σK avoid) = true := by
      rw [wfColKeyList_eq_freeColKeyList] at hwav ⊢
      exact freeColKeyList_subst hv.keyFree hwav
    exact .t_rowLam (by rw [isPolySafe_substAllExpr]; exact hps) hwav' hb
  case t_rowApp =>
    intro _ _ _ _ _ avoid _ sch he hsepSch hfSch hord hap ihe hfΓ _ ΓK' ΓR' σT σK σR hv
    rw [substAll_substRow0 σT σK σR hv.allSubst.2.2.2.1]
    have hord' : (substAllSchema σT σK σR sch).ordered = false := by
      rcases sch with ⟨es, tl, ord⟩
      cases tl with
      | closed => exact hord
      | slush _ => exact hord
      | rvar r => cases hsr : σR r; simp [substAllSchema, hsr]; exact hord
    have hap' : (substColKeyList σK avoid).all
        (fun ak => KeyApartFromSchema ΓK' ΓR' ak (substAllSchema σT σK σR sch)) = true := by
      clear he ihe
      induction avoid with
      | nil => rfl
      | cons ak aks ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hap
        simp only [substColKeyList, List.all_cons, Bool.and_eq_true]
        exact ⟨keyApartFromSchema_substAll hv.allSubst hap.1, ih hap.2⟩
    exact .t_rowApp (ihe hfΓ hv) (sepSchema_substAll hv.allSubst hsepSch)
      (freeFromSchema_substAll hfSch hv.tyFree hv.keyFree hv.rowFree) hord' hap'
  case t_fold =>
    intro _ _ _ _ body _ hsepM hfM _ ihe hfΓ _ _ _ σT σK σR hv
    have he' := ihe hfΓ hv
    rw [substAll_substTy0 σT σK σR hv.allSubst.2.2.2.1] at he'
    exact .t_fold (sepTy_substAll (t := .mu body) hv.allSubst hsepM)
      (freeFrom_substAll (t := .mu body) hfM hv.tyFree hv.keyFree hv.rowFree) he'
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe hfΓ _ _ _ σT σK σR hv
    rw [substAll_substTy0 σT σK σR hv.allSubst.2.2.2.1]
    exact .t_unfold (ihe hfΓ hv)
  case t_tuple =>
    intro _ _ _ _ _ _ ts _ ihArgs hfΓ _ _ _ σT σK σR hv
    have ha := ihArgs hfΓ hv
    rw [← substAllList_eq_map σT σK σR ts] at ha
    exact .t_tuple ha
  case t_tupleGet =>
    intro _ _ _ _ _ idx ts t _ hget ihe hfΓ _ _ _ σT σK σR hv
    have hget' : (substAllList σT σK σR ts)[idx]? = some (substAll σT σK σR t) := by
      rw [substAllList_eq_map]; simp [hget]
    exact .t_tupleGet (ihe hfΓ hv) hget'
  case t_record =>
    intro _ _ _ _ _ fs _ hdist _ ihFs hfΓ _ _ _ _ _ _ hv
    exact .t_record (by rw [substAllExprFields_fst]; exact hdist) (ihFs hfΓ hv)
  case t_record_val =>
    intro _ _ _ _ _ vfs vfsAct fts hval hnw hdV hdF hpick _ _ ihTop ihFs hfΓ _ _ _ σT σK σR hv
    have hpick' : pickRecordFields (substAllExprFields σT σK σR vfs) ((substAllFields σT σK σR fts).map Prod.fst) =
        some (substAllExprFields σT σK σR vfsAct) := by
      rw [substAllFields_fst_eq, substAllExprFields_eq_map σT σK σR vfs, substAllExprFields_eq_map σT σK σR vfsAct]
      exact pickRecordFields_mapVal (substAllExpr σT σK σR) vfs (fts.map Prod.fst) hpick
    have htop' := ihTop hfΓ hv
    rw [List.map_replicate] at htop'
    change HasTypeArgs _ _ _ _ _ _ _ (substAllExprList σT σK σR (filterTypedRecordVals vfs))
      (List.replicate (filterTypedRecordVals vfs).length .top) at htop'
    rw [← substAllExprList_length σT σK σR (filterTypedRecordVals vfs),
      ← filterTypedRecordVals_substAllExprFields σT σK σR vfs] at htop'
    exact .t_record_val (isValFields_substAllExprFields σT σK σR hval)
      (by rw [noWrapperBVarFields_substAllExprFields]; exact hnw)
      (by rw [substAllExprFields_fst]; exact hdV)
      (by rw [substAllFields_fst_eq]; exact hdF)
      hpick' htop' (ihFs hfΓ hv)
  case t_getField =>
    intro _ _ _ _ _ k fts t _ hlk hnm ihe hfΓ _ _ _ σT σK σR hv
    have hlk' : lookupField (substAllFields σT σK σR fts) k = some (substAll σT σK σR t) := by
      rw [lookupField_substAllFields, hlk]; rfl
    exact .t_getField (ihe hfΓ hv) hlk'
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm)
  case t_getFieldDirect =>
    intro _ _ _ _ _ k fts t _ hlk hnm ihe hfΓ _ _ _ σT σK σR hv
    have hlk' : lookupField (substAllFields σT σK σR fts) k = some (substAll σT σK σR t) := by
      rw [lookupField_substAllFields, hlk]; rfl
    exact .t_getFieldDirect (ihe hfΓ hv) hlk'
      (nonMethFieldTy_substAll σT σK σR hnm)
  case t_getField_meth =>
    intro _ _ _ _ _ k fts selfTy fnTy _ hlk hvself ihe hfΓ _ _ _ σT σK σR hv
    have hlk' : lookupField (substAllFields σT σK σR fts) k =
        some (.meth (substAll σT σK σR selfTy) (substAll σT σK σR fnTy)) := by
      rw [lookupField_substAllFields, hlk]; rfl
    exact .t_getField_meth (ihe hfΓ hv) hlk' (validSelfSep_substAll hv.allSubst hvself)
  case t_getField_open =>
    intro _ _ _ _ _ k s t hsepS _ hlk hnm ihe hfΓ _ _ _ σT σK σR hv
    have hlk' : lookupColKey (substAllSchema σT σK σR s).entries (.lit k) =
        some (substAll σT σK σR t) := by
      simpa [substColKey] using lookupColKey_substAllSchema_some hv.allSubst hsepS hlk
    exact .t_getField_open (sepSchema_substAll hv.allSubst hsepS) (ihe hfΓ hv) hlk'
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm)
  case t_recExtend_rec =>
    intro _ _ _ _ _ updates baseFs updTys hdistU _ _ ihBase ihUpds hfΓ _ _ _ σT σK σR hv
    simp only [substAll, substAllExpr, recExtendFields_substAll]
    exact .t_recExtend_rec (by rw [substAllExprFields_fst]; exact hdistU)
      (ihBase hfΓ hv) (ihUpds hfΓ hv)
  case t_recExtend_open =>
    intro _ _ _ _ _ updates s updTys hdist hsepS hovr _ _ ihBase ihUpds hfΓ _ _ _ σT σK σR hv
    simp only [substAll, substAllSchema_withOrdered_false, substAllExpr]
    have hovr' := openOverrideFields_substAll (σT := σT) (σK := σK) (σR := σR)
      hv.allSubst (sepSchema_withOrdered hsepS) hovr
    rw [substAllSchema_withOrdered_false] at hovr'
    exact .t_recExtend_open (by rw [substAllExprFields_fst]; exact hdist)
      (sepSchema_substAll hv.allSubst hsepS) hovr' (ihBase hfΓ hv) (ihUpds hfΓ hv)
  case t_instFields =>
    intro _ _ _ _ _ insts fts outFts hdistF hdistI htgt happ _ ihe hfΓ _ _ _ σT σK σR hv
    exact .t_instFields
      (by rw [substAllFields_fst_eq]; exact hdistF)
      (by rw [substFieldInsts_fst]; exact hdistI)
      (by rw [checkInstTargetsInRecord_substAll]; exact htgt)
      (applyInstFieldTysRel_substAll hv happ)
      (ihe hfΓ hv)
  case t_rowLit =>
    intro _ _ _ _ alloc fs _ hdist hnm _ ihFs hfΓ _ _ _ σT σK σR hv
    simp only [substAll, substAllSchema, ← substAllFields_map_lit, substAllExpr]
    exact .t_rowLit (alloc := alloc) (by rw [substAllExprFields_fst]; exact hdist)
      (noSurfaceMethFields_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm) (ihFs hfΓ hv)
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm _ _ ihCol ihVal hfΓ _ _ _ σT σK σR hv
    exact .t_rowLit1_static (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm)
      (ihCol hfΓ hv) (ihVal hfΓ hv)
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm _ _ ihCol ihVal hfΓ _ _ _ σT σK σR hv
    exact .t_rowLit1_slush (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm)
      (ihCol hfΓ hv) (ihVal hfΓ hv)
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ hsepS hlk _ _ ihRow ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_rowGet_static (sepSchema_substAll hv.allSubst hsepS)
      (lookupColKey_substAllSchema_some hv.allSubst hsepS hlk) (ihRow hfΓ hv) (ihCol hfΓ hv)
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_rowGet_slush (ihRow hfΓ hv) (ihCol hfΓ hv)
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ hap _ _ ihRow ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_rowGet_slush_apart (keyApartFromSchema_substAll hv.allSubst hap) (ihRow hfΓ hv) (ihCol hfΓ hv)
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_rowHas (ihRow hfΓ hv) (ihCol hfΓ hv)
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow hfΓ _ _ _ _ _ _ hv
    exact .t_rowColCount (ihRow hfΓ hv)
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihIdx hfΓ _ _ _ _ _ _ hv
    exact .t_rowColNameN (ihRow hfΓ hv) (ihIdx hfΓ hv)
  case t_tableLit =>
    intro _ _ _ _ _ _ _ _ _ hdist hlen hsepC hfC hnmC _ ihRows hfΓ _ _ _ σT σK σR hv
    simp only [substAll, substAllSchema, zip_lit_substAll, substAllExpr]
    exact .t_tableLit hdist (by rw [substAllList_length]; exact hlen)
      (sepTyList_substAll hv.allSubst hsepC)
      (freeFromList_substAll hfC hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMethList_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmC) (ihRows hfΓ hv)
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV hfV hnmV _ ihCol hfΓ _ _ _ σT σK σR hv
    exact .t_tableEmpty1_static (sepTy_substAll hv.allSubst hsepV)
      (freeFrom_substAll hfV hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmV) (ihCol hfΓ hv)
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV hfV hnmV _ ihCol hfΓ _ _ _ σT σK σR hv
    exact .t_tableEmpty1_slush (sepTy_substAll hv.allSubst hsepV)
      (freeFrom_substAll hfV hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmV) (ihCol hfΓ hv)
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ _ ihRow hfΓ _ _ _ _ _ _ hv
    simp only [substAll, substAllSchema_withOrdered, substAllExpr]
    exact .t_tableEmptyFromRow (ihRow hfΓ hv)
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl hfΓ _ _ _ _ _ _ hv
    exact .t_tableLen (ihTbl hfΓ hv)
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl hfΓ _ _ _ _ _ _ hv
    exact .t_tableColCount (ihTbl hfΓ hv)
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx hfΓ _ _ _ _ _ _ hv
    exact .t_tableColNameN (ihTbl hfΓ hv) (ihIdx hfΓ hv)
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx hfΓ _ _ _ _ _ _ hv
    simp only [substAll, substAllSchema_withOrdered, substAllExpr]
    exact .t_tableRowN (ihTbl hfΓ hv) (ihIdx hfΓ hv)
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS hlk _ _ _ ihTbl ihRIdx ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_tableCell_static (sepSchema_substAll hv.allSubst hsepS)
      (lookupColKey_substAllSchema_some hv.allSubst hsepS hlk)
      (ihTbl hfΓ hv) (ihRIdx hfΓ hv) (ihCol hfΓ hv)
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_tableCell_slush (ihTbl hfΓ hv) (ihRIdx hfΓ hv) (ihCol hfΓ hv)
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ hap _ _ _ ihTbl ihRIdx ihCol hfΓ _ _ _ _ _ _ hv
    exact .t_tableCell_slush_apart (keyApartFromSchema_substAll hv.allSubst hap)
      (ihTbl hfΓ hv) (ihRIdx hfΓ hv) (ihCol hfΓ hv)
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCIdx hfΓ _ _ _ _ _ _ hv
    exact .t_tableCellIndex (ihTbl hfΓ hv) (ihRIdx hfΓ hv) (ihCIdx hfΓ hv)
  case t_tableRow =>
    intro _ _ _ _ _ _ es _ _ ihTbl ihArgs hfΓ _ _ _ σT σK σR hv
    have ha := ihArgs hfΓ hv
    rw [← substAllList_eq_map σT σK σR (es.map Prod.snd), ← substAllKeyFields_snd σT σK σR es] at ha
    exact .t_tableRow (ihTbl hfΓ hv) ha
  case t_tableEmpty =>
    intro _ _ _ _ _ _ _ ihTbl hfΓ _ _ _ _ _ _ hv
    exact .t_tableEmpty (ihTbl hfΓ hv)
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihRow hfΓ _ _ _ σT σK σR hv
    have hr := ihRow hfΓ hv
    simp only [substAll, substAllSchema_withOrdered] at hr
    exact .t_tableAddRow (ihTbl hfΓ hv) hr
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 hfΓ _ _ _ _ _ _ hv
    exact .t_tableStack (ih1 hfΓ hv) (ih2 hfΓ hv)
  case t_tableHConcat_static =>
    intro tvars0 ΓK0 ΓR0 Γ0 e1 e2 s1 es2 ord2 hsep1 hsep2 hap he1 he2 ih1 ih2 hfΓ tvars' ΓK' ΓR' σT σK σR hv
    have hap' : (substAllKeyFields σT σK σR es2).all
        (fun (k2, _) => KeyApartFromSchema ΓK' ΓR' k2 (substAllSchema σT σK σR s1)) = true := by
      have hall := hap
      clear hsep2 hap he2 ih1 ih2
      induction es2 with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨k2, t2⟩
        simp only [List.all_cons, Bool.and_eq_true] at hall
        simp only [substAllKeyFields, List.all_cons, Bool.and_eq_true]
        exact ⟨keyApartFromSchema_substAll hv.allSubst hall.1, ih hall.2⟩
    have hsep1' := sepSchema_substAll hv.allSubst hsep1
    have hsep2' := sepSchema_substAll hv.allSubst hsep2
    rcases s1 with ⟨es1, tl1, ord1⟩
    cases tl1 with
    | closed =>
      simp only [substAll, substAllSchema, Schema.entries, Schema.tail, Schema.ordered,
        substAllKeyFields_append, substAllExpr]
      exact .t_tableHConcat_static hsep1' hsep2' hap' (ih1 hfΓ hv) (ih2 hfΓ hv)
    | slush u =>
      simp only [substAll, substAllSchema, Schema.entries, Schema.tail, Schema.ordered,
        substAllKeyFields_append, substAllExpr]
      exact .t_tableHConcat_static hsep1' hsep2' hap' (ih1 hfΓ hv) (ih2 hfΓ hv)
    | rvar r =>
      have hord1 : !ord1 = true := by simp only [SepSchema, Bool.and_eq_true] at hsep1; exact hsep1.2.1
      have hord1_f : ord1 = false := by cases ord1 <;> simp at hord1 ⊢
      subst hord1_f
      have ht_raw := HasType.t_tableHConcat_static hsep1' hsep2' hap' (ih1 hfΓ hv) (ih2 hfΓ hv)
      have hsep_raw := sepSchema_hconcat_static_any hsep1' hsep2' hap'
      have hsep_goal : SepSchema ΓK' ΓR'
          (substAllSchema σT σK σR (.mk (es1 ++ es2) (.rvar r) false)) = true :=
        sepSchema_substAll hv.allSubst (sepSchema_hconcat_static_any hsep1 hsep2 hap)
      cases hsr : σR r with
      | mk res rtl rord =>
        simp only [substAllSchema, hsr, Schema.entries, Schema.tail, Schema.ordered, Bool.false_and] at ht_raw hsep_raw
        simp only [substAll, substAllSchema, hsr, Schema.entries, Schema.tail, Schema.ordered,
          Bool.false_and, substAllKeyFields_append] at hsep_goal ⊢
        have hsub_sch := sepSchemaSub_swap_append hv.allSubst.1 hsep_raw hsep_goal
        have hfOrig : freeFromSchema tvars0 ΓK0.length ΓR0.length (.mk (es1 ++ es2) (.rvar r) false) = true :=
          hasType_freeFrom (.t_tableHConcat_static hsep1 hsep2 hap he1 he2) hfΓ
        have hfGoal : freeFrom tvars' ΓK'.length ΓR'.length
            (.table (.mk ((substAllKeyFields σT σK σR es1 ++ substAllKeyFields σT σK σR es2) ++ res) rtl false)) = true := by
          have hf0 := freeFromSchema_substAll hfOrig hv.tyFree hv.keyFree hv.rowFree
          simpa [substAllSchema, hsr, substAllKeyFields_append, freeFrom] using hf0
        exact .t_subsumption ht_raw hfGoal (.sep_table hsub_sch)
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ hsep1 _ _ ih1 ih2 hfΓ _ _ _ _ _ _ hv
    exact .t_tableHConcat_slush (sepSchema_substAll hv.allSubst hsep1) (ih1 hfΓ hv) (ih2 hfΓ hv)
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ s k _ _ _ hsepS his hnmV _ _ _ ihTbl ihCol ihVals hfΓ _ _ _ σT σK σR hv
    have his' : (lookupColKey (substAllSchema σT σK σR s).entries (substColKey σK k)).isSome = true := by
      rcases s with ⟨es, tl, ord⟩
      have his0 := isSome_lookupColKey_substAll σT σK σR his
      cases tl with
      | closed => exact his0
      | slush _ => exact his0
      | rvar r =>
        cases hsr : σR r
        simp only [substAllSchema, hsr, Schema.entries]
        exact isSome_lookupColKey_append_left his0
    simp only [substAll, replaceColEntries_substAll_schema hv.wfK hv.allSubst hsepS his, substAllExpr]
    exact .t_tableReplaceCol_static (sepSchema_substAll hv.allSubst hsepS) his'
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmV)
      (ihTbl hfΓ hv) (ihCol hfΓ hv) (ihVals hfΓ hv)
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihCol ihVals hfΓ _ _ _ σT σK σR hv
    exact .t_tableReplaceCol_slush (sepTy_substAll hv.allSubst hsepU)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmU)
      (ihTbl hfΓ hv) (ihCol hfΓ hv) (ihVals hfΓ hv)
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ s k hsepS his _ _ ihTbl ihCol hfΓ _ _ _ σT σK σR hv
    have his' : (lookupColKey (substAllSchema σT σK σR s).entries (substColKey σK k)).isSome = true := by
      rcases s with ⟨es, tl, ord⟩
      have his0 := isSome_lookupColKey_substAll σT σK σR his
      cases tl with
      | closed => exact his0
      | slush _ => exact his0
      | rvar r =>
        cases hsr : σR r
        simp only [substAllSchema, hsr, Schema.entries]
        exact isSome_lookupColKey_append_left his0
    simp only [substAll, dropColEntries_substAll_schema hv.wfK hv.allSubst hsepS his, substAllExpr]
    exact .t_tableDrop_static (sepSchema_substAll hv.allSubst hsepS) his' (ihTbl hfΓ hv) (ihCol hfΓ hv)
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU _ _ ihTbl ihCol hfΓ _ _ _ σT σK σR hv
    exact .t_tableDrop_slush (sepTy_substAll hv.allSubst hsepU)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmU)
      (ihTbl hfΓ hv) (ihCol hfΓ hv)
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ s kOld kNew hsepS his hap _ _ _ ihTbl ihOld ihNew hfΓ _ _ _ σT σK σR hv
    have his' : (lookupColKey (substAllSchema σT σK σR s).entries (substColKey σK kOld)).isSome = true := by
      rcases s with ⟨es, tl, ord⟩
      have his0 := isSome_lookupColKey_substAll σT σK σR his
      cases tl with
      | closed => exact his0
      | slush _ => exact his0
      | rvar r =>
        cases hsr : σR r
        simp only [substAllSchema, hsr, Schema.entries]
        exact isSome_lookupColKey_append_left his0
    simp only [substAll, renameColEntries_substAll_schema hv.wfK hv.allSubst hsepS his, substAllExpr]
    exact .t_tableRename_static (sepSchema_substAll hv.allSubst hsepS) his'
      (keyApartFromSchema_substAll hv.allSubst hap)
      (ihTbl hfΓ hv) (ihOld hfΓ hv) (ihNew hfΓ hv)
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihOld ihNew hfΓ _ _ _ σT σK σR hv
    exact .t_tableRename_slush (sepTy_substAll hv.allSubst hsepU)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmU)
      (ihTbl hfΓ hv) (ihOld hfΓ hv) (ihNew hfΓ hv)
  case t_tableSelect_static =>
    intro _ _ _ _ _ colsExprs s ks _ hsepS hne hpw hsel _ _ ihTbl ihCols hfΓ _ ΓK' _ σT σK σR hv
    have hne' : substAllExprList σT σK σR colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [substAllExprList]
    have hpw' : pairwiseKeyApart ΓK' (substColKeyList σK ks) = true := by
      rw [substColKeyList_eq_map]
      exact pairwiseKeyApart_map hv.allSubst.2.2.1 hpw
    exact .t_tableSelect_static (sepSchema_substAll hv.allSubst hsepS) hne' hpw'
      (selectLookupCols_substAll hv.allSubst hsepS hsel) (ihTbl hfΓ hv) (ihCols hfΓ hv)
  case t_tableSelect_slush =>
    intro _ _ _ _ _ colsExprs _ hne hsepU hnmU _ _ ihTbl ihCols hfΓ _ _ _ σT σK σR hv
    have hne' : substAllExprList σT σK σR colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [substAllExprList]
    have hc := ihCols hfΓ hv
    have hrep : (List.replicate colsExprs.length Ty.str).map (substAll σT σK σR) =
        List.replicate (substAllExprList σT σK σR colsExprs).length Ty.str := by
      rw [substAllExprList_length, List.map_replicate]; rfl
    rw [hrep] at hc
    exact .t_tableSelect_slush hne' (sepTy_substAll hv.allSubst hsepU)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmU) (ihTbl hfΓ hv) hc
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ _ σT σK σR _
    simp only [substAll, substAllExpr, substAll_closed hf σT σK σR]
    exact .t_refVal hloc hsep hf hnm
  case t_allocRef =>
    intro _ _ _ _ _ _ hsepT hfT hnmT _ ih hfΓ _ _ _ σT σK σR hv
    exact .t_allocRef (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmT) (ih hfΓ hv)
  case t_allocUninit =>
    intro _ _ _ _ _ hsepT hfT hnmT _ _ _ _ σT σK σR hv
    exact .t_allocUninit (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmT)
  case t_deref =>
    intro _ _ _ _ _ _ _ ihe hfΓ _ _ _ _ _ _ hv
    exact .t_deref (ihe hfΓ hv)
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ihr ihv hfΓ _ _ _ _ _ _ hv
    exact .t_setRef (ihr hfΓ hv) (ihv hfΓ hv)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ _ σT σK σR _
    simp only [substAll, substAllExpr, substAll_closed hf σT σK σR]
    exact .t_arrVal hloc hsep hf hnm
  case t_rawArrayLit =>
    intro _ _ _ _ elemTy elems hsepT hfT hnmT _ ihArgs hfΓ _ _ _ σT σK σR hv
    have ha := ihArgs hfΓ hv
    rw [List.map_replicate, ← substAllExprList_length σT σK σR elems] at ha
    exact .t_rawArrayLit (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmT) ha
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ hsepT hfT hnmT _ _ ihI ihC hfΓ _ _ _ σT σK σR hv
    exact .t_rawArrayOf (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmT) (ihI hfΓ hv) (ihC hfΓ hv)
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ iha ihi hfΓ _ _ _ _ _ _ hv
    exact .t_rawArrayGet (iha hfΓ hv) (ihi hfΓ hv)
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ iha ihi ihv hfΓ _ _ _ _ _ _ hv
    exact .t_rawArraySet (iha hfΓ hv) (ihi hfΓ hv) (ihv hfΓ hv)
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha hfΓ _ _ _ _ _ _ hv
    exact .t_rawArrayLen (iha hfΓ hv)
  case t_adtCtor =>
    intro _ _ _ _ _ _ tyArgs _ _ adt vdecl hadt hvar hlen hsepA hfA hnmA _ ihArgs hfΓ _ _ _ σT σK σR hv
    have ha := ihArgs hfΓ hv
    rw [instantiateVariantFields_substAll hwfAdts (List.mem_of_getElem? hadt) (List.mem_of_getElem? hvar) hlen] at ha
    simp only [substAll, substAllExpr, ← zip_substAllList]
    exact .t_adtCtor hadt hvar (by rw [substAllList_length]; exact hlen)
      (sepTyList_substAll hv.allSubst hsepA)
      (freeFromList_substAll hfA hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMethList_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmA) ha
  case t_cases_exhaustive =>
    intro _ _ _ _ _ tyArgs _ _ branches adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ hcov ihScrut ihBrs hfΓ _ _ _ σT σK σR hv
    have hs := ihScrut hfΓ hv
    simp only [substAll, ← zip_substAllList] at hs
    have hbrs := ihBrs hfΓ hfA hlen (List.mem_of_getElem? hadt) hv
    exact .t_cases_exhaustive hadt (by rw [substAllList_length]; exact hlen)
      (sepTyList_substAll hv.allSubst hsepA)
      (freeFromList_substAll hfA hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMethList_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmA)
      (sepTy_substAll hv.allSubst hsepR)
      (freeFrom_substAll hfR hv.tyFree hv.keyFree hv.rowFree)
      hs hbrs (by rw [branchesCoverAll_substAllExpr]; exact hcov)
  case t_cases_else =>
    intro _ _ _ _ _ tyArgs _ _ _ _ adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ _ ihScrut ihBrs ihElse hfΓ _ _ _ σT σK σR hv
    have hs := ihScrut hfΓ hv
    simp only [substAll, ← zip_substAllList] at hs
    have hbrs := ihBrs hfΓ hfA hlen (List.mem_of_getElem? hadt) hv
    exact .t_cases_else hadt (by rw [substAllList_length]; exact hlen)
      (sepTyList_substAll hv.allSubst hsepA)
      (freeFromList_substAll hfA hv.tyFree hv.keyFree hv.rowFree)
      (noSurfaceMethList_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnmA)
      (sepTy_substAll hv.allSubst hsepR)
      (freeFrom_substAll hfR hv.tyFree hv.keyFree hv.rowFree)
      hs hbrs (ihElse hfΓ hv)
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ihe hfΓ _ _ _ _ _ _ hv
    exact .t_isAdt hlt (ihe hfΓ hv)
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ hadt hlt _ ihe hfΓ _ _ _ _ _ _ hv
    exact .t_isVariant hadt hlt (ihe hfΓ hv)
  case t_asTag =>
    intro _ _ _ _ tag _ _ hvalid _ _ ihs ihe hfΓ _ _ _ σT σK σR hv
    have htag : substAll σT σK σR tag.toTy = tag.toTy := by cases tag <;> rfl
    rw [htag]
    have ie := ihe hfΓ hv
    rw [htag] at ie
    exact .t_asTag hvalid (ihs hfΓ hv) ie
  case t_app =>
    intro _ _ _ _ _ _ paramTys _ _ _ ihFn ihArgs hfΓ _ _ _ σT σK σR hv
    have ha := ihArgs hfΓ hv
    rw [← substAllList_eq_map σT σK σR paramTys] at ha
    exact .t_app (ihFn hfΓ hv) ha
  case t_primApp =>
    intro _ _ _ _ p _ paramTys retTy hns hδ _ ihArgs hfΓ _ _ _ σT σK σR hv
    have hp := δ_ty_closed p
    have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
    have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
    have ha := ihArgs hfΓ hv
    have hmapP : paramTys.map (substAll σT σK σR) = paramTys := by
      calc paramTys.map (substAll σT σK σR)
        _ = paramTys.map id := List.map_congr_left (fun t ht => substAll_closed (hp.1 t (hp1 ▸ ht)) σT σK σR)
        _ = paramTys := List.map_id _
    rw [hmapP] at ha
    rw [substAll_closed (hp2 ▸ hp.2.1) σT σK σR]
    exact .t_primApp hns hδ ha
  case t_structEq2 =>
    intro _ _ _ _ _ isNow _ _ t1 t2 heq2 hnoh hnm1 hnm2 _ _ ih1 ih2 hfΓ _ _ _ σT σK σR hv
    have hnoh' : (noEqualsHook Δ isNow (substAll σT σK σR t1) || noEqualsHook Δ isNow (substAll σT σK σR t2)) = true := by
      simp only [Bool.or_eq_true] at hnoh ⊢
      exact hnoh.imp (noEqualsHook_substAll σT σK σR) (noEqualsHook_substAll σT σK σR)
    exact .t_structEq2 heq2 hnoh'
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm1)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm2)
      (ih1 hfΓ hv) (ih2 hfΓ hv)
  case t_structWithin3 =>
    intro _ _ _ _ _ isNow _ _ _ t1 t2 heq3 hnoh hnm1 hnm2 _ _ _ ihTol ih1 ih2 hfΓ _ _ _ σT σK σR hv
    have hnoh' : (noEqualsHook Δ isNow (substAll σT σK σR t1) || noEqualsHook Δ isNow (substAll σT σK σR t2)) = true := by
      simp only [Bool.or_eq_true] at hnoh ⊢
      exact hnoh.imp (noEqualsHook_substAll σT σK σR) (noEqualsHook_substAll σT σK σR)
    exact .t_structWithin3 heq3 hnoh'
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm1)
      (noSurfaceMeth_substAll σK σR (fun i => (hv.allSubst.2.1 i).2) hnm2)
      (ihTol hfΓ hv) (ih1 hfΓ hv) (ih2 hfΓ hv)
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ hstep _ ihArgs hfΓ _ _ _ _ _ _ hv
    exact .t_eqStep hstep (ihArgs hfΓ hv)
  case t_let =>
    intro _ _ _ _ _ _ _ _ hsepT hfT _ _ ihVal ihBody hfΓ _ _ _ _ _ _ hv
    exact .t_let (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (ihVal hfΓ hv) (ihBody (by simp [freeFromList, hfT, hfΓ]) hv)
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihc iht ihe hfΓ _ _ _ _ _ _ hv
    exact .t_if (ihc hfΓ hv) (iht hfΓ hv) (ihe hfΓ hv)
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 hfΓ _ _ _ _ _ _ hv
    exact .t_seq (ih1 hfΓ hv) (ih2 hfΓ hv)
  case t_sub =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih hfΓ _ _ _ σT σK σR hv
    exact .t_sub (ih hfΓ hv) (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (contextualSub_substAll hsub σT σK σR hv.allSubst)
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ihb ihh hfΓ _ _ _ _ _ _ hv
    exact .t_tryCatch (ihb hfΓ hv) (ihh hfΓ hv)
  case t_raise =>
    intro _ _ _ _ _ _ ih hfΓ _ _ _ _ _ _ hv
    exact .t_raise (ih hfΓ hv)
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ hsepT hfT _ _ hri ihVal ihCond hfΓ _ _ _ σT σK σR hv
    exact .t_refineCast (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (ihVal hfΓ hv) (ihCond (by simp only [freeFrom, Bool.and_eq_true] at hfT; simp [freeFromList, hfT.2, hfΓ]) hv)
      (RefineSubstInv.cast_substAll σT σK σR hri)
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ _ hri ihVal ihCond hfΓ _ _ _ σT σK σR hv
    exact .t_refineCheck (isVal_substAllExpr σT σK σR hv0) (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree) (ihVal hfΓ hv) (ihCond hfΓ hv)
      (RefineSubstInv.check_substAll σT σK σR hri)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ hri ihVal hfΓ _ _ _ σT σK σR hv
    exact .t_refine_val (isVal_substAllExpr σT σK σR hv0) (sepTy_substAll hv.allSubst hsepT)
      (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree) (ihVal hfΓ hv)
      (RefineSubstInv.val_substAll σT σK σR hri)
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih hfΓ _ _ _ σT σK σR hv
    exact .t_subsumption (ih hfΓ hv) (freeFrom_substAll hfT hv.tyFree hv.keyFree hv.rowFree)
      (contextualSub_substAll hsub σT σK σR hv.allSubst)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes hfΓ _ _ _ _ _ _ hv
    exact .cons (ihe hfΓ hv) (ihes hfΓ hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs hfΓ _ _ _ _ _ _ hv
    exact .cons (ihe hfΓ hv) (ihfs hfΓ hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ colTys _ _ ihr ihrs hfΓ _ _ _ σT σK σR hv
    have hr := ihr hfΓ hv
    rw [← substAllList_eq_map σT σK σR colTys] at hr
    exact .cons hr (ihrs hfΓ hv)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihks hfΓ _ _ _ _ _ _ hv
    exact .cons (ihe hfΓ hv) (ihks hfΓ hv)
  case nil => intros; exact .nil
  case cons =>
    intro tvars0 ΓK0 ΓR0 Γ_rec pbs ps rt _ b _ hpb hb _ ihb ihbs hfRec hfSig tvars' ΓK' ΓR' σT σK σR hv
    simp only [sigRecTys, List.map_cons, freeFromList, Bool.and_eq_true] at hfSig
    have henter_ff : ∀ {bs : List PolyBinder} {nt : Nat} {gk gr : List (List ColKey)} {g : List Ty},
        freeFromList nt gk.length gr.length g = true →
        freeFrom nt gk.length gr.length (wrapPolyBinders bs (.arrow ps rt)) = true →
        let (nt1, gk1, gr1, g1) := enterPolyBinders nt gk gr g bs
        freeFromList nt1 gk1.length gr1.length g1 = true ∧
        freeFromList nt1 gk1.length gr1.length ps = true := by
      intro bs
      induction bs with
      | nil =>
        intro nt gk gr g hfg hfw
        simp [wrapPolyBinders, freeFrom] at hfw
        exact ⟨hfg, hfw.1⟩
      | cons b rest ih =>
        intro nt gk gr g hfg hfw
        cases b with
        | ty =>
          simp [wrapPolyBinders, freeFrom] at hfw
          exact ih (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfg) hfw
        | key av =>
          simp [wrapPolyBinders, freeFrom] at hfw
          have hfg' : freeFromList nt ((shiftKeyList 1 av :: gk.map (shiftKeyList 1)).length)
              ((gk.map (shiftKeyList 1)).length - (gk.map (shiftKeyList 1)).length + (gr.map (shiftKeyList 1)).length)
              (g.map (shiftAll 0 1 0)) = true := by
            simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfg
          simp only [Nat.sub_self, Nat.zero_add] at hfg'
          have hfw' : freeFrom nt ((shiftKeyList 1 av :: gk.map (shiftKeyList 1)).length)
              ((gr.map (shiftKeyList 1)).length) (wrapPolyBinders rest (.arrow ps rt)) = true := by
            simpa using hfw.2
          exact ih hfg' hfw'
        | row av =>
          simp [wrapPolyBinders, freeFrom] at hfw
          have hfg' : freeFromList nt gk.length ((av :: gr).length) (g.map (shiftAll 0 0 1)) = true := by
            simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfg
          have hfw' : freeFrom nt gk.length ((av :: gr).length) (wrapPolyBinders rest (.arrow ps rt)) = true := by
            simpa using hfw.2
          exact ih hfg' hfw'
    have hff := henter_ff hfRec hfSig.1
    have henter := enterPolyBinders_substAll pbs Γ_rec hv
    rcases h1 : enterPolyBinders tvars0 ΓK0 ΓR0 Γ_rec pbs with ⟨tvars1, ΓK1, ΓR1, Γ_rec1⟩
    rcases h2 : enterPolyBinders tvars' ΓK' ΓR' (Γ_rec.map (substAll σT σK σR)) (substPolyBinders σK pbs) with
      ⟨tvars1', ΓK1', ΓR1', Γ_rec1'⟩
    rcases h3 : liftAllSubstBinders σT σK σR pbs with ⟨σT1, σK1, σR1⟩
    rw [h1] at hb ihb hff
    rw [h1, h2, h3] at henter
    have hb' := ihb (freeFromList_append hff.2 hff.1) henter.1
    rw [List.map_append, ← substAllList_eq_map, ← henter.2] at hb'
    refine .cons (checkPolyBindersWf_subst hv.keyFree hpb) ?_ (ihbs hfRec hfSig.2 hv)
    simp only [h3, h2]
    exact hb'
  case nil => intros; exact .nil
  case cons =>
    intro tvars0 ΓK0 ΓR0 _ adt tyArgs _ _ _ _ vdecl hvar _ _ ihb ihr hfΓ hfA hlen hadtMem _ _ _ σT σK σR hv
    have hfInst : freeFromList tvars0 ΓK0.length ΓR0.length (instantiateVariantFields vdecl tyArgs) = true :=
      freeFromList_substTyList_any hfA (fun p hp =>
        hlen ▸ wfTy_to_freeFrom (wfAdts_variant_field_props hwfAdts hadtMem (List.mem_of_getElem? hvar) hp).1)
    have hb := ihb (freeFromList_append hfInst hfΓ) hv
    rw [List.map_append, instantiateVariantFields_substAll hwfAdts hadtMem (List.mem_of_getElem? hvar) hlen] at hb
    exact .cons hvar hb (ihr hfΓ hfA hlen hadtMem hv)
  exact ht

theorem fullSubstValid_ty0 {a : Ty}
    (hsep : SepTy [] [] a = true)
    (hf : freeFrom 0 0 0 a = true)
    (hnm : noSurfaceMeth a = true) :
    FullSubstValid 1 0 [] [] [] [] (substTyEnv0 a) ColKey.kvar idRowSubst := by
  refine ⟨rfl, allSubstValid_substTy0 rfl hsep hnm, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; exact hf
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro _ h; exact absurd h (Nat.not_lt_zero _)

theorem fullSubstValid_key0 {av : List ColKey} {k0 : ColKey}
    (hwk : WfColKey 0 k0 = true)
    (hap : av.all (KeyApart [] k0) = true) :
    FullSubstValid 0 0 [shiftKeyList 1 av] [] [] [] Ty.tvar (substKeyEnv0 k0) idRowSubst := by
  refine ⟨wfKeyCtx_enterKey (ΓK := []) av rfl, allSubstValid_substKey0 rfl hap, ?_, ?_, ?_⟩
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [wfColKey_eq_freeColKey] at hwk
    exact hwk
  · intro _ h; exact absurd h (Nat.not_lt_zero _)

theorem fullSubstValid_row0 {av : List ColKey} {s0 : Schema}
    (hsep : SepSchema [] [] s0 = true)
    (hf : freeFromSchema 0 0 0 s0 = true)
    (hap : av.all (fun ak => KeyApartFromSchema [] [] ak s0) = true) :
    FullSubstValid 0 0 [] [av] [] [] Ty.tvar ColKey.kvar (substRowEnv0 s0) := by
  refine ⟨rfl, allSubstValid_substRow0 rfl hsep hap, ?_, ?_, ?_⟩
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro _ h; exact absurd h (Nat.not_lt_zero _)
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rcases s0 with ⟨es, tl, ord⟩
    exact hf

theorem typing_substTy0 {Δ : Adts} {D : Defs} {ST : StoreTy} {body : Expr} {bodyTy argTy : Ty}
    (hwfAdts : WfAdts Δ)
    (hbody : HasType Δ D ST 1 [] [] [] body bodyTy)
    (hsepArg : SepTy [] [] argTy = true)
    (hfArg : freeFrom 0 0 0 argTy = true)
    (hnmArg : noSurfaceMeth argTy = true) :
    HasType Δ D ST 0 [] [] [] (substTyExpr0 argTy body) (substTy0 argTy bodyTy) :=
  typing_substAll hwfAdts hbody rfl (fullSubstValid_ty0 hsepArg hfArg hnmArg)

theorem typing_substKey0 {Δ : Adts} {D : Defs} {ST : StoreTy} {avoid : List ColKey} {body : Expr} {bodyTy : Ty} {k : ColKey}
    (hwfAdts : WfAdts Δ)
    (hbody : HasType Δ D ST 0 [shiftKeyList 1 avoid] [] [] body bodyTy)
    (hwk : WfColKey 0 k = true)
    (hap : avoid.all (KeyApart [] k) = true) :
    HasType Δ D ST 0 [] [] [] (substKeyExpr0 k body) (substKey0 k bodyTy) :=
  typing_substAll hwfAdts hbody rfl (fullSubstValid_key0 hwk hap)

theorem typing_substRow0 {Δ : Adts} {D : Defs} {ST : StoreTy} {avoid : List ColKey} {body : Expr} {bodyTy : Ty} {sch : Schema}
    (hwfAdts : WfAdts Δ)
    (hbody : HasType Δ D ST 0 [] [avoid] [] body bodyTy)
    (hsepSch : SepSchema [] [] sch = true)
    (hfSch : freeFromSchema 0 0 0 sch = true)
    (hap : avoid.all (fun ak => KeyApartFromSchema [] [] ak sch) = true) :
    HasType Δ D ST 0 [] [] [] (substRowExpr0 sch body) (substRow0 sch bodyTy) :=
  typing_substAll hwfAdts hbody rfl (fullSubstValid_row0 hsepSch hfSch hap)

private theorem enterPolyBinders_freeFrom_ps {ps : List Ty} {rt : Ty} :
    ∀ {bs : List PolyBinder} {nt : Nat} {gk gr : List (List ColKey)} {g : List Ty},
      freeFromList nt gk.length gr.length g = true →
      freeFrom nt gk.length gr.length (wrapPolyBinders bs (.arrow ps rt)) = true →
      let (nt1, gk1, gr1, g1) := enterPolyBinders nt gk gr g bs
      freeFromList nt1 gk1.length gr1.length g1 = true ∧
      freeFromList nt1 gk1.length gr1.length ps = true
  | [], _, _, _, _, hfg, hfw => by
    simp [wrapPolyBinders, freeFrom] at hfw
    exact ⟨hfg, hfw.1⟩
  | .ty :: rest, _, _, _, _, hfg, hfw => by
    simp [wrapPolyBinders, freeFrom] at hfw
    exact enterPolyBinders_freeFrom_ps
      (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfg) hfw
  | .key av :: rest, nt, gk, gr, g, hfg, hfw => by
    simp [wrapPolyBinders, freeFrom] at hfw
    have hfg' : freeFromList nt ((shiftKeyList 1 av :: gk.map (shiftKeyList 1)).length)
        ((gr.map (shiftKeyList 1)).length) (g.map (shiftAll 0 1 0)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfg
    have hfw' : freeFrom nt ((shiftKeyList 1 av :: gk.map (shiftKeyList 1)).length)
        ((gr.map (shiftKeyList 1)).length) (wrapPolyBinders rest (.arrow ps rt)) = true := by
      simpa using hfw.2
    exact enterPolyBinders_freeFrom_ps hfg' hfw'
  | .row av :: rest, nt, gk, gr, g, hfg, hfw => by
    simp [wrapPolyBinders, freeFrom] at hfw
    have hfg' : freeFromList nt gk.length ((av :: gr).length) (g.map (shiftAll 0 0 1)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfg
    have hfw' : freeFrom nt gk.length ((av :: gr).length)
        (wrapPolyBinders rest (.arrow ps rt)) = true := by
      simpa using hfw.2
    exact enterPolyBinders_freeFrom_ps hfg' hfw'

private theorem substPolyBinders_length :
    ∀ (σK : Nat → ColKey) (pbs : List PolyBinder), (substPolyBinders σK pbs).length = pbs.length
  | _, [] => rfl
  | σK, .ty :: bs => congrArg (· + 1) (substPolyBinders_length σK bs)
  | σK, .key _ :: bs => congrArg (· + 1) (substPolyBinders_length (liftKeySubstAll 1 σK) bs)
  | σK, .row _ :: bs => congrArg (· + 1) (substPolyBinders_length σK bs)

theorem applyPolyArgsExpr_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {R : List Ty}
    (hwfAdts : WfAdts Δ)
    (hfR : freeFromList 0 0 0 R = true) :
    ∀ {pArgs : List PolyArg} {pbs : List PolyBinder} {ps : List Ty} {rt resTy : Ty} {fbody : Expr},
      pArgs.length = pbs.length →
      checkPolyBindersWf 0 pbs = true →
      freeFrom 0 0 0 (wrapPolyBinders pbs (.arrow ps rt)) = true →
      applyPolyArgsRel 0 [] [] pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy →
      (let (tvars1, ΓK1, ΓR1, R1) := enterPolyBinders 0 [] [] R pbs
       HasType Δ D ST tvars1 ΓK1 ΓR1 (ps ++ R1) fbody rt) →
      ∃ ps' rt',
        resTy = .arrow ps' rt' ∧
        HasType Δ D ST 0 [] [] (ps' ++ R) (applyPolyArgsExpr pbs pArgs fbody) rt'
  | [], [], ps, rt, _, fbody, _, _, _, happ, hfbody => by
    simp [wrapPolyBinders, applyPolyArgsRel, enterPolyBinders, applyPolyArgsExpr] at happ hfbody ⊢
    subst happ
    exact ⟨ps, rt, rfl, hfbody⟩
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | arg :: args, pb :: bs, ps, rt, resTy, fbody, hlen, hpb, hfWrap, happ, hfbody => by
    have hlen' : args.length = bs.length := Nat.succ.inj hlen
    cases pb with
    | ty =>
      cases arg with
      | key _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | row _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | ty a0 =>
        simp only [wrapPolyBinders, applyPolyArgsRel] at happ
        split at happ
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have hv0 := fullSubstValid_ty0 hc.1.1 hc.1.2 hc.2
          have hmapR : (R.map (shiftAll 1 0 0)).map (substAll (substTyEnv0 a0) ColKey.kvar idRowSubst) = R := by
            simp only [List.map_map]
            exact (List.map_congr_left (fun t _ => substTy0_shiftAll1 a0 t)).trans (List.map_id R)
          have hfR_sh : freeFromList 1 0 0 (R.map (shiftAll 1 0 0)) = true := by
            simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfR
          have hfWrap_sh : freeFrom 1 0 0 (wrapPolyBinders bs (.arrow ps rt)) = true := by
            simpa [wrapPolyBinders, freeFrom] using hfWrap
          have hff := enterPolyBinders_freeFrom_ps (ps := ps) (rt := rt) (gk := []) (gr := []) hfR_sh hfWrap_sh
          have henter := enterPolyBinders_substAll bs (R.map (shiftAll 1 0 0)) hv0
          rw [hmapR] at henter
          rcases h1 : enterPolyBinders 1 [] [] (R.map (shiftAll 1 0 0)) bs with ⟨tv1, gk1, gr1, r1⟩
          rcases h2 : enterPolyBinders 0 [] [] R (substPolyBinders ColKey.kvar bs) with ⟨tv1', gk1', gr1', r1'⟩
          rcases h3 : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT1, σK1, σR1⟩
          simp only [enterPolyBinders] at hfbody
          rw [h1] at hfbody hff
          rw [h1, h2, h3] at henter
          have hstep := typing_substAll hwfAdts hfbody (freeFromList_append hff.2 hff.1) henter.1
          rw [List.map_append, ← henter.2] at hstep
          have hw := substAll_wrapPolyBinders bs (substTyEnv0 a0) ColKey.kvar idRowSubst (.arrow ps rt)
          rw [h3] at hw
          simp only [substAll, substAllList_eq_map] at hw
          change applyPolyArgsRel 0 [] [] args (substAll (substTyEnv0 a0) ColKey.kvar idRowSubst (wrapPolyBinders bs (.arrow ps rt))) = some resTy at happ
          rw [hw] at happ
          have hfWrap_next : freeFrom 0 0 0 (wrapPolyBinders (substPolyBinders ColKey.kvar bs)
              (.arrow (ps.map (substAll σT1 σK1 σR1)) (substAll σT1 σK1 σR1 rt))) = true := by
            rw [← hw]
            exact freeFrom_substAll hfWrap_sh hv0.tyFree hv0.keyFree hv0.rowFree
          have hpb_next : checkPolyBindersWf 0 (substPolyBinders ColKey.kvar bs) = true :=
            checkPolyBindersWf_subst hv0.keyFree hpb
          simp only [applyPolyArgsExpr, h3]
          exact applyPolyArgsExpr_typed hwfAdts hfR (hlen'.trans (substPolyBinders_length _ bs).symm)
            hpb_next hfWrap_next happ (by rw [h2]; exact hstep)
        · cases happ
    | key av0 =>
      cases arg with
      | ty _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | row _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | key k0 =>
        simp only [wrapPolyBinders, applyPolyArgsRel] at happ
        split at happ
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
          have hv0 := fullSubstValid_key0 hc.1 hc.2
          have hmapR : (R.map (shiftAll 0 1 0)).map (substAll Ty.tvar (substKeyEnv0 k0) idRowSubst) = R := by
            simp only [List.map_map]
            exact (List.map_congr_left (fun t _ => substKey0_shiftAll1 k0 t)).trans (List.map_id R)
          have hfR_sh : freeFromList 0 ([shiftKeyList 1 av0].length) 0 (R.map (shiftAll 0 1 0)) = true := by
            simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfR
          have hfWrap_sh : freeFrom 0 ([shiftKeyList 1 av0].length) 0 (wrapPolyBinders bs (.arrow ps rt)) = true := by
            simp [wrapPolyBinders, freeFrom] at hfWrap; exact hfWrap.2
          have hff := enterPolyBinders_freeFrom_ps (ps := ps) (rt := rt) (gk := [shiftKeyList 1 av0]) (gr := []) hfR_sh hfWrap_sh
          have henter := enterPolyBinders_substAll bs (R.map (shiftAll 0 1 0)) hv0
          rw [hmapR] at henter
          rcases h1 : enterPolyBinders 0 [shiftKeyList 1 av0] [] (R.map (shiftAll 0 1 0)) bs with ⟨tv1, gk1, gr1, r1⟩
          rcases h2 : enterPolyBinders 0 [] [] R (substPolyBinders (substKeyEnv0 k0) bs) with ⟨tv1', gk1', gr1', r1'⟩
          rcases h3 : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT1, σK1, σR1⟩
          simp only [enterPolyBinders, List.map_nil] at hfbody
          rw [h1] at hfbody hff
          rw [h1, h2, h3] at henter
          have hstep := typing_substAll hwfAdts hfbody (freeFromList_append hff.2 hff.1) henter.1
          rw [List.map_append, ← henter.2] at hstep
          have hw := substAll_wrapPolyBinders bs Ty.tvar (substKeyEnv0 k0) idRowSubst (.arrow ps rt)
          rw [h3] at hw
          simp only [substAll, substAllList_eq_map] at hw
          change applyPolyArgsRel 0 [] [] args (substAll Ty.tvar (substKeyEnv0 k0) idRowSubst (wrapPolyBinders bs (.arrow ps rt))) = some resTy at happ
          rw [hw] at happ
          have hfWrap_next : freeFrom 0 0 0 (wrapPolyBinders (substPolyBinders (substKeyEnv0 k0) bs)
              (.arrow (ps.map (substAll σT1 σK1 σR1)) (substAll σT1 σK1 σR1 rt))) = true := by
            rw [← hw]
            exact freeFrom_substAll hfWrap_sh hv0.tyFree hv0.keyFree hv0.rowFree
          have hpb_next : checkPolyBindersWf 0 (substPolyBinders (substKeyEnv0 k0) bs) = true :=
            checkPolyBindersWf_subst hv0.keyFree hpb.2
          simp only [applyPolyArgsExpr, h3]
          exact applyPolyArgsExpr_typed hwfAdts hfR (hlen'.trans (substPolyBinders_length _ bs).symm)
            hpb_next hfWrap_next happ (by rw [h2]; exact hstep)
        · cases happ
    | row av0 =>
      cases arg with
      | ty _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | key _ => simp [wrapPolyBinders, applyPolyArgsRel] at happ
      | row s0 =>
        simp only [wrapPolyBinders, applyPolyArgsRel] at happ
        split at happ
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
          have hv0 := fullSubstValid_row0 hc.1.1.1 hc.1.1.2 hc.2
          have hmapR : (R.map (shiftAll 0 0 1)).map (substAll Ty.tvar ColKey.kvar (substRowEnv0 s0)) = R := by
            simp only [List.map_map]
            exact (List.map_congr_left (fun t _ => substRow0_shiftAll1 s0 t)).trans (List.map_id R)
          have hfR_sh : freeFromList 0 0 ([av0].length) (R.map (shiftAll 0 0 1)) = true := by
            simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfR
          have hfWrap_sh : freeFrom 0 0 ([av0].length) (wrapPolyBinders bs (.arrow ps rt)) = true := by
            simp [wrapPolyBinders, freeFrom] at hfWrap; exact hfWrap.2
          have hff := enterPolyBinders_freeFrom_ps (ps := ps) (rt := rt) (gk := []) (gr := [av0]) hfR_sh hfWrap_sh
          have henter := enterPolyBinders_substAll bs (R.map (shiftAll 0 0 1)) hv0
          rw [hmapR] at henter
          rcases h1 : enterPolyBinders 0 [] [av0] (R.map (shiftAll 0 0 1)) bs with ⟨tv1, gk1, gr1, r1⟩
          rcases h2 : enterPolyBinders 0 [] [] R (substPolyBinders ColKey.kvar bs) with ⟨tv1', gk1', gr1', r1'⟩
          rcases h3 : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT1, σK1, σR1⟩
          simp only [enterPolyBinders] at hfbody
          rw [h1] at hfbody hff
          rw [h1, h2, h3] at henter
          have hstep := typing_substAll hwfAdts hfbody (freeFromList_append hff.2 hff.1) henter.1
          rw [List.map_append, ← henter.2] at hstep
          have hw := substAll_wrapPolyBinders bs Ty.tvar ColKey.kvar (substRowEnv0 s0) (.arrow ps rt)
          rw [h3] at hw
          simp only [substAll, substAllList_eq_map] at hw
          change applyPolyArgsRel 0 [] [] args (substAll Ty.tvar ColKey.kvar (substRowEnv0 s0) (wrapPolyBinders bs (.arrow ps rt))) = some resTy at happ
          rw [hw] at happ
          have hfWrap_next : freeFrom 0 0 0 (wrapPolyBinders (substPolyBinders ColKey.kvar bs)
              (.arrow (ps.map (substAll σT1 σK1 σR1)) (substAll σT1 σK1 σR1 rt))) = true := by
            rw [← hw]
            exact freeFrom_substAll hfWrap_sh hv0.tyFree hv0.keyFree hv0.rowFree
          have hpb_next : checkPolyBindersWf 0 (substPolyBinders ColKey.kvar bs) = true :=
            checkPolyBindersWf_subst hv0.keyFree hpb.2
          simp only [applyPolyArgsExpr, h3]
          exact applyPolyArgsExpr_typed hwfAdts hfR (hlen'.trans (substPolyBinders_length _ bs).symm)
            hpb_next hfWrap_next happ (by rw [h2]; exact hstep)
        · cases happ

def RenValid (Γ Γ' : List Ty) (ρ : Nat → Nat) : Prop :=
  ∀ i t, Γ[i]? = some t → Γ'[ρ i]? = some t

theorem renValid_liftRen {Γ Γ' : List Ty} {ρ : Nat → Nat} (P : List Ty)
    (hρ : RenValid Γ Γ' ρ) :
    RenValid (P ++ Γ) (P ++ Γ') (liftRen P.length ρ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftRen
  split at hi
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left hlt]
    exact hi
  · rename_i hge
    simp [hge]
    have hle2 : P.length ≤ P.length + ρ (i - P.length) := Nat.le_add_right _ _
    rw [List.getElem?_append_right hle2]
    have hsub : P.length + ρ (i - P.length) - P.length = ρ (i - P.length) := Nat.add_sub_cancel_left _ _
    rw [hsub]
    exact hρ (i - P.length) t hi

theorem renValid_map {Γ Γ' : List Ty} {ρ : Nat → Nat} (f : Ty → Ty) (hρ : RenValid Γ Γ' ρ) :
    RenValid (Γ.map f) (Γ'.map f) ρ := by
  intro i t hi
  simp only [List.getElem?_map] at hi ⊢
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u => simp [hg] at hi; subst hi; rw [hρ i u hg]; rfl

theorem renameBodies_length (Δ : Adts) (nRec : Nat) (ρ : Nat → Nat) :
    ∀ (ss : List RecSig) (bs : List Expr), (renameBodies Δ ss nRec ρ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (renameBodies_length Δ nRec ρ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (renameBodies_length Δ nRec ρ ss bs)

theorem substBodies_length (Δ : Adts) (nRec : Nat) (σ : Nat → Expr) :
    ∀ (ss : List RecSig) (bs : List Expr), (substBodies Δ ss nRec σ bs).length = bs.length
  | _, [] => rfl
  | [], _ :: bs => congrArg (· + 1) (substBodies_length Δ nRec σ [] bs)
  | _ :: ss, _ :: bs => congrArg (· + 1) (substBodies_length Δ nRec σ ss bs)

theorem renameExprs_length (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es : List Expr), (renameExprs Δ ρ es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (renameExprs_length Δ ρ es)

theorem substExprs_length (Δ : Adts) (σ : Nat → Expr) :
    ∀ (es : List Expr), (substExprs Δ σ es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (substExprs_length Δ σ es)

theorem sigRecTys_length (sig : List RecSig) : (sigRecTys sig).length = sig.length := by
  simp [sigRecTys]

theorem isPolySafe_rename (Δ : Adts) : ∀ (ρ : Nat → Nat) (e : Expr), isPolySafe (rename Δ ρ e) = isPolySafe e
  | _, .lit _ | _, .lam _ _ | _, .recLam _ _ _ _ | _, .methVal _ _ => rfl
  | ρ, .tyLam e => isPolySafe_rename Δ ρ e
  | ρ, .keyLam _ e => isPolySafe_rename Δ ρ e
  | ρ, .rowLam _ e => isPolySafe_rename Δ ρ e
  | ρ, .fold _ e => isPolySafe_rename Δ ρ e
  | ρ, .sub e _ => isPolySafe_rename Δ ρ e
  | _, .adtCtor _ _ _ _ [] => rfl
  | _, .adtCtor _ _ _ _ (_ :: _) => rfl
  | _, .bvar _ | _, .gvar _ | _, .letrec _ _ _
  | _, .tyApp _ _ | _, .keyApp _ _ | _, .rowApp _ _ | _, .unfold _
  | _, .tuple _ _ | _, .tupleGet _ _ | _, .record _ _ | _, .recExtend _ _ | _, .instFields _ _ | _, .getField _ _ | _, .getFieldDirect _ _
  | _, .rowLit _ _ | _, .rowLit1 _ _ | _, .rowGet _ _
  | _, .rowHas _ _ | _, .rowColCount _ | _, .rowColNameN _ _
  | _, .tableLit _ _ _ _ | _, .tableEmpty1 _ _ | _, .tableEmptyFromRow _
  | _, .tableLen _ | _, .tableColCount _ | _, .tableColNameN _ _
  | _, .tableRowN _ _ | _, .tableCell _ _ _ | _, .tableCellIndex _ _ _
  | _, .tableRow _ _ | _, .tableEmpty _ | _, .tableAddRow _ _
  | _, .tableStack _ _ | _, .tableHConcat _ _ | _, .tableReplaceCol _ _ _
  | _, .tableDrop _ _ | _, .tableRename _ _ _ | _, .tableSelect _ _
  | _, .refVal _ | _, .allocRef _ _ | _, .allocUninit _ | _, .deref _ | _, .setRef _ _
  | _, .arrVal _ | _, .rawArrayLit _ _ | _, .rawArrayOf _ _ _ | _, .rawArrayGet _ _
  | _, .rawArraySet _ _ _ | _, .rawArrayLen _
  | _, .cases_ _ _ _ _ _ _ | _, .isAdt _ _ | _, .isVariant _ _ _ | _, .asTag _ _ _
  | _, .app _ _ | _, .primApp _ _ | _, .eqStep _ _ _ _ | _, .let_ _ _ _ | _, .if_ _ _ _ | _, .seq _ _ | _, .tryCatch _ _ | _, .raise _
  | _, .refineCast _ _ _ _ | _, .refineCheck _ _ _ _ => rfl

theorem isPolySafe_subst (Δ : Adts) :
    ∀ (σ : Nat → Expr) {e : Expr}, isPolySafe e = true → isPolySafe (subst Δ σ e) = true
  | _, .lit _, _ | _, .lam _ _, _ | _, .recLam _ _ _ _, _ | _, .methVal _ _, _ => rfl
  | σ, .tyLam e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ (shiftAllSubstEnv 1 0 0 σ) (e := e) h
  | σ, .keyLam _ e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ (shiftAllSubstEnv 0 1 0 σ) (e := e) h
  | σ, .rowLam _ e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ (shiftAllSubstEnv 0 0 1 σ) (e := e) h
  | σ, .fold _ e, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ σ (e := e) h
  | σ, .sub e _, h => by simp [isPolySafe] at h; exact isPolySafe_subst Δ σ (e := e) h
  | _, .adtCtor _ _ _ _ [], _ => rfl
  | _, .adtCtor _ _ _ _ (_ :: _), h => by simp [isPolySafe] at h
  | _, .bvar _, h | _, .gvar _, h | _, .letrec _ _ _, h
  | _, .tyApp _ _, h | _, .keyApp _ _, h | _, .rowApp _ _, h | _, .unfold _, h
  | _, .tuple _ _, h | _, .tupleGet _ _, h | _, .record _ _, h | _, .recExtend _ _, h | _, .instFields _ _, h | _, .getField _ _, h | _, .getFieldDirect _ _, h
  | _, .rowLit _ _, h | _, .rowLit1 _ _, h | _, .rowGet _ _, h
  | _, .rowHas _ _, h | _, .rowColCount _, h | _, .rowColNameN _ _, h
  | _, .tableLit _ _ _ _, h | _, .tableEmpty1 _ _, h | _, .tableEmptyFromRow _, h
  | _, .tableLen _, h | _, .tableColCount _, h | _, .tableColNameN _ _, h
  | _, .tableRowN _ _, h | _, .tableCell _ _ _, h | _, .tableCellIndex _ _ _, h
  | _, .tableRow _ _, h | _, .tableEmpty _, h | _, .tableAddRow _ _, h
  | _, .tableStack _ _, h | _, .tableHConcat _ _, h | _, .tableReplaceCol _ _ _, h
  | _, .tableDrop _ _, h | _, .tableRename _ _ _, h | _, .tableSelect _ _, h
  | _, .refVal _, h | _, .allocRef _ _, h | _, .allocUninit _, h | _, .deref _, h | _, .setRef _ _, h
  | _, .arrVal _, h | _, .rawArrayLit _ _, h | _, .rawArrayOf _ _ _, h | _, .rawArrayGet _ _, h
  | _, .rawArraySet _ _ _ , h | _, .rawArrayLen _, h
  | _, .cases_ _ _ _ _ _ _, h | _, .isAdt _ _, h | _, .isVariant _ _ _, h | _, .asTag _ _ _, h
  | _, .app _ _, h | _, .primApp _ _, h | _, .eqStep _ _ _ _, h | _, .let_ _ _ _, h | _, .if_ _ _ _, h | _, .seq _ _, h | _, .tryCatch _ _, h | _, .raise _, h
  | _, .refineCast _ _ _ _, h | _, .refineCheck _ _ _ _, h => by
    simp [isPolySafe] at h

theorem renameFields_fst (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)), (renameFields Δ ρ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameFields_fst Δ ρ fs)

theorem substFields_fst (Δ : Adts) (σ : Nat → Expr) :
    ∀ (fs : List (PString × Expr)), (substFields Δ σ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substFields_fst Δ σ fs)

theorem branchesCoverAll_rename (Δ : Adts) (adtId numVars : Nat) (ρ : Nat → Nat)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (renameBranches Δ adtId ρ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (renameBranches Δ adtId ρ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [renameBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

theorem branchesCoverAll_subst (Δ : Adts) (adtId numVars : Nat) (σ : Nat → Expr)
    (branches : List (Nat × Expr)) :
    branchesCoverAll numVars (substBranches Δ adtId σ branches) = branchesCoverAll numVars branches := by
  have hfst : ∀ (bs : List (Nat × Expr)) (v : Nat),
      (substBranches Δ adtId σ bs).any (fun b => b.1 == v) = bs.any (fun b => b.1 == v) := by
    intro bs v
    induction bs with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨vIdx, body⟩; simp [substBranches, ih]
  unfold branchesCoverAll
  congr 1; funext vIdx; exact hfst branches vIdx

private theorem enterPolyBinders_renValid (pbs : List PolyBinder) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey))
      (R Γ0 Γ' : List Ty) {ρ : Nat → Nat},
      RenValid Γ0 Γ' ρ →
      let (tv1, gk1, gr1, rec0) := enterPolyBinders tvars ΓK ΓR (R ++ Γ0) pbs
      let (tv1', gk1', gr1', rec') := enterPolyBinders tvars ΓK ΓR (R ++ Γ') pbs
      tv1 = tv1' ∧ gk1 = gk1' ∧ gr1 = gr1' ∧
      ∃ R1 G0 G', rec0 = R1 ++ G0 ∧ rec' = R1 ++ G' ∧ R1.length = R.length ∧ RenValid G0 G' ρ := by
  induction pbs with
  | nil => intro _ _ _ R Γ0 Γ' _ hρ; exact ⟨rfl, rfl, rfl, R, Γ0, Γ', rfl, rfl, rfl, hρ⟩
  | cons b bs ih =>
    intro tvars ΓK ΓR R Γ0 Γ' ρ hρ
    cases b with
    | ty =>
      simp only [enterPolyBinders, List.map_append]
      have h := ih (tvars + 1) ΓK ΓR
        (R.map (shiftAll 1 0 0)) (Γ0.map (shiftAll 1 0 0)) (Γ'.map (shiftAll 1 0 0))
        (renValid_map (shiftAll 1 0 0) hρ)
      rcases h1 : enterPolyBinders (tvars + 1) ΓK ΓR (R.map (shiftAll 1 0 0) ++ Γ0.map (shiftAll 1 0 0)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders (tvars + 1) ΓK ΓR (R.map (shiftAll 1 0 0) ++ Γ'.map (shiftAll 1 0 0)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, R1, G0, G', he1, he2, hl, hrv⟩ := h
      exact ⟨ht, hk, hr, R1, G0, G', he1, he2, hl.trans (List.length_map _), hrv⟩
    | key av =>
      simp only [enterPolyBinders, List.map_append]
      have h := ih tvars
        ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
        (R.map (shiftAll 0 1 0)) (Γ0.map (shiftAll 0 1 0)) (Γ'.map (shiftAll 0 1 0))
        (renValid_map (shiftAll 0 1 0) hρ)
      rcases h1 : enterPolyBinders tvars _ _ (R.map (shiftAll 0 1 0) ++ Γ0.map (shiftAll 0 1 0)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders tvars _ _ (R.map (shiftAll 0 1 0) ++ Γ'.map (shiftAll 0 1 0)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, R1, G0, G', he1, he2, hl, hrv⟩ := h
      exact ⟨ht, hk, hr, R1, G0, G', he1, he2, hl.trans (List.length_map _), hrv⟩
    | row av =>
      simp only [enterPolyBinders, List.map_append]
      have h := ih tvars ΓK (av :: ΓR)
        (R.map (shiftAll 0 0 1)) (Γ0.map (shiftAll 0 0 1)) (Γ'.map (shiftAll 0 0 1))
        (renValid_map (shiftAll 0 0 1) hρ)
      rcases h1 : enterPolyBinders tvars ΓK (av :: ΓR) (R.map (shiftAll 0 0 1) ++ Γ0.map (shiftAll 0 0 1)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders tvars ΓK (av :: ΓR) (R.map (shiftAll 0 0 1) ++ Γ'.map (shiftAll 0 0 1)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, R1, G0, G', he1, he2, hl, hrv⟩ := h
      exact ⟨ht, hk, hr, R1, G0, G', he1, he2, hl.trans (List.length_map _), hrv⟩

private theorem renameFields_eq_map (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (vfs : List (PString × Expr)),
      renameFields Δ ρ vfs = vfs.map (fun (k, e) => (k, rename Δ ρ e))
  | [] => rfl
  | (k, e) :: rest => congrArg ((k, rename Δ ρ e) :: ·) (renameFields_eq_map Δ ρ rest)

mutual
private theorem isVal_rename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ {e : Expr}, isVal e = true → isVal (rename Δ ρ e) = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _
  | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _ | .refVal _, _ | .arrVal _, _ => rfl
  | .fold _ inner, h => isVal_rename Δ ρ (e := inner) (by simpa [isVal] using h)
  | .tuple (some _) es, h => isValList_renameExprs Δ ρ (by simpa [isVal] using h)
  | .record (some _) fs, h => isValFields_renameFields Δ ρ (by simpa [isVal] using h)
  | .rowLit (some _) fs, h => isValFields_renameFields Δ ρ (by simpa [isVal] using h)
  | .tableLit (some _) _ _ rs, h => isValRows_renameRows Δ ρ (by simpa [isVal] using h)
  | .adtCtor _ _ _ (some _) es, h => isValList_renameExprs Δ ρ (by simpa [isVal] using h)
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h | .keyApp _ _, h | .rowApp _ _, h
  | .unfold _, h | .tuple none _, h | .tupleGet _ _, h | .record none _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit none _, h | .rowLit1 _ _, h | .rowGet _ _, h
  | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h | .tableLit none _ _ _, h
  | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h
  | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ none _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h
  | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h | .tryCatch _ _, h | .raise _, h
  | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => by simp [isVal] at h

private theorem isValList_renameExprs (Δ : Adts) (ρ : Nat → Nat) :
    ∀ {es : List Expr}, isValList es = true → isValList (renameExprs Δ ρ es) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValList] at h
    simp [renameExprs, isValList, isVal_rename Δ ρ h.1, isValList_renameExprs Δ ρ h.2]

private theorem isValFields_renameFields (Δ : Adts) (ρ : Nat → Nat) :
    ∀ {fs : List (PString × Expr)}, isValFields fs = true → isValFields (renameFields Δ ρ fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [isValFields] at h
    simp [renameFields, isValFields, isVal_rename Δ ρ h.1, isValFields_renameFields Δ ρ h.2]

private theorem isValRows_renameRows (Δ : Adts) (ρ : Nat → Nat) :
    ∀ {rs : List (List Expr)}, isValRows rs = true → isValRows (renameRows Δ ρ rs) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValRows] at h
    simp [renameRows, isValRows, isValList_renameExprs Δ ρ h.1, isValRows_renameRows Δ ρ h.2]
end

private theorem noWrapperBVar_rename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (e : Expr), noWrapperBVar (rename Δ ρ e) = noWrapperBVar e
  | .bvar _ => rfl
  | .fold _ e => noWrapperBVar_rename Δ ρ e
  | .tyLam e => noWrapperBVar_rename Δ ρ e
  | .keyLam _ e => noWrapperBVar_rename Δ ρ e
  | .rowLam _ e => noWrapperBVar_rename Δ ρ e
  | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _
  | .record _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

private theorem noWrapperBVarFields_renameFields (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)), noWrapperBVarFields (renameFields Δ ρ fs) = noWrapperBVarFields fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [renameFields, noWrapperBVarFields, noWrapperBVar_rename Δ ρ e,
      noWrapperBVarFields_renameFields Δ ρ fs]

private theorem isFuncOrMeth_rename (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (e : Expr), isFuncVal (rename Δ ρ e) = isFuncVal e ∧ isMethVal (rename Δ ρ e) = isMethVal e
  | .fold _ e => isFuncOrMeth_rename Δ ρ e
  | .tyLam e => isFuncOrMeth_rename Δ ρ e
  | .keyLam _ e => isFuncOrMeth_rename Δ ρ e
  | .rowLam _ e => isFuncOrMeth_rename Δ ρ e
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _
  | .record _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => ⟨rfl, rfl⟩

private theorem filterTypedRecordVals_renameFields (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs : List (PString × Expr)),
      filterTypedRecordVals (renameFields Δ ρ fs) = renameExprs Δ ρ (filterTypedRecordVals fs)
  | [] => rfl
  | (_, e) :: rest => by
    obtain ⟨hf, hm⟩ := isFuncOrMeth_rename Δ ρ e
    simp only [renameFields, filterTypedRecordVals, hf, hm]
    split <;> simp [renameExprs, filterTypedRecordVals_renameFields Δ ρ rest]

theorem typing_rename {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty}
    {e : Expr} {T : Ty} {ρ : Nat → Nat}
    (ht : HasType Δ D ST tvars ΓK ΓR Γ e T) (hρ : RenValid Γ Γ' ρ) :
    HasType Δ D ST tvars ΓK ΓR Γ' (rename Δ ρ e) T := by
  revert Γ' ρ
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasType Δ D ST tvars ΓK ΓR Γ' (rename Δ ρ e) T)
    (fun tvars ΓK ΓR Γ es ts _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeArgs Δ D ST tvars ΓK ΓR Γ' (renameExprs Δ ρ es) ts)
    (fun tvars ΓK ΓR Γ fs fts _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeFields Δ D ST tvars ΓK ΓR Γ' (renameFields Δ ρ fs) fts)
    (fun tvars ΓK ΓR Γ rows colTys _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeRows Δ D ST tvars ΓK ΓR Γ' (renameRows Δ ρ rows) colTys)
    (fun tvars ΓK ΓR Γ es ks _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ' (renameExprs Δ ρ es) ks)
    (fun tvars ΓK ΓR Γ_rec ss bs _ =>
      ∀ (R Γ0 Γ' : List Ty) (ρ : Nat → Nat),
        Γ_rec = R ++ Γ0 → RenValid Γ0 Γ' ρ →
        HasTypeBodies Δ D ST tvars ΓK ΓR (R ++ Γ') ss (renameBodies Δ ss R.length ρ bs))
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      ∀ (adtId : Nat), Δ[adtId]? = some adt →
        ∀ {Γ' : List Ty} {ρ : Nat → Nat},
          RenValid Γ Γ' ρ →
          HasTypeBranches Δ D ST tvars ΓK ΓR Γ' adt tyArgs retTy (renameBranches Δ adtId ρ branches))
  apply hrec
  case t_bvar => intro _ _ _ _ i t hi _ _ hρ; exact .t_bvar (hρ i t hi)
  case t_gvar => intro _ _ _ _ _ _ hd hfree hsep _ _ _; exact .t_gvar hd hfree hsep
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam =>
    intro _ _ _ _ paramTys _ _ hsepP hfP _ ih _ _ hρ
    exact .t_lam hsepP hfP (ih (renValid_liftRen paramTys hρ))
  case t_recLam =>
    intro _ _ _ Γ0 sig bodies _ _ _ _ _ _ hlen hidx hsepSig hfSig hsepRes hfRes happ _ ihBodies Γ' ρ hρ
    have hb := ihBodies (sigRecTys sig) Γ0 Γ' ρ rfl hρ
    rw [sigRecTys_length] at hb
    exact .t_recLam (by rw [renameBodies_length]; exact hlen) hidx hsepSig hfSig hsepRes hfRes happ hb
  case t_letrec =>
    intro _ _ _ Γ0 sig bodies _ _ hlen hsepSig hfSig _ _ ihBodies ihBody Γ' ρ hρ
    have hb := ihBodies (sigRecTys sig) Γ0 Γ' ρ rfl hρ
    rw [sigRecTys_length] at hb
    have hbody := ihBody (renValid_liftRen (sigRecTys sig) hρ)
    rw [sigRecTys_length] at hbody
    exact .t_letrec (by rw [renameBodies_length]; exact hlen) hsepSig hfSig hb hbody
  case t_methVal =>
    intro _ _ _ Γ0 selfTy _ _ hsepS hvalS hfS hcall _ ih Γ' ρ hρ
    have hlift : RenValid ([selfTy] ++ Γ0) ([selfTy] ++ Γ') (liftRen 1 ρ) :=
      renValid_liftRen [selfTy] hρ
    exact .t_methVal hsepS hvalS hfS hcall (ih (by simpa using hlift))
  case t_tyLam =>
    intro _ _ _ _ _ _ hps _ ih _ _ hρ
    exact .t_tyLam (by rw [isPolySafe_rename]; exact hps) (ih (renValid_map (shiftAll 1 0 0) hρ))
  case t_tyApp =>
    intro _ _ _ _ _ _ _ _ hsepA hfA hnmA ihe _ _ hρ
    exact .t_tyApp (ihe hρ) hsepA hfA hnmA
  case t_keyLam =>
    intro _ _ _ _ _ _ _ hps hwav _ ih _ _ hρ
    exact .t_keyLam (by rw [isPolySafe_rename]; exact hps) hwav (ih (renValid_map (shiftAll 0 1 0) hρ))
  case t_keyApp =>
    intro _ _ _ _ _ _ _ _ _ hwk hap ihe _ _ hρ
    exact .t_keyApp (ihe hρ) hwk hap
  case t_rowLam =>
    intro _ _ _ _ _ _ _ hps hwav _ ih _ _ hρ
    exact .t_rowLam (by rw [isPolySafe_rename]; exact hps) hwav (ih (renValid_map (shiftAll 0 0 1) hρ))
  case t_rowApp =>
    intro _ _ _ _ _ _ _ _ _ hsepSch hfSch hord hap ihe _ _ hρ
    exact .t_rowApp (ihe hρ) hsepSch hfSch hord hap
  case t_fold =>
    intro _ _ _ _ _ _ hsepM hfM _ ihe _ _ hρ
    exact .t_fold hsepM hfM (ihe hρ)
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe _ _ hρ
    exact .t_unfold (ihe hρ)
  case t_tuple =>
    intro _ _ _ _ _ _ _ _ ihArgs _ _ hρ
    exact .t_tuple (ihArgs hρ)
  case t_tupleGet =>
    intro _ _ _ _ _ _ _ _ _ hget ihe _ _ hρ
    exact .t_tupleGet (ihe hρ) hget
  case t_record =>
    intro _ _ _ _ _ _ _ hdist _ ihFs _ _ hρ
    exact .t_record (by rw [renameFields_fst]; exact hdist) (ihFs hρ)
  case t_record_val =>
    intro _ _ _ _ _ vfs vfsAct fts hval hnw hdV hdF hpick _ _ ihTop ihFs _ ρ hρ
    have hpick' : pickRecordFields (renameFields Δ ρ vfs) (fts.map Prod.fst) = some (renameFields Δ ρ vfsAct) := by
      rw [renameFields_eq_map Δ ρ vfs, renameFields_eq_map Δ ρ vfsAct]
      exact pickRecordFields_mapVal (rename Δ ρ) vfs (fts.map Prod.fst) hpick
    have htop' := ihTop hρ
    rw [← renameExprs_length Δ ρ (filterTypedRecordVals vfs),
      ← filterTypedRecordVals_renameFields Δ ρ vfs] at htop'
    exact .t_record_val (isValFields_renameFields Δ ρ hval)
      (by rw [noWrapperBVarFields_renameFields]; exact hnw)
      (by rw [renameFields_fst]; exact hdV) hdF hpick' htop' (ihFs hρ)
  case t_getField =>
    intro _ _ _ _ _ _ _ _ _ hlk hnm ihe _ _ hρ
    exact .t_getField (ihe hρ) hlk hnm
  case t_getFieldDirect =>
    intro _ _ _ _ _ _ _ _ _ hlk hnm ihe _ _ hρ
    exact .t_getFieldDirect (ihe hρ) hlk hnm
  case t_getField_meth =>
    intro _ _ _ _ _ _ _ _ _ _ hlk hvself ihe _ _ hρ
    exact .t_getField_meth (ihe hρ) hlk hvself
  case t_getField_open =>
    intro _ _ _ _ _ _ _ _ hsepS _ hlk hnm ihe _ _ hρ
    exact .t_getField_open hsepS (ihe hρ) hlk hnm
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ hdistU _ _ ihBase ihUpds _ _ hρ
    exact .t_recExtend_rec (by rw [renameFields_fst]; exact hdistU) (ihBase hρ) (ihUpds hρ)
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ hdist hsepS hovr _ _ ihBase ihUpds _ _ hρ
    exact .t_recExtend_open (by rw [renameFields_fst]; exact hdist) hsepS hovr (ihBase hρ) (ihUpds hρ)
  case t_instFields =>
    intro _ _ _ _ _ _ _ _ hdistF hdistI htgt happ _ ihe _ _ hρ
    exact .t_instFields hdistF hdistI htgt happ (ihe hρ)
  case t_rowLit =>
    intro _ _ _ _ _ _ _ hdist hnm _ ihFs _ _ hρ
    exact .t_rowLit (by rw [renameFields_fst]; exact hdist) hnm (ihFs hρ)
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm _ _ ihCol ihVal _ _ hρ
    exact .t_rowLit1_static hnm (ihCol hρ) (ihVal hρ)
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm _ _ ihCol ihVal _ _ hρ
    exact .t_rowLit1_slush hnm (ihCol hρ) (ihVal hρ)
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ hsepS hlk _ _ ihRow ihCol _ _ hρ
    exact .t_rowGet_static hsepS hlk (ihRow hρ) (ihCol hρ)
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol _ _ hρ
    exact .t_rowGet_slush (ihRow hρ) (ihCol hρ)
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ hap _ _ ihRow ihCol _ _ hρ
    exact .t_rowGet_slush_apart hap (ihRow hρ) (ihCol hρ)
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol _ _ hρ
    exact .t_rowHas (ihRow hρ) (ihCol hρ)
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow _ _ hρ
    exact .t_rowColCount (ihRow hρ)
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihIdx _ _ hρ
    exact .t_rowColNameN (ihRow hρ) (ihIdx hρ)
  case t_tableLit =>
    intro _ _ _ _ _ _ _ _ _ hdist hlen hsepC hfC hnmC _ ihRows _ _ hρ
    exact .t_tableLit hdist hlen hsepC hfC hnmC (ihRows hρ)
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV hfV hnmV _ ihCol _ _ hρ
    exact .t_tableEmpty1_static hsepV hfV hnmV (ihCol hρ)
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV hfV hnmV _ ihCol _ _ hρ
    exact .t_tableEmpty1_slush hsepV hfV hnmV (ihCol hρ)
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ _ ihRow _ _ hρ
    exact .t_tableEmptyFromRow (ihRow hρ)
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl _ _ hρ
    exact .t_tableLen (ihTbl hρ)
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl _ _ hρ
    exact .t_tableColCount (ihTbl hρ)
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx _ _ hρ
    exact .t_tableColNameN (ihTbl hρ) (ihIdx hρ)
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx _ _ hρ
    exact .t_tableRowN (ihTbl hρ) (ihIdx hρ)
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS hlk _ _ _ ihTbl ihRIdx ihCol _ _ hρ
    exact .t_tableCell_static hsepS hlk (ihTbl hρ) (ihRIdx hρ) (ihCol hρ)
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol _ _ hρ
    exact .t_tableCell_slush (ihTbl hρ) (ihRIdx hρ) (ihCol hρ)
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ hap _ _ _ ihTbl ihRIdx ihCol _ _ hρ
    exact .t_tableCell_slush_apart hap (ihTbl hρ) (ihRIdx hρ) (ihCol hρ)
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCIdx _ _ hρ
    exact .t_tableCellIndex (ihTbl hρ) (ihRIdx hρ) (ihCIdx hρ)
  case t_tableRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihArgs _ _ hρ
    exact .t_tableRow (ihTbl hρ) (ihArgs hρ)
  case t_tableEmpty =>
    intro _ _ _ _ _ _ _ ihTbl _ _ hρ
    exact .t_tableEmpty (ihTbl hρ)
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihRow _ _ hρ
    exact .t_tableAddRow (ihTbl hρ) (ihRow hρ)
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 _ _ hρ
    exact .t_tableStack (ih1 hρ) (ih2 hρ)
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ hsep1 hsep2 hap _ _ ih1 ih2 _ _ hρ
    exact .t_tableHConcat_static hsep1 hsep2 hap (ih1 hρ) (ih2 hρ)
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ hsep1 _ _ ih1 ih2 _ _ hρ
    exact .t_tableHConcat_slush hsep1 (ih1 hρ) (ih2 hρ)
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsepS his hnmV _ _ _ ihTbl ihCol ihVals _ _ hρ
    exact .t_tableReplaceCol_static hsepS his hnmV (ihTbl hρ) (ihCol hρ) (ihVals hρ)
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihCol ihVals _ _ hρ
    exact .t_tableReplaceCol_slush hsepU hnmU (ihTbl hρ) (ihCol hρ) (ihVals hρ)
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ hsepS his _ _ ihTbl ihCol _ _ hρ
    exact .t_tableDrop_static hsepS his (ihTbl hρ) (ihCol hρ)
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU _ _ ihTbl ihCol _ _ hρ
    exact .t_tableDrop_slush hsepU hnmU (ihTbl hρ) (ihCol hρ)
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS his hap _ _ _ ihTbl ihOld ihNew _ _ hρ
    exact .t_tableRename_static hsepS his hap (ihTbl hρ) (ihOld hρ) (ihNew hρ)
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihOld ihNew _ _ hρ
    exact .t_tableRename_slush hsepU hnmU (ihTbl hρ) (ihOld hρ) (ihNew hρ)
  case t_tableSelect_static =>
    intro _ _ _ _ _ colsExprs _ _ _ hsepS hne hpw hsel _ _ ihTbl ihCols _ ρ hρ
    have hne' : renameExprs Δ ρ colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [renameExprs]
    exact .t_tableSelect_static hsepS hne' hpw hsel (ihTbl hρ) (ihCols hρ)
  case t_tableSelect_slush =>
    intro _ _ _ _ _ colsExprs _ hne hsepU hnmU _ _ ihTbl ihCols _ ρ hρ
    have hne' : renameExprs Δ ρ colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [renameExprs]
    have hc := ihCols hρ
    rw [← renameExprs_length Δ ρ colsExprs] at hc
    exact .t_tableSelect_slush hne' hsepU hnmU (ihTbl hρ) hc
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _
    exact .t_refVal hloc hsep hf hnm
  case t_allocRef =>
    intro _ _ _ _ _ _ hsepT hfT hnmT _ ih _ _ hρ
    exact .t_allocRef hsepT hfT hnmT (ih hρ)
  case t_allocUninit =>
    intro _ _ _ _ _ hsepT hfT hnmT _ _ _
    exact .t_allocUninit hsepT hfT hnmT
  case t_deref =>
    intro _ _ _ _ _ _ _ ihe _ _ hρ
    exact .t_deref (ihe hρ)
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ihr ihv _ _ hρ
    exact .t_setRef (ihr hρ) (ihv hρ)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _
    exact .t_arrVal hloc hsep hf hnm
  case t_rawArrayLit =>
    intro _ _ _ _ _ elems hsepT hfT hnmT _ ihArgs _ ρ hρ
    have ha := ihArgs hρ
    rw [← renameExprs_length Δ ρ elems] at ha
    exact .t_rawArrayLit hsepT hfT hnmT ha
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ hsepT hfT hnmT _ _ ihI ihC _ _ hρ
    exact .t_rawArrayOf hsepT hfT hnmT (ihI hρ) (ihC hρ)
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ iha ihi _ _ hρ
    exact .t_rawArrayGet (iha hρ) (ihi hρ)
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ iha ihi ihv _ _ hρ
    exact .t_rawArraySet (iha hρ) (ihi hρ) (ihv hρ)
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha _ _ hρ
    exact .t_rawArrayLen (iha hρ)
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ _ _ _ _ hadt hvar hlen hsepA hfA hnmA _ ihArgs _ _ hρ
    exact .t_adtCtor hadt hvar hlen hsepA hfA hnmA (ihArgs hρ)
  case t_cases_exhaustive =>
    intro _ _ _ _ adtId _ _ _ _ adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ hcov ihScrut ihBrs _ _ hρ
    exact .t_cases_exhaustive hadt hlen hsepA hfA hnmA hsepR hfR (ihScrut hρ) (ihBrs adtId hadt hρ)
      (by rw [branchesCoverAll_rename]; exact hcov)
  case t_cases_else =>
    intro _ _ _ _ adtId _ _ _ _ _ _ hadt hlen hsepA hfA hnmA hsepR hfR _ _ _ ihScrut ihBrs ihElse _ _ hρ
    exact .t_cases_else hadt hlen hsepA hfA hnmA hsepR hfR (ihScrut hρ) (ihBrs adtId hadt hρ) (ihElse hρ)
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ihe _ _ hρ
    exact .t_isAdt hlt (ihe hρ)
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ hadt hlt _ ihe _ _ hρ
    exact .t_isVariant hadt hlt (ihe hρ)
  case t_asTag =>
    intro _ _ _ _ _ _ _ hvalid _ _ ihs ihe _ _ hρ
    exact .t_asTag hvalid (ihs hρ) (ihe hρ)
  case t_app =>
    intro _ _ _ _ _ _ _ _ _ _ ihFn ihArgs _ _ hρ
    exact .t_app (ihFn hρ) (ihArgs hρ)
  case t_primApp =>
    intro _ _ _ _ _ _ _ _ hns hδ _ ihArgs _ _ hρ
    exact .t_primApp hns hδ (ihArgs hρ)
  case t_structEq2 =>
    intro _ _ _ _ _ _ _ _ _ _ heq2 hnoh hnm1 hnm2 _ _ ih1 ih2 _ _ hρ
    exact .t_structEq2 heq2 hnoh hnm1 hnm2 (ih1 hρ) (ih2 hρ)
  case t_structWithin3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ heq3 hnoh hnm1 hnm2 _ _ _ ihTol ih1 ih2 _ _ hρ
    exact .t_structWithin3 heq3 hnoh hnm1 hnm2 (ihTol hρ) (ih1 hρ) (ih2 hρ)
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ hstep _ ihArgs _ _ hρ
    exact .t_eqStep hstep (ihArgs hρ)
  case t_let =>
    intro _ _ _ _ ty _ _ _ hsepT hfT _ _ ihVal ihBody _ _ hρ
    exact .t_let hsepT hfT (ihVal hρ) (ihBody (renValid_liftRen [ty] hρ))
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihc iht ihe _ _ hρ
    exact .t_if (ihc hρ) (iht hρ) (ihe hρ)
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 _ _ hρ
    exact .t_seq (ih1 hρ) (ih2 hρ)
  case t_sub =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih _ _ hρ
    exact .t_sub (ih hρ) hfT hsub
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ihb ihh _ _ hρ
    exact .t_tryCatch (ihb hρ) (ihh hρ)
  case t_raise =>
    intro _ _ _ _ _ _ ih _ _ hρ
    exact .t_raise (ih hρ)
  case t_refineCast =>
    intro _ _ _ _ _ _ _ unfolded _ _ _ hsepT hfT _ _ hri ihVal ihCond _ ρ hρ
    exact .t_refineCast hsepT hfT (ihVal hρ) (ihCond (renValid_liftRen [unfolded] hρ))
      (RefineSubstInv.cast_rename ρ hri)
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ _ hri ihVal ihCond _ ρ hρ
    exact .t_refineCheck (isVal_rename Δ ρ hv0) hsepT hfT (ihVal hρ) (ihCond hρ)
      (RefineSubstInv.check_rename ρ hri)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ hri ihVal _ ρ hρ
    exact .t_refine_val (isVal_rename Δ ρ hv0) hsepT hfT (ihVal hρ)
      (RefineSubstInv.val_rename ρ hri)
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih _ _ hρ
    exact .t_subsumption (ih hρ) hfT hsub
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes _ _ hρ
    exact .cons (ihe hρ) (ihes hρ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs _ _ hρ
    exact .cons (ihe hρ) (ihfs hρ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ ihr ihrs _ _ hρ
    exact .cons (ihr hρ) (ihrs hρ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihks _ _ hρ
    exact .cons (ihe hρ) (ihks hρ)
  case nil => intros; exact .nil
  case cons =>
    intro tvars0 ΓK0 ΓR0 _ pbs ps rt ss b bs hpb _ _ ihb ihbs R Γ0 Γ' ρ hEq hρ
    subst hEq
    have hen := enterPolyBinders_renValid pbs tvars0 ΓK0 ΓR0 R Γ0 Γ' hρ
    rcases h1 : enterPolyBinders tvars0 ΓK0 ΓR0 (R ++ Γ0) pbs with ⟨tv1, gk1, gr1, rec0⟩
    rcases h2 : enterPolyBinders tvars0 ΓK0 ΓR0 (R ++ Γ') pbs with ⟨tv1', gk1', gr1', rec'⟩
    rw [h1] at ihb hen
    rw [h2] at hen
    obtain ⟨rfl, rfl, rfl, R1, G0, G', rfl, rfl, hlenR1, hrv⟩ := hen
    have hlift := renValid_liftRen (ps ++ R1) hrv
    have hlenPR : (ps ++ R1).length = ps.length + R.length := by simp [hlenR1]
    rw [hlenPR, List.append_assoc, List.append_assoc] at hlift
    refine .cons hpb ?_ (ihbs R Γ0 Γ' ρ rfl hρ)
    rw [h2]
    exact ihb hlift
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ adt tyArgs _ vIdx _ _ vdecl hvar _ _ ihb ihr adtId hadt _ _ hρ
    have har : branchArity Δ adtId vIdx = (instantiateVariantFields vdecl tyArgs).length := by
      simp [branchArity, hadt, hvar, instantiateVariantFields]
    simp only [renameBranches, har]
    exact .cons hvar (ihb (renValid_liftRen (instantiateVariantFields vdecl tyArgs) hρ)) (ihr adtId hadt hρ)
  exact ht

def SubstValid (Δ : Adts) (D : Defs) (ST : StoreTy) (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (Γ Γ' : List Ty) (σ : Nat → Expr) : Prop :=
  ∀ i t, Γ[i]? = some t → HasType Δ D ST tvars ΓK ΓR Γ' (σ i) t

theorem substValid_liftN {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (P : List Ty) (hσ : SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ) :
    SubstValid Δ D ST tvars ΓK ΓR (P ++ Γ) (P ++ Γ') (liftN Δ P.length σ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftN
  split at hi
  · rename_i hlt
    simp [hlt]
    exact .t_bvar (by rw [List.getElem?_append_left hlt]; exact hi)
  · rename_i hge
    simp [hge]
    apply typing_rename (hσ (i - P.length) t hi)
    intro j u hj
    have hle : P.length ≤ j + P.length := Nat.le_add_left _ _
    rw [List.getElem?_append_right hle, Nat.add_sub_cancel]
    exact hj

theorem substValid_shiftTy {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ) (hwfK : WfKeyCtx ΓK = true) (dt : Nat)
    (hσ : SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ) :
    SubstValid Δ D ST (tvars + dt) ΓK ΓR (Γ.map (shiftAll dt 0 0)) (Γ'.map (shiftAll dt 0 0))
      (shiftAllSubstEnv dt 0 0 σ) := by
  intro i t hi
  simp only [List.getElem?_map] at hi
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u =>
    simp [hg] at hi; subst hi
    have hv : FullRenValid tvars (tvars + dt) ΓK ΓR ΓK ΓR (fun j => j + dt) (fun j => j + 0) (fun j => j + 0) :=
      ⟨hwfK, fun _ hj => by omega, fun _ hj => by omega, fun _ hj => by omega,
       ⟨fun _ _ he => by omega,
        fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk,
        fun _ k0 hr => by cases k0 <;> simpa [renameColKey] using hr⟩⟩
    exact typing_renameAll hwfAdts (hσ i u hg) hv

theorem substValid_shiftKey1 {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ) (hwfK : WfKeyCtx ΓK = true) (avoid : List ColKey)
    (hσ : SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ) :
    SubstValid Δ D ST tvars
      ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (Γ.map (shiftAll 0 1 0)) (Γ'.map (shiftAll 0 1 0))
      (shiftAllSubstEnv 0 1 0 σ) := by
  intro i t hi
  simp only [List.getElem?_map] at hi
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u =>
    simp [hg] at hi; subst hi
    have hall := allRenValid_shiftKey1 ΓK ΓR avoid
    have hv : FullRenValid tvars tvars ΓK ΓR
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
        (fun j => j + 0) (fun j => j + 1) (fun j => j + 0) := by
      refine ⟨wfKeyCtx_enterKey avoid hwfK, fun _ hj => by omega,
        fun _ hj => by simp; omega, fun _ hj => by simp; omega, ?_⟩
      refine ⟨hall.1, hall.2.1, ?_⟩
      intro r k0 hr
      simpa using hall.2.2 r k0 hr
    exact typing_renameAll hwfAdts (hσ i u hg) hv

theorem substValid_shiftRow1 {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ) (hwfK : WfKeyCtx ΓK = true) (avoid : List ColKey)
    (hσ : SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ) :
    SubstValid Δ D ST tvars ΓK (avoid :: ΓR)
      (Γ.map (shiftAll 0 0 1)) (Γ'.map (shiftAll 0 0 1))
      (shiftAllSubstEnv 0 0 1 σ) := by
  intro i t hi
  simp only [List.getElem?_map] at hi
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u =>
    simp [hg] at hi; subst hi
    have hall := allRenValid_shiftRow1 ΓK ΓR avoid
    have hv : FullRenValid tvars tvars ΓK ΓR ΓK (avoid :: ΓR)
        (fun j => j + 0) (fun j => j + 0) (fun j => j + 1) := by
      refine ⟨hwfK, fun _ hj => by omega, fun _ hj => by omega, fun _ hj => by simp; omega, ?_⟩
      refine ⟨fun _ _ he => by omega,
        fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk, ?_⟩
      intro r k0 hr
      have hr0 := hall.2.2 r k0 hr
      cases k0 <;> simpa [renameColKey] using hr0
    exact typing_renameAll hwfAdts (hσ i u hg) hv

private theorem enterPolyBinders_substValid {Δ : Adts} {D : Defs} {ST : StoreTy} (hwfAdts : WfAdts Δ) (pbs : List PolyBinder) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)}
      (R Γ0 Γ' : List Ty) {σ : Nat → Expr},
      WfKeyCtx ΓK = true →
      SubstValid Δ D ST tvars ΓK ΓR Γ0 Γ' σ →
      let (tv1, gk1, gr1, rec0) := enterPolyBinders tvars ΓK ΓR (R ++ Γ0) pbs
      let (tv1', gk1', gr1', rec') := enterPolyBinders tvars ΓK ΓR (R ++ Γ') pbs
      tv1 = tv1' ∧ gk1 = gk1' ∧ gr1 = gr1' ∧ WfKeyCtx gk1 = true ∧
      ∃ R1 G0 G', rec0 = R1 ++ G0 ∧ rec' = R1 ++ G' ∧ R1.length = R.length ∧
        SubstValid Δ D ST tv1 gk1 gr1 G0 G' (shiftEnvByBinders pbs σ) := by
  induction pbs with
  | nil => intro _ _ _ R Γ0 Γ' _ hwfK hσ; exact ⟨rfl, rfl, rfl, hwfK, R, Γ0, Γ', rfl, rfl, rfl, hσ⟩
  | cons b bs ih =>
    intro tvars ΓK ΓR R Γ0 Γ' σ hwfK hσ
    cases b with
    | ty =>
      simp only [enterPolyBinders, shiftEnvByBinders, List.map_append]
      have h := ih (R.map (shiftAll 1 0 0)) (Γ0.map (shiftAll 1 0 0)) (Γ'.map (shiftAll 1 0 0))
        hwfK (substValid_shiftTy hwfAdts hwfK 1 hσ)
      rcases h1 : enterPolyBinders _ _ _ (R.map (shiftAll 1 0 0) ++ Γ0.map (shiftAll 1 0 0)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders _ _ _ (R.map (shiftAll 1 0 0) ++ Γ'.map (shiftAll 1 0 0)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl, hsv⟩ := h
      exact ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl.trans (List.length_map _), hsv⟩
    | key av =>
      simp only [enterPolyBinders, shiftEnvByBinders, List.map_append]
      have h := ih (R.map (shiftAll 0 1 0)) (Γ0.map (shiftAll 0 1 0)) (Γ'.map (shiftAll 0 1 0))
        (wfKeyCtx_enterKey av hwfK) (substValid_shiftKey1 hwfAdts hwfK av hσ)
      rcases h1 : enterPolyBinders _ _ _ (R.map (shiftAll 0 1 0) ++ Γ0.map (shiftAll 0 1 0)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders _ _ _ (R.map (shiftAll 0 1 0) ++ Γ'.map (shiftAll 0 1 0)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl, hsv⟩ := h
      exact ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl.trans (List.length_map _), hsv⟩
    | row av =>
      simp only [enterPolyBinders, shiftEnvByBinders, List.map_append]
      have h := ih (R.map (shiftAll 0 0 1)) (Γ0.map (shiftAll 0 0 1)) (Γ'.map (shiftAll 0 0 1))
        hwfK (substValid_shiftRow1 hwfAdts hwfK av hσ)
      rcases h1 : enterPolyBinders _ _ _ (R.map (shiftAll 0 0 1) ++ Γ0.map (shiftAll 0 0 1)) bs with ⟨t1, k1, r1, rc0⟩
      rcases h2 : enterPolyBinders _ _ _ (R.map (shiftAll 0 0 1) ++ Γ'.map (shiftAll 0 0 1)) bs with ⟨t2, k2, r2, rc'⟩
      rw [h1, h2] at h
      obtain ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl, hsv⟩ := h
      exact ⟨ht, hk, hr, hwk1, R1, G0, G', he1, he2, hl.trans (List.length_map _), hsv⟩

private theorem substFields_eq_map (Δ : Adts) (σ : Nat → Expr) :
    ∀ (vfs : List (PString × Expr)),
      substFields Δ σ vfs = vfs.map (fun (k, e) => (k, subst Δ σ e))
  | [] => rfl
  | (k, e) :: rest => congrArg ((k, subst Δ σ e) :: ·) (substFields_eq_map Δ σ rest)

mutual
private theorem isVal_subst (Δ : Adts) (σ : Nat → Expr) :
    ∀ {e : Expr}, isVal e = true → isVal (subst Δ σ e) = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _
  | .tyLam _, _ | .keyLam _ _, _ | .rowLam _ _, _ | .refVal _, _ | .arrVal _, _ => rfl
  | .fold _ inner, h => isVal_subst Δ σ (e := inner) (by simpa [isVal] using h)
  | .tuple (some _) es, h => isValList_substExprs Δ σ (by simpa [isVal] using h)
  | .record (some _) fs, h => isValFields_substFields Δ σ (by simpa [isVal] using h)
  | .rowLit (some _) fs, h => isValFields_substFields Δ σ (by simpa [isVal] using h)
  | .tableLit (some _) _ _ rs, h => isValRows_substRows Δ σ (by simpa [isVal] using h)
  | .adtCtor _ _ _ (some _) es, h => isValList_substExprs Δ σ (by simpa [isVal] using h)
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h | .keyApp _ _, h | .rowApp _ _, h
  | .unfold _, h | .tuple none _, h | .tupleGet _ _, h | .record none _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit none _, h | .rowLit1 _ _, h | .rowGet _ _, h
  | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h | .tableLit none _ _ _, h
  | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h
  | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ none _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h
  | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h | .tryCatch _ _, h | .raise _, h
  | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => by simp [isVal] at h

private theorem isValList_substExprs (Δ : Adts) (σ : Nat → Expr) :
    ∀ {es : List Expr}, isValList es = true → isValList (substExprs Δ σ es) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValList] at h
    simp [substExprs, isValList, isVal_subst Δ σ h.1, isValList_substExprs Δ σ h.2]

private theorem isValFields_substFields (Δ : Adts) (σ : Nat → Expr) :
    ∀ {fs : List (PString × Expr)}, isValFields fs = true → isValFields (substFields Δ σ fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [isValFields] at h
    simp [substFields, isValFields, isVal_subst Δ σ h.1, isValFields_substFields Δ σ h.2]

private theorem isValRows_substRows (Δ : Adts) (σ : Nat → Expr) :
    ∀ {rs : List (List Expr)}, isValRows rs = true → isValRows (substRows Δ σ rs) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp [isValRows] at h
    simp [substRows, isValRows, isValList_substExprs Δ σ h.1, isValRows_substRows Δ σ h.2]
end

private theorem noWrapperBVar_subst (Δ : Adts) :
    ∀ (σ : Nat → Expr) {e : Expr}, noWrapperBVar e = true → noWrapperBVar (subst Δ σ e) = true
  | _, .bvar _, h => by simp [noWrapperBVar] at h
  | σ, .fold _ e, h => noWrapperBVar_subst Δ σ (e := e) h
  | σ, .tyLam e, h => noWrapperBVar_subst Δ (shiftAllSubstEnv 1 0 0 σ) (e := e) h
  | σ, .keyLam _ e, h => noWrapperBVar_subst Δ (shiftAllSubstEnv 0 1 0 σ) (e := e) h
  | σ, .rowLam _ e, h => noWrapperBVar_subst Δ (shiftAllSubstEnv 0 0 1 σ) (e := e) h
  | _, .gvar _, _ | _, .lit _, _ | _, .lam _ _, _ | _, .recLam _ _ _ _, _ | _, .letrec _ _ _, _ | _, .methVal _ _, _
  | _, .tyApp _ _, _ | _, .keyApp _ _, _ | _, .rowApp _ _, _ | _, .unfold _, _ | _, .tuple _ _, _ | _, .tupleGet _ _, _
  | _, .record _ _, _ | _, .recExtend _ _, _ | _, .instFields _ _, _ | _, .getField _ _, _ | _, .getFieldDirect _ _, _
  | _, .rowLit _ _, _ | _, .rowLit1 _ _, _ | _, .rowGet _ _, _ | _, .rowHas _ _, _ | _, .rowColCount _, _ | _, .rowColNameN _ _, _
  | _, .tableLit _ _ _ _, _ | _, .tableEmpty1 _ _, _ | _, .tableEmptyFromRow _, _ | _, .tableLen _, _ | _, .tableColCount _, _
  | _, .tableColNameN _ _, _ | _, .tableRowN _ _, _ | _, .tableCell _ _ _, _ | _, .tableCellIndex _ _ _, _
  | _, .tableRow _ _, _ | _, .tableEmpty _, _ | _, .tableAddRow _ _, _ | _, .tableStack _ _, _ | _, .tableHConcat _ _, _
  | _, .tableReplaceCol _ _ _, _ | _, .tableDrop _ _, _ | _, .tableRename _ _ _, _ | _, .tableSelect _ _, _
  | _, .refVal _, _ | _, .allocRef _ _, _ | _, .allocUninit _, _ | _, .deref _, _ | _, .setRef _ _, _
  | _, .arrVal _, _ | _, .rawArrayLit _ _, _ | _, .rawArrayOf _ _ _, _ | _, .rawArrayGet _ _, _ | _, .rawArraySet _ _ _, _ | _, .rawArrayLen _, _
  | _, .adtCtor _ _ _ _ _, _ | _, .cases_ _ _ _ _ _ _, _ | _, .isAdt _ _, _ | _, .isVariant _ _ _, _ | _, .asTag _ _ _, _
  | _, .app _ _, _ | _, .primApp _ _, _ | _, .eqStep _ _ _ _, _ | _, .let_ _ _ _, _ | _, .if_ _ _ _, _ | _, .seq _ _, _
  | _, .sub _ _, _ | _, .tryCatch _ _, _ | _, .raise _, _
  | _, .refineCast _ _ _ _, _ | _, .refineCheck _ _ _ _, _ => rfl

private theorem noWrapperBVarFields_substFields (Δ : Adts) (σ : Nat → Expr) :
    ∀ {fs : List (PString × Expr)}, noWrapperBVarFields fs = true → noWrapperBVarFields (substFields Δ σ fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [noWrapperBVarFields] at h
    simp [substFields, noWrapperBVarFields, noWrapperBVar_subst Δ σ h.1, noWrapperBVarFields_substFields Δ σ h.2]

private theorem isFuncOrMeth_subst (Δ : Adts) :
    ∀ (σ : Nat → Expr) {e : Expr}, noWrapperBVar e = true →
      isFuncVal (subst Δ σ e) = isFuncVal e ∧ isMethVal (subst Δ σ e) = isMethVal e
  | _, .bvar _, h => by simp [noWrapperBVar] at h
  | σ, .fold _ e, h => isFuncOrMeth_subst Δ σ (e := e) h
  | σ, .tyLam e, h => isFuncOrMeth_subst Δ (shiftAllSubstEnv 1 0 0 σ) (e := e) h
  | σ, .keyLam _ e, h => isFuncOrMeth_subst Δ (shiftAllSubstEnv 0 1 0 σ) (e := e) h
  | σ, .rowLam _ e, h => isFuncOrMeth_subst Δ (shiftAllSubstEnv 0 0 1 σ) (e := e) h
  | _, .gvar _, _ | _, .lit _, _ | _, .lam _ _, _ | _, .recLam _ _ _ _, _ | _, .letrec _ _ _, _ | _, .methVal _ _, _
  | _, .tyApp _ _, _ | _, .keyApp _ _, _ | _, .rowApp _ _, _ | _, .unfold _, _ | _, .tuple _ _, _ | _, .tupleGet _ _, _
  | _, .record _ _, _ | _, .recExtend _ _, _ | _, .instFields _ _, _ | _, .getField _ _, _ | _, .getFieldDirect _ _, _
  | _, .rowLit _ _, _ | _, .rowLit1 _ _, _ | _, .rowGet _ _, _ | _, .rowHas _ _, _ | _, .rowColCount _, _ | _, .rowColNameN _ _, _
  | _, .tableLit _ _ _ _, _ | _, .tableEmpty1 _ _, _ | _, .tableEmptyFromRow _, _ | _, .tableLen _, _ | _, .tableColCount _, _
  | _, .tableColNameN _ _, _ | _, .tableRowN _ _, _ | _, .tableCell _ _ _, _ | _, .tableCellIndex _ _ _, _
  | _, .tableRow _ _, _ | _, .tableEmpty _, _ | _, .tableAddRow _ _, _ | _, .tableStack _ _, _ | _, .tableHConcat _ _, _
  | _, .tableReplaceCol _ _ _, _ | _, .tableDrop _ _, _ | _, .tableRename _ _ _, _ | _, .tableSelect _ _, _
  | _, .refVal _, _ | _, .allocRef _ _, _ | _, .allocUninit _, _ | _, .deref _, _ | _, .setRef _ _, _
  | _, .arrVal _, _ | _, .rawArrayLit _ _, _ | _, .rawArrayOf _ _ _, _ | _, .rawArrayGet _ _, _ | _, .rawArraySet _ _ _, _ | _, .rawArrayLen _, _
  | _, .adtCtor _ _ _ _ _, _ | _, .cases_ _ _ _ _ _ _, _ | _, .isAdt _ _, _ | _, .isVariant _ _ _, _ | _, .asTag _ _ _, _
  | _, .app _ _, _ | _, .primApp _ _, _ | _, .eqStep _ _ _ _, _ | _, .let_ _ _ _, _ | _, .if_ _ _ _, _ | _, .seq _ _, _
  | _, .sub _ _, _ | _, .tryCatch _ _, _ | _, .raise _, _
  | _, .refineCast _ _ _ _, _ | _, .refineCheck _ _ _ _, _ => ⟨rfl, rfl⟩

private theorem filterTypedRecordVals_substFields (Δ : Adts) (σ : Nat → Expr) :
    ∀ {fs : List (PString × Expr)}, noWrapperBVarFields fs = true →
      filterTypedRecordVals (substFields Δ σ fs) = substExprs Δ σ (filterTypedRecordVals fs)
  | [], _ => rfl
  | (_, e) :: rest, h => by
    simp [noWrapperBVarFields] at h
    obtain ⟨hf, hm⟩ := isFuncOrMeth_subst Δ σ h.1
    simp only [substFields, filterTypedRecordVals, hf, hm]
    split <;> simp [substExprs, filterTypedRecordVals_substFields Δ σ h.2]

theorem typing_subst {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ Γ' : List Ty}
    {e : Expr} {T : Ty} {σ : Nat → Expr}
    (hwfAdts : WfAdts Δ)
    (hwfK : WfKeyCtx ΓK = true)
    (ht : HasType Δ D ST tvars ΓK ΓR Γ e T)
    (hσ : SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ) :
    HasType Δ D ST tvars ΓK ΓR Γ' (subst Δ σ e) T := by
  suffices hmain : WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasType Δ D ST tvars ΓK ΓR Γ' (subst Δ σ e) T from hmain hwfK hσ
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ =>
      WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasType Δ D ST tvars ΓK ΓR Γ' (subst Δ σ e) T)
    (fun tvars ΓK ΓR Γ es ts _ =>
      WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasTypeArgs Δ D ST tvars ΓK ΓR Γ' (substExprs Δ σ es) ts)
    (fun tvars ΓK ΓR Γ fs fts _ =>
      WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasTypeFields Δ D ST tvars ΓK ΓR Γ' (substFields Δ σ fs) fts)
    (fun tvars ΓK ΓR Γ rows colTys _ =>
      WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasTypeRows Δ D ST tvars ΓK ΓR Γ' (substRows Δ σ rows) colTys)
    (fun tvars ΓK ΓR Γ es ks _ =>
      WfKeyCtx ΓK = true →
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
        HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ' (substExprs Δ σ es) ks)
    (fun tvars ΓK ΓR Γ_rec ss bs _ =>
      WfKeyCtx ΓK = true →
      ∀ (R Γ0 Γ' : List Ty) (σ : Nat → Expr),
        Γ_rec = R ++ Γ0 → SubstValid Δ D ST tvars ΓK ΓR Γ0 Γ' σ →
        HasTypeBodies Δ D ST tvars ΓK ΓR (R ++ Γ') ss (substBodies Δ ss R.length σ bs))
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      WfKeyCtx ΓK = true →
      ∀ (adtId : Nat), Δ[adtId]? = some adt →
        ∀ {Γ' : List Ty} {σ : Nat → Expr},
          SubstValid Δ D ST tvars ΓK ΓR Γ Γ' σ →
          HasTypeBranches Δ D ST tvars ΓK ΓR Γ' adt tyArgs retTy (substBranches Δ adtId σ branches))
  apply hrec
  case t_bvar => intro _ _ _ _ i t hi _ _ _ hσ; exact hσ i t hi
  case t_gvar => intro _ _ _ _ _ _ hd hfree hsep _ _ _ _; exact .t_gvar hd hfree hsep
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam =>
    intro _ _ _ _ paramTys _ _ hsepP hfP _ ih hwfK _ _ hσ
    exact .t_lam hsepP hfP (ih hwfK (substValid_liftN paramTys hσ))
  case t_recLam =>
    intro _ _ _ Γ0 sig bodies _ _ _ _ _ _ hlen hidx hsepSig hfSig hsepRes hfRes happ _ ihBodies hwfK Γ' σ hσ
    have hb := ihBodies hwfK (sigRecTys sig) Γ0 Γ' σ rfl hσ
    rw [sigRecTys_length] at hb
    exact .t_recLam (by rw [substBodies_length]; exact hlen) hidx hsepSig hfSig hsepRes hfRes happ hb
  case t_letrec =>
    intro _ _ _ Γ0 sig bodies _ _ hlen hsepSig hfSig _ _ ihBodies ihBody hwfK Γ' σ hσ
    have hb := ihBodies hwfK (sigRecTys sig) Γ0 Γ' σ rfl hσ
    rw [sigRecTys_length] at hb
    have hbody := ihBody hwfK (substValid_liftN (sigRecTys sig) hσ)
    rw [sigRecTys_length] at hbody
    exact .t_letrec (by rw [substBodies_length]; exact hlen) hsepSig hfSig hb hbody
  case t_methVal =>
    intro tvars0 ΓK0 ΓR0 Γ0 selfTy _ _ hsepS hvalS hfS hcall _ ih hwfK Γ' σ hσ
    have hlift : SubstValid Δ D ST tvars0 ΓK0 ΓR0 ([selfTy] ++ Γ0) ([selfTy] ++ Γ') (liftN Δ 1 σ) :=
      substValid_liftN [selfTy] hσ
    exact .t_methVal hsepS hvalS hfS hcall (ih hwfK (by simpa using hlift))
  case t_tyLam =>
    intro _ _ _ _ _ _ hps _ ih hwfK _ σ hσ
    exact .t_tyLam (isPolySafe_subst Δ (shiftAllSubstEnv 1 0 0 σ) hps)
      (ih hwfK (substValid_shiftTy hwfAdts hwfK 1 hσ))
  case t_tyApp =>
    intro _ _ _ _ _ _ _ _ hsepA hfA hnmA ihe hwfK _ _ hσ
    exact .t_tyApp (ihe hwfK hσ) hsepA hfA hnmA
  case t_keyLam =>
    intro _ _ _ _ avoid _ _ hps hwav _ ih hwfK _ σ hσ
    exact .t_keyLam (isPolySafe_subst Δ (shiftAllSubstEnv 0 1 0 σ) hps) hwav
      (ih (wfKeyCtx_enterKey avoid hwfK) (substValid_shiftKey1 hwfAdts hwfK avoid hσ))
  case t_keyApp =>
    intro _ _ _ _ _ _ _ _ _ hwk hap ihe hwfK _ _ hσ
    exact .t_keyApp (ihe hwfK hσ) hwk hap
  case t_rowLam =>
    intro _ _ _ _ avoid _ _ hps hwav _ ih hwfK _ σ hσ
    exact .t_rowLam (isPolySafe_subst Δ (shiftAllSubstEnv 0 0 1 σ) hps) hwav
      (ih hwfK (substValid_shiftRow1 hwfAdts hwfK avoid hσ))
  case t_rowApp =>
    intro _ _ _ _ _ _ _ _ _ hsepSch hfSch hord hap ihe hwfK _ _ hσ
    exact .t_rowApp (ihe hwfK hσ) hsepSch hfSch hord hap
  case t_fold =>
    intro _ _ _ _ _ _ hsepM hfM _ ihe hwfK _ _ hσ
    exact .t_fold hsepM hfM (ihe hwfK hσ)
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe hwfK _ _ hσ
    exact .t_unfold (ihe hwfK hσ)
  case t_tuple =>
    intro _ _ _ _ _ _ _ _ ihArgs hwfK _ _ hσ
    exact .t_tuple (ihArgs hwfK hσ)
  case t_tupleGet =>
    intro _ _ _ _ _ _ _ _ _ hget ihe hwfK _ _ hσ
    exact .t_tupleGet (ihe hwfK hσ) hget
  case t_record =>
    intro _ _ _ _ _ _ _ hdist _ ihFs hwfK _ _ hσ
    exact .t_record (by rw [substFields_fst]; exact hdist) (ihFs hwfK hσ)
  case t_record_val =>
    intro _ _ _ _ _ vfs vfsAct fts hval hnw hdV hdF hpick _ _ ihTop ihFs hwfK _ σ hσ
    have hpick' : pickRecordFields (substFields Δ σ vfs) (fts.map Prod.fst) = some (substFields Δ σ vfsAct) := by
      rw [substFields_eq_map Δ σ vfs, substFields_eq_map Δ σ vfsAct]
      exact pickRecordFields_mapVal (subst Δ σ) vfs (fts.map Prod.fst) hpick
    have htop' := ihTop hwfK hσ
    rw [← substExprs_length Δ σ (filterTypedRecordVals vfs),
      ← filterTypedRecordVals_substFields Δ σ hnw] at htop'
    exact .t_record_val (isValFields_substFields Δ σ hval)
      (noWrapperBVarFields_substFields Δ σ hnw)
      (by rw [substFields_fst]; exact hdV) hdF hpick' htop' (ihFs hwfK hσ)
  case t_getField =>
    intro _ _ _ _ _ _ _ _ _ hlk hnm ihe hwfK _ _ hσ
    exact .t_getField (ihe hwfK hσ) hlk hnm
  case t_getFieldDirect =>
    intro _ _ _ _ _ _ _ _ _ hlk hnm ihe hwfK _ _ hσ
    exact .t_getFieldDirect (ihe hwfK hσ) hlk hnm
  case t_getField_meth =>
    intro _ _ _ _ _ _ _ _ _ _ hlk hvself ihe hwfK _ _ hσ
    exact .t_getField_meth (ihe hwfK hσ) hlk hvself
  case t_getField_open =>
    intro _ _ _ _ _ _ _ _ hsepS _ hlk hnm ihe hwfK _ _ hσ
    exact .t_getField_open hsepS (ihe hwfK hσ) hlk hnm
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ hdistU _ _ ihBase ihUpds hwfK _ _ hσ
    exact .t_recExtend_rec (by rw [substFields_fst]; exact hdistU) (ihBase hwfK hσ) (ihUpds hwfK hσ)
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ hdist hsepS hovr _ _ ihBase ihUpds hwfK _ _ hσ
    exact .t_recExtend_open (by rw [substFields_fst]; exact hdist) hsepS hovr
      (ihBase hwfK hσ) (ihUpds hwfK hσ)
  case t_instFields =>
    intro _ _ _ _ _ _ _ _ hdistF hdistI htgt happ _ ihe hwfK _ _ hσ
    exact .t_instFields hdistF hdistI htgt happ (ihe hwfK hσ)
  case t_rowLit =>
    intro _ _ _ _ _ _ _ hdist hnm _ ihFs hwfK _ _ hσ
    exact .t_rowLit (by rw [substFields_fst]; exact hdist) hnm (ihFs hwfK hσ)
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm _ _ ihCol ihVal hwfK _ _ hσ
    exact .t_rowLit1_static hnm (ihCol hwfK hσ) (ihVal hwfK hσ)
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm _ _ ihCol ihVal hwfK _ _ hσ
    exact .t_rowLit1_slush hnm (ihCol hwfK hσ) (ihVal hwfK hσ)
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ hsepS hlk _ _ ihRow ihCol hwfK _ _ hσ
    exact .t_rowGet_static hsepS hlk (ihRow hwfK hσ) (ihCol hwfK hσ)
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol hwfK _ _ hσ
    exact .t_rowGet_slush (ihRow hwfK hσ) (ihCol hwfK hσ)
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ hap _ _ ihRow ihCol hwfK _ _ hσ
    exact .t_rowGet_slush_apart hap (ihRow hwfK hσ) (ihCol hwfK hσ)
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol hwfK _ _ hσ
    exact .t_rowHas (ihRow hwfK hσ) (ihCol hwfK hσ)
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow hwfK _ _ hσ
    exact .t_rowColCount (ihRow hwfK hσ)
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihIdx hwfK _ _ hσ
    exact .t_rowColNameN (ihRow hwfK hσ) (ihIdx hwfK hσ)
  case t_tableLit =>
    intro _ _ _ _ _ _ _ _ _ hdist hlen hsepC hfC hnmC _ ihRows hwfK _ _ hσ
    exact .t_tableLit hdist hlen hsepC hfC hnmC (ihRows hwfK hσ)
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV hfV hnmV _ ihCol hwfK _ _ hσ
    exact .t_tableEmpty1_static hsepV hfV hnmV (ihCol hwfK hσ)
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV hfV hnmV _ ihCol hwfK _ _ hσ
    exact .t_tableEmpty1_slush hsepV hfV hnmV (ihCol hwfK hσ)
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ _ ihRow hwfK _ _ hσ
    exact .t_tableEmptyFromRow (ihRow hwfK hσ)
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl hwfK _ _ hσ
    exact .t_tableLen (ihTbl hwfK hσ)
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl hwfK _ _ hσ
    exact .t_tableColCount (ihTbl hwfK hσ)
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx hwfK _ _ hσ
    exact .t_tableColNameN (ihTbl hwfK hσ) (ihIdx hwfK hσ)
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx hwfK _ _ hσ
    exact .t_tableRowN (ihTbl hwfK hσ) (ihIdx hwfK hσ)
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS hlk _ _ _ ihTbl ihRIdx ihCol hwfK _ _ hσ
    exact .t_tableCell_static hsepS hlk (ihTbl hwfK hσ) (ihRIdx hwfK hσ) (ihCol hwfK hσ)
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol hwfK _ _ hσ
    exact .t_tableCell_slush (ihTbl hwfK hσ) (ihRIdx hwfK hσ) (ihCol hwfK hσ)
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ hap _ _ _ ihTbl ihRIdx ihCol hwfK _ _ hσ
    exact .t_tableCell_slush_apart hap (ihTbl hwfK hσ) (ihRIdx hwfK hσ) (ihCol hwfK hσ)
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCIdx hwfK _ _ hσ
    exact .t_tableCellIndex (ihTbl hwfK hσ) (ihRIdx hwfK hσ) (ihCIdx hwfK hσ)
  case t_tableRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihArgs hwfK _ _ hσ
    exact .t_tableRow (ihTbl hwfK hσ) (ihArgs hwfK hσ)
  case t_tableEmpty =>
    intro _ _ _ _ _ _ _ ihTbl hwfK _ _ hσ
    exact .t_tableEmpty (ihTbl hwfK hσ)
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihRow hwfK _ _ hσ
    exact .t_tableAddRow (ihTbl hwfK hσ) (ihRow hwfK hσ)
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 hwfK _ _ hσ
    exact .t_tableStack (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ hsep1 hsep2 hap _ _ ih1 ih2 hwfK _ _ hσ
    exact .t_tableHConcat_static hsep1 hsep2 hap (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ hsep1 _ _ ih1 ih2 hwfK _ _ hσ
    exact .t_tableHConcat_slush hsep1 (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsepS his hnmV _ _ _ ihTbl ihCol ihVals hwfK _ _ hσ
    exact .t_tableReplaceCol_static hsepS his hnmV (ihTbl hwfK hσ) (ihCol hwfK hσ) (ihVals hwfK hσ)
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihCol ihVals hwfK _ _ hσ
    exact .t_tableReplaceCol_slush hsepU hnmU (ihTbl hwfK hσ) (ihCol hwfK hσ) (ihVals hwfK hσ)
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ hsepS his _ _ ihTbl ihCol hwfK _ _ hσ
    exact .t_tableDrop_static hsepS his (ihTbl hwfK hσ) (ihCol hwfK hσ)
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU _ _ ihTbl ihCol hwfK _ _ hσ
    exact .t_tableDrop_slush hsepU hnmU (ihTbl hwfK hσ) (ihCol hwfK hσ)
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS his hap _ _ _ ihTbl ihOld ihNew hwfK _ _ hσ
    exact .t_tableRename_static hsepS his hap (ihTbl hwfK hσ) (ihOld hwfK hσ) (ihNew hwfK hσ)
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU _ _ _ ihTbl ihOld ihNew hwfK _ _ hσ
    exact .t_tableRename_slush hsepU hnmU (ihTbl hwfK hσ) (ihOld hwfK hσ) (ihNew hwfK hσ)
  case t_tableSelect_static =>
    intro _ _ _ _ _ colsExprs _ _ _ hsepS hne hpw hsel _ _ ihTbl ihCols hwfK _ σ hσ
    have hne' : substExprs Δ σ colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [substExprs]
    exact .t_tableSelect_static hsepS hne' hpw hsel (ihTbl hwfK hσ) (ihCols hwfK hσ)
  case t_tableSelect_slush =>
    intro _ _ _ _ _ colsExprs _ hne hsepU hnmU _ _ ihTbl ihCols hwfK _ σ hσ
    have hne' : substExprs Δ σ colsExprs ≠ [] := by
      cases colsExprs with | nil => exact absurd rfl hne | cons _ _ => simp [substExprs]
    have hc := ihCols hwfK hσ
    rw [← substExprs_length Δ σ colsExprs] at hc
    exact .t_tableSelect_slush hne' hsepU hnmU (ihTbl hwfK hσ) hc
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ _
    exact .t_refVal hloc hsep hf hnm
  case t_allocRef =>
    intro _ _ _ _ _ _ hsepT hfT hnmT _ ih hwfK _ _ hσ
    exact .t_allocRef hsepT hfT hnmT (ih hwfK hσ)
  case t_allocUninit =>
    intro _ _ _ _ _ hsepT hfT hnmT _ _ _ _
    exact .t_allocUninit hsepT hfT hnmT
  case t_deref =>
    intro _ _ _ _ _ _ _ ihe hwfK _ _ hσ
    exact .t_deref (ihe hwfK hσ)
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ihr ihv hwfK _ _ hσ
    exact .t_setRef (ihr hwfK hσ) (ihv hwfK hσ)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ _ _
    exact .t_arrVal hloc hsep hf hnm
  case t_rawArrayLit =>
    intro _ _ _ _ _ elems hsepT hfT hnmT _ ihArgs hwfK _ σ hσ
    have ha := ihArgs hwfK hσ
    rw [← substExprs_length Δ σ elems] at ha
    exact .t_rawArrayLit hsepT hfT hnmT ha
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ hsepT hfT hnmT _ _ ihI ihC hwfK _ _ hσ
    exact .t_rawArrayOf hsepT hfT hnmT (ihI hwfK hσ) (ihC hwfK hσ)
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ iha ihi hwfK _ _ hσ
    exact .t_rawArrayGet (iha hwfK hσ) (ihi hwfK hσ)
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ iha ihi ihv hwfK _ _ hσ
    exact .t_rawArraySet (iha hwfK hσ) (ihi hwfK hσ) (ihv hwfK hσ)
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha hwfK _ _ hσ
    exact .t_rawArrayLen (iha hwfK hσ)
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ _ _ _ _ hadt hvar hlen hsepA hfA hnmA _ ihArgs hwfK _ _ hσ
    exact .t_adtCtor hadt hvar hlen hsepA hfA hnmA (ihArgs hwfK hσ)
  case t_cases_exhaustive =>
    intro _ _ _ _ adtId _ _ _ _ adt hadt hlen hsepA hfA hnmA hsepR hfR _ _ hcov ihScrut ihBrs hwfK _ _ hσ
    exact .t_cases_exhaustive hadt hlen hsepA hfA hnmA hsepR hfR (ihScrut hwfK hσ) (ihBrs hwfK adtId hadt hσ)
      (by rw [branchesCoverAll_subst]; exact hcov)
  case t_cases_else =>
    intro _ _ _ _ adtId _ _ _ _ _ _ hadt hlen hsepA hfA hnmA hsepR hfR _ _ _ ihScrut ihBrs ihElse hwfK _ _ hσ
    exact .t_cases_else hadt hlen hsepA hfA hnmA hsepR hfR (ihScrut hwfK hσ) (ihBrs hwfK adtId hadt hσ)
      (ihElse hwfK hσ)
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ihe hwfK _ _ hσ
    exact .t_isAdt hlt (ihe hwfK hσ)
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ hadt hlt _ ihe hwfK _ _ hσ
    exact .t_isVariant hadt hlt (ihe hwfK hσ)
  case t_asTag =>
    intro _ _ _ _ _ _ _ hvalid _ _ ihs ihe hwfK _ _ hσ
    exact .t_asTag hvalid (ihs hwfK hσ) (ihe hwfK hσ)
  case t_app =>
    intro _ _ _ _ _ _ _ _ _ _ ihFn ihArgs hwfK _ _ hσ
    exact .t_app (ihFn hwfK hσ) (ihArgs hwfK hσ)
  case t_primApp =>
    intro _ _ _ _ _ _ _ _ hns hδ _ ihArgs hwfK _ _ hσ
    exact .t_primApp hns hδ (ihArgs hwfK hσ)
  case t_structEq2 =>
    intro _ _ _ _ _ _ _ _ _ _ heq2 hnoh hnm1 hnm2 _ _ ih1 ih2 hwfK _ _ hσ
    exact .t_structEq2 heq2 hnoh hnm1 hnm2 (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_structWithin3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ heq3 hnoh hnm1 hnm2 _ _ _ ihTol ih1 ih2 hwfK _ _ hσ
    exact .t_structWithin3 heq3 hnoh hnm1 hnm2 (ihTol hwfK hσ) (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ hstep _ ihArgs hwfK _ _ hσ
    exact .t_eqStep hstep (ihArgs hwfK hσ)
  case t_let =>
    intro _ _ _ _ ty _ _ _ hsepT hfT _ _ ihVal ihBody hwfK _ _ hσ
    exact .t_let hsepT hfT (ihVal hwfK hσ) (ihBody hwfK (substValid_liftN [ty] hσ))
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihc iht ihe hwfK _ _ hσ
    exact .t_if (ihc hwfK hσ) (iht hwfK hσ) (ihe hwfK hσ)
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 hwfK _ _ hσ
    exact .t_seq (ih1 hwfK hσ) (ih2 hwfK hσ)
  case t_sub =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih hwfK _ _ hσ
    exact .t_sub (ih hwfK hσ) hfT hsub
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ihb ihh hwfK _ _ hσ
    exact .t_tryCatch (ihb hwfK hσ) (ihh hwfK hσ)
  case t_raise =>
    intro _ _ _ _ _ _ ih hwfK _ _ hσ
    exact .t_raise (ih hwfK hσ)
  case t_refineCast =>
    intro _ _ _ _ _ _ _ unfolded _ _ _ hsepT hfT _ _ hri ihVal ihCond hwfK _ σ hσ
    exact .t_refineCast hsepT hfT (ihVal hwfK hσ) (ihCond hwfK (substValid_liftN [unfolded] hσ))
      (RefineSubstInv.cast_subst σ hri)
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ _ hri ihVal ihCond hwfK _ σ hσ
    exact .t_refineCheck (isVal_subst Δ σ hv0) hsepT hfT (ihVal hwfK hσ) (ihCond hwfK hσ)
      (RefineSubstInv.check_subst σ hri)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv0 hsepT hfT _ hri ihVal hwfK _ σ hσ
    exact .t_refine_val (isVal_subst Δ σ hv0) hsepT hfT (ihVal hwfK hσ)
      (RefineSubstInv.val_subst σ hri)
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih hwfK _ _ hσ
    exact .t_subsumption (ih hwfK hσ) hfT hsub
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes hwfK _ _ hσ
    exact .cons (ihe hwfK hσ) (ihes hwfK hσ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs hwfK _ _ hσ
    exact .cons (ihe hwfK hσ) (ihfs hwfK hσ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ ihr ihrs hwfK _ _ hσ
    exact .cons (ihr hwfK hσ) (ihrs hwfK hσ)
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihks hwfK _ _ hσ
    exact .cons (ihe hwfK hσ) (ihks hwfK hσ)
  case nil => intros; exact .nil
  case cons =>
    intro tvars0 ΓK0 ΓR0 _ pbs ps rt ss b bs hpb _ _ ihb ihbs hwfK R Γ0 Γ' σ hEq hσ
    subst hEq
    have hen := enterPolyBinders_substValid hwfAdts pbs R Γ0 Γ' hwfK hσ
    rcases h1 : enterPolyBinders tvars0 ΓK0 ΓR0 (R ++ Γ0) pbs with ⟨tv1, gk1, gr1, rec0⟩
    rcases h2 : enterPolyBinders tvars0 ΓK0 ΓR0 (R ++ Γ') pbs with ⟨tv1', gk1', gr1', rec'⟩
    rw [h1] at ihb hen
    rw [h2] at hen
    obtain ⟨rfl, rfl, rfl, hwk1, R1, G0, G', rfl, rfl, hlenR1, hsv⟩ := hen
    have hlift := substValid_liftN (ps ++ R1) hsv
    have hlenPR : (ps ++ R1).length = ps.length + R.length := by simp [hlenR1]
    rw [hlenPR, List.append_assoc, List.append_assoc] at hlift
    refine .cons hpb ?_ (ihbs hwfK R Γ0 Γ' σ rfl hσ)
    rw [h2]
    exact ihb hwk1 hlift
  case nil => intros; exact .nil
  case cons =>
    intro _ _ _ _ adt tyArgs _ vIdx _ _ vdecl hvar _ _ ihb ihr hwfK adtId hadt _ _ hσ
    have har : branchArity Δ adtId vIdx = (instantiateVariantFields vdecl tyArgs).length := by
      simp [branchArity, hadt, hvar, instantiateVariantFields]
    simp only [substBranches, har]
    exact .cons hvar (ihb hwfK (substValid_liftN (instantiateVariantFields vdecl tyArgs) hσ))
      (ihr hwfK adtId hadt hσ)
  exact ht

theorem hasTypeArgs_length {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty}, HasTypeArgs Δ D ST tvars ΓK ΓR Γ es ts → es.length = ts.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hs => congrArg (· + 1) (hasTypeArgs_length hs)

theorem hasTypeArgs_get {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {t : Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es ts → (hlt : i < es.length) → ts[i]? = some t →
      HasType Δ D ST tvars ΓK ΓR Γ es[i] t
  | [], _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, .cons he _, _, ht => by cases ht; exact he
  | _ :: _, _ :: _, _ + 1, _, .cons _ hs, hlt, ht =>
    hasTypeArgs_get hs (Nat.lt_of_succ_lt_succ hlt) ht

theorem hasTypeArgs_get? {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {e : Expr} {t : Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es ts → es[i]? = some e → ts[i]? = some t →
      HasType Δ D ST tvars ΓK ΓR Γ e t
  | [], _, _, _, _, .nil, he, _ => by simp at he
  | _ :: _, _ :: _, 0, _, _, .cons hhead _, he, ht => by cases he; cases ht; exact hhead
  | _ :: _, _ :: _, _ + 1, _, _, .cons _ hs, he, ht => hasTypeArgs_get? hs he ht

theorem substValid_env {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {vs : List Expr} {V : List Ty}
    (hvs : HasTypeArgs Δ D ST tvars ΓK ΓR Γ vs V) :
    SubstValid Δ D ST tvars ΓK ΓR (V ++ Γ) Γ (substEnv vs) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  have hlen : vs.length = V.length := hasTypeArgs_length hvs
  unfold substEnv
  split
  · rename_i hlt
    have hltV : i < V.length := hlen ▸ hlt
    simp only [hltV, ↓reduceIte] at hi
    exact hasTypeArgs_get hvs hlt hi
  · rename_i hge
    have hgeV : ¬ (i < V.length) := hlen ▸ hge
    simp [hgeV] at hi
    rw [hlen]
    exact .t_bvar hi

theorem typing_substList {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {vs : List Expr} {V : List Ty} {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ)
    (hwfK : WfKeyCtx ΓK = true)
    (hvs : HasTypeArgs Δ D ST tvars ΓK ΓR Γ vs V)
    (he : HasType Δ D ST tvars ΓK ΓR (V ++ Γ) e T) :
    HasType Δ D ST tvars ΓK ΓR Γ (substList Δ vs e) T :=
  typing_subst hwfAdts hwfK he (substValid_env hvs)

private theorem mkRecLams_typed_aux {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {sig : List RecSig} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hsepSig : SepTyList ΓK ΓR (sigRecTys sig) = true)
    (hfSig : freeFromList tvars ΓK.length ΓR.length (sigRecTys sig) = true)
    (hbodies : HasTypeBodies Δ D ST tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies) :
    ∀ (k : Nat) (ss : List RecSig),
      k + ss.length = sig.length →
      (∀ j s, ss[j]? = some s → sig[k + j]? = some s) →
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ
        ((List.range ss.length).map (fun j => Expr.recLam sig bodies (k + j) []))
        (sigRecTys ss)
  | _, [], _, _ => .nil
  | k, (pbs, ps, rt) :: ss, hsum, hget => by
    have hk : sig[k]? = some (pbs, ps, rt) := by
      have h0 := hget 0 (pbs, ps, rt) rfl
      simpa using h0
    have hgetRec : (sigRecTys sig)[k]? = some (wrapPolyBinders pbs (.arrow ps rt)) := by
      simp [sigRecTys, hk]
    have hhead : HasType Δ D ST tvars ΓK ΓR Γ (.recLam sig bodies k [])
        (wrapPolyBinders pbs (.arrow ps rt)) :=
      .t_recLam hlen hk hsepSig hfSig
        (sepTy_of_getElem hsepSig hgetRec) (freeFrom_of_getElem hfSig hgetRec) rfl hbodies
    have htail := mkRecLams_typed_aux hlen hsepSig hfSig hbodies (k + 1) ss
      (by simp at hsum; omega)
      (fun j s hj => by
        have hj' := hget (j + 1) s hj
        have hadd : k + (j + 1) = k + 1 + j := by omega
        rwa [← hadd])
    have hrng : List.range ((pbs, ps, rt) :: ss).length = 0 :: (List.range ss.length).map (· + 1) :=
      List.range_succ_eq_map
    simp only [hrng, List.map_cons, List.map_map, Nat.add_zero, sigRecTys]
    have hfn : ((fun j => Expr.recLam sig bodies (k + j) []) ∘ (· + 1)) =
        (fun j => Expr.recLam sig bodies (k + 1 + j) []) := by
      funext j; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]
    rw [hfn]
    exact .cons hhead htail

theorem mkRecLams_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {sig : List RecSig} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hsepSig : SepTyList ΓK ΓR (sigRecTys sig) = true)
    (hfSig : freeFromList tvars ΓK.length ΓR.length (sigRecTys sig) = true)
    (hbodies : HasTypeBodies Δ D ST tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies) :
    HasTypeArgs Δ D ST tvars ΓK ΓR Γ (mkRecLams sig bodies) (sigRecTys sig) := by
  have h := mkRecLams_typed_aux hlen hsepSig hfSig hbodies 0 sig (Nat.zero_add _) (fun _ _ hj => by simpa using hj)
  simpa [mkRecLams] using h

private theorem subHead_to_bot_of_sepTy {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SubHead t .bot → SepSub ΓK ΓR t .bot
  | .bot, _, _ => .sep_bot rfl
  | .union _ _, hsep, .sh_union_elim ha hb => by
    simp [SepTy] at hsep
    exact .sep_union_elim (subHead_to_bot_of_sepTy hsep.1 ha) (subHead_to_bot_of_sepTy hsep.2 hb)
  | .refine _ _ _ _, hsep, .sh_refine_unfold hu => by
    simp [SepTy] at hsep
    exact .sep_refine_unfold hsep.1 (subHead_to_bot_of_sepTy hsep.2 hu)

theorem sepSub_to_bot_of_sub_bot {ΓK ΓR : List (List ColKey)} {t : Ty}
    (hsep : SepTy ΓK ΓR t = true) (h : Sub t .bot) : SepSub ΓK ΓR t .bot :=
  subHead_to_bot_of_sepTy hsep (sub_to_subHead h)

private theorem subHead_meth_sub {s fn : Ty} :
    ∀ {u : Ty}, SubHead (.meth s fn) u → Sub (.meth s fn) u
  | .top, .sh_top hnm => .sub_top hnm
  | .meth _ _, .sh_meth hs hfn => .sub_meth hs hfn
  | .union _ _, .sh_union_l hl => .sub_union_l (subHead_meth_sub hl)
  | .union _ _, .sh_union_r hr => .sub_union_r (subHead_meth_sub hr)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .ref _, h | .rawArray _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .data _ _, h | .refine _ _ _ _, h => by
    cases h

theorem subHead_meth_not_noSurfaceMeth {s fn : Ty} :
    ∀ {T : Ty}, SubHead (.meth s fn) T → noSurfaceMeth T = true → False
  | .top, .sh_top hnm, _ => by simp [noSurfaceMeth] at hnm
  | .meth _ _, _, hnm => by simp [noSurfaceMeth] at hnm
  | .union _ _, .sh_union_l h1, hnm => by
    simp [noSurfaceMeth] at hnm
    exact subHead_meth_not_noSurfaceMeth h1 hnm.1
  | .union _ _, .sh_union_r h2, hnm => by
    simp [noSurfaceMeth] at hnm
    exact subHead_meth_not_noSurfaceMeth h2 hnm.2
  | .num, h, _ | .str, h, _ | .singStr _, h, _ | .bool, h, _ | .nothing, h, _ | .bot, h, _
  | .tvar _, h, _ | .arrow _ _, h, _ | .forall_ _, h, _ | .forallKey _ _, h, _ | .forallRow _ _, h, _
  | .mu _, h, _ | .tuple _, h, _ | .record _, h, _ | .openRec _, h, _ | .table _, h, _
  | .row _, h, _ | .ref _, h, _ | .rawArray _, h, _ | .data _ _, h, _ | .refine _ _ _ _, h, _ => by cases h

def SepRecFieldRel (ΓK ΓR : List (List ColKey)) (fs1 : List (PString × Ty)) (k : PString) (t2 : Ty) : Prop :=
  ∃ t1, lookupField fs1 k = some t1 ∧ SepSub ΓK ΓR t1 t2

theorem sepRecFieldRel_sub_right {ΓK ΓR : List (List ColKey)} {fs1 : List (PString × Ty)} {k : PString} {t2 t3 : Ty}
    (hrel : SepRecFieldRel ΓK ΓR fs1 k t2) (hsub : SepSub ΓK ΓR t2 t3) :
    SepRecFieldRel ΓK ΓR fs1 k t3 := by
  obtain ⟨t1, hlk, h1⟩ := hrel
  exact ⟨t1, hlk, .sep_trans h1 hsub⟩

theorem sepRecFieldRel_compose {ΓK ΓR : List (List ColKey)} {fs1 fs2 : List (PString × Ty)} {k : PString} {t3 : Ty}
    (hrel12 : ∀ k' t2', lookupField fs2 k' = some t2' → SepRecFieldRel ΓK ΓR fs1 k' t2')
    (hrel23 : SepRecFieldRel ΓK ΓR fs2 k t3) :
    SepRecFieldRel ΓK ΓR fs1 k t3 := by
  obtain ⟨t2, hlk2, hsub23⟩ := hrel23
  exact sepRecFieldRel_sub_right (hrel12 k t2 hlk2) hsub23

theorem sepRecFields_to_forall {ΓK ΓR : List (List ColKey)} :
    ∀ {fs1 fs2 : List (PString × Ty)}, SepRecFields ΓK ΓR fs1 fs2 →
      ∀ k t2, lookupField fs2 k = some t2 → SepRecFieldRel ΓK ΓR fs1 k t2
  | _, [], .nil, _, _, h => by simp [lookupField] at h
  | _, (k', _) :: _, .cons_keep hlk hsub hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact ⟨_, hlk, hsub⟩
    · exact sepRecFields_to_forall hrest k t2 h

theorem list_rel_to_sepRecFields {ΓK ΓR : List (List ColKey)} (fs1 : List (PString × Ty)) :
    ∀ (fs2 : List (PString × Ty)),
      (∀ p ∈ fs2, SepRecFieldRel ΓK ΓR fs1 p.1 p.2) → SepRecFields ΓK ΓR fs1 fs2
  | [], _ => .nil
  | (k, t2) :: rest, hall => by
    obtain ⟨_, hlk, hsub⟩ := hall (k, t2) List.mem_cons_self
    exact .cons_keep hlk hsub
      (list_rel_to_sepRecFields fs1 rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)))

def SepObjFieldRel (ΓK ΓR : List (List ColKey)) (fs1 : List (PString × Ty))
    (esFull : List (ColKey × Ty)) (k : PString) (t2 : Ty) : Prop :=
  ∃ t1, lookupField fs1 k = some t1 ∧
    (SepSub ΓK ΓR t1 t2 ∨
      ∃ selfTy fnTy, SepSub ΓK ΓR t1 (.meth selfTy fnTy) ∧
        ValidSelfSep ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy ∧
        SepSub ΓK ΓR fnTy t2)

theorem sepObjFieldRel_sub_right {ΓK ΓR : List (List ColKey)} {fs1 : List (PString × Ty)}
    {esFull : List (ColKey × Ty)} {k : PString} {t2 t3 : Ty}
    (hrel : SepObjFieldRel ΓK ΓR fs1 esFull k t2) (hsub : SepSub ΓK ΓR t2 t3) :
    SepObjFieldRel ΓK ΓR fs1 esFull k t3 := by
  rcases hrel with ⟨t1, hlk, h1 | ⟨selfTy, fnTy, hm, hv, ha⟩⟩
  · exact ⟨t1, hlk, Or.inl (.sep_trans h1 hsub)⟩
  · exact ⟨t1, hlk, Or.inr ⟨selfTy, fnTy, hm, hv, .sep_trans ha hsub⟩⟩

theorem sepObjFieldRel_compose_left {ΓK ΓR : List (List ColKey)} {fs1 fs2 : List (PString × Ty)}
    {esFull : List (ColKey × Ty)} {k : PString} {tFull : Ty}
    (hrel12 : ∀ k' t2', lookupField fs2 k' = some t2' → SepRecFieldRel ΓK ΓR fs1 k' t2')
    (hobj2 : SepObjFieldRel ΓK ΓR fs2 esFull k tFull) :
    SepObjFieldRel ΓK ΓR fs1 esFull k tFull := by
  rcases hobj2 with ⟨t2, hlk2, hsub | ⟨selfTy, fnTy, hm, hv, ha⟩⟩
  · obtain ⟨t1, hlk1, hs12⟩ := hrel12 k t2 hlk2
    exact ⟨t1, hlk1, Or.inl (.sep_trans hs12 hsub)⟩
  · obtain ⟨t1, hlk1, hs12⟩ := hrel12 k t2 hlk2
    exact ⟨t1, hlk1, Or.inr ⟨selfTy, fnTy, .sep_trans hs12 hm, hv, ha⟩⟩

theorem list_rel_to_sepLitKeyObj {ΓK ΓR : List (List ColKey)}
    (fs1 : List (PString × Ty)) (esFull : List (ColKey × Ty)) :
    ∀ (rem : List (ColKey × Ty)),
      (∀ ck t, (ck, t) ∈ rem → ∃ str, ck = .lit str ∧ SepObjFieldRel ΓK ΓR fs1 esFull str t) →
      SepLitKeyObj ΓK ΓR fs1 esFull rem
  | [], _ => .nil
  | (ck, t2) :: rest, hall => by
    obtain ⟨str, rfl, t1, hlk, hsub | ⟨selfTy, fnTy, hm, hv, ha⟩⟩ := hall ck t2 List.mem_cons_self
    · exact .cons_keep hlk hsub
        (list_rel_to_sepLitKeyObj fs1 esFull rest (fun c t hm' => hall c t (List.mem_cons_of_mem _ hm')))
    · rcases hv with hdir | ⟨muBody, hmu, hunf⟩
      · exact .cons_erase_direct hlk hm hdir ha
          (list_rel_to_sepLitKeyObj fs1 esFull rest (fun c t hm' => hall c t (List.mem_cons_of_mem _ hm')))
      · exact .cons_erase_mu hlk hm hmu hunf ha
          (list_rel_to_sepLitKeyObj fs1 esFull rest (fun c t hm' => hall c t (List.mem_cons_of_mem _ hm')))

private theorem subHead_meth_not_nonMethFieldTy {s fn : Ty} :
    ∀ {u : Ty}, SubHead (.meth s fn) u → nonMethFieldTy u = true → False
  | .top, _, hnm | .meth _ _, _, hnm => by simp [nonMethFieldTy] at hnm
  | .union _ _, .sh_union_l hl, hnm => by
    simp [nonMethFieldTy] at hnm
    exact subHead_meth_not_nonMethFieldTy hl hnm.1
  | .union _ _, .sh_union_r hr, hnm => by
    simp [nonMethFieldTy] at hnm
    exact subHead_meth_not_nonMethFieldTy hr hnm.2
  | .num, h, _ | .str, h, _ | .singStr _, h, _ | .bool, h, _ | .nothing, h, _ | .bot, h, _
  | .tvar _, h, _ | .arrow _ _, h, _ | .forall_ _, h, _ | .forallKey _ _, h, _ | .forallRow _ _, h, _
  | .mu _, h, _ | .tuple _, h, _ | .ref _, h, _ | .rawArray _, h, _ | .record _, h, _
  | .openRec _, h, _ | .table _, h, _ | .row _, h, _ | .data _ _, h, _ | .refine _ _ _ _, h, _ => by cases h

private theorem subHead_callable_not_nonMethFieldTy :
    ∀ {fn u : Ty}, isCallableMethFnTy fn = true → SubHead fn u → nonMethFieldTy u = true → False
  | _, .top, _, _, hnm | _, .arrow _ _, _, _, hnm
  | _, .forall_ _, _, _, hnm | _, .forallKey _ _, _, _, hnm | _, .forallRow _ _, _, _, hnm => by
    simp [nonMethFieldTy] at hnm
  | _, .union _ _, hc, .sh_union_l hl, hnm => by
    simp [nonMethFieldTy] at hnm
    exact subHead_callable_not_nonMethFieldTy hc hl hnm.1
  | _, .union _ _, hc, .sh_union_r hr, hnm => by
    simp [nonMethFieldTy] at hnm
    exact subHead_callable_not_nonMethFieldTy hc hr hnm.2
  | fn, .num, hc, h, _ | fn, .str, hc, h, _ | fn, .singStr _, hc, h, _ | fn, .bool, hc, h, _
  | fn, .nothing, hc, h, _ | fn, .bot, hc, h, _ | fn, .tvar _, hc, h, _ | fn, .meth _ _, hc, h, _
  | fn, .mu _, hc, h, _ | fn, .tuple _, hc, h, _ | fn, .ref _, hc, h, _ | fn, .rawArray _, hc, h, _
  | fn, .record _, hc, h, _ | fn, .openRec _, hc, h, _ | fn, .table _, hc, h, _ | fn, .row _, hc, h, _
  | fn, .data _ _, hc, h, _ | fn, .refine _ _ _ _, hc, h, _ => by
    cases fn <;> simp [isCallableMethFnTy] at hc <;> cases h

def SepSchemaRel (ΓK ΓR : List (List ColKey)) (s1 s2 : Schema) : Prop :=
  SepSchema ΓK ΓR s1 = true ∧
  SepSchema ΓK ΓR s2 = true ∧
  SubSchema s1 s2 ∧
  (∀ k2 t2, lookupColKey s2.entries k2 = some t2 →
    ∃ t1, lookupColKey s1.entries k2 = some t1 ∧ SepSub ΓK ΓR t1 t2) ∧
  (∀ u2, s2.tail = .slush u2 →
    (∀ k1 t1, lookupColKey s2.entries k1 = none → lookupColKey s1.entries k1 = some t1 → SepSub ΓK ΓR t1 u2) ∧
    SepTailSlush ΓK ΓR s1.tail u2)

theorem sepSchemaRel_refl {ΓK ΓR : List (List ColKey)} {s : Schema} (hs : SepSchema ΓK ΓR s = true) :
    SepSchemaRel ΓK ΓR s s := by
  have hkf : SepKeyFields ΓK ΓR s.entries = true := by
    cases s; simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
  refine ⟨hs, hs, .refl, (fun _ t2 hlk => ⟨t2, hlk, .sep_refl (sepTy_of_lookupColKey hkf hlk)⟩), ?_⟩
  intro u2 htl
  refine ⟨(fun _ _ hnone hsome => by rw [hnone] at hsome; cases hsome), ?_⟩
  cases s with
  | mk es tl ord =>
    simp [Schema.tail] at htl; subst htl
    simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs
    exact .slush (.sep_refl hs.1.2.1)

private theorem sepKeyLookup_to_forall {ΓK ΓR : List (List ColKey)} :
    ∀ {es1 es2 : List (ColKey × Ty)}, SepKeyLookup ΓK ΓR es1 es2 →
      ∀ k2 t2, (k2, t2) ∈ es2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2
  | _, [], .nil, _, _, hm => by cases hm
  | _, (_, _) :: _, .cons hlk hsub hrest, k2, t2, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk, hsub⟩
    | inr h => exact sepKeyLookup_to_forall hrest k2 t2 h

private theorem ordered_sepLookupColKey {ΓK ΓR : List (List ColKey)} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      es1.map Prod.fst = es2.map Prod.fst →
      SepCovList ΓK ΓR (es1.map Prod.snd) (es2.map Prod.snd) →
      ∀ k t2, lookupColKey es2 k = some t2 → ∃ t1, lookupColKey es1 k = some t1 ∧ SepSub ΓK ΓR t1 t2
  | [], [], _, _, _, _, hlk => by simp [lookupColKey] at hlk
  | _ :: _, [], hk, _, _, _, _ => by simp at hk
  | [], _ :: _, hk, _, _, _, _ => by simp at hk
  | (k1, _) :: r1, (k2, _) :: r2, hk, .cons hsub hcov, k, t2, hlk => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    simp only [lookupColKey] at hlk ⊢
    by_cases heq : (k1 == k) = true
    · simp [heq] at hlk ⊢; subst hlk; exact hsub
    · simp [heq] at hlk ⊢; exact ordered_sepLookupColKey hr_eq hcov k t2 hlk

private theorem sepSlushDropped_mem_inv {ΓK ΓR : List (List ColKey)} {es1 es2 : List (ColKey × Ty)} {u2 : Ty} :
    ∀ {rem : List (ColKey × Ty)},
      SepSlushDropped ΓK ΓR es1 es2 u2 rem →
      ∀ {k1 t0}, (k1, t0) ∈ rem → lookupColKey es2 k1 = none →
      ∃ t1, lookupColKey es1 k1 = some t1 ∧ SepSub ΓK ΓR t1 u2
  | [], .nil, _, _, hm, _ => by cases hm
  | (_, _) :: _, .cons_present hp hrest, _, _, hm, hnone => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; simp [hnone] at hp
    | inr h => exact sepSlushDropped_mem_inv hrest h hnone
  | (_, _) :: _, .cons_dropped _ hlk1 hsub hrest, _, _, hm, hnone => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk1, hsub⟩
    | inr h => exact sepSlushDropped_mem_inv hrest h hnone

theorem sepSchemaSub_to_rel {ΓK ΓR : List (List ColKey)} {s1 s2 : Schema}
    (hs : SepSchemaSub ΓK ΓR s1 s2) : SepSchemaRel ΓK ΓR s1 s2 := by
  have hsub : SubSchema s1 s2 := sub_table_inv (sepSub_to_sub (.sep_table hs))
  cases hs with
  | refl hsep => exact sepSchemaRel_refl hsep
  | ordered hs1 hs2 hk hcov =>
    exact ⟨hs1, hs2, hsub, ordered_sepLookupColKey hk hcov, fun _ h => by cases h⟩
  | unordered_closed hs1 hs2 _ hkl =>
    exact ⟨hs1, hs2, hsub, fun k2 t2 hlk2 => sepKeyLookup_to_forall hkl k2 t2 (lookupColKey_mem hlk2),
      fun _ h => by cases h⟩
  | unordered_rvar hs1 hs2 _ hkl =>
    exact ⟨hs1, hs2, hsub, fun k2 t2 hlk2 => sepKeyLookup_to_forall hkl k2 t2 (lookupColKey_mem hlk2),
      fun _ h => by cases h⟩
  | unordered_slush hs1 hs2 hkl hd htl =>
    refine ⟨hs1, hs2, hsub, fun k2 t2 hlk2 => sepKeyLookup_to_forall hkl k2 t2 (lookupColKey_mem hlk2), ?_⟩
    intro u2 hu2
    simp [Schema.tail] at hu2; subst hu2
    refine ⟨(fun k1 t1 hnone hlk1 => ?_), htl⟩
    simp only [Schema.entries] at hnone hlk1
    obtain ⟨t1', hlk1', hsub1⟩ := sepSlushDropped_mem_inv hd (lookupColKey_mem hlk1) hnone
    rw [hlk1] at hlk1'; cases hlk1'; exact hsub1

theorem sepSchemaRel_trans {ΓK ΓR : List (List ColKey)} {s1 s2 s3 : Schema}
    (h12 : SepSchemaRel ΓK ΓR s1 s2) (h23 : SepSchemaRel ΓK ΓR s2 s3) :
    SepSchemaRel ΓK ΓR s1 s3 := by
  refine ⟨h12.1, h23.2.1, subSchema_trans h12.2.2.1 h23.2.2.1, ?_, ?_⟩
  · intro k3 t3 hlk3
    obtain ⟨t2, hlk2, hs23⟩ := h23.2.2.2.1 k3 t3 hlk3
    obtain ⟨t1, hlk1, hs12⟩ := h12.2.2.2.1 k3 t2 hlk2
    exact ⟨t1, hlk1, .sep_trans hs12 hs23⟩
  · intro u3 hs3t
    obtain ⟨hdrop23, htl23⟩ := h23.2.2.2.2 u3 hs3t
    refine ⟨(fun k1 t1 hnone3 hlk1 => ?_), ?_⟩
    · cases hlk2 : lookupColKey s2.entries k1 with
      | some t2 =>
        obtain ⟨t1', hlk1', hs12⟩ := h12.2.2.2.1 k1 t2 hlk2
        rw [hlk1] at hlk1'; cases hlk1'
        exact .sep_trans hs12 (hdrop23 k1 t2 hnone3 hlk2)
      | none =>
        have hsub12 := h12.2.2.1
        cases hsub12 with
        | refl => rw [hlk1] at hlk2; cases hlk2
        | @ordered es1 es2 hk _ =>
          simp only [Schema.entries] at hlk1 hlk2
          have his : (lookupColKey es2 k1).isSome = true := by
            have hm1 := lookupColKey_mem hlk1
            have hk2 : k1 ∈ es2.map Prod.fst := hk ▸ List.mem_map.mpr ⟨(k1, t1), hm1, rfl⟩
            obtain ⟨⟨k2, v2⟩, hm2, heqk⟩ := List.mem_map.mp hk2
            simp at heqk; subst heqk
            exact isSome_lookupColKey_of_mem (p := (k2, v2)) hm2
          rw [hlk2] at his; cases his
        | unordered_closed hpres _ =>
          simp only [Schema.entries] at hlk1 hlk2
          have his := hpres (k1, t1) (lookupColKey_mem hlk1)
          rw [hlk2] at his; cases his
        | unordered_rvar hpres _ =>
          simp only [Schema.entries] at hlk1 hlk2
          have his := hpres (k1, t1) (lookupColKey_mem hlk1)
          rw [hlk2] at his; cases his
        | @unordered_slush _ _ _ _ u2 _ _ _ =>
          obtain ⟨hdrop12, _⟩ := h12.2.2.2.2 u2 rfl
          cases htl23 with
          | slush hu23 => exact .sep_trans (hdrop12 k1 t1 hlk2 hlk1) hu23
    · cases hs1t : s1.tail with
      | closed => exact .closed
      | slush u1 =>
        have hsub12 := h12.2.2.1
        rcases s1 with ⟨es1, tl1, ord1⟩
        simp [Schema.tail] at hs1t; subst hs1t
        cases hsub12 with
        | refl =>
          cases htl23 with
          | slush hu23 => exact .slush hu23
        | @unordered_slush _ _ _ _ u2 _ _ _ =>
          obtain ⟨_, htl12⟩ := h12.2.2.2.2 u2 rfl
          cases htl12 with
          | slush hu12 =>
            cases htl23 with
            | slush hu23 => exact .slush (.sep_trans hu12 hu23)
      | rvar r =>
        have hsub12 := h12.2.2.1
        rcases s1 with ⟨es1, tl1, ord1⟩
        simp [Schema.tail] at hs1t; subst hs1t
        cases hsub12 with
        | refl =>
          cases htl23 with
          | rvar htop23 => exact .rvar htop23
        | unordered_rvar _ _ =>
          cases htl23 with
          | rvar htop23 => exact .rvar htop23
        | @unordered_slush _ _ _ _ u2 _ _ _ =>
          obtain ⟨_, htl12⟩ := h12.2.2.2.2 u2 rfl
          cases htl12 with
          | rvar htop12 =>
            cases htl23 with
            | slush hu23 => exact .rvar (.sep_trans htop12 hu23)

def SepOpenSchemaRel (ΓK ΓR : List (List ColKey)) (s1 s2 : Schema) : Prop :=
  SepSchema ΓK ΓR s1 = true ∧
  SepSchema ΓK ΓR s2 = true ∧
  OpenSchemaSub s1 s2 ∧
  (s1.tail = .closed → s2.tail = .closed) ∧
  ((∀ k2 t2, lookupColKey s2.entries k2 = some t2 →
      ∃ t1, lookupColKey s1.entries k2 = some t1 ∧ SepSub ΓK ΓR t1 t2 ∧ SepSub ΓK ΓR t2 t1) ∨
   (s2.tail = .closed ∧
    ∀ k2 t2, lookupColKey s2.entries k2 = some t2 →
      ∃ t1 tMid, lookupColKey s1.entries k2 = some t1 ∧
        nonMethFieldTy tMid = true ∧ SepSub ΓK ΓR t1 tMid ∧ SepSub ΓK ΓR tMid t2))

theorem sepOpenSchemaRel_refl {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : SepSchema ΓK ΓR s = true) : SepOpenSchemaRel ΓK ΓR s s := by
  have hkf : SepKeyFields ΓK ΓR s.entries = true := by
    cases s; simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
  refine ⟨hs, hs, openSchemaSub_refl s, id, Or.inl (fun _ t2 hlk => ?_)⟩
  have ht2 := sepTy_of_lookupColKey hkf hlk
  exact ⟨t2, hlk, .sep_refl ht2, .sep_refl ht2⟩

theorem sepOpenSchemaRel_trans {ΓK ΓR : List (List ColKey)} {s1 s2 s3 : Schema}
    (h12 : SepOpenSchemaRel ΓK ΓR s1 s2) (h23 : SepOpenSchemaRel ΓK ΓR s2 s3) :
    SepOpenSchemaRel ΓK ΓR s1 s3 := by
  refine ⟨h12.1, h23.2.1, openSchemaSub_trans h12.2.2.1 h23.2.2.1,
    fun hc1 => h23.2.2.2.1 (h12.2.2.2.1 hc1), ?_⟩
  rcases h12.2.2.2.2 with hinv12 | ⟨hc2, hcov12⟩
  · rcases h23.2.2.2.2 with hinv23 | ⟨hc3, hcov23⟩
    · refine Or.inl (fun k3 t3 hlk3 => ?_)
      obtain ⟨t2, hlk2, hs23, hs32⟩ := hinv23 k3 t3 hlk3
      obtain ⟨t1, hlk1, hs12, hs21⟩ := hinv12 k3 t2 hlk2
      exact ⟨t1, hlk1, .sep_trans hs12 hs23, .sep_trans hs32 hs21⟩
    · refine Or.inr ⟨hc3, fun k3 t3 hlk3 => ?_⟩
      obtain ⟨t2, tMid, hlk2, hnm, hs2m, hms3⟩ := hcov23 k3 t3 hlk3
      obtain ⟨t1, hlk1, hs12, _⟩ := hinv12 k3 t2 hlk2
      exact ⟨t1, tMid, hlk1, hnm, .sep_trans hs12 hs2m, hms3⟩
  · rcases h23.2.2.2.2 with hinv23 | ⟨hc3, hcov23⟩
    · refine Or.inr ⟨h23.2.2.2.1 hc2, fun k3 t3 hlk3 => ?_⟩
      obtain ⟨t2, hlk2, hs23, _⟩ := hinv23 k3 t3 hlk3
      obtain ⟨t1, tMid, hlk1, hnm, hs1m, hms2⟩ := hcov12 k3 t2 hlk2
      exact ⟨t1, tMid, hlk1, hnm, hs1m, .sep_trans hms2 hs23⟩
    · refine Or.inr ⟨hc3, fun k3 t3 hlk3 => ?_⟩
      obtain ⟨t2, tMid2, hlk2, hnm2, hs2m, hms3⟩ := hcov23 k3 t3 hlk3
      obtain ⟨t1, tMid1, hlk1, _, hs1m, hms2⟩ := hcov12 k3 t2 hlk2
      exact ⟨t1, tMid2, hlk1, hnm2, .sep_trans hs1m (.sep_trans hms2 hs2m), hms3⟩

def SepRecToOpenRel (ΓK ΓR : List (List ColKey)) (fs1 : List (PString × Ty)) (s2 : Schema) : Prop :=
  s2.tail = .closed ∧
  ∃ esFull,
    SepSchema ΓK ΓR (.mk esFull .closed false) = true ∧
    (∀ ck t, (ck, t) ∈ esFull → ∃ str, ck = .lit str) ∧
    (∀ str tFull, lookupColKey esFull (.lit str) = some tFull →
      SepObjFieldRel ΓK ΓR fs1 esFull str tFull) ∧
    (∀ k2 t2, lookupColKey s2.entries k2 = some t2 →
      ∃ tFull, lookupColKey esFull k2 = some tFull ∧ SepSub ΓK ΓR tFull t2 ∧ SepSub ΓK ΓR t2 tFull)

inductive SepSubHead (ΓK ΓR : List (List ColKey)) : Ty → Ty → Prop where
  | ssh_bot {u} : SepTy ΓK ΓR u = true → SepSubHead ΓK ΓR .bot u
  | ssh_top {t} : SepTy ΓK ΓR t = true → noSurfaceMeth t = true → SepSubHead ΓK ΓR t .top
  | ssh_num : SepSubHead ΓK ΓR .num .num
  | ssh_str : SepSubHead ΓK ΓR .str .str
  | ssh_singStr {k} : SepSubHead ΓK ΓR (.singStr k) (.singStr k)
  | ssh_sing_str {k} : SepSubHead ΓK ΓR (.singStr k) .str
  | ssh_bool : SepSubHead ΓK ΓR .bool .bool
  | ssh_nothing : SepSubHead ΓK ΓR .nothing .nothing
  | ssh_tvar {i} : SepSubHead ΓK ΓR (.tvar i) (.tvar i)
  | ssh_arrow {ps1 ps2 r1 r2} :
      SepContraList ΓK ΓR ps1 ps2 →
      SepSub ΓK ΓR r1 r2 →
      SepSubHead ΓK ΓR (.arrow ps1 r1) (.arrow ps2 r2)
  | ssh_meth {s1 s2 fn1 fn2} :
      isCallableMethFnTy fn1 = true →
      isCallableMethFnTy fn2 = true →
      SepSub ΓK ΓR s2 s1 →
      SepSub ΓK ΓR fn1 fn2 →
      SepSubHead ΓK ΓR (.meth s1 fn1) (.meth s2 fn2)
  | ssh_forall {b1 b2} :
      SepSub ΓK ΓR b1 b2 →
      SepSubHead ΓK ΓR (.forall_ b1) (.forall_ b2)
  | ssh_forallKey {avoid b1 b2} :
      SepSub ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b1 b2 →
      SepSubHead ΓK ΓR (.forallKey avoid b1) (.forallKey avoid b2)
  | ssh_forallRow {avoid b1 b2} :
      SepSub ΓK (avoid :: ΓR) b1 b2 →
      SepSubHead ΓK ΓR (.forallRow avoid b1) (.forallRow avoid b2)
  | ssh_mu {b} :
      SepTy ΓK ΓR (.mu b) = true →
      SepSubHead ΓK ΓR (.mu b) (.mu b)
  | ssh_tuple {ts1 ts2} :
      SepCovList ΓK ΓR ts1 ts2 →
      SepSubHead ΓK ΓR (.tuple ts1) (.tuple ts2)
  | ssh_ref {t1 t2} :
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t1 →
      SepSubHead ΓK ΓR (.ref t1) (.ref t2)
  | ssh_rawArray {t1 t2} :
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t1 →
      SepSubHead ΓK ΓR (.rawArray t1) (.rawArray t2)
  | ssh_data {id args1 args2} :
      SepDataArgs ΓK ΓR args1 args2 →
      SepSubHead ΓK ΓR (.data id args1) (.data id args2)
  | ssh_refine_unfold {id args vas u t} :
      SepTyVars ΓK ΓR args = true →
      SepSubHead ΓK ΓR u t →
      SepSubHead ΓK ΓR (.refine id args vas u) t
  | ssh_refine_same {id args1 args2 vas1 vas2 u1 u2} :
      SepDataArgs ΓK ΓR args1 args2 →
      SepSub ΓK ΓR u1 u2 →
      SepSubHead ΓK ΓR u1 u2 →
      SepSubHead ΓK ΓR (.refine id args1 vas1 u1) (.refine id args2 vas2 u2)
  | ssh_record {fs1 fs2} :
      SepSub ΓK ΓR (.record fs1) (.record fs2) →
      (∀ k t2, lookupField fs2 k = some t2 → SepRecFieldRel ΓK ΓR fs1 k t2) →
      (∀ p ∈ fs2, p ∈ fs1 ∨ SepRecFieldRel ΓK ΓR fs1 p.1 p.2) →
      SepSubHead ΓK ΓR (.record fs1) (.record fs2)
  | ssh_table {s1 s2} :
      SepSchemaRel ΓK ΓR s1 s2 →
      SepSubHead ΓK ΓR (.table s1) (.table s2)
  | ssh_row {s1 s2} :
      SepSchema ΓK ΓR s1 = true →
      SepSchema ΓK ΓR s2 = true →
      SepSchemaRel ΓK ΓR (s1.withOrdered false) (s2.withOrdered false) →
      SepSubHead ΓK ΓR (.row s1) (.row s2)
  | ssh_open {s1 s2} :
      SepSub ΓK ΓR (.openRec s1) (.openRec s2) →
      SepOpenSchemaRel ΓK ΓR s1 s2 →
      SepSubHead ΓK ΓR (.openRec s1) (.openRec s2)
  | ssh_rec_to_open {fs1 s2} :
      SepSub ΓK ΓR (.record fs1) (.openRec s2) →
      SepRecToOpenRel ΓK ΓR fs1 s2 →
      SepSubHead ΓK ΓR (.record fs1) (.openRec s2)
  | ssh_open_to_rec {s1 fs2} :
      SepSub ΓK ΓR (.openRec s1) (.record fs2) →
      (∀ p ∈ fs2, ∃ t1 tMid, lookupColKey s1.entries (.lit p.1) = some t1 ∧
        nonMethFieldTy tMid = true ∧ SepSub ΓK ΓR t1 tMid ∧ SepSub ΓK ΓR tMid p.2) →
      SepSubHead ΓK ΓR (.openRec s1) (.record fs2)
  | ssh_union_l {t u1 u2} :
      SepTy ΓK ΓR u2 = true →
      SepSubHead ΓK ΓR t u1 →
      SepSubHead ΓK ΓR t (.union u1 u2)
  | ssh_union_r {t u1 u2} :
      SepTy ΓK ΓR u1 = true →
      SepSubHead ΓK ΓR t u2 →
      SepSubHead ΓK ΓR t (.union u1 u2)
  | ssh_union_elim {t1 t2 u} :
      SepSubHead ΓK ΓR t1 u →
      SepSubHead ΓK ΓR t2 u →
      SepSubHead ΓK ΓR (.union t1 t2) u

private theorem sepCovList_refl {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty}, SepTyList ΓK ΓR ts = true → SepCovList ΓK ΓR ts ts
  | [], _ => .nil
  | _ :: _, hs => by simp [SepTyList] at hs; exact .cons (.sep_refl hs.1) (sepCovList_refl hs.2)

private theorem sepContraList_refl {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty}, SepTyList ΓK ΓR ts = true → SepContraList ΓK ΓR ts ts
  | [], _ => .nil
  | _ :: _, hs => by simp [SepTyList] at hs; exact .cons (.sep_refl hs.1) (sepContraList_refl hs.2)

private theorem sepDataArgs_refl {ΓK ΓR : List (List ColKey)} :
    ∀ {as_ : List (Variance × Ty)}, SepTyVars ΓK ΓR as_ = true → SepDataArgs ΓK ΓR as_ as_
  | [], _ => .nil
  | (.cov, _) :: _, hs => by simp [SepTyVars] at hs; exact .cons_cov (.sep_refl hs.1) (sepDataArgs_refl hs.2)
  | (.contra, _) :: _, hs => by simp [SepTyVars] at hs; exact .cons_contra (.sep_refl hs.1) (sepDataArgs_refl hs.2)
  | (.inv, _) :: _, hs => by simp [SepTyVars] at hs; exact .cons_inv (.sep_refl hs.1) (.sep_refl hs.1) (sepDataArgs_refl hs.2)
  | (.bivar, _) :: _, hs => by simp [SepTyVars] at hs; exact .cons_bivar hs.1 hs.1 (sepDataArgs_refl hs.2)

private theorem sepCovList_trans {ΓK ΓR : List (List ColKey)} :
    ∀ {xs ys zs : List Ty}, SepCovList ΓK ΓR xs ys → SepCovList ΓK ΓR ys zs → SepCovList ΓK ΓR xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 => .cons (.sep_trans h1 h2) (sepCovList_trans hs1 hs2)

private theorem sepContraList_trans {ΓK ΓR : List (List ColKey)} :
    ∀ {xs ys zs : List Ty}, SepContraList ΓK ΓR xs ys → SepContraList ΓK ΓR ys zs → SepContraList ΓK ΓR xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 => .cons (.sep_trans h2 h1) (sepContraList_trans hs1 hs2)

private theorem sepDataArgs_trans {ΓK ΓR : List (List ColKey)} :
    ∀ {xs ys zs : List (Variance × Ty)}, SepDataArgs ΓK ΓR xs ys → SepDataArgs ΓK ΓR ys zs → SepDataArgs ΓK ΓR xs zs
  | [], [], [], .nil, .nil => .nil
  | _, _, _, .cons_cov s1 hs1, .cons_cov s2 hs2 => .cons_cov (.sep_trans s1 s2) (sepDataArgs_trans hs1 hs2)
  | _, _, _, .cons_contra s1 hs1, .cons_contra s2 hs2 => .cons_contra (.sep_trans s2 s1) (sepDataArgs_trans hs1 hs2)
  | _, _, _, .cons_inv s1a s1b hs1, .cons_inv s2a s2b hs2 =>
    .cons_inv (.sep_trans s1a s2a) (.sep_trans s2b s1b) (sepDataArgs_trans hs1 hs2)
  | _, _, _, .cons_bivar ht1 _ hs1, .cons_bivar _ ht3 hs2 => .cons_bivar ht1 ht3 (sepDataArgs_trans hs1 hs2)

theorem sepSubHead_sepTy {ΓK ΓR : List (List ColKey)} :
    ∀ {t u : Ty}, SepSubHead ΓK ΓR t u → SepTy ΓK ΓR t = true ∧ SepTy ΓK ΓR u = true
  | _, _, .ssh_bot hu => ⟨rfl, hu⟩
  | _, _, .ssh_top ht _ => ⟨ht, rfl⟩
  | _, _, .ssh_num | _, _, .ssh_str | _, _, .ssh_singStr | _, _, .ssh_sing_str
  | _, _, .ssh_bool | _, _, .ssh_nothing | _, _, .ssh_tvar => ⟨rfl, rfl⟩
  | _, _, .ssh_arrow hps hr => sepSub_sepTy (.sep_arrow hps hr)
  | _, _, .ssh_meth hc1 hc2 hs hfn => sepSub_sepTy (.sep_meth hc1 hc2 hs hfn)
  | _, _, .ssh_forall hb => sepSub_sepTy (.sep_forall hb)
  | _, _, .ssh_forallKey hb => sepSub_sepTy (.sep_forallKey hb)
  | _, _, .ssh_forallRow hb => sepSub_sepTy (.sep_forallRow hb)
  | _, _, .ssh_mu hm => ⟨hm, hm⟩
  | _, _, .ssh_tuple hts => sepSub_sepTy (.sep_tuple hts)
  | _, _, .ssh_ref h12 h21 => sepSub_sepTy (.sep_ref h12 h21)
  | _, _, .ssh_rawArray h12 h21 => sepSub_sepTy (.sep_rawArray h12 h21)
  | _, _, .ssh_data has => sepSub_sepTy (.sep_data has)
  | _, _, .ssh_refine_unfold hargs hu =>
    let ih := sepSubHead_sepTy hu
    ⟨by simp [SepTy, hargs, ih.1], ih.2⟩
  | _, _, .ssh_refine_same has hsub _ => sepSub_sepTy (.sep_refine_same has hsub)
  | _, _, .ssh_record hsub _ _ => sepSub_sepTy hsub
  | _, _, .ssh_table hrel => ⟨hrel.1, hrel.2.1⟩
  | _, _, .ssh_row hs1 hs2 _ => ⟨hs1, hs2⟩
  | _, _, .ssh_open hsub _ => sepSub_sepTy hsub
  | _, _, .ssh_rec_to_open hsub _ => sepSub_sepTy hsub
  | _, _, .ssh_open_to_rec hsub _ => sepSub_sepTy hsub
  | _, _, .ssh_union_l hu2 h1 =>
    let ih := sepSubHead_sepTy h1
    ⟨ih.1, by simp [SepTy, ih.2, hu2]⟩
  | _, _, .ssh_union_r hu1 h2 =>
    let ih := sepSubHead_sepTy h2
    ⟨ih.1, by simp [SepTy, hu1, ih.2]⟩
  | _, _, .ssh_union_elim h1 h2 =>
    let ih1 := sepSubHead_sepTy h1
    let ih2 := sepSubHead_sepTy h2
    ⟨by simp [SepTy, ih1.1, ih2.1], ih1.2⟩

theorem sepSubHead_refl {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepSubHead ΓK ΓR t t
  | .num, _ => .ssh_num
  | .str, _ => .ssh_str
  | .singStr _, _ => .ssh_singStr
  | .bool, _ => .ssh_bool
  | .nothing, _ => .ssh_nothing
  | .top, _ => .ssh_top rfl rfl
  | .bot, _ => .ssh_bot rfl
  | .tvar _, _ => .ssh_tvar
  | .arrow _ _, hs => by
    simp [SepTy] at hs
    exact .ssh_arrow (sepContraList_refl hs.1) (.sep_refl hs.2)
  | .meth _ _, hs => by
    simp [SepTy] at hs
    exact .ssh_meth hs.2 hs.2 (.sep_refl hs.1.1) (.sep_refl hs.1.2)
  | .forall_ _, hs => .ssh_forall (.sep_refl hs)
  | .forallKey _ _, hs => .ssh_forallKey (.sep_refl hs)
  | .forallRow _ _, hs => .ssh_forallRow (.sep_refl hs)
  | .mu _, hs => .ssh_mu hs
  | .tuple _, hs => .ssh_tuple (sepCovList_refl hs)
  | .ref _, hs => .ssh_ref (.sep_refl hs) (.sep_refl hs)
  | .rawArray _, hs => .ssh_rawArray (.sep_refl hs) (.sep_refl hs)
  | .data _ _, hs => .ssh_data (sepDataArgs_refl hs)
  | .refine _ _ _ _, hs => by
    simp [SepTy] at hs
    exact .ssh_refine_same (sepDataArgs_refl hs.1) (.sep_refl hs.2) (sepSubHead_refl hs.2)
  | .record fs, hs =>
    .ssh_record (.sep_refl hs)
      (fun _ t2 hlk => ⟨t2, hlk, .sep_refl (sepTy_of_lookupField hs hlk)⟩)
      (fun _ hp => Or.inl hp)
  | .openRec s, hs => .ssh_open (.sep_refl hs) (sepOpenSchemaRel_refl hs)
  | .table _, hs => .ssh_table (sepSchemaRel_refl hs)
  | .row _, hs => .ssh_row hs hs (sepSchemaRel_refl (sepSchema_withOrdered hs))
  | .union t1 t2, hs => by
    simp [SepTy] at hs
    exact .ssh_union_elim (.ssh_union_l hs.2 (sepSubHead_refl hs.1)) (.ssh_union_r hs.1 (sepSubHead_refl hs.2))

private def isNonBotNonUnionS : Ty → Bool
  | .bot => false
  | .union _ _ => false
  | .refine _ _ _ _ => false
  | _ => true

private def unionSizeS : Ty → Nat
  | .union a b => 1 + unionSizeS a + unionSizeS b
  | .refine _ _ _ u => 1 + unionSizeS u
  | _ => 0

private theorem sepSubHead_noSurfaceMeth_left {ΓK ΓR : List (List ColKey)} :
    ∀ {t u : Ty}, SepSubHead ΓK ΓR t u → noSurfaceMeth u = true → noSurfaceMeth t = true
  | _, .top, .ssh_top _ hnm, _ => hnm
  | .meth _ _, .meth _ _, .ssh_meth _ _ _ _, hnm => by simp [noSurfaceMeth] at hnm
  | .refine _ _ _ u, v, .ssh_refine_unfold _ hu, hnm =>
    sepSubHead_noSurfaceMeth_left (t := u) (u := v) hu hnm
  | .refine _ _ _ u1, .refine _ _ _ u2, .ssh_refine_same _ _ hsh, hnm =>
    sepSubHead_noSurfaceMeth_left (t := u1) (u := u2) hsh hnm
  | _, .union _ _, .ssh_union_l _ hl, hnm => by
    simp [noSurfaceMeth] at hnm
    exact sepSubHead_noSurfaceMeth_left hl hnm.1
  | _, .union _ _, .ssh_union_r _ hr, hnm => by
    simp [noSurfaceMeth] at hnm
    exact sepSubHead_noSurfaceMeth_left hr hnm.2
  | .union _ _, _, .ssh_union_elim ha hb, hnm => by
    simp [noSurfaceMeth, sepSubHead_noSurfaceMeth_left ha hnm, sepSubHead_noSurfaceMeth_left hb hnm]
  | .bot, _, _, _ | .num, _, _, _ | .str, _, _, _ | .singStr _, _, _, _ | .bool, _, _, _
  | .nothing, _, _, _ | .top, _, _, _ | .tvar _, _, _, _ | .arrow _ _, _, _, _
  | .forall_ _, _, _, _ | .forallKey _ _, _, _, _ | .forallRow _ _, _, _, _ | .mu _, _, _, _
  | .tuple _, _, _, _ | .ref _, _, _, _ | .rawArray _, _, _, _ | .data _ _, _, _, _
  | .record _, _, _, _ | .table _, _, _, _ | .row _, _, _, _ | .openRec _, _, _, _ => rfl

private theorem sepSubHead_union_r1 {ΓK ΓR : List (List ColKey)} {u1 u2 : Ty} (hu2 : SepTy ΓK ΓR u2 = true) :
    ∀ {t : Ty}, SepSubHead ΓK ΓR t u1 → SepSubHead ΓK ΓR t (.union u1 u2)
  | .union _ _, .ssh_union_elim ha hb => .ssh_union_elim (sepSubHead_union_r1 hu2 ha) (sepSubHead_union_r1 hu2 hb)
  | .union _ _, .ssh_union_l h1b hl => .ssh_union_l hu2 (.ssh_union_l h1b hl)
  | .union _ _, .ssh_union_r h1a hr => .ssh_union_l hu2 (.ssh_union_r h1a hr)
  | .union _ _, .ssh_top ht hnm => .ssh_union_l hu2 (.ssh_top ht hnm)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .ref _, h | .rawArray _, h | .record _, h | .openRec _, h | .table _, h | .row _, h
  | .data _ _, h | .refine _ _ _ _, h =>
    .ssh_union_l hu2 h

private theorem sepSubHead_union_r2 {ΓK ΓR : List (List ColKey)} {u1 u2 : Ty} (hu1 : SepTy ΓK ΓR u1 = true) :
    ∀ {t : Ty}, SepSubHead ΓK ΓR t u2 → SepSubHead ΓK ΓR t (.union u1 u2)
  | .union _ _, .ssh_union_elim ha hb => .ssh_union_elim (sepSubHead_union_r2 hu1 ha) (sepSubHead_union_r2 hu1 hb)
  | .union _ _, .ssh_union_l h2b hl => .ssh_union_r hu1 (.ssh_union_l h2b hl)
  | .union _ _, .ssh_union_r h2a hr => .ssh_union_r hu1 (.ssh_union_r h2a hr)
  | .union _ _, .ssh_top ht hnm => .ssh_union_r hu1 (.ssh_top ht hnm)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .ref _, h | .rawArray _, h | .record _, h | .openRec _, h | .table _, h | .row _, h
  | .data _ _, h | .refine _ _ _ _, h =>
    .ssh_union_r hu1 h

private theorem sepOpenSchemaRel_lookup {ΓK ΓR : List (List ColKey)} {s1 s2 : Schema}
    (hop : SepOpenSchemaRel ΓK ΓR s1 s2) {k2 : ColKey} {t2 : Ty}
    (hlk2 : lookupColKey s2.entries k2 = some t2) :
    ∃ t1, lookupColKey s1.entries k2 = some t1 ∧ SepSub ΓK ΓR t1 t2 := by
  rcases hop.2.2.2.2 with hinv | ⟨_, hcov⟩
  · obtain ⟨t1, hlk1, hs12, _⟩ := hinv k2 t2 hlk2
    exact ⟨t1, hlk1, hs12⟩
  · obtain ⟨t1, _, hlk1, _, hs1m, hms2⟩ := hcov k2 t2 hlk2
    exact ⟨t1, hlk1, .sep_trans hs1m hms2⟩

private theorem sepSubHead_trans_aux {ΓK ΓR : List (List ColKey)} :
    ∀ n : Nat, ∀ t1 t2 t3 : Ty,
      1 + unionSizeS t1 + unionSizeS t2 + unionSizeS t3 ≤ n →
      SepSubHead ΓK ΓR t1 t2 → SepSubHead ΓK ΓR t2 t3 → SepSubHead ΓK ΓR t1 t3
  | 0, _, _, _, hsz, _, _ => by omega
  | n + 1, t1, t2, t3, hsz, h12, h23 => by
    have ih := sepSubHead_trans_aux (ΓK := ΓK) (ΓR := ΓR) n
    have hsep1 := (sepSubHead_sepTy h12).1
    have hsep3 := (sepSubHead_sepTy h23).2
    cases hnb1 : isNonBotNonUnionS t1 with
    | false =>
      cases t1 with
      | bot => exact .ssh_bot hsep3
      | union a b =>
        simp [SepTy] at hsep1
        cases h12 with
        | ssh_union_elim ha hb =>
          exact .ssh_union_elim
            (ih a t2 t3 (by simp only [unionSizeS] at hsz; omega) ha h23)
            (ih b t2 t3 (by simp only [unionSizeS] at hsz; omega) hb h23)
        | ssh_top _ hnm =>
          simp [noSurfaceMeth] at hnm
          exact .ssh_union_elim
            (ih a .top t3 (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_top hsep1.1 hnm.1) h23)
            (ih b .top t3 (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_top hsep1.2 hnm.2) h23)
        | ssh_union_l hu2 h1 =>
          cases h23 with
          | ssh_top _ hnm2 =>
            exact .ssh_top (by simp [SepTy, hsep1.1, hsep1.2]) (sepSubHead_noSurfaceMeth_left (.ssh_union_l hu2 h1) hnm2)
          | ssh_union_l hu3b hu3a =>
            exact sepSubHead_union_r1 hu3b (ih (.union a b) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_l hu2 h1) hu3a)
          | ssh_union_r hu3a hu3b =>
            exact sepSubHead_union_r2 hu3a (ih (.union a b) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_l hu2 h1) hu3b)
          | ssh_union_elim hm1 _ =>
            exact ih (.union a b) _ t3 (by simp only [unionSizeS] at hsz ⊢; omega) h1 hm1
        | ssh_union_r hu1 h2 =>
          cases h23 with
          | ssh_top _ hnm2 =>
            exact .ssh_top (by simp [SepTy, hsep1.1, hsep1.2]) (sepSubHead_noSurfaceMeth_left (.ssh_union_r hu1 h2) hnm2)
          | ssh_union_l hu3b hu3a =>
            exact sepSubHead_union_r1 hu3b (ih (.union a b) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_r hu1 h2) hu3a)
          | ssh_union_r hu3a hu3b =>
            exact sepSubHead_union_r2 hu3a (ih (.union a b) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_r hu1 h2) hu3b)
          | ssh_union_elim _ hm2 =>
            exact ih (.union a b) _ t3 (by simp only [unionSizeS] at hsz ⊢; omega) h2 hm2
      | refine id1 as1 va1 u1 =>
        simp [SepTy] at hsep1
        cases h12 with
        | ssh_refine_unfold has1 hu1 =>
          exact .ssh_refine_unfold has1 (ih u1 t2 t3 (by simp only [unionSizeS] at hsz; omega) hu1 h23)
        | ssh_top _ hnm =>
          exact .ssh_refine_unfold hsep1.1
            (ih u1 .top t3 (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_top hsep1.2 hnm) h23)
        | ssh_union_l hu2 h1 =>
          cases h23 with
          | ssh_top _ hnm2 =>
            exact .ssh_top (by simp [SepTy, hsep1.1, hsep1.2]) (sepSubHead_noSurfaceMeth_left (.ssh_union_l hu2 h1) hnm2)
          | ssh_union_l hu3b hu3a =>
            exact .ssh_union_l hu3b (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_l hu2 h1) hu3a)
          | ssh_union_r hu3a hu3b =>
            exact .ssh_union_r hu3a (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_l hu2 h1) hu3b)
          | ssh_union_elim hm1 _ =>
            exact ih (.refine id1 as1 va1 u1) _ t3 (by simp only [unionSizeS] at hsz ⊢; omega) h1 hm1
        | ssh_union_r hu1 h2 =>
          cases h23 with
          | ssh_top _ hnm2 =>
            exact .ssh_top (by simp [SepTy, hsep1.1, hsep1.2]) (sepSubHead_noSurfaceMeth_left (.ssh_union_r hu1 h2) hnm2)
          | ssh_union_l hu3b hu3a =>
            exact .ssh_union_l hu3b (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_r hu1 h2) hu3a)
          | ssh_union_r hu3a hu3b =>
            exact .ssh_union_r hu3a (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega) (.ssh_union_r hu1 h2) hu3b)
          | ssh_union_elim _ hm2 =>
            exact ih (.refine id1 as1 va1 u1) _ t3 (by simp only [unionSizeS] at hsz ⊢; omega) h2 hm2
        | ssh_refine_same has12 hsub12 hsh12 =>
          cases h23 with
          | ssh_top _ hnm2 =>
            exact .ssh_top (by simp [SepTy, hsep1.1, hsep1.2])
              (sepSubHead_noSurfaceMeth_left (.ssh_refine_same has12 hsub12 hsh12) hnm2)
          | ssh_union_l hu3b hu3a =>
            exact .ssh_union_l hu3b (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega)
              (.ssh_refine_same has12 hsub12 hsh12) hu3a)
          | ssh_union_r hu3a hu3b =>
            exact .ssh_union_r hu3a (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSizeS] at hsz ⊢; omega)
              (.ssh_refine_same has12 hsub12 hsh12) hu3b)
          | ssh_refine_unfold _ hu23 =>
            exact .ssh_refine_unfold hsep1.1 (ih u1 _ t3 (by simp only [unionSizeS] at hsz; omega) hsh12 hu23)
          | ssh_refine_same has23 hsub23 hsh23 =>
            exact .ssh_refine_same (sepDataArgs_trans has12 has23) (.sep_trans hsub12 hsub23)
              (ih u1 _ _ (by simp only [unionSizeS] at hsz; omega) hsh12 hsh23)
      | _ => simp [isNonBotNonUnionS] at hnb1
    | true =>
      cases h23 with
      | ssh_top _ hnm2 => exact .ssh_top hsep1 (sepSubHead_noSurfaceMeth_left h12 hnm2)
      | ssh_union_l hu3b hu3a =>
        exact sepSubHead_union_r1 hu3b (ih t1 t2 _ (by simp only [unionSizeS] at hsz; omega) h12 hu3a)
      | ssh_union_r hu3a hu3b =>
        exact sepSubHead_union_r2 hu3a (ih t1 t2 _ (by simp only [unionSizeS] at hsz; omega) h12 hu3b)
      | ssh_union_elim hm1 hm2 =>
        cases h12 with
        | ssh_union_l _ h1 =>
          exact ih t1 _ t3 (by simp only [unionSizeS] at hsz; omega) h1 hm1
        | ssh_union_r _ h2 =>
          exact ih t1 _ t3 (by simp only [unionSizeS] at hsz; omega) h2 hm2
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_refine_unfold _ _ | ssh_refine_same _ _ _ =>
        cases h12 <;> simp [isNonBotNonUnionS] at hnb1
      | ssh_bot _ => cases h12 <;> simp [isNonBotNonUnionS] at hnb1
      | ssh_num => cases h12 <;> simp [isNonBotNonUnionS] at hnb1; exact .ssh_num
      | ssh_str =>
        cases h12 with
        | ssh_str => exact .ssh_str
        | ssh_sing_str => exact .ssh_sing_str
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_singStr =>
        cases h12 with
        | ssh_singStr => exact .ssh_singStr
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_sing_str =>
        cases h12 with
        | ssh_singStr => exact .ssh_sing_str
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_bool => cases h12 <;> simp [isNonBotNonUnionS] at hnb1; exact .ssh_bool
      | ssh_nothing => cases h12 <;> simp [isNonBotNonUnionS] at hnb1; exact .ssh_nothing
      | ssh_tvar => cases h12 <;> simp [isNonBotNonUnionS] at hnb1; exact .ssh_tvar
      | ssh_mu hm => cases h12 <;> simp [isNonBotNonUnionS] at hnb1; exact .ssh_mu hm
      | ssh_forall hb23 =>
        cases h12 with
        | ssh_forall hb12 => exact .ssh_forall (.sep_trans hb12 hb23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_forallKey hb23 =>
        cases h12 with
        | ssh_forallKey hb12 => exact .ssh_forallKey (.sep_trans hb12 hb23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_forallRow hb23 =>
        cases h12 with
        | ssh_forallRow hb12 => exact .ssh_forallRow (.sep_trans hb12 hb23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_arrow hps23 hr23 =>
        cases h12 with
        | ssh_arrow hps12 hr12 =>
          exact .ssh_arrow (sepContraList_trans hps12 hps23) (.sep_trans hr12 hr23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_meth hc2 hc3 hs23 hfn23 =>
        cases h12 with
        | ssh_meth hc1 _ hs12 hfn12 =>
          exact .ssh_meth hc1 hc3 (.sep_trans hs23 hs12) (.sep_trans hfn12 hfn23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_tuple hts23 =>
        cases h12 with
        | ssh_tuple hts12 => exact .ssh_tuple (sepCovList_trans hts12 hts23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_ref h23a h23b =>
        cases h12 with
        | ssh_ref h12a h12b => exact .ssh_ref (.sep_trans h12a h23a) (.sep_trans h23b h12b)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_rawArray h23a h23b =>
        cases h12 with
        | ssh_rawArray h12a h12b => exact .ssh_rawArray (.sep_trans h12a h23a) (.sep_trans h23b h12b)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_data has23 =>
        cases h12 with
        | ssh_data has12 => exact .ssh_data (sepDataArgs_trans has12 has23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_table hs23 =>
        cases h12 with
        | ssh_table hs12 => exact .ssh_table (sepSchemaRel_trans hs12 hs23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | ssh_row _ hs3 hr23 =>
        cases h12 with
        | ssh_row hs1 _ hr12 => exact .ssh_row hs1 hs3 (sepSchemaRel_trans hr12 hr23)
        | _ => simp [isNonBotNonUnionS] at hnb1
      | @ssh_record _ fs3 hsub23 hrel23 hmem23 =>
        cases h12 with
        | ssh_record hsub12 hrel12 hmem12 =>
          refine .ssh_record (.sep_trans hsub12 hsub23)
            (fun k t3Field hlk3 => sepRecFieldRel_compose hrel12 (hrel23 k t3Field hlk3))
            (fun p hp3 => ?_)
          rcases hmem23 p hp3 with hp2 | hr23
          · exact hmem12 p hp2
          · exact Or.inr (sepRecFieldRel_compose hrel12 hr23)
        | ssh_open_to_rec hsub12 hmem12 =>
          refine .ssh_open_to_rec (.sep_trans hsub12 hsub23) (fun p hp3 => ?_)
          rcases hmem23 p hp3 with hp2 | ⟨t2Field, hlk2, hs23⟩
          · exact hmem12 p hp2
          · obtain ⟨t1Field, tMid, hlk1, hnm, hs1m, hms2⟩ := hmem12 (p.1, t2Field) (lookupField_mem hlk2)
            exact ⟨t1Field, tMid, hlk1, hnm, hs1m, .sep_trans hms2 hs23⟩
        | _ => simp [isNonBotNonUnionS] at hnb1
      | @ssh_open _ s3 hsub23 hop23 =>
        cases h12 with
        | ssh_open hsub12 hop12 =>
          exact .ssh_open (.sep_trans hsub12 hsub23) (sepOpenSchemaRel_trans hop12 hop23)
        | ssh_rec_to_open hsub12 hrto12 =>
          obtain ⟨hc2, esFull, hsepFull, hlitFull, hobj12, hinv12⟩ := hrto12
          rcases hop23.2.2.2.2 with hinv23 | ⟨hc3, hcov23⟩
          · refine .ssh_rec_to_open (.sep_trans hsub12 hsub23)
              ⟨hop23.2.2.2.1 hc2, esFull, hsepFull, hlitFull, hobj12, fun k3 t3Field hlk3 => ?_⟩
            obtain ⟨t2Field, hlk2, hs23, hs32⟩ := hinv23 k3 t3Field hlk3
            obtain ⟨tFull, hlkF, hsF2, hs2F⟩ := hinv12 k3 t2Field hlk2
            exact ⟨tFull, hlkF, .sep_trans hsF2 hs23, .sep_trans hs32 hs2F⟩
          · have hsep3u : SepSchema ΓK ΓR (.mk s3.entries .closed false) = true := by
              have h3 := sepSchema_withOrdered hsep3
              cases s3 with
              | mk es3 tl3 ord3 =>
                simp [Schema.tail] at hc3; subst hc3; exact h3
            have hkf3 : SepKeyFields ΓK ΓR s3.entries = true := by
              simp only [SepSchema, Bool.and_eq_true] at hsep3u; exact hsep3u.1.1.2
            refine .ssh_rec_to_open (.sep_trans hsub12 hsub23)
              ⟨hc3, s3.entries, hsep3u, ?_, ?_, ?_⟩
            · intro ck t hmem3
              obtain ⟨t3', hlk3'⟩ := lookupColKey_some_of_mem hmem3
              obtain ⟨t2Field, _, hlk2, _, _, _⟩ := hcov23 ck t3' hlk3'
              obtain ⟨tFull, hlkF, _, _⟩ := hinv12 ck t2Field hlk2
              exact hlitFull ck tFull (lookupColKey_mem hlkF)
            · intro str t3Field hlk3
              obtain ⟨t2Field, tMid, hlk2, hnmMid, hs2m, hms3⟩ := hcov23 (.lit str) t3Field hlk3
              obtain ⟨tFull, hlkF, hsF2, _⟩ := hinv12 (.lit str) t2Field hlk2
              rcases hobj12 str tFull hlkF with ⟨t1Field, hlk1, hs1F | ⟨_, fn1, hm1, _, haF⟩⟩
              · exact ⟨t1Field, hlk1, Or.inl (.sep_trans hs1F (.sep_trans hsF2 (.sep_trans hs2m hms3)))⟩
              · have hcall : isCallableMethFnTy fn1 = true := by
                  have hsm := (sepSub_sepTy hm1).2
                  simp [SepTy] at hsm; exact hsm.2
                exact False.elim (subHead_callable_not_nonMethFieldTy hcall
                  (sub_to_subHead (sepSub_to_sub (.sep_trans haF (.sep_trans hsF2 hs2m)))) hnmMid)
            · intro k3 t3Field hlk3
              have ht3 := sepTy_of_lookupColKey hkf3 hlk3
              exact ⟨t3Field, hlk3, .sep_refl ht3, .sep_refl ht3⟩
        | _ => simp [isNonBotNonUnionS] at hnb1
      | @ssh_rec_to_open _ s3 hsub23 hrto23 =>
        cases h12 with
        | ssh_record hsub12 hrel12 _ =>
          obtain ⟨hc3, esFull, hsepFull, hlitFull, hobj23, hinv23⟩ := hrto23
          refine .ssh_rec_to_open (.sep_trans hsub12 hsub23)
            ⟨hc3, esFull, hsepFull, hlitFull,
              fun str tFull hlkF => sepObjFieldRel_compose_left hrel12 (hobj23 str tFull hlkF),
              hinv23⟩
        | @ssh_open_to_rec s1 _ hsub12 hmem12 =>
          obtain ⟨hc3, esFull, _, hlitFull, hobj23, hinv23⟩ := hrto23
          have hkf3 : SepKeyFields ΓK ΓR s3.entries = true := by
            cases s3; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsep3; exact hsep3.1.1.2
          have hcov13 : ∀ k3 t3Field, lookupColKey s3.entries k3 = some t3Field →
              ∃ t1Field tMid, lookupColKey s1.entries k3 = some t1Field ∧
                nonMethFieldTy tMid = true ∧ SepSub ΓK ΓR t1Field tMid ∧ SepSub ΓK ΓR tMid t3Field := by
            intro k3 t3Field hlk3
            obtain ⟨tFull, hlkF, hsF3, _⟩ := hinv23 k3 t3Field hlk3
            obtain ⟨str3, rfl⟩ := hlitFull k3 tFull (lookupColKey_mem hlkF)
            rcases hobj23 str3 tFull hlkF with ⟨t2Field, hlk2, hs2F | ⟨_, _, hm2, _, _⟩⟩
            · obtain ⟨t1Field, tMid, hlk1, hnm, hs1m, hms2⟩ := hmem12 (str3, t2Field) (lookupField_mem hlk2)
              exact ⟨t1Field, tMid, hlk1, hnm, hs1m, .sep_trans hms2 (.sep_trans hs2F hsF3)⟩
            · obtain ⟨t1Field, tMid, hlk1, hnm, hs1m, hms2⟩ := hmem12 (str3, t2Field) (lookupField_mem hlk2)
              have hbot : Sub tMid .bot := sub_to_meth_of_noSurfaceMeth
                (.sub_trans (sepSub_to_sub hms2) (sepSub_to_sub hm2)) (nonMethFieldTy_noSurfaceMeth hnm)
              have ht3 := sepTy_of_lookupColKey hkf3 hlk3
              exact ⟨t1Field, tMid, hlk1, hnm, hs1m,
                .sep_trans (sepSub_to_bot_of_sub_bot (sepSub_sepTy hms2).1 hbot) (.sep_bot ht3)⟩
          refine .ssh_open (.sep_trans hsub12 hsub23)
            ⟨hsep1, hsep3, ⟨(fun k3 t3Field hlk3 => ?_), ?_⟩, fun _ => hc3, Or.inr ⟨hc3, hcov13⟩⟩
          · obtain ⟨t1Field, _, hlk1, _, hs1m, hms3⟩ := hcov13 k3 t3Field hlk3
            exact ⟨t1Field, hlk1, sepSub_to_sub (.sep_trans hs1m hms3)⟩
          · rw [hc3]; trivial
        | _ => simp [isNonBotNonUnionS] at hnb1
      | @ssh_open_to_rec _ fs3 hsub23 hmem23 =>
        cases h12 with
        | ssh_open hsub12 hop12 =>
          refine .ssh_open_to_rec (.sep_trans hsub12 hsub23) (fun p hp3 => ?_)
          obtain ⟨t2Field, tMid, hlk2, hnm, hs2m, hms3⟩ := hmem23 p hp3
          obtain ⟨t1Field, hlk1, hs12⟩ := sepOpenSchemaRel_lookup hop12 hlk2
          exact ⟨t1Field, tMid, hlk1, hnm, .sep_trans hs12 hs2m, hms3⟩
        | @ssh_rec_to_open fs1 _ hsub12 hrto12 =>
          obtain ⟨_, esFull, _, _, hobj12, hinv12⟩ := hrto12
          have hrel13 : ∀ p ∈ fs3, SepRecFieldRel ΓK ΓR fs1 p.1 p.2 := by
            intro p hp3
            obtain ⟨t2Field, tMid, hlk2, hnmMid, hs2m, hms3⟩ := hmem23 p hp3
            obtain ⟨tFull, hlkF, hsF2, _⟩ := hinv12 (.lit p.1) t2Field hlk2
            rcases hobj12 p.1 tFull hlkF with ⟨t1Field, hlk1, hs1F | ⟨_, fn1, hm1, _, haF⟩⟩
            · exact ⟨t1Field, hlk1, .sep_trans hs1F (.sep_trans hsF2 (.sep_trans hs2m hms3))⟩
            · have hcall : isCallableMethFnTy fn1 = true := by
                have hsm := (sepSub_sepTy hm1).2
                simp [SepTy] at hsm; exact hsm.2
              exact False.elim (subHead_callable_not_nonMethFieldTy hcall
                (sub_to_subHead (sepSub_to_sub (.sep_trans haF (.sep_trans hsF2 hs2m)))) hnmMid)
          exact .ssh_record (.sep_trans hsub12 hsub23)
            (fun k t3Field hlk3 => hrel13 (k, t3Field) (lookupField_mem hlk3))
            (fun p hp3 => Or.inr (hrel13 p hp3))
        | _ => simp [isNonBotNonUnionS] at hnb1

theorem sepSubHead_trans {ΓK ΓR : List (List ColKey)} {t1 t2 t3 : Ty}
    (h12 : SepSubHead ΓK ΓR t1 t2) (h23 : SepSubHead ΓK ΓR t2 t3) : SepSubHead ΓK ΓR t1 t3 :=
  sepSubHead_trans_aux (1 + unionSizeS t1 + unionSizeS t2 + unionSizeS t3) t1 t2 t3 (Nat.le_refl _) h12 h23

private theorem sepKeyLookupInv_to_forall {ΓK ΓR : List (List ColKey)} :
    ∀ {es1 es2 : List (ColKey × Ty)}, SepKeyLookupInv ΓK ΓR es1 es2 →
      ∀ k2 t2, (k2, t2) ∈ es2 →
        ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2 ∧ SepSub ΓK ΓR t2 t1
  | _, [], .nil, _, _, hm => by cases hm
  | _, (_, _) :: _, .cons hlk h12 h21 hrest, k2, t2, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk, h12, h21⟩
    | inr h => exact sepKeyLookupInv_to_forall hrest k2 t2 h

private theorem sepLitKeyObj_lit {ΓK ΓR : List (List ColKey)} :
    ∀ {fs1 : List (PString × Ty)} {esFull rem : List (ColKey × Ty)},
      SepLitKeyObj ΓK ΓR fs1 esFull rem →
      ∀ ck t, (ck, t) ∈ rem → ∃ str, ck = .lit str
  | _, _, [], .nil, _, _, hm => by cases hm
  | _, _, _ :: _, .cons_keep _ _ hrest, ck, t, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, rfl⟩
    | inr h => exact sepLitKeyObj_lit hrest ck t h
  | _, _, _ :: _, .cons_erase_direct _ _ _ _ hrest, ck, t, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, rfl⟩
    | inr h => exact sepLitKeyObj_lit hrest ck t h
  | _, _, _ :: _, .cons_erase_mu _ _ _ _ _ hrest, ck, t, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, rfl⟩
    | inr h => exact sepLitKeyObj_lit hrest ck t h

private theorem sepLitKeyObj_to_forall {ΓK ΓR : List (List ColKey)} :
    ∀ {fs1 : List (PString × Ty)} {esFull rem : List (ColKey × Ty)},
      SepLitKeyObj ΓK ΓR fs1 esFull rem →
      ∀ str t2, lookupColKey rem (.lit str) = some t2 → SepObjFieldRel ΓK ΓR fs1 esFull str t2
  | _, _, [], .nil, _, _, h => by simp [lookupColKey] at h
  | _, _, (.lit str2, _) :: _, .cons_keep hlk hsub hrest, str, t2, h => by
    simp only [lookupColKey] at h
    split at h
    · rename_i heq
      have hkk := LawfulBEq.eq_of_beq heq
      cases hkk; cases h
      exact ⟨_, hlk, Or.inl hsub⟩
    · exact sepLitKeyObj_to_forall hrest str t2 h
  | _, _, (.lit str2, _) :: _, .cons_erase_direct hlk hm hdir ha hrest, str, t2, h => by
    simp only [lookupColKey] at h
    split at h
    · rename_i heq
      have hkk := LawfulBEq.eq_of_beq heq
      cases hkk; cases h
      exact ⟨_, hlk, Or.inr ⟨_, _, hm, Or.inl hdir, ha⟩⟩
    · exact sepLitKeyObj_to_forall hrest str t2 h
  | _, _, (.lit str2, _) :: _, .cons_erase_mu hlk hm hmu hunf ha hrest, str, t2, h => by
    simp only [lookupColKey] at h
    split at h
    · rename_i heq
      have hkk := LawfulBEq.eq_of_beq heq
      cases hkk; cases h
      exact ⟨_, hlk, Or.inr ⟨_, _, hm, Or.inr ⟨_, hmu, hunf⟩, ha⟩⟩
    · exact sepLitKeyObj_to_forall hrest str t2 h

private theorem sepRecFields_mem {ΓK ΓR : List (List ColKey)} :
    ∀ {fs1 fs2 : List (PString × Ty)}, SepRecFields ΓK ΓR fs1 fs2 →
      ∀ p ∈ fs2, SepRecFieldRel ΓK ΓR fs1 p.1 p.2
  | _, [], .nil, _, hm => by cases hm
  | _, (_, _) :: _, .cons_keep hlk hsub hrest, p, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact ⟨_, hlk, hsub⟩
    | inr h => exact sepRecFields_mem hrest p h

private theorem sepOpenToRec_mem_nonMeth {ΓK ΓR : List (List ColKey)} :
    ∀ {es1 : List (ColKey × Ty)} {fs2 : List (PString × Ty)},
      SepKeyFields ΓK ΓR es1 = true →
      allNonMethFields fs2 = true →
      SepOpenToRec ΓK ΓR es1 fs2 →
      ∀ p ∈ fs2, ∃ t1 tMid, lookupColKey es1 (.lit p.1) = some t1 ∧
        nonMethFieldTy tMid = true ∧ SepSub ΓK ΓR t1 tMid ∧ SepSub ΓK ΓR tMid p.2
  | _, [], _, _, .nil, _, hm => by cases hm
  | _, (_, t2) :: _, hkf1, hanm, .cons hlk hsub hrest, p, hm => by
    simp [allNonMethFields] at hanm
    cases List.mem_cons.mp hm with
    | inl h =>
      subst h
      have ht2 := (sepSub_sepTy hsub).2
      exact ⟨_, t2, hlk, hanm.1, hsub, .sep_refl ht2⟩
    | inr h => exact sepOpenToRec_mem_nonMeth hkf1 hanm.2 hrest p h

theorem sepSub_to_sepSubHead {ΓK ΓR : List (List ColKey)} {t u : Ty} (h : SepSub ΓK ΓR t u) :
    SepSubHead ΓK ΓR t u := by
  have hrec := @SepSub.rec
    (fun ΓK ΓR t u _ => SepSubHead ΓK ΓR t u)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
  apply hrec
  case sep_refl => intro _ _ _ ht; exact sepSubHead_refl ht
  case sep_bot => intro _ _ _ ht; exact .ssh_bot ht
  case sep_top => intro _ _ _ ht hnm; exact .ssh_top ht hnm
  case sep_sing_str => intros; exact .ssh_sing_str
  case sep_arrow => intro _ _ _ _ _ _ hps hr _ _; exact .ssh_arrow hps hr
  case sep_meth => intro _ _ _ _ _ _ hc1 hc2 hs hfn _ _; exact .ssh_meth hc1 hc2 hs hfn
  case sep_forall => intro _ _ _ _ hb _; exact .ssh_forall hb
  case sep_forallKey => intro _ _ _ _ _ hb _; exact .ssh_forallKey hb
  case sep_forallRow => intro _ _ _ _ _ hb _; exact .ssh_forallRow hb
  case sep_tuple => intro _ _ _ _ hts _; exact .ssh_tuple hts
  case sep_ref => intro _ _ _ _ h12 h21 _ _; exact .ssh_ref h12 h21
  case sep_rawArray => intro _ _ _ _ h12 h21 _ _; exact .ssh_rawArray h12 h21
  case sep_data => intro _ _ _ _ _ has _; exact .ssh_data has
  case sep_refine_unfold => intro _ _ _ _ _ _ _ hargs _ ih; exact .ssh_refine_unfold hargs ih
  case sep_refine_same => intro _ _ _ _ _ _ _ _ _ has hsub _ ih; exact .ssh_refine_same has hsub ih
  case sep_record =>
    intro _ _ _ _ hfs1 hrf _
    exact .ssh_record (.sep_record hfs1 hrf) (sepRecFields_to_forall hrf)
      (fun p hp => Or.inr (sepRecFields_mem hrf p hp))
  case sep_table => intro _ _ _ _ hs _; exact .ssh_table (sepSchemaSub_to_rel hs)
  case sep_row => intro _ _ _ _ hs1 hs2 hs _; exact .ssh_row hs1 hs2 (sepSchemaSub_to_rel hs)
  case sep_open_same =>
    intro _ _ _ _ tl _ _ hs1 hs2 hpres hkl _
    refine .ssh_open (.sep_open_same hs1 hs2 hpres hkl) ⟨hs1, hs2, ⟨?_, ?_⟩, id, Or.inl ?_⟩
    · intro k2 t2 hlk2
      obtain ⟨t1, hlk1, hs12, _⟩ := sepKeyLookupInv_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
      exact ⟨t1, hlk1, sepSub_to_sub hs12⟩
    · cases tl with
      | closed => trivial
      | slush _ => trivial
      | rvar _ => exact ⟨rfl, hpres⟩
    · intro k2 t2 hlk2
      exact sepKeyLookupInv_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
  case sep_open_closed_inv =>
    intro _ _ _ _ _ hs1 hs2 hkl _
    refine .ssh_open (.sep_open_closed_inv hs1 hs2 hkl) ⟨hs1, hs2, ⟨?_, trivial⟩, fun _ => rfl, Or.inl ?_⟩
    · intro k2 t2 hlk2
      obtain ⟨t1, hlk1, hs12, _⟩ := sepKeyLookupInv_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
      exact ⟨t1, hlk1, sepSub_to_sub hs12⟩
    · intro k2 t2 hlk2
      exact sepKeyLookupInv_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
  case sep_open_closed_cov =>
    intro _ _ _ _ _ hs1 hs2 hanm2 hkl _
    refine .ssh_open (.sep_open_closed_cov hs1 hs2 hanm2 hkl) ⟨hs1, hs2, ⟨?_, trivial⟩, fun _ => rfl, Or.inr ⟨rfl, ?_⟩⟩
    · intro k2 t2 hlk2
      obtain ⟨t1, hlk1, hs12⟩ := sepKeyLookup_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
      exact ⟨t1, hlk1, sepSub_to_sub hs12⟩
    · intro k2 t2 hlk2
      obtain ⟨t1, hlk1, hs12⟩ := sepKeyLookup_to_forall hkl k2 t2 (lookupColKey_mem hlk2)
      have hnm2 := nonMethFieldTy_of_lookupColKey hanm2 hlk2
      exact ⟨t1, t2, hlk1, hnm2, hs12, .sep_refl (sepSub_sepTy hs12).2⟩
  case sep_rec_to_open =>
    intro ΓK0 ΓR0 _ es _ hfs hseps hlko _
    have hkf : SepKeyFields ΓK0 ΓR0 es = true := by
      simp only [SepSchema, Bool.and_eq_true] at hseps; exact hseps.1.1.2
    exact .ssh_rec_to_open (.sep_rec_to_open hfs hseps hlko)
      ⟨rfl, es, sepSchema_withOrdered hseps, sepLitKeyObj_lit hlko,
        sepLitKeyObj_to_forall hlko,
        fun _ t2 hlk =>
          let ht2 := sepTy_of_lookupColKey hkf hlk
          ⟨t2, hlk, .sep_refl ht2, .sep_refl ht2⟩⟩
  case sep_open_to_rec =>
    intro ΓK0 ΓR0 s _ hseps hanm hotr _
    have hkf : SepKeyFields ΓK0 ΓR0 s.entries = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hseps; exact hseps.1.1.2
    exact .ssh_open_to_rec (.sep_open_to_rec hseps hanm hotr) (sepOpenToRec_mem_nonMeth hkf hanm hotr)
  case sep_union_l => intro _ _ _ _ _ hu2 _ ih; exact .ssh_union_l hu2 ih
  case sep_union_r => intro _ _ _ _ _ hu1 _ ih; exact .ssh_union_r hu1 ih
  case sep_union_elim => intro _ _ _ _ _ _ _ ih1 ih2; exact .ssh_union_elim ih1 ih2
  case sep_trans => intro _ _ _ _ _ _ _ ih1 ih2; exact sepSubHead_trans ih1 ih2
  case t => exact h
  all_goals (intros; trivial)

theorem sepSub_singStr_inv {ΓK ΓR : List (List ColKey)} {k1 k2 : ColKey}
    (h : SepSub ΓK ΓR (.singStr k1) (.singStr k2)) : k1 = k2 :=
  sub_singStr_inv (sepSub_to_sub h)

theorem sepSub_arrow_inv {ΓK ΓR : List (List ColKey)} {ps1 ps2 : List Ty} {r1 r2 : Ty}
    (h : SepSub ΓK ΓR (.arrow ps1 r1) (.arrow ps2 r2)) :
    SepContraList ΓK ΓR ps1 ps2 ∧ SepSub ΓK ΓR r1 r2 ∧ ps1.length = ps2.length := by
  cases sepSub_to_sepSubHead h with
  | ssh_arrow hps hr =>
    exact ⟨hps, hr, (sub_arrow_inv (sepSub_to_sub h)).2.2⟩

theorem sepSub_meth_inv {ΓK ΓR : List (List ColKey)} {s1 s2 fn1 fn2 : Ty}
    (h : SepSub ΓK ΓR (.meth s1 fn1) (.meth s2 fn2)) :
    SepSub ΓK ΓR s2 s1 ∧ SepSub ΓK ΓR fn1 fn2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_meth _ _ hs hfn =>
    exact ⟨hs, hfn⟩

theorem sepSub_forall_inv {ΓK ΓR : List (List ColKey)} {b1 b2 : Ty}
    (h : SepSub ΓK ΓR (.forall_ b1) (.forall_ b2)) : SepSub ΓK ΓR b1 b2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_forall hb => exact hb

theorem sepSub_forallKey_inv {ΓK ΓR : List (List ColKey)} {av1 av2 : List ColKey} {b1 b2 : Ty}
    (h : SepSub ΓK ΓR (.forallKey av1 b1) (.forallKey av2 b2)) :
    av1 = av2 ∧ SepSub ((shiftKeyList 1 av1) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b1 b2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_forallKey hb => exact ⟨rfl, hb⟩

theorem sepSub_forallRow_inv {ΓK ΓR : List (List ColKey)} {av1 av2 : List ColKey} {b1 b2 : Ty}
    (h : SepSub ΓK ΓR (.forallRow av1 b1) (.forallRow av2 b2)) :
    av1 = av2 ∧ SepSub ΓK (av1 :: ΓR) b1 b2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_forallRow hb => exact ⟨rfl, hb⟩

theorem sepSub_mu_inv {ΓK ΓR : List (List ColKey)} {b1 b2 : Ty}
    (h : SepSub ΓK ΓR (.mu b1) (.mu b2)) : b1 = b2 :=
  sub_mu_inv (sepSub_to_sub h)

theorem sepSub_tuple_inv {ΓK ΓR : List (List ColKey)} {ts1 ts2 : List Ty}
    (h : SepSub ΓK ΓR (.tuple ts1) (.tuple ts2)) :
    SepCovList ΓK ΓR ts1 ts2 ∧ ts1.length = ts2.length := by
  cases sepSub_to_sepSubHead h with
  | ssh_tuple hts => exact ⟨hts, (sub_tuple_inv (sepSub_to_sub h)).2⟩

theorem sepSub_ref_inv {ΓK ΓR : List (List ColKey)} {t1 t2 : Ty}
    (h : SepSub ΓK ΓR (.ref t1) (.ref t2)) :
    SepSub ΓK ΓR t1 t2 ∧ SepSub ΓK ΓR t2 t1 := by
  cases sepSub_to_sepSubHead h with
  | ssh_ref h12 h21 => exact ⟨h12, h21⟩

theorem sepSub_rawArray_inv {ΓK ΓR : List (List ColKey)} {t1 t2 : Ty}
    (h : SepSub ΓK ΓR (.rawArray t1) (.rawArray t2)) :
    SepSub ΓK ΓR t1 t2 ∧ SepSub ΓK ΓR t2 t1 := by
  cases sepSub_to_sepSubHead h with
  | ssh_rawArray h12 h21 => exact ⟨h12, h21⟩

theorem sepSub_data_inv {ΓK ΓR : List (List ColKey)} {id1 id2 : Nat} {args1 args2 : List (Variance × Ty)}
    (h : SepSub ΓK ΓR (.data id1 args1) (.data id2 args2)) :
    id1 = id2 ∧ SepDataArgs ΓK ΓR args1 args2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_data has => exact ⟨rfl, has⟩

theorem sepSub_record_inv {ΓK ΓR : List (List ColKey)} {fs1 fs2 : List (PString × Ty)}
    (h : SepSub ΓK ΓR (.record fs1) (.record fs2)) :
    ∀ k t2, lookupField fs2 k = some t2 → SepRecFieldRel ΓK ΓR fs1 k t2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_record _ hrel _ => exact hrel

private theorem lookupField_of_mem_distinct :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      distinctStrings (fs.map Prod.fst) = true → (k, t) ∈ fs → lookupField fs k = some t
  | [], _, _, _, hm => by cases hm
  | (k0, t0) :: rest, k, t, hd, hm => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd
    cases List.mem_cons.mp hm with
    | inl h => cases h; simp [lookupField]
    | inr h =>
      have hk_in : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, t), h, rfl⟩
      have hne : (k0 == k) = false := by
        cases hb : (k0 == k)
        · rfl
        · have heq := LawfulBEq.eq_of_beq hb; subst heq
          have hc : (rest.map Prod.fst).contains k0 = true := by simp [hk_in]
          rw [hc] at hd; cases hd.1
      simp [lookupField, hne, lookupField_of_mem_distinct hd.2 h]

theorem sepSub_record_mem_inv {ΓK ΓR : List (List ColKey)} {fs1 fs2 : List (PString × Ty)}
    (hdist1 : distinctStrings (fs1.map Prod.fst) = true)
    (h : SepSub ΓK ΓR (.record fs1) (.record fs2)) :
    ∀ p ∈ fs2, SepRecFieldRel ΓK ΓR fs1 p.1 p.2 := by
  have hsep1 : SepTyFields ΓK ΓR fs1 = true := (sepSub_sepTy h).1
  cases sepSub_to_sepSubHead h with
  | ssh_record _ _ hmem =>
    intro p hp
    rcases hmem p hp with hp1 | hr
    · rcases p with ⟨k, t2⟩
      have hlk := lookupField_of_mem_distinct hdist1 hp1
      exact ⟨t2, hlk, .sep_refl (sepTy_of_lookupField hsep1 hlk)⟩
    · exact hr

theorem sepSub_rec_to_open_inv {ΓK ΓR : List (List ColKey)} {fs1 : List (PString × Ty)} {s2 : Schema}
    (h : SepSub ΓK ΓR (.record fs1) (.openRec s2)) :
    SepRecToOpenRel ΓK ΓR fs1 s2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_rec_to_open _ hrto => exact hrto

theorem sepRecToOpenRel_to_witness_sub {ΓK ΓR : List (List ColKey)}
    {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)}
    (hfs1 : SepTyFields ΓK ΓR fs1 = true)
    (hsepFull : SepSchema ΓK ΓR (.mk esFull .closed false) = true)
    (hlitFull : ∀ ck t, (ck, t) ∈ esFull → ∃ str, ck = .lit str)
    (hpwFull : pairwiseKeyApart ΓK (esFull.map Prod.fst) = true)
    (hwfK : WfKeyCtx ΓK = true)
    (hobj : ∀ str tFull, lookupColKey esFull (.lit str) = some tFull →
      SepObjFieldRel ΓK ΓR fs1 esFull str tFull) :
    SepSub ΓK ΓR (.record fs1) (.openRec (.mk esFull .closed false)) := by
  refine .sep_rec_to_open hfs1 hsepFull (list_rel_to_sepLitKeyObj fs1 esFull esFull (fun ck t hm => ?_))
  obtain ⟨str, rfl⟩ := hlitFull ck t hm
  exact ⟨str, rfl, hobj str t (lookupColKey_of_mem_pairwise hwfK hpwFull hm)⟩

theorem forall_to_sepKeyLookupInv {ΓK ΓR : List (List ColKey)} (es1 : List (ColKey × Ty)) :
    ∀ (es2 : List (ColKey × Ty)),
      (∀ k2 t2, (k2, t2) ∈ es2 →
        ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2 ∧ SepSub ΓK ΓR t2 t1) →
      SepKeyLookupInv ΓK ΓR es1 es2
  | [], _ => .nil
  | (k2, t2) :: rest, hall => by
    obtain ⟨t1, hlk, h12, h21⟩ := hall k2 t2 List.mem_cons_self
    exact .cons hlk h12 h21 (forall_to_sepKeyLookupInv es1 rest (fun k t hm => hall k t (List.mem_cons_of_mem _ hm)))

theorem sepSub_table_inv {ΓK ΓR : List (List ColKey)} {s1 s2 : Schema}
    (h : SepSub ΓK ΓR (.table s1) (.table s2)) : SepSchemaRel ΓK ΓR s1 s2 := by
  cases sepSub_to_sepSubHead h with
  | ssh_table hs => exact hs

theorem sepSub_row_inv {ΓK ΓR : List (List ColKey)} {s1 s2 : Schema}
    (h : SepSub ΓK ΓR (.row s1) (.row s2)) :
    SepSchemaRel ΓK ΓR (s1.withOrdered false) (s2.withOrdered false) := by
  cases sepSub_to_sepSubHead h with
  | ssh_row _ _ hs => exact hs

private theorem forall_to_sepKeyLookup {ΓK ΓR : List (List ColKey)} (es1 : List (ColKey × Ty)) :
    ∀ (es2 : List (ColKey × Ty)),
      (∀ k2 t2, (k2, t2) ∈ es2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2) →
      SepKeyLookup ΓK ΓR es1 es2
  | [], _ => .nil
  | (k2, t2) :: rest, hall => by
    obtain ⟨t1, hlk, hsub⟩ := hall k2 t2 List.mem_cons_self
    exact .cons hlk hsub (forall_to_sepKeyLookup es1 rest (fun k t hm => hall k t (List.mem_cons_of_mem _ hm)))

private theorem forall_to_sepSlushDropped_aux {ΓK ΓR : List (List ColKey)} {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hall : ∀ k1 t1, lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 → SepSub ΓK ΓR t1 u2) :
    ∀ (rem : List (ColKey × Ty)), (∀ p ∈ rem, p ∈ es1) → SepSlushDropped ΓK ΓR es1 es2 u2 rem
  | [], _ => .nil
  | (k1, t0) :: rest, hsub_mem => by
    have htail := forall_to_sepSlushDropped_aux hall rest (fun p hp => hsub_mem p (List.mem_cons_of_mem _ hp))
    cases hlk2 : lookupColKey es2 k1 with
    | some _ => exact .cons_present (by simp [hlk2]) htail
    | none =>
      have hm1 : (k1, t0) ∈ es1 := hsub_mem (k1, t0) List.mem_cons_self
      obtain ⟨t1, hlk1⟩ := lookupColKey_some_of_mem hm1
      exact .cons_dropped hlk2 hlk1 (hall k1 t1 hlk2 hlk1) htail

private theorem list_contains_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {x : α}, x ∈ l → l.contains x = true
  | [], _, hm => by cases hm
  | y :: rest, x, hm => by
    simp only [List.contains_cons, Bool.or_eq_true]
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact Or.inl (beq_self_eq_true x)
    | inr h => exact Or.inr (list_contains_of_mem h)

private theorem distinct_lookup_to_sepCovList {ΓK ΓR : List (List ColKey)} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      distinctColKeys (es1.map Prod.fst) = true →
      distinctColKeys (es2.map Prod.fst) = true →
      es1.map Prod.fst = es2.map Prod.fst →
      (∀ k2 t2, lookupColKey es2 k2 = some t2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2) →
      SepCovList ΓK ΓR (es1.map Prod.snd) (es2.map Prod.snd)
  | [], [], _, _, _, _ => .nil
  | _ :: _, [], _, _, hk, _ => by simp at hk
  | [], _ :: _, _, _, hk, _ => by simp at hk
  | (k1, t1) :: r1, (k2, t2) :: r2, hd1, hd2, hk, hlk => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    simp only [List.map_cons, distinctColKeys, Bool.and_eq_true] at hd1 hd2
    obtain ⟨t1', hlk1, hsub⟩ := hlk k1 t2 (by simp [lookupColKey])
    simp [lookupColKey] at hlk1; subst hlk1
    refine .cons hsub (distinct_lookup_to_sepCovList hd1.2 hd2.2 hr_eq (fun k' t2' hlk2' => ?_))
    have hk'_mem2 : k' ∈ r2.map Prod.fst := List.mem_map.mpr ⟨(k', t2'), lookupColKey_mem hlk2', rfl⟩
    have hk'_mem1 : k' ∈ r1.map Prod.fst := hr_eq ▸ hk'_mem2
    have hne : (k1 == k') = false := by
      cases hb : (k1 == k')
      · rfl
      · have heq := LawfulBEq.eq_of_beq hb; subst heq
        have hc := list_contains_of_mem hk'_mem1
        rw [hc] at hd1; cases hd1.1
    obtain ⟨u1, hu1, husub⟩ := hlk k' t2' (by simp [lookupColKey, hne, hlk2'])
    simp [lookupColKey, hne] at hu1
    exact ⟨u1, hu1, husub⟩

theorem sepSchemaRel_to_sepSchemaSub_closed {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {es1 : List (ColKey × Ty)} {ord1 : Bool} {s2 : Schema}
    (hrel : SepSchemaRel ΓK ΓR (.mk es1 .closed ord1) s2) :
    SepSchemaSub ΓK ΓR (.mk es1 .closed ord1) s2 := by
  obtain ⟨hs1, hs2, hsub, hlk, hsl⟩ := hrel
  have hd1 : distinctColKeys (es1.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs1
    exact distinctColKeys_of_pairwise hwfK hs1.1.1.1.1
  have hkl_of : ∀ {es2 : List (ColKey × Ty)},
      pairwiseKeyApart ΓK (es2.map Prod.fst) = true →
      (∀ k2 t2, lookupColKey es2 k2 = some t2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub ΓK ΓR t1 t2) →
      SepKeyLookup ΓK ΓR es1 es2 := by
    intro es2 hpw2 hl2
    refine forall_to_sepKeyLookup es1 es2 (fun k2 t2 hm2 => ?_)
    exact hl2 k2 t2 (lookupColKey_of_mem_pairwise hwfK hpw2 hm2)
  cases hsub with
  | refl => exact .refl hs1
  | @ordered _ es2 hk _ =>
    have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
    exact .ordered hs1 hs2 hk (distinct_lookup_to_sepCovList hd1 (distinctColKeys_of_pairwise hwfK hpw2) hk hlk)
  | @unordered_closed _ es2 _ hpres _ =>
    have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
    exact .unordered_closed hs1 hs2 hpres (hkl_of hpw2 hlk)
  | @unordered_slush _ es2 _ _ u2 _ _ _ =>
    have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
    obtain ⟨hdrop, _⟩ := hsl u2 rfl
    exact .unordered_slush hs1 hs2 (hkl_of hpw2 hlk)
      (forall_to_sepSlushDropped_aux hdrop es1 (fun _ hp => hp)) .closed

def keyFieldsToFields : List (ColKey × Ty) → List (PString × Ty)
  | [] => []
  | (.lit s, t) :: rest => (s, t) :: keyFieldsToFields rest
  | (.kvar _, _) :: rest => keyFieldsToFields rest

inductive SepDataArgOne (ΓK ΓR : List (List ColKey)) : Variance → Ty → Ty → Prop where
  | cov {t1 t2} : SepSub ΓK ΓR t1 t2 → SepDataArgOne ΓK ΓR .cov t1 t2
  | contra {t1 t2} : SepSub ΓK ΓR t2 t1 → SepDataArgOne ΓK ΓR .contra t1 t2
  | inv {t1 t2} : SepSub ΓK ΓR t1 t2 → SepSub ΓK ΓR t2 t1 → SepDataArgOne ΓK ΓR .inv t1 t2
  | bivar {t1 t2} : SepTy ΓK ΓR t1 = true → SepTy ΓK ΓR t2 = true → SepDataArgOne ΓK ΓR .bivar t1 t2

def SepVarEnvRel (ΓK ΓR : List (List ColKey)) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty) : Prop :=
  WfKeyCtx ΓK = true ∧
  (∀ j < depth, σ1 j = .tvar j ∧ σ2 j = .tvar j) ∧
  (∀ k (hk : k < vars.length), SepDataArgOne ΓK ΓR vars[k] (σ1 (depth + k)) (σ2 (depth + k))) ∧
  (∀ i, depth + vars.length ≤ i → σ1 i = σ2 i) ∧
  (∀ i, SepTy ΓK ΓR (σ1 i) = true ∧ SepTy ΓK ΓR (σ2 i) = true ∧
        noSurfaceMeth (σ1 i) = true ∧ noSurfaceMeth (σ2 i) = true)

private theorem allSubstValid_tyOnly {ΓK ΓR : List (List ColKey)} {σ : Nat → Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hσ : ∀ i, SepTy ΓK ΓR (σ i) = true ∧ noSurfaceMeth (σ i) = true) :
    AllSubstValid ΓK ΓR ΓK ΓR σ ColKey.kvar idRowSubst := by
  refine ⟨hwfK, hσ, ?_, ?_, ?_, ?_⟩
  · intro k1 k2 hk; cases k1 <;> cases k2 <;> simpa [substColKey] using hk
  · intro _; rfl
  · intro _; simp [idRowSubst, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail]
  · intro r k hr; cases k <;> simp [idRowSubst, KeyApartFromSchema, Schema.entries, Schema.tail, substColKey, hr]

private theorem sepVarEnvRel_lift_100 {ΓK ΓR : List (List ColKey)} {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : SepVarEnvRel ΓK ΓR depth vars σ1 σ2) :
    SepVarEnvRel ΓK ΓR (depth + 1) vars (liftTySubst 1 σ1) (liftTySubst 1 σ2) := by
  obtain ⟨hwfK, hdep, hvars, hhi, hprops⟩ := hrel
  have hren := allRenValid_id ΓK ΓR
  refine ⟨hwfK, ?_, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j0 =>
      obtain ⟨e1, e2⟩ := hdep j0 (Nat.lt_of_succ_lt_succ hj)
      have hnl : ¬ (j0 + 1 < 1) := by omega
      simp [liftTySubst, liftTySubstAll, hnl, e1, e2, shiftAll, renameAll]
  · intro k hk
    have hadd : depth + 1 + k = (depth + k) + 1 := by omega
    have hnl : ¬ ((depth + k) + 1 < 1) := by omega
    have hd := hvars k hk
    generalize vars[k] = vr at hd
    simp only [hadd, liftTySubst, liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, shiftAll]
    cases hd with
    | cov hs => exact .cov (sepSub_renameAll hs (fun i => i + 1) (fun i => i + 0) (fun i => i + 0) hren)
    | contra hs => exact .contra (sepSub_renameAll hs (fun i => i + 1) (fun i => i + 0) (fun i => i + 0) hren)
    | inv ha hb =>
      exact .inv (sepSub_renameAll ha (fun i => i + 1) (fun i => i + 0) (fun i => i + 0) hren)
                 (sepSub_renameAll hb (fun i => i + 1) (fun i => i + 0) (fun i => i + 0) hren)
    | bivar ht1 ht2 =>
      exact .bivar (sepTy_renameAll hren ht1) (sepTy_renameAll hren ht2)
  · intro i hi
    cases i with
    | zero => omega
    | succ i0 =>
      have hnl : ¬ (i0 + 1 < 1) := by omega
      simp [liftTySubst, liftTySubstAll, hnl, hhi i0 (by omega)]
  · intro i
    cases i with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ i0 =>
      have hnl : ¬ (i0 + 1 < 1) := by omega
      obtain ⟨s1, s2, n1, n2⟩ := hprops i0
      simp only [liftTySubst, liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, shiftAll]
      exact ⟨sepTy_renameAll hren s1, sepTy_renameAll hren s2,
        by rw [noSurfaceMeth_renameAll]; exact n1, by rw [noSurfaceMeth_renameAll]; exact n2⟩

private theorem sepVarEnvRel_shift_010 {ΓK ΓR : List (List ColKey)} (av : List ColKey)
    {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : SepVarEnvRel ΓK ΓR depth vars σ1 σ2) :
    SepVarEnvRel ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      depth vars (liftTySubstAll 0 1 0 σ1) (liftTySubstAll 0 1 0 σ2) := by
  obtain ⟨hwfK, hdep, hvars, hhi, hprops⟩ := hrel
  have hren : AllRenValid ΓK ΓR ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (fun i => i + 1) (fun i => i) :=
    ⟨fun _ _ h => Nat.add_right_cancel h,
     fun _ _ hk => keyApart_shift1 ΓK (shiftKeyList 1 av) hk,
     fun r k hr => by
       simp only [RowApart, List.getElem?_map] at hr ⊢
       cases hg : ΓR[r]? with
       | none => simp [hg] at hr
       | some rav =>
         simp only [hg, Option.map_some, Option.getD_some] at hr ⊢
         exact (contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => Nat.add_right_cancel he) rav k).trans hr⟩
  refine ⟨wfKeyCtx_enterKey av hwfK, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨e1, e2⟩ := hdep j hj
    simp [liftTySubstAll, e1, e2, shiftAll, renameAll]
  · intro k hk
    have hd := hvars k hk
    generalize vars[k] = vr at hd
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftAll]
    cases hd with
    | cov hs => exact .cov (sepSub_renameAll hs (fun i => i + 0) (fun i => i + 1) (fun i => i + 0) hren)
    | contra hs => exact .contra (sepSub_renameAll hs (fun i => i + 0) (fun i => i + 1) (fun i => i + 0) hren)
    | inv ha hb =>
      exact .inv (sepSub_renameAll ha (fun i => i + 0) (fun i => i + 1) (fun i => i + 0) hren)
                 (sepSub_renameAll hb (fun i => i + 0) (fun i => i + 1) (fun i => i + 0) hren)
    | bivar ht1 ht2 => exact .bivar (sepTy_renameAll hren ht1) (sepTy_renameAll hren ht2)
  · intro i hi; simp [liftTySubstAll, hhi i hi]
  · intro i
    obtain ⟨s1, s2, n1, n2⟩ := hprops i
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftAll]
    exact ⟨sepTy_renameAll hren s1, sepTy_renameAll hren s2,
      by rw [noSurfaceMeth_renameAll]; exact n1, by rw [noSurfaceMeth_renameAll]; exact n2⟩

private theorem sepVarEnvRel_shift_001 {ΓK ΓR : List (List ColKey)} (av : List ColKey)
    {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : SepVarEnvRel ΓK ΓR depth vars σ1 σ2) :
    SepVarEnvRel ΓK (av :: ΓR) depth vars (liftTySubstAll 0 0 1 σ1) (liftTySubstAll 0 0 1 σ2) := by
  obtain ⟨hwfK, hdep, hvars, hhi, hprops⟩ := hrel
  have hren : AllRenValid ΓK ΓR ΓK (av :: ΓR) (fun i => i) (fun i => i + 1) :=
    ⟨fun _ _ h => h,
     fun k1 k2 hk => by rwa [renameColKey_id, renameColKey_id],
     fun r k hr => by
       have hadd : r + 1 = Nat.succ r := rfl
       simp only [RowApart, hadd, List.getElem?_cons_succ, renameColKey_id]
       exact hr⟩
  refine ⟨hwfK, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨e1, e2⟩ := hdep j hj
    simp [liftTySubstAll, e1, e2, shiftAll, renameAll]
  · intro k hk
    have hd := hvars k hk
    generalize vars[k] = vr at hd
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftAll]
    cases hd with
    | cov hs => exact .cov (sepSub_renameAll hs (fun i => i + 0) (fun i => i + 0) (fun i => i + 1) hren)
    | contra hs => exact .contra (sepSub_renameAll hs (fun i => i + 0) (fun i => i + 0) (fun i => i + 1) hren)
    | inv ha hb =>
      exact .inv (sepSub_renameAll ha (fun i => i + 0) (fun i => i + 0) (fun i => i + 1) hren)
                 (sepSub_renameAll hb (fun i => i + 0) (fun i => i + 0) (fun i => i + 1) hren)
    | bivar ht1 ht2 => exact .bivar (sepTy_renameAll hren ht1) (sepTy_renameAll hren ht2)
  · intro i hi; simp [liftTySubstAll, hhi i hi]
  · intro i
    obtain ⟨s1, s2, n1, n2⟩ := hprops i
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftAll]
    exact ⟨sepTy_renameAll hren s1, sepTy_renameAll hren s2,
      by rw [noSurfaceMeth_renameAll]; exact n1, by rw [noSurfaceMeth_renameAll]; exact n2⟩

private theorem sepCovList_to_contra {ΓK ΓR : List (List ColKey)} :
    ∀ {xs ys : List Ty}, SepCovList ΓK ΓR ys xs → SepContraList ΓK ΓR xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (sepCovList_to_contra hs)

private theorem distinct_cov_to_sepRecFields {ΓK ΓR : List (List ColKey)} (fs0 : List (PString × Ty)) :
    ∀ {fs2 : List (PString × Ty)},
      (∀ p ∈ fs2, ∃ t1, lookupField fs0 p.1 = some t1 ∧ SepSub ΓK ΓR t1 p.2) →
      SepRecFields ΓK ΓR fs0 fs2
  | [], _ => .nil
  | (k, t2) :: rest, hall => by
    obtain ⟨t1, hlk, hsub⟩ := hall (k, t2) List.mem_cons_self
    exact .cons_keep hlk hsub (distinct_cov_to_sepRecFields fs0 (fun p hp => hall p (List.mem_cons_of_mem _ hp)))

private theorem sepSchemaSub_of_cov_same_keys {ΓK ΓR : List (List ColKey)}
    {es1 es2 : List (ColKey × Ty)} {tl1 tl2 : RowTail} {ord : Bool}
    (hs1 : SepSchema ΓK ΓR (.mk es1 tl1 ord) = true)
    (hs2 : SepSchema ΓK ΓR (.mk es2 tl2 ord) = true)
    (hd : distinctColKeys (es1.map Prod.fst) = true)
    (hk : es1.map Prod.fst = es2.map Prod.fst)
    (hcov : SepCovList ΓK ΓR (es1.map Prod.snd) (es2.map Prod.snd))
    (htl : match tl1, tl2 with
      | .closed, .closed => True
      | .rvar r1, .rvar r2 => r1 = r2 ∧ ord = false
      | .slush u1, .slush u2 => SepSub ΓK ΓR u1 u2 ∧ ord = false
      | _, _ => False) :
    SepSchemaSub ΓK ΓR (.mk es1 tl1 ord) (.mk es2 tl2 ord) := by
  have hpres : ∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true := by
    intro p hp
    have hk2 : p.1 ∈ es2.map Prod.fst := hk ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨⟨_, v2⟩, hm2, rfl⟩ := List.mem_map.mp hk2
    exact isSome_lookupColKey_of_mem (p := (p.1, v2)) hm2
  have hkl : SepKeyLookup ΓK ΓR es1 es2 := by
    have haux : ∀ {a1 a2 : List (ColKey × Ty)},
        distinctColKeys (a1.map Prod.fst) = true →
        a1.map Prod.fst = a2.map Prod.fst →
        SepCovList ΓK ΓR (a1.map Prod.snd) (a2.map Prod.snd) →
        SepKeyLookup ΓK ΓR a1 a2 := by
      intro a1 a2 hda hka hcova
      induction a1 generalizing a2 with
      | nil => cases a2 with | nil => exact .nil | cons _ _ => simp at hka
      | cons p1 r1 ih =>
        cases a2 with
        | nil => simp at hka
        | cons p2 r2 =>
          rcases p1 with ⟨k1, v1⟩; rcases p2 with ⟨k2, v2⟩
          simp at hka; obtain ⟨rfl, hr_eq⟩ := hka
          cases hcova with
          | cons hsub hcov' =>
            simp only [List.map_cons, distinctColKeys, Bool.and_eq_true] at hda
            have hrest := ih hda.2 hr_eq hcov'
            have hshift : ∀ {rem : List (ColKey × Ty)},
                (∀ q ∈ rem, q.1 ∈ r2.map Prod.fst) →
                SepKeyLookup ΓK ΓR r1 rem → SepKeyLookup ΓK ΓR ((k1, v1) :: r1) rem := by
              intro rem hmem hkl0
              induction rem with
              | nil => exact .nil
              | cons q tail' iht =>
                rcases q with ⟨kq, vq⟩
                cases hkl0 with
                | cons hlk' hs' hkl' =>
                  have hq1 : kq ∈ r1.map Prod.fst := hr_eq ▸ hmem (kq, vq) List.mem_cons_self
                  have hne : (k1 == kq) = false := by
                    cases hb : (k1 == kq)
                    · rfl
                    · have heq := LawfulBEq.eq_of_beq hb; subst heq
                      have hc := list_contains_of_mem hq1
                      rw [hc] at hda; cases hda.1
                  exact .cons (by simp [lookupColKey, hne, hlk']) hs'
                    (iht (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) hkl')
            exact .cons (by simp [lookupColKey]) hsub (hshift (fun z hz => List.mem_map.mpr ⟨z, hz, rfl⟩) hrest)
    exact haux hd hk hcov
  cases tl1 with
  | closed =>
    cases tl2 with
    | closed =>
      cases ord with
      | true => exact .ordered hs1 hs2 hk hcov
      | false => exact .unordered_closed hs1 hs2 hpres hkl
    | slush _ => cases htl
    | rvar _ => cases htl
  | rvar r1 =>
    cases tl2 with
    | closed => cases htl
    | slush _ => cases htl
    | rvar r2 =>
      obtain ⟨rfl, rfl⟩ := htl
      exact .unordered_rvar hs1 hs2 hpres hkl
  | slush u1 =>
    cases tl2 with
    | closed => cases htl
    | rvar _ => cases htl
    | slush u2 =>
      obtain ⟨hsub_u, rfl⟩ := htl
      have hdrop : SepSlushDropped ΓK ΓR es1 es2 u2 es1 :=
        forall_to_sepSlushDropped_aux (fun k1 t1 hnone2 hlk1 => by
          have his := hpres (k1, t1) (lookupColKey_mem hlk1)
          simp [hnone2] at his) es1 (fun _ hp => hp)
      exact .unordered_slush hs1 hs2 hkl hdrop (.slush hsub_u)

private theorem liftKeySubstAll_kvar (k : Nat) (i : Nat) :
    liftKeySubstAll k ColKey.kvar i = .kvar i := by
  unfold liftKeySubstAll
  split
  · rfl
  · rename_i hge
    simp [shiftKey, renameColKey, Nat.sub_add_cancel (Nat.le_of_not_lt hge)]

private theorem liftRowSubstAll_idRow (dt dk dr : Nat) (i : Nat) :
    liftRowSubstAll dt dk dr idRowSubst i = idRowSubst i := by
  unfold liftRowSubstAll
  split
  · rfl
  · rename_i hge
    simp [idRowSubst, shiftSchemaAll, renameAllSchema, renameAllKeyFields, renameAllRowTail,
      Nat.sub_add_cancel (Nat.le_of_not_lt hge)]

private theorem sepOpenSame_of_bi_sepSchemaSub {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {es1 es2 : List (ColKey × Ty)} {tl : RowTail}
    (hs12 : SepSchemaSub ΓK ΓR (.mk es1 tl false) (.mk es2 tl false))
    (hs21 : SepSchemaSub ΓK ΓR (.mk es2 tl false) (.mk es1 tl false)) :
    SepSub ΓK ΓR (.openRec (.mk es1 tl false)) (.openRec (.mk es2 tl false)) := by
  have hr12 := sepSchemaSub_to_rel hs12
  have hr21 := sepSchemaSub_to_rel hs21
  have hsep1 := hr12.1
  have hsep2 := hr12.2.1
  have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsep1; exact hsep1.1.1.1.1
  have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hsep2; exact hsep2.1.1.1.1
  refine .sep_open_same hsep1 hsep2 ?_ ?_
  · intro p hp
    have hlk1 := lookupColKey_of_mem_pairwise hwfK hpw1 hp
    obtain ⟨t2, hlk2, _⟩ := hr21.2.2.2.1 p.1 p.2 hlk1
    dsimp only [Schema.entries] at hlk2
    simp [hlk2]
  · refine forall_to_sepKeyLookupInv es1 es2 (fun k2 t2 hm2 => ?_)
    have hlk2 := lookupColKey_of_mem_pairwise hwfK hpw2 hm2
    obtain ⟨t1, hlk1, hsub12⟩ := hr12.2.2.2.1 k2 t2 hlk2
    dsimp only [Schema.entries] at hlk1
    obtain ⟨t2', hlk2', hsub21⟩ := hr21.2.2.2.1 k2 t1 hlk1
    dsimp only [Schema.entries] at hlk2'
    rw [hlk2] at hlk2'; cases hlk2'
    exact ⟨t1, hlk1, hsub12, hsub21⟩

mutual
theorem variance_sepSub {Δ : Adts} :
    ∀ (t : Ty) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfTy Δ (depth + vars.length) ΓK ΓR t = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVariance pol vars[k] (depth + k) t = true) →
      (if pol then SepSub ΓK ΓR (substTy σ1 t) (substTy σ2 t)
       else SepSub ΓK ΓR (substTy σ2 t) (substTy σ1 t))
  | .num, pol, _, _, _, _, _, _, _, _, _ | .str, pol, _, _, _, _, _, _, _, _, _
  | .singStr _, pol, _, _, _, _, _, _, _, _, _ | .bool, pol, _, _, _, _, _, _, _, _, _
  | .nothing, pol, _, _, _, _, _, _, _, _, _ | .top, pol, _, _, _, _, _, _, _, _, _
  | .bot, pol, _, _, _, _, _, _, _, _, _ => by
    cases pol <;> exact .sep_refl rfl
  | .tvar i, pol, depth, vars, _, _, σ1, σ2, _, hrel, hchk => by
    obtain ⟨_, hdep, hvars, hhi, hprops⟩ := hrel
    by_cases hltD : i < depth
    · obtain ⟨e1, e2⟩ := hdep i hltD
      cases pol <;> simp [substTy, substAll, e1, e2] <;> exact .sep_refl rfl
    · by_cases hltV : i < depth + vars.length
      · let k := i - depth
        have hk : k < vars.length := by omega
        have hik : depth + k = i := by omega
        have hd := hvars k hk
        have hc := hchk k hk
        rw [hik] at hd hc
        simp only [checkVariance, beq_self_eq_true, ↓reduceIte] at hc
        cases hvk : vars[k] <;> rw [hvk] at hd hc
        · cases hd with
          | cov hs =>
            cases pol
            · simp at hc
            · simp [substTy, substAll]; exact hs
        · cases hd with
          | contra hs =>
            cases pol
            · simp [substTy, substAll]; exact hs
            · simp at hc
        · cases hd with
          | inv hsa hsb =>
            cases pol <;> simp [substTy, substAll]
            · exact hsb
            · exact hsa
        · simp at hc
      · have heq := hhi i (by omega)
        cases pol <;> simp [substTy, substAll, heq] <;> exact .sep_refl (hprops i).2.1
  | .arrow ps r, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hps := variance_sepSub_list (Δ := Δ) ps (!pol) depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hr := variance_sepSub (Δ := Δ) r pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at hps hr ⊢ <;> exact .sep_arrow (sepCovList_to_contra hps) hr
  | .meth s fn, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hs := variance_sepSub (Δ := Δ) s (!pol) depth vars ΓK ΓR σ1 σ2 hwf.1.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hfn := variance_sepSub (Δ := Δ) fn pol depth vars ΓK ΓR σ1 σ2 hwf.1.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    have hc1 : isCallableMethFnTy (substAll σ1 ColKey.kvar idRowSubst fn) = true :=
      isCallableMethFnTy_substAll σ1 ColKey.kvar idRowSubst hwf.2
    have hc2 : isCallableMethFnTy (substAll σ2 ColKey.kvar idRowSubst fn) = true :=
      isCallableMethFnTy_substAll σ2 ColKey.kvar idRowSubst hwf.2
    cases pol <;> simp [substTy, substAll] at hs hfn ⊢
    · exact .sep_meth hc2 hc1 hs hfn
    · exact .sep_meth hc1 hc2 hs hfn
  | .forall_ b, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hadd0 : depth + vars.length + 1 = depth + 1 + vars.length := by omega
    rw [hadd0] at hwf
    have hb := variance_sepSub (Δ := Δ) b pol (depth + 1) vars ΓK ΓR (liftTySubst 1 σ1) (liftTySubst 1 σ2)
      hwf (sepVarEnvRel_lift_100 hrel)
      (fun k hk => by
        have h := hchk k hk
        simp [checkVariance] at h
        have hadd : depth + 1 + k = depth + k + 1 := by omega
        rwa [hadd])
    have heq1 : substAll (liftTySubstAll 1 0 0 σ1) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
        substTy (liftTySubst 1 σ1) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 1 0 0) b
    have heq2 : substAll (liftTySubstAll 1 0 0 σ2) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
        substTy (liftTySubst 1 σ2) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 1 0 0) b
    cases pol <;> simp only [substTy, substAll, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sep_forall hb
  | .forallKey av b, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hb := variance_sepSub (Δ := Δ) b pol depth vars
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (liftTySubstAll 0 1 0 σ1) (liftTySubstAll 0 1 0 σ2)
      hwf.2 (sepVarEnvRel_shift_010 av hrel)
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    have heq1 : substAll (liftTySubstAll 0 1 0 σ1) (liftKeySubstAll 1 ColKey.kvar) (liftRowSubstAll 0 1 0 idRowSubst) b =
        substTy (liftTySubstAll 0 1 0 σ1) b :=
      substAll_ext (fun _ => rfl) (liftKeySubstAll_kvar 1) (liftRowSubstAll_idRow 0 1 0) b
    have heq2 : substAll (liftTySubstAll 0 1 0 σ2) (liftKeySubstAll 1 ColKey.kvar) (liftRowSubstAll 0 1 0 idRowSubst) b =
        substTy (liftTySubstAll 0 1 0 σ2) b :=
      substAll_ext (fun _ => rfl) (liftKeySubstAll_kvar 1) (liftRowSubstAll_idRow 0 1 0) b
    cases pol <;> simp only [substTy, substAll, substColKeyList_id, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sep_forallKey hb
  | .forallRow av b, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hb := variance_sepSub (Δ := Δ) b pol depth vars ΓK (av :: ΓR)
      (liftTySubstAll 0 0 1 σ1) (liftTySubstAll 0 0 1 σ2)
      hwf.2 (sepVarEnvRel_shift_001 av hrel)
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    have heq1 : substAll (liftTySubstAll 0 0 1 σ1) ColKey.kvar (liftRowSubstAll 0 0 1 idRowSubst) b =
        substTy (liftTySubstAll 0 0 1 σ1) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 0 0 1) b
    have heq2 : substAll (liftTySubstAll 0 0 1 σ2) ColKey.kvar (liftRowSubstAll 0 0 1 idRowSubst) b =
        substTy (liftTySubstAll 0 0 1 σ2) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 0 0 1) b
    cases pol <;> simp only [substTy, substAll, substColKeyList_id, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sep_forallRow hb
  | .mu b, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    have hsep1 : SepTy ΓK ΓR (substTy σ1 (.mu b)) = true :=
      sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).1, (hrel.2.2.2.2 i).2.2.1⟩))
        (wfTy_to_sepTy hwf)
    have hsep2 : SepTy ΓK ΓR (substTy σ2 (.mu b)) = true :=
      sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).2.1, (hrel.2.2.2.2 i).2.2.2⟩))
        (wfTy_to_sepTy hwf)
    cases hvarsEmpty : vars with
    | nil =>
      obtain ⟨_, hdep, _, hhi, _⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp [hvarsEmpty]; omega)
      have heqMu : substTy σ1 (.mu b) = substTy σ2 (.mu b) := substTy_ext heqAll (.mu b)
      cases pol <;> rw [heqMu] <;> exact .sep_refl hsep2
    | cons _ _ =>
      have hc0 := hchk 0 (by simp [hvarsEmpty])
      simp [checkVariance] at hc0
      have heqBody : substTy (liftTySubstAll 1 0 0 σ1) b = substTy (liftTySubstAll 1 0 0 σ2) b :=
        substTy_eq_of_tvarOnlyBelow hc0 (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rfl)
      have heq1 : substAll (liftTySubstAll 1 0 0 σ1) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
          substTy (liftTySubstAll 1 0 0 σ1) b :=
        substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 1 0 0) b
      have heq2 : substAll (liftTySubstAll 1 0 0 σ2) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
          substTy (liftTySubstAll 1 0 0 σ2) b :=
        substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_idRow 1 0 0) b
      dsimp only [substTy] at heq1 heq2 heqBody
      have heqMu : substTy σ1 (.mu b) = substTy σ2 (.mu b) := by
        simp [substTy, substAll, heq1, heq2, heqBody]
      cases pol <;> rw [heqMu] <;> exact .sep_refl hsep2
  | .tuple ts, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hts := variance_sepSub_list (Δ := Δ) ts pol depth vars ΓK ΓR σ1 σ2 hwf hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at hts ⊢ <;> exact .sep_tuple hts
  | .ref t, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have ht1 := variance_sepSub (Δ := Δ) t pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have ht2 := variance_sepSub (Δ := Δ) t (!pol) depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ht1 ht2 ⊢ <;> exact .sep_ref ht1 ht2
  | .rawArray t, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have ht1 := variance_sepSub (Δ := Δ) t pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have ht2 := variance_sepSub (Δ := Δ) t (!pol) depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ht1 ht2 ⊢ <;> exact .sep_rawArray ht1 ht2
  | .record fs, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    have hsep1 : SepTyFields ΓK ΓR (substAllFields σ1 ColKey.kvar idRowSubst fs) = true :=
      sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).1, (hrel.2.2.2.2 i).2.2.1⟩))
        (wfTy_to_sepTy hwf)
    have hsep2 : SepTyFields ΓK ΓR (substAllFields σ2 ColKey.kvar idRowSubst fs) = true :=
      sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).2.1, (hrel.2.2.2.2 i).2.2.2⟩))
        (wfTy_to_sepTy hwf)
    simp [WfTy] at hwf
    have hfs := variance_sepSub_fields (Δ := Δ) fs pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    have hd1 : distinctStrings ((substAllFields σ1 ColKey.kvar idRowSubst fs).map Prod.fst) = true := by
      rw [substAllFields_fst]; exact hwf.1
    have hd2 : distinctStrings ((substAllFields σ2 ColKey.kvar idRowSubst fs).map Prod.fst) = true := by
      rw [substAllFields_fst]; exact hwf.1
    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, substTy, substAll] at hfs ⊢
    · exact .sep_record hsep2 (distinct_cov_to_sepRecFields _ (fun p hp => hfs p hp hd1))
    · exact .sep_record hsep1 (distinct_cov_to_sepRecFields _ (fun p hp => hfs p hp hd2))
  | .table s, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have hs := variance_sepSub_schema (Δ := Δ) s false pol depth vars ΓK ΓR σ1 σ2 hwf hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at hs ⊢ <;> exact .sep_table hs
  | .row s, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    have hsep1 : SepSchema ΓK ΓR (substAllSchema σ1 ColKey.kvar idRowSubst s) = true :=
      sepSchema_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).1, (hrel.2.2.2.2 i).2.2.1⟩))
        (wfSchema_to_sepSchema (by simp [WfTy] at hwf; exact hwf.1))
    have hsep2 : SepSchema ΓK ΓR (substAllSchema σ2 ColKey.kvar idRowSubst s) = true :=
      sepSchema_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).2.1, (hrel.2.2.2.2 i).2.2.2⟩))
        (wfSchema_to_sepSchema (by simp [WfTy] at hwf; exact hwf.1))
    simp [WfTy] at hwf
    have hs := variance_sepSub_schema (Δ := Δ) s true pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at hs ⊢
    · exact .sep_row hsep2 hsep1 hs
    · exact .sep_row hsep1 hsep2 hs
  | .openRec s, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    have hwfS : WfSchema Δ (depth + vars.length) ΓK ΓR s = true := by
      simp only [WfTy, Bool.and_eq_true] at hwf; exact hwf.1.1
    have hs1 := variance_sepSub_schema (Δ := Δ) s false pol depth vars ΓK ΓR σ1 σ2 hwfS hrel
      (fun k hk => by have h := hchk k hk; simp only [checkVariance, Bool.and_eq_true] at h; exact h.1.2)
    have hs2 := variance_sepSub_schema (Δ := Δ) s false (!pol) depth vars ΓK ΓR σ1 σ2 hwfS hrel
      (fun k hk => by have h := hchk k hk; simp only [checkVariance, Bool.and_eq_true] at h; exact h.2)
    rcases s with ⟨es, tl, ord⟩
    simp only [WfTy, Bool.and_eq_true] at hwf
    have hord : ord = false := by cases ord <;> simp [Schema.ordered] at hwf ⊢
    subst hord
    have hns : isSlushTail tl = false := by cases h : isSlushTail tl <;> simp [Schema.tail, h] at hwf ⊢
    cases tl with
    | slush _ => simp [isSlushTail] at hns
    | closed =>
      cases pol <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        substTy, substAll, substAllSchema] at hs1 hs2 ⊢
      · exact sepOpenSame_of_bi_sepSchemaSub hrel.1 hs1 hs2
      · exact sepOpenSame_of_bi_sepSchemaSub hrel.1 hs1 hs2
    | rvar r =>
      cases pol <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        substTy, substAll, substAllSchema, idRowSubst, List.append_nil] at hs1 hs2 ⊢
      · exact sepOpenSame_of_bi_sepSchemaSub hrel.1 hs1 hs2
      · exact sepOpenSame_of_bi_sepSchemaSub hrel.1 hs1 hs2
  | .data _ as_, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have has := variance_sepSub_vars (Δ := Δ) as_ pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at has ⊢ <;> exact .sep_data has
  | .refine _ as_ _ u, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have has := variance_sepSub_vars (Δ := Δ) as_ pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hu := variance_sepSub (Δ := Δ) u pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at has hu ⊢ <;> exact .sep_refine_same has hu
  | .union a b, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTy] at hwf
    have ha := variance_sepSub (Δ := Δ) a pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hb := variance_sepSub (Δ := Δ) b pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ha hb ⊢
    · exact .sep_union_elim (.sep_union_l (sepSub_sepTy hb).2 ha) (.sep_union_r (sepSub_sepTy ha).2 hb)
    · exact .sep_union_elim (.sep_union_l (sepSub_sepTy hb).2 ha) (.sep_union_r (sepSub_sepTy ha).2 hb)

theorem variance_sepSub_schema {Δ : Adts} :
    ∀ (s : Schema) (unord : Bool) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfSchema Δ (depth + vars.length) ΓK ΓR s = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceSchema pol vars[k] (depth + k) s = true) →
      (if pol then
         SepSchemaSub ΓK ΓR
           (if unord then (substAllSchema σ1 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ1 ColKey.kvar idRowSubst s)
           (if unord then (substAllSchema σ2 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ2 ColKey.kvar idRowSubst s)
       else
         SepSchemaSub ΓK ΓR
           (if unord then (substAllSchema σ2 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ2 ColKey.kvar idRowSubst s)
           (if unord then (substAllSchema σ1 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ1 ColKey.kvar idRowSubst s))
  | .mk es tl ord, unord, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    have hsep0 : SepSchema ΓK ΓR (.mk es tl ord) = true := wfSchema_to_sepSchema hwf
    have hsep1 : SepSchema ΓK ΓR (substAllSchema σ1 ColKey.kvar idRowSubst (.mk es tl ord)) = true :=
      sepSchema_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).1, (hrel.2.2.2.2 i).2.2.1⟩)) hsep0
    have hsep2 : SepSchema ΓK ΓR (substAllSchema σ2 ColKey.kvar idRowSubst (.mk es tl ord)) = true :=
      sepSchema_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).2.1, (hrel.2.2.2.2 i).2.2.2⟩)) hsep0
    cases vars with
    | nil =>
      obtain ⟨_, hdep, _, hhi, _⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp; omega)
      have heqS : substAllSchema σ1 ColKey.kvar idRowSubst (.mk es tl ord) =
          substAllSchema σ2 ColKey.kvar idRowSubst (.mk es tl ord) :=
        substAllSchema_ext heqAll (fun _ => rfl) (fun _ => rfl) (.mk es tl ord)
      cases unord <;> cases pol <;> simp [heqS]
      · exact .refl hsep2
      · exact .refl hsep2
      · exact .refl (sepSchema_withOrdered hsep2)
      · exact .refl (sepSchema_withOrdered hsep2)
    | cons v0 vrest =>
      have hc0 := hchk 0 (Nat.zero_lt_succ vrest.length)
      have hd : distinctColKeys (es.map Prod.fst) = true := by
        cases tl with
        | closed => simp [checkVarianceSchema] at hc0; exact hc0.1.1
        | slush _ => simp [checkVarianceSchema] at hc0; exact hc0.1.1.1
        | rvar _ => simp [checkVarianceSchema] at hc0; exact hc0.1.1.1
      have hk1 : (substAllKeyFields σ1 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
        rw [substAllKeyFields_fst]; simp [substColKey_id]
      have hk2 : (substAllKeyFields σ2 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
        rw [substAllKeyFields_fst]; simp [substColKey_id]
      have hwfEs : WfKeyFields Δ (depth + (v0 :: vrest).length) ΓK ΓR es = true := by
        cases tl with
        | closed => simp [WfSchema] at hwf; exact hwf.2
        | slush _ => simp [WfSchema] at hwf; exact hwf.1.2
        | rvar _ => simp only [WfSchema, Bool.and_eq_true] at hwf; exact hwf.1.2
      have hcov := variance_sepSub_keyFields (Δ := Δ) es pol depth (v0 :: vrest) ΓK ΓR σ1 σ2 hwfEs hrel
        (fun k hk => by
          have h := hchk k hk
          cases tl with
          | closed => simp [checkVarianceSchema] at h; exact h.2
          | slush _ => simp [checkVarianceSchema] at h; exact h.1.2
          | rvar _ => simp [checkVarianceSchema] at h; exact h.1.2)
      cases tl with
      | closed =>
        have hsep1u := sepSchema_withOrdered hsep1
        have hsep2u := sepSchema_withOrdered hsep2
        cases unord <;> cases pol <;>
          simp only [Bool.false_eq_true, ↓reduceIte, substAllSchema, Schema.withOrdered] at hsep1 hsep2 hsep1u hsep2u hcov ⊢
        · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
          exact sepSchemaSub_of_cov_same_keys hsep2 hsep1 (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
          exact sepSchemaSub_of_cov_same_keys hsep1 hsep2 (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
          exact sepSchemaSub_of_cov_same_keys hsep2u hsep1u (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
          exact sepSchemaSub_of_cov_same_keys hsep1u hsep2u (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov trivial
      | rvar r =>
        cases ord with
        | false =>
          cases unord <;> cases pol <;>
            simp only [Bool.false_eq_true, ↓reduceIte, substAllSchema, idRowSubst, List.append_nil, Schema.withOrdered] at hsep1 hsep2 hcov ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep2 hsep1 (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep1 hsep2 (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep2 hsep1 (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep1 hsep2 (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨rfl, rfl⟩
        | true => simp [checkVarianceSchema] at hc0
      | slush u =>
        have hwfU : WfTy Δ (depth + (v0 :: vrest).length) ΓK ΓR u = true := by
          simp [WfSchema] at hwf; exact hwf.2.1.2
        have hu := variance_sepSub (Δ := Δ) u pol depth (v0 :: vrest) ΓK ΓR σ1 σ2 hwfU hrel
          (fun k hk => by have h := hchk k hk; simp [checkVarianceSchema] at h; exact h.2.2)
        cases ord with
        | false =>
          cases unord <;> cases pol <;>
            simp only [Bool.false_eq_true, ↓reduceIte, substTy, substAllSchema, Schema.withOrdered] at hsep1 hsep2 hcov hu ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep2 hsep1 (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep1 hsep2 (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep2 hsep1 (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact sepSchemaSub_of_cov_same_keys hsep1 hsep2 (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨hu, rfl⟩
        | true => simp [checkVarianceSchema] at hc0

theorem variance_sepSub_keyFields {Δ : Adts} :
    ∀ (es : List (ColKey × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfKeyFields Δ (depth + vars.length) ΓK ΓR es = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceKeyFields pol vars[k] (depth + k) es = true) →
      (if pol then SepCovList ΓK ΓR (substAllList σ1 ColKey.kvar idRowSubst (es.map Prod.snd))
                                    (substAllList σ2 ColKey.kvar idRowSubst (es.map Prod.snd))
       else SepCovList ΓK ΓR (substAllList σ2 ColKey.kvar idRowSubst (es.map Prod.snd))
                             (substAllList σ1 ColKey.kvar idRowSubst (es.map Prod.snd)))
  | [], pol, _, _, _, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (_, ft) :: rest, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfKeyFields] at hwf
    have ht := variance_sepSub (Δ := Δ) ft pol depth vars ΓK ΓR σ1 σ2 hwf.1.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceKeyFields] at h; exact h.1)
    have hrest := variance_sepSub_keyFields (Δ := Δ) rest pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceKeyFields] at h; exact h.2)
    cases pol <;> simp [substAllList, substTy] at ht hrest ⊢ <;> exact .cons ht hrest

theorem variance_sepSub_list {Δ : Adts} :
    ∀ (l : List Ty) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfTyList Δ (depth + vars.length) ΓK ΓR l = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceList pol vars[k] (depth + k) l = true) →
      (if pol then SepCovList ΓK ΓR (substAllList σ1 ColKey.kvar idRowSubst l)
                                    (substAllList σ2 ColKey.kvar idRowSubst l)
       else SepCovList ΓK ΓR (substAllList σ2 ColKey.kvar idRowSubst l)
                             (substAllList σ1 ColKey.kvar idRowSubst l))
  | [], pol, _, _, _, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | x :: xs, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTyList] at hwf
    have hx := variance_sepSub (Δ := Δ) x pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.1)
    have hxs := variance_sepSub_list (Δ := Δ) xs pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.2)
    cases pol <;> simp [substAllList, substTy] at hx hxs ⊢ <;> exact .cons hx hxs

theorem variance_sepSub_fields {Δ : Adts} :
    ∀ (f : List (PString × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfTyFields Δ (depth + vars.length) ΓK ΓR f = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceFields pol vars[k] (depth + k) f = true) →
      (if pol then
         ∀ p ∈ substAllFields σ2 ColKey.kvar idRowSubst f,
           distinctStrings ((substAllFields σ2 ColKey.kvar idRowSubst f).map Prod.fst) = true →
           ∃ t1, lookupField (substAllFields σ1 ColKey.kvar idRowSubst f) p.1 = some t1 ∧ SepSub ΓK ΓR t1 p.2
       else
         ∀ p ∈ substAllFields σ1 ColKey.kvar idRowSubst f,
           distinctStrings ((substAllFields σ1 ColKey.kvar idRowSubst f).map Prod.fst) = true →
           ∃ t2, lookupField (substAllFields σ2 ColKey.kvar idRowSubst f) p.1 = some t2 ∧ SepSub ΓK ΓR t2 p.2)
  | [], pol, _, _, _, _, _, _, _, _, _ => by
    cases pol <;> simp [substAllFields]
  | (k0, ft) :: rest, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTyFields] at hwf
    have ht := variance_sepSub (Δ := Δ) ft pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.1)
    have hrest := variance_sepSub_fields (Δ := Δ) rest pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.2)
    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, substAllFields, substTy] at ht hrest ⊢
    · intro p hp hd1
      simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd1
      cases List.mem_cons.mp hp with
      | inl heq => subst heq; exact ⟨_, by simp [lookupField], ht⟩
      | inr hm =>
        have hk_in : p.1 ∈ (substAllFields σ1 ColKey.kvar idRowSubst rest).map Prod.fst :=
          List.mem_map.mpr ⟨p, hm, rfl⟩
        have hne : (k0 == p.1) = false := by
          cases hb : (k0 == p.1)
          · rfl
          · have heq := LawfulBEq.eq_of_beq hb
            rw [← heq] at hk_in
            have hc := list_contains_of_mem hk_in
            rw [hc] at hd1; cases hd1.1
        obtain ⟨t2, hlk2, hs2⟩ := hrest p hm hd1.2
        exact ⟨t2, by simp [lookupField, hne, hlk2], hs2⟩
    · intro p hp hd2
      simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd2
      cases List.mem_cons.mp hp with
      | inl heq => subst heq; exact ⟨_, by simp [lookupField], ht⟩
      | inr hm =>
        have hk_in : p.1 ∈ (substAllFields σ2 ColKey.kvar idRowSubst rest).map Prod.fst :=
          List.mem_map.mpr ⟨p, hm, rfl⟩
        have hne : (k0 == p.1) = false := by
          cases hb : (k0 == p.1)
          · rfl
          · have heq := LawfulBEq.eq_of_beq hb
            rw [← heq] at hk_in
            have hc := list_contains_of_mem hk_in
            rw [hc] at hd2; cases hd2.1
        obtain ⟨t1, hlk1, hs1⟩ := hrest p hm hd2.2
        exact ⟨t1, by simp [lookupField, hne, hlk1], hs1⟩

theorem variance_sepSub_vars {Δ : Adts} :
    ∀ (v : List (Variance × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance)
      (ΓK ΓR : List (List ColKey)) (σ1 σ2 : Nat → Ty),
      WfTyVars Δ (depth + vars.length) ΓK ΓR v = true →
      SepVarEnvRel ΓK ΓR depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceDataArgs pol vars[k] (depth + k) v = true) →
      (if pol then SepDataArgs ΓK ΓR (substAllVarList σ1 ColKey.kvar idRowSubst v)
                                     (substAllVarList σ2 ColKey.kvar idRowSubst v)
       else SepDataArgs ΓK ΓR (substAllVarList σ2 ColKey.kvar idRowSubst v)
                              (substAllVarList σ1 ColKey.kvar idRowSubst v))
  | [], pol, _, _, _, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (vr, vt) :: rest, pol, depth, vars, ΓK, ΓR, σ1, σ2, hwf, hrel, hchk => by
    simp [WfTyVars] at hwf
    have hrest := variance_sepSub_vars (Δ := Δ) rest pol depth vars ΓK ΓR σ1 σ2 hwf.2 hrel
      (fun k hk => by
        have h := hchk k hk
        cases vr <;> simp [checkVarianceDataArgs] at h
        · exact h.2
        · exact h.2
        · exact h.2
        · exact h)
    cases vr with
    | cov =>
      have ht := variance_sepSub (Δ := Δ) vt pol depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substAllVarList, substTy] at ht hrest ⊢ <;> exact .cons_cov ht hrest
    | contra =>
      have ht := variance_sepSub (Δ := Δ) vt (!pol) depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substAllVarList, substTy] at ht hrest ⊢ <;> exact .cons_contra ht hrest
    | inv =>
      have ht1 := variance_sepSub (Δ := Δ) vt true depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.1)
      have ht2 := variance_sepSub (Δ := Δ) vt false depth vars ΓK ΓR σ1 σ2 hwf.1 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.2)
      simp [substTy] at ht1 ht2
      cases pol <;> simp [substAllVarList] at hrest ⊢
      · exact .cons_inv ht2 ht1 hrest
      · exact .cons_inv ht1 ht2 hrest
    | bivar =>
      have hs1 := sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).1, (hrel.2.2.2.2 i).2.2.1⟩))
        (wfTy_to_sepTy hwf.1)
      have hs2 := sepTy_substAll (allSubstValid_tyOnly hrel.1 (fun i => ⟨(hrel.2.2.2.2 i).2.1, (hrel.2.2.2.2 i).2.2.2⟩))
        (wfTy_to_sepTy hwf.1)
      cases pol <;> simp [substAllVarList] at hrest ⊢
      · exact .cons_bivar hs2 hs1 hrest
      · exact .cons_bivar hs1 hs2 hrest
end

private theorem zip_sepDataArgOne_get {ΓK ΓR : List (List ColKey)} :
    ∀ {vars : List Variance} {as1 as2 : List Ty},
      (hl1 : vars.length = as1.length) →
      (hl2 : vars.length = as2.length) →
      SepDataArgs ΓK ΓR (vars.zip as1) (vars.zip as2) →
      ∀ k (hk : k < vars.length),
        SepDataArgOne ΓK ΓR vars[k] (as1[k]'(by omega)) (as2[k]'(by omega))
  | [], [], [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .cov :: _, _ :: _, _ :: _, _, _, .cons_cov hd _, 0, _ => .cov hd
  | .contra :: _, _ :: _, _ :: _, _, _, .cons_contra hd _, 0, _ => .contra hd
  | .inv :: _, _ :: _, _ :: _, _, _, .cons_inv ha hb _, 0, _ => .inv ha hb
  | .bivar :: _, _ :: _, _ :: _, _, _, .cons_bivar h1 h2 _, 0, _ => .bivar h1 h2
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons_cov _ hds, k + 1, hk =>
    zip_sepDataArgOne_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons_contra _ hds, k + 1, hk =>
    zip_sepDataArgOne_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons_inv _ _ hds, k + 1, hk =>
    zip_sepDataArgOne_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons_bivar _ _ hds, k + 1, hk =>
    zip_sepDataArgOne_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)

private theorem noSurfaceMeth_of_getElem :
    ∀ {ts : List Ty} {i : Nat} {u : Ty},
      noSurfaceMethList ts = true → ts[i]? = some u → noSurfaceMeth u = true
  | [], _, _, _, hg => by simp at hg
  | _ :: _, 0, _, hnm, hg => by simp [noSurfaceMethList] at hnm; cases hg; exact hnm.1
  | _ :: rest, i + 1, _, hnm, hg => by simp [noSurfaceMethList] at hnm; exact noSurfaceMeth_of_getElem hnm.2 hg

theorem variance_substTyList_sepSub {Δ : Adts} {vars : List Variance} {as1 as2 : List Ty} {ft : Ty}
    (hl1 : vars.length = as1.length)
    (hl2 : vars.length = as2.length)
    (hsep1 : SepTyList [] [] as1 = true)
    (hsep2 : SepTyList [] [] as2 = true)
    (hnm1 : noSurfaceMethList as1 = true)
    (hnm2 : noSurfaceMethList as2 = true)
    (hwfFt : WfTy Δ vars.length [] [] ft = true)
    (hargs : SepDataArgs [] [] (vars.zip as1) (vars.zip as2))
    (hchk : ∀ k (hk : k < vars.length), checkVariance true vars[k] k ft = true) :
    SepSub [] [] (substTyList as1 ft) (substTyList as2 ft) := by
  unfold substTyList
  have hrel : SepVarEnvRel [] [] 0 vars
      (fun i => match as1[i]? with | some u => u | none => .tvar (i - as1.length))
      (fun i => match as2[i]? with | some u => u | none => .tvar (i - as2.length)) := by
    refine ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : k < as1.length := hl1 ▸ hk
      have hk2 : k < as2.length := hl2 ▸ hk
      simp only [Nat.zero_add, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      exact zip_sepDataArgOne_get hl1 hl2 hargs k hk
    · intro i hi
      dsimp only
      have hge1 : ¬ (i < as1.length) := by omega
      have hge2 : ¬ (i < as2.length) := by omega
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge1), List.getElem?_eq_none (Nat.le_of_not_lt hge2), ← hl1, ← hl2]
    · intro i
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases hg1 : as1[i]? with | none => rfl | some u1 => exact sepTy_of_getElem hsep1 hg1
      · cases hg2 : as2[i]? with | none => rfl | some u2 => exact sepTy_of_getElem hsep2 hg2
      · cases hg1 : as1[i]? with | none => rfl | some u1 => exact noSurfaceMeth_of_getElem hnm1 hg1
      · cases hg2 : as2[i]? with | none => rfl | some u2 => exact noSurfaceMeth_of_getElem hnm2 hg2
  have hwfFt' : WfTy Δ (0 + vars.length) [] [] ft = true := by simpa using hwfFt
  have hchk' : ∀ k (hk : k < vars.length), checkVariance true vars[k] (0 + k) ft = true := by
    intro k hk; simpa using hchk k hk
  exact variance_sepSub (Δ := Δ) ft true 0 vars [] [] _ _ hwfFt' hrel hchk'

theorem isValFields_to_forall_val : ∀ {fs : List (PString × Expr)}, isValFields fs = true → ∀ p ∈ fs, isVal p.2 = true
  | [], _, _, hm => by cases hm
  | (_, _) :: _, hv, _, hm => by
    simp [isValFields] at hv
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hv.1
    | inr h => exact isValFields_to_forall_val hv.2 _ h

theorem isValRows_to_forall_val : ∀ {rs : List (List Expr)}, isValRows rs = true → ∀ r ∈ rs, ∀ v ∈ r, isVal v = true
  | [], _, _, hm, _, _ => by cases hm
  | _ :: _, hv, _, hm, v, hvm => by
    simp [isValRows] at hv
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact isValList_to_forall hv.1 v hvm
    | inr h => exact isValRows_to_forall_val hv.2 _ h v hvm

theorem hasType_noWrapperBVar {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {e : Expr} {T : Ty}
    (ht : HasType Δ D ST tvars ΓK ΓR [] e T) :
    noWrapperBVar e = true := by
  suffices hmain : ∀ {tv gk gr g e0 U}, HasType Δ D ST tv gk gr g e0 U → g = [] → noWrapperBVar e0 = true from
    hmain ht rfl
  intro tv gk gr g e0 U h
  have hrec := @HasType.rec Δ D ST RI
    (fun _ _ _ g e0 _ _ => g = [] → noWrapperBVar e0 = true)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_bvar => intro _ _ _ _ _ _ hi hg; subst hg; simp at hi
  case t_tyLam => intro _ _ _ _ _ _ _ _ ih hg; exact ih (by simp [hg])
  case t_keyLam => intro _ _ _ _ _ _ _ _ _ _ ih hg; exact ih (by simp [hg])
  case t_rowLam => intro _ _ _ _ _ _ _ _ _ _ ih hg; exact ih (by simp [hg])
  case t_fold => intro _ _ _ _ _ _ _ _ _ ih hg; exact ih hg
  case t_refine_val => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih hg; exact ih hg
  case t_subsumption => intro _ _ _ _ _ _ _ _ _ _ ih hg; exact ih hg
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case t => exact h
  all_goals (intros; rfl)

theorem hasType_val_nonFuncMeth_top {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {T : Ty}
    (hv : isVal v = true)
    (hnfm : (isFuncVal v || isMethVal v) = false)
    (ht : HasType Δ D ST 0 [] [] [] v T) :
    HasType Δ D ST 0 [] [] [] v .top := by
  suffices hmain : ∀ {tvars ΓK ΓR Γ e U},
      HasType Δ D ST tvars ΓK ΓR Γ e U →
      isVal e = true → (isFuncVal e || isMethVal e) = false →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      HasType Δ D ST 0 [] [] [] e .top from
    hmain ht hv hnfm rfl rfl rfl rfl
  intro tvars ΓK ΓR Γ e U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e _ _ =>
      isVal e = true → (isFuncVal e || isMethVal e) = false →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      HasType Δ D ST 0 [] [] [] e .top)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_lit_num => intros; exact .t_subsumption .t_lit_num rfl (.sep_top rfl rfl)
  case t_lit_str => intros; exact .t_subsumption .t_lit_str rfl (.sep_top rfl rfl)
  case t_lit_bool => intros; exact .t_subsumption .t_lit_bool rfl (.sep_top rfl rfl)
  case t_lit_nothing => intros; exact .t_subsumption .t_lit_nothing rfl (.sep_top rfl rfl)
  case t_lam => intro _ _ _ _ _ _ _ _ _ _ _ _ hn; simp [isFuncVal, peelWrappers] at hn
  case t_recLam => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn; simp [isFuncVal, peelWrappers] at hn
  case t_methVal => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn; simp [isMethVal, peelWrappers] at hn
  case t_tyLam =>
    intro _ _ _ _ _ _ hps hbody _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_tyLam hps hbody
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_keyLam =>
    intro _ _ _ _ _ _ _ hps hwav hbody _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_keyLam hps hwav hbody
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_rowLam =>
    intro _ _ _ _ _ _ _ hps hwav hbody _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_rowLam hps hwav hbody
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_fold =>
    intro _ _ _ _ _ _ hsepM hfM he _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .t_subsumption (HasType.t_fold hsepM hfM he) rfl (.sep_top hsepM rfl)
  case t_tuple =>
    intro _ _ _ _ alloc _ _ hargs _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_tuple (alloc := alloc) hargs
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_record =>
    intro _ _ _ _ alloc _ _ hdist hfs _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_record (alloc := alloc) hdist hfs
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_record_val =>
    intro _ _ _ _ id _ _ _ hvf hnw hdV hdF hpick htop hfs _ _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_record_val (id := id) hvf hnw hdV hdF hpick htop hfs
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_rowLit =>
    intro _ _ _ _ alloc _ _ hdist hnm hfs _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_rowLit (alloc := alloc) hdist hnm hfs
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_tableLit =>
    intro _ _ _ _ alloc _ hintTys _ _ hdist hlen hsepC hfC hnmC hrows _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_tableLit (alloc := alloc) (hintTys := hintTys) hdist hlen hsepC hfC hnmC hrows
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .t_subsumption (HasType.t_refVal hloc hsep hf hnm) rfl (.sep_top hsep rfl)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .t_subsumption (HasType.t_arrVal hloc hsep hf hnm) rfl (.sep_top hsep rfl)
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ alloc _ _ _ hadt hvar hlen hsepA hfA hnmA hargs _ _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_adtCtor (alloc := alloc) hadt hvar hlen hsepA hfA hnmA hargs
    exact .t_subsumption ht0 rfl (.sep_top (hasType_sepTy ht0 rfl rfl) rfl)
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih hval hn htv hgk hgr hg
    exact ih hval hn htv hgk hgr hg
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ _ ih hval hn htv hgk hgr hg
    exact ih hval hn htv hgk hgr hg
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case t => exact h
  all_goals (intro _ _ _ _; intros; rename_i hval _ _ _ _ _; cases hval)

private theorem hasTypeFields_noWrapperBVarFields {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR [] fs fts → noWrapperBVarFields fs = true
  | [], [], .nil => rfl
  | (_, _) :: _, (_, _) :: _, .cons he hrest => by
    simp [noWrapperBVarFields, hasType_noWrapperBVar he, hasTypeFields_noWrapperBVarFields hrest]

private theorem hasTypeFields_filterTop {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {vfs : List (PString × Expr)} {fts : List (PString × Ty)},
      isValFields vfs = true →
      HasTypeFields Δ D ST 0 [] [] [] vfs fts →
      HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals vfs)
        (List.replicate (filterTypedRecordVals vfs).length .top)
  | [], [], _, .nil => .nil
  | (_, e) :: rest, (_, _) :: _, hvf, .cons he hrest => by
    simp [isValFields] at hvf
    have ih := hasTypeFields_filterTop hvf.2 hrest
    simp only [filterTypedRecordVals]
    cases hn : isFuncVal e || isMethVal e with
    | true => exact ih
    | false => exact .cons (hasType_val_nonFuncMeth_top hvf.1 hn he) ih

inductive ClosedValInv (Δ : Adts) (D : Defs) (ST : StoreTy) : Expr → Ty → Prop where
  | cvi_num {nv T} :
      SepSub [] [] .num T →
      ClosedValInv Δ D ST (.lit (.num nv)) T
  | cvi_str {s T} :
      SepSub [] [] (.singStr (.lit s)) T →
      ClosedValInv Δ D ST (.lit (.str s)) T
  | cvi_bool {b T} :
      SepSub [] [] .bool T →
      ClosedValInv Δ D ST (.lit (.bool b)) T
  | cvi_nothing {T} :
      SepSub [] [] .nothing T →
      ClosedValInv Δ D ST (.lit .nothing) T
  | cvi_lam {ps body retTy T} :
      SepTyList [] [] ps = true →
      freeFromList 0 0 0 ps = true →
      HasType Δ D ST 0 [] [] ps body retTy →
      SepSub [] [] (.arrow ps retTy) T →
      ClosedValInv Δ D ST (.lam ps body) T
  | cvi_recLam {sig bodies idx pArgs pbs ps rt resTy T} :
      sig.length = bodies.length →
      sig[idx]? = some (pbs, ps, rt) →
      SepTyList [] [] (sigRecTys sig) = true →
      freeFromList 0 0 0 (sigRecTys sig) = true →
      SepTy [] [] resTy = true →
      freeFrom 0 0 0 resTy = true →
      applyPolyArgsRel 0 [] [] pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy →
      HasTypeBodies Δ D ST 0 [] [] (sigRecTys sig) sig bodies →
      SepSub [] [] resTy T →
      ClosedValInv Δ D ST (.recLam sig bodies idx pArgs) T
  | cvi_meth {selfTy fnBody fnTy T} :
      (SepTy [] [] selfTy = true ∧ validMethSelfTy selfTy = true) →
      freeFrom 0 0 0 selfTy = true →
      isCallableMethFnTy fnTy = true →
      HasType Δ D ST 0 [] [] [selfTy] fnBody fnTy →
      SepSub [] [] (.meth selfTy fnTy) T →
      ClosedValInv Δ D ST (.methVal selfTy fnBody) T
  | cvi_tyLam {body bodyTy T} :
      isPolySafe body = true →
      HasType Δ D ST 1 [] [] [] body bodyTy →
      SepSub [] [] (.forall_ bodyTy) T →
      ClosedValInv Δ D ST (.tyLam body) T
  | cvi_keyLam {avoid body bodyTy T} :
      isPolySafe body = true →
      WfColKeyList 0 avoid = true →
      HasType Δ D ST 0 [shiftKeyList 1 avoid] [] [] body bodyTy →
      SepSub [] [] (.forallKey avoid bodyTy) T →
      ClosedValInv Δ D ST (.keyLam avoid body) T
  | cvi_rowLam {avoid body bodyTy T} :
      isPolySafe body = true →
      WfColKeyList 0 avoid = true →
      HasType Δ D ST 0 [] [avoid] [] body bodyTy →
      SepSub [] [] (.forallRow avoid bodyTy) T →
      ClosedValInv Δ D ST (.rowLam avoid body) T
  | cvi_fold {body v T} :
      isVal v = true →
      SepTy [] [] (.mu body) = true →
      freeFrom 0 0 0 (.mu body) = true →
      HasType Δ D ST 0 [] [] [] v (substTy0 (.mu body) body) →
      SepSub [] [] (.mu body) T →
      ClosedValInv Δ D ST (.fold (.mu body) v) T
  | cvi_tuple {id vs ts T} :
      isValList vs = true →
      HasTypeArgs Δ D ST 0 [] [] [] vs ts →
      SepSub [] [] (.tuple ts) T →
      ClosedValInv Δ D ST (.tuple (some id) vs) T
  | cvi_record {id vfs vfsActive fts T} :
      isValFields vfs = true →
      (noWrapperBVarFields vfs = true ∧
       distinctStrings (vfs.map Prod.fst) = true ∧
       distinctStrings (fts.map Prod.fst) = true ∧
       pickRecordFields vfs (fts.map Prod.fst) = some vfsActive ∧
       HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals vfs)
         (List.replicate (filterTypedRecordVals vfs).length .top)) →
      HasTypeFields Δ D ST 0 [] [] [] vfsActive fts →
      SepSub [] [] (.record fts) T →
      ClosedValInv Δ D ST (.record (some id) vfs) T
  | cvi_rowLit {id vfs fts T} :
      isValFields vfs = true →
      distinctStrings (vfs.map Prod.fst) = true →
      noSurfaceMethFields fts = true →
      HasTypeFields Δ D ST 0 [] [] [] vfs fts →
      SepSub [] [] (.row (.mk (fts.map (fun (k, t) => (.lit k, t))) .closed false)) T →
      ClosedValInv Δ D ST (.rowLit (some id) vfs) T
  | cvi_tableLit {id cols hintTys rows colTys T} :
      isValRows rows = true →
      distinctStrings cols = true →
      cols.length = colTys.length →
      SepTyList [] [] colTys = true →
      freeFromList 0 0 0 colTys = true →
      noSurfaceMethList colTys = true →
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      SepSub [] [] (.table (.mk ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) .closed true)) T →
      ClosedValInv Δ D ST (.tableLit (some id) cols hintTys rows) T
  | cvi_adtCtor {adtId varIdx tyArgs id vs adt vdecl T} :
      isValList vs = true →
      Δ[adtId]? = some adt →
      adt.variants[varIdx]? = some vdecl →
      tyArgs.length = adt.variances.length →
      SepTyList [] [] tyArgs = true →
      freeFromList 0 0 0 tyArgs = true →
      noSurfaceMethList tyArgs = true →
      HasTypeArgs Δ D ST 0 [] [] [] vs (instantiateVariantFields vdecl tyArgs) →
      SepSub [] [] (.data adtId (adt.variances.zip tyArgs)) T →
      ClosedValInv Δ D ST (.adtCtor adtId varIdx tyArgs (some id) vs) T
  | cvi_refVal {loc t0 T} :
      ST[loc]? = some (.refTy t0) →
      SepTy [] [] t0 = true →
      freeFrom 0 0 0 t0 = true →
      noSurfaceMeth t0 = true →
      SepSub [] [] (.ref t0) T →
      ClosedValInv Δ D ST (.refVal loc) T
  | cvi_arrVal {loc t0 T} :
      ST[loc]? = some (.arrTy t0) →
      SepTy [] [] t0 = true →
      freeFrom 0 0 0 t0 = true →
      noSurfaceMeth t0 = true →
      SepSub [] [] (.rawArray t0) T →
      ClosedValInv Δ D ST (.arrVal loc) T

theorem ClosedValInv.sub {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {S T : Ty}
    (h : ClosedValInv Δ D ST v S) (hsub : SepSub [] [] S T) : ClosedValInv Δ D ST v T := by
  cases h with
  | cvi_num hs => exact .cvi_num (.sep_trans hs hsub)
  | cvi_str hs => exact .cvi_str (.sep_trans hs hsub)
  | cvi_bool hs => exact .cvi_bool (.sep_trans hs hsub)
  | cvi_nothing hs => exact .cvi_nothing (.sep_trans hs hsub)
  | cvi_lam a b c hs => exact .cvi_lam a b c (.sep_trans hs hsub)
  | cvi_recLam a b c d e f g hb hs => exact .cvi_recLam a b c d e f g hb (.sep_trans hs hsub)
  | cvi_meth a b c d hs => exact .cvi_meth a b c d (.sep_trans hs hsub)
  | cvi_tyLam a b hs => exact .cvi_tyLam a b (.sep_trans hs hsub)
  | cvi_keyLam a b c hs => exact .cvi_keyLam a b c (.sep_trans hs hsub)
  | cvi_rowLam a b c hs => exact .cvi_rowLam a b c (.sep_trans hs hsub)
  | cvi_fold a b c d hs => exact .cvi_fold a b c d (.sep_trans hs hsub)
  | cvi_tuple a b hs => exact .cvi_tuple a b (.sep_trans hs hsub)
  | cvi_record a b c hs => exact .cvi_record a b c (.sep_trans hs hsub)
  | cvi_rowLit a b c d hs => exact .cvi_rowLit a b c d (.sep_trans hs hsub)
  | cvi_tableLit a b c d e f g hs => exact .cvi_tableLit a b c d e f g (.sep_trans hs hsub)
  | cvi_adtCtor a b c d e f g ha hs => exact .cvi_adtCtor a b c d e f g ha (.sep_trans hs hsub)
  | cvi_refVal a b c d hs => exact .cvi_refVal a b c d (.sep_trans hs hsub)
  | cvi_arrVal a b c d hs => exact .cvi_arrVal a b c d (.sep_trans hs hsub)

def unfoldRefineSpine : Ty → Ty
  | .refine _ _ _ u => unfoldRefineSpine u
  | .union a b => .union (unfoldRefineSpine a) (unfoldRefineSpine b)
  | t => t

theorem sepTy_unfoldRefineSpine {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepTy ΓK ΓR (unfoldRefineSpine t) = true
  | .refine _ _ _ u, hs => by
    simp [SepTy] at hs
    exact sepTy_unfoldRefineSpine (t := u) hs.2
  | .union a b, hs => by
    simp [SepTy] at hs
    simp [unfoldRefineSpine, SepTy, sepTy_unfoldRefineSpine hs.1, sepTy_unfoldRefineSpine hs.2]
  | .num, hs | .str, hs | .singStr _, hs | .bool, hs | .nothing, hs | .top, hs | .bot, hs
  | .tvar _, hs | .arrow _ _, hs | .meth _ _, hs | .forall_ _, hs | .forallKey _ _, hs | .forallRow _ _, hs
  | .mu _, hs | .tuple _, hs | .ref _, hs | .rawArray _, hs | .record _, hs | .openRec _, hs
  | .table _, hs | .row _, hs | .data _ _, hs => hs

theorem noSurfaceMeth_unfoldRefineSpine :
    ∀ (t : Ty), noSurfaceMeth (unfoldRefineSpine t) = noSurfaceMeth t
  | .refine _ _ _ u => noSurfaceMeth_unfoldRefineSpine u
  | .union a b => by
    simp [unfoldRefineSpine, noSurfaceMeth, noSurfaceMeth_unfoldRefineSpine a, noSurfaceMeth_unfoldRefineSpine b]
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot
  | .tvar _ | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .mu _ | .tuple _ | .ref _ | .rawArray _ | .record _ | .openRec _
  | .table _ | .row _ | .data _ _ => rfl

theorem nonMethFieldTy_unfoldRefineSpine :
    ∀ (t : Ty), nonMethFieldTy (unfoldRefineSpine t) = nonMethFieldTy t
  | .refine _ _ _ u => nonMethFieldTy_unfoldRefineSpine u
  | .union a b => by
    simp [unfoldRefineSpine, nonMethFieldTy, nonMethFieldTy_unfoldRefineSpine a, nonMethFieldTy_unfoldRefineSpine b]
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot
  | .tvar _ | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .mu _ | .tuple _ | .ref _ | .rawArray _ | .record _ | .openRec _
  | .table _ | .row _ | .data _ _ => rfl

theorem sepSub_to_unfoldRefineSpine {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepSub ΓK ΓR t (unfoldRefineSpine t)
  | .refine _ _ _ u, hs => by
    simp [SepTy] at hs
    exact .sep_refine_unfold hs.1 (sepSub_to_unfoldRefineSpine (t := u) hs.2)
  | .union a b, hs => by
    simp [SepTy] at hs
    exact .sep_union_elim
      (.sep_union_l (sepTy_unfoldRefineSpine hs.2) (sepSub_to_unfoldRefineSpine hs.1))
      (.sep_union_r (sepTy_unfoldRefineSpine hs.1) (sepSub_to_unfoldRefineSpine hs.2))
  | .num, hs | .str, hs | .singStr _, hs | .bool, hs | .nothing, hs | .top, hs | .bot, hs
  | .tvar _, hs | .arrow _ _, hs | .meth _ _, hs | .forall_ _, hs | .forallKey _ _, hs | .forallRow _ _, hs
  | .mu _, hs | .tuple _, hs | .ref _, hs | .rawArray _, hs | .record _, hs | .openRec _, hs
  | .table _, hs | .row _, hs | .data _ _, hs => .sep_refl hs

theorem sepSub_unfoldRefineSpine {ΓK ΓR : List (List ColKey)} {t1 t2 : Ty}
    (h : SepSub ΓK ΓR t1 t2) : SepSub ΓK ΓR (unfoldRefineSpine t1) (unfoldRefineSpine t2) := by
  have hrec := @SepSub.rec
    (fun ΓK ΓR t1 t2 _ => SepSub ΓK ΓR (unfoldRefineSpine t1) (unfoldRefineSpine t2))
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
  apply hrec
  case sep_refl => intro _ _ _ ht; exact .sep_refl (sepTy_unfoldRefineSpine ht)
  case sep_bot => intro _ _ _ ht; exact .sep_bot (sepTy_unfoldRefineSpine ht)
  case sep_top =>
    intro _ _ t ht hnm
    exact .sep_top (sepTy_unfoldRefineSpine ht) (by rw [noSurfaceMeth_unfoldRefineSpine]; exact hnm)
  case sep_sing_str => intros; exact .sep_sing_str
  case sep_arrow => intro _ _ _ _ _ _ hps hr _ _; exact .sep_arrow hps hr
  case sep_meth => intro _ _ _ _ _ _ hc1 hc2 hs hfn _ _; exact .sep_meth hc1 hc2 hs hfn
  case sep_forall => intro _ _ _ _ hb _; exact .sep_forall hb
  case sep_forallKey => intro _ _ _ _ _ hb _; exact .sep_forallKey hb
  case sep_forallRow => intro _ _ _ _ _ hb _; exact .sep_forallRow hb
  case sep_tuple => intro _ _ _ _ hts _; exact .sep_tuple hts
  case sep_ref => intro _ _ _ _ h12 h21 _ _; exact .sep_ref h12 h21
  case sep_rawArray => intro _ _ _ _ h12 h21 _ _; exact .sep_rawArray h12 h21
  case sep_data => intro _ _ _ _ _ has _; exact .sep_data has
  case sep_refine_unfold => intro _ _ _ _ _ _ _ _ _ ih; exact ih
  case sep_refine_same => intro _ _ _ _ _ _ _ _ _ _ _ _ ih; exact ih
  case sep_record => intro _ _ _ _ hfs hrf _; exact .sep_record hfs hrf
  case sep_table => intro _ _ _ _ hs _; exact .sep_table hs
  case sep_row => intro _ _ _ _ hs1 hs2 hs _; exact .sep_row hs1 hs2 hs
  case sep_open_same => intro _ _ _ _ _ _ _ hs1 hs2 hp hk _; exact .sep_open_same hs1 hs2 hp hk
  case sep_open_closed_inv => intro _ _ _ _ _ hs1 hs2 hk _; exact .sep_open_closed_inv hs1 hs2 hk
  case sep_open_closed_cov => intro _ _ _ _ _ hs1 hs2 ha hk _; exact .sep_open_closed_cov hs1 hs2 ha hk
  case sep_rec_to_open => intro _ _ _ _ _ hf hs hl _; exact .sep_rec_to_open hf hs hl
  case sep_open_to_rec => intro _ _ _ _ hs ha ho _; exact .sep_open_to_rec hs ha ho
  case sep_union_l => intro _ _ _ _ _ hu2 _ ih; exact .sep_union_l (sepTy_unfoldRefineSpine hu2) ih
  case sep_union_r => intro _ _ _ _ _ hu1 _ ih; exact .sep_union_r (sepTy_unfoldRefineSpine hu1) ih
  case sep_union_elim => intro _ _ _ _ _ _ _ ih1 ih2; exact .sep_union_elim ih1 ih2
  case sep_trans => intro _ _ _ _ _ _ _ ih1 ih2; exact .sep_trans ih1 ih2
  case t => exact h
  all_goals (intros; trivial)

theorem val_typing_inv {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {T : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v T) :
    ClosedValInv Δ D ST v (unfoldRefineSpine T) := by
  suffices hmain : ∀ {tvars ΓK ΓR Γ e U},
      HasType Δ D ST tvars ΓK ΓR Γ e U →
      isVal e = true → tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → ClosedValInv Δ D ST e (unfoldRefineSpine U) from
    hmain ht hv rfl rfl rfl rfl
  intro tvars ΓK ΓR Γ e U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e U _ =>
      isVal e = true → tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] → ClosedValInv Δ D ST e (unfoldRefineSpine U))
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_lit_num => intros; exact .cvi_num (.sep_refl rfl)
  case t_lit_str => intros; exact .cvi_str (.sep_refl rfl)
  case t_lit_bool => intros; exact .cvi_bool (.sep_refl rfl)
  case t_lit_nothing => intros; exact .cvi_nothing (.sep_refl rfl)
  case t_lam =>
    intro _ _ _ _ _ _ _ hsepP hfP hbody _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_lam hsepP hfP hbody
    simp only [List.append_nil] at hbody
    exact .cvi_lam hsepP hfP hbody (.sep_refl (hasType_sepTy ht0 rfl rfl))
  case t_recLam =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hlen hsig hsepS hfS hsepR hfR happ hbodies _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    simp only [List.append_nil] at hbodies
    exact .cvi_recLam hlen hsig hsepS hfS hsepR hfR happ hbodies (sepSub_to_unfoldRefineSpine hsepR)
  case t_methVal =>
    intro _ _ _ _ _ _ _ hsepS hvalS hfS hcall hbody _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have hm := HasType.t_methVal hsepS hvalS hfS hcall hbody
    exact .cvi_meth ⟨hsepS, hvalS⟩ hfS hcall hbody (.sep_refl (hasType_sepTy hm rfl rfl))
  case t_tyLam =>
    intro _ _ _ _ _ _ hps hbody _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_tyLam hps hbody
    simp only [Nat.zero_add, List.map_nil] at hbody
    exact .cvi_tyLam hps hbody (.sep_refl (hasType_sepTy ht0 rfl rfl))
  case t_keyLam =>
    intro _ _ _ _ _ _ _ hps hwav hbody _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_keyLam hps hwav hbody
    simp only [List.length_nil, List.map_nil] at hwav hbody
    exact .cvi_keyLam hps hwav hbody (.sep_refl (hasType_sepTy ht0 rfl rfl))
  case t_rowLam =>
    intro _ _ _ _ _ _ _ hps hwav hbody _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    have ht0 := HasType.t_rowLam hps hwav hbody
    simp only [List.length_nil, List.map_nil] at hwav hbody
    exact .cvi_rowLam hps hwav hbody (.sep_refl (hasType_sepTy ht0 rfl rfl))
  case t_fold =>
    intro _ _ _ _ _ _ hsepM hfM he _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .cvi_fold hval hsepM hfM he (.sep_refl hsepM)
  case t_tuple =>
    intro _ _ _ _ alloc _ _ hargs _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    cases alloc with
    | none => cases hval
    | some id =>
      exact .cvi_tuple hval hargs (.sep_refl (hasType_sepTy (HasType.t_tuple (alloc := some id) hargs) rfl rfl))
  case t_record =>
    intro _ _ _ _ alloc vfs fts hdist hfs _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    cases alloc with
    | none => cases hval
    | some id =>
      have hfst : vfs.map Prod.fst = fts.map Prod.fst := hasTypeFields_fst_eq hfs
      have hpickSelf : ∀ (l : List (PString × Expr)), distinctStrings (l.map Prod.fst) = true →
          pickRecordFields l (l.map Prod.fst) = some l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons hd tl ihl =>
          rcases hd with ⟨k, v⟩
          intro hd0
          simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd0
          have hskip : ∀ (ks : List PString), (∀ x ∈ ks, (k == x) = false) →
              pickRecordFields ((k, v) :: tl) ks = pickRecordFields tl ks := by
            intro ks hne
            induction ks with
            | nil => rfl
            | cons x xs ihk =>
              simp only [pickRecordFields, lookupFieldExpr, hne x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
                ihk (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
          have hne_tl : ∀ x ∈ tl.map Prod.fst, (k == x) = false := by
            intro x hx
            cases hb : (k == x) with
            | false => rfl
            | true =>
              have hkx := LawfulBEq.eq_of_beq hb; subst hkx
              have hc := List.contains_iff_mem.mpr hx
              rw [hc] at hd0; cases hd0.1
          simp only [List.map_cons, pickRecordFields, lookupFieldExpr, BEq.rfl, ↓reduceIte,
            hskip (tl.map Prod.fst) hne_tl, ihl hd0.2]
      exact .cvi_record hval
        ⟨hasTypeFields_noWrapperBVarFields hfs, hdist, hfst ▸ hdist, hfst ▸ hpickSelf vfs hdist,
         hasTypeFields_filterTop hval hfs⟩ hfs
        (.sep_refl (hasType_sepTy (HasType.t_record (alloc := some id) hdist hfs) rfl rfl))
  case t_record_val =>
    intro _ _ _ _ id _ _ _ hvf hnw hdV hdF hpick htop hfs _ _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .cvi_record hvf ⟨hnw, hdV, hdF, hpick, htop⟩ hfs
      (.sep_refl (hasType_sepTy (HasType.t_record_val (id := id) hvf hnw hdV hdF hpick htop hfs) rfl rfl))
  case t_rowLit =>
    intro _ _ _ _ alloc _ _ hdist hnm hfs _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    cases alloc with
    | none => cases hval
    | some id =>
      exact .cvi_rowLit hval hdist hnm hfs (.sep_refl (hasType_sepTy (HasType.t_rowLit (alloc := some id) hdist hnm hfs) rfl rfl))
  case t_tableLit =>
    intro _ _ _ _ alloc _ hintTys _ _ hdist hlen hsepC hfC hnmC hrows _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    cases alloc with
    | none => cases hval
    | some id =>
      exact .cvi_tableLit hval hdist hlen hsepC hfC hnmC hrows
        (.sep_refl (hasType_sepTy (HasType.t_tableLit (alloc := some id) (hintTys := hintTys) hdist hlen hsepC hfC hnmC hrows) rfl rfl))
  case t_refVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .cvi_refVal hloc hsep hf hnm (.sep_refl hsep)
  case t_arrVal =>
    intro _ _ _ _ _ _ hloc hsep hf hnm _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    exact .cvi_arrVal hloc hsep hf hnm (.sep_refl hsep)
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ alloc _ _ _ hadt hvar hlen hsepA hfA hnmA hargs _ hval htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    cases alloc with
    | none => cases hval
    | some id =>
      exact .cvi_adtCtor hval hadt hvar hlen hsepA hfA hnmA hargs
        (.sep_refl (hasType_sepTy (HasType.t_adtCtor (alloc := some id) hadt hvar hlen hsepA hfA hnmA hargs) rfl rfl))
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih hval htv hgk hgr hg
    exact ih hval htv hgk hgr hg
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ hsub ih hval htv hgk hgr hg
    have hcvi := ih hval htv hgk hgr hg
    subst hgk; subst hgr
    exact hcvi.sub (sepSub_unfoldRefineSpine hsub)
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case t => exact h
  all_goals (intro _ _ _ _; intros; rename_i hval _ _ _ _; cases hval)

theorem applyPolyArgsRel_wrapPolyBinders_shape :
    ∀ {pArgs : List PolyArg} {pbs : List PolyBinder} {ps : List Ty} {rt resTy : Ty},
      applyPolyArgsRel 0 [] [] pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy →
      (pArgs.length = pbs.length ∧ ∃ ps' rt', resTy = .arrow ps' rt') ∨
      (pArgs.length < pbs.length ∧
        ((∃ b, resTy = .forall_ b) ∨ (∃ av b, resTy = .forallKey av b) ∨ (∃ av b, resTy = .forallRow av b)))
  | [], [], ps, rt, _, h => by
    simp [wrapPolyBinders, applyPolyArgsRel] at h; subst h
    exact Or.inl ⟨rfl, ps, rt, rfl⟩
  | [], .ty :: bs, ps, rt, _, h => by
    simp [wrapPolyBinders, applyPolyArgsRel] at h; subst h
    exact Or.inr ⟨Nat.zero_lt_succ _, Or.inl ⟨_, rfl⟩⟩
  | [], .key av :: bs, ps, rt, _, h => by
    simp [wrapPolyBinders, applyPolyArgsRel] at h; subst h
    exact Or.inr ⟨Nat.zero_lt_succ _, Or.inr (Or.inl ⟨av, _, rfl⟩)⟩
  | [], .row av :: bs, ps, rt, _, h => by
    simp [wrapPolyBinders, applyPolyArgsRel] at h; subst h
    exact Or.inr ⟨Nat.zero_lt_succ _, Or.inr (Or.inr ⟨av, _, rfl⟩)⟩
  | _ :: _, [], _, _, _, h => by
    cases ‹PolyArg› <;> simp [wrapPolyBinders, applyPolyArgsRel] at h
  | arg :: args, .ty :: bs, ps, rt, resTy, h => by
    cases arg with
    | key _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | row _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | ty a0 =>
      simp only [wrapPolyBinders, applyPolyArgsRel] at h
      split at h
      · rcases h3 : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT1, σK1, σR1⟩
        have hw := substAll_wrapPolyBinders bs (substTyEnv0 a0) ColKey.kvar idRowSubst (.arrow ps rt)
        rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
        change applyPolyArgsRel 0 [] [] args (substAll (substTyEnv0 a0) ColKey.kvar idRowSubst (wrapPolyBinders bs (.arrow ps rt))) = some resTy at h
        rw [hw] at h
        have ih := applyPolyArgsRel_wrapPolyBinders_shape h
        rw [substPolyBinders_length] at ih
        rcases ih with ⟨hlen, hshape⟩ | ⟨hlt, hshape⟩
        · exact Or.inl ⟨congrArg (· + 1) hlen, hshape⟩
        · exact Or.inr ⟨Nat.succ_lt_succ hlt, hshape⟩
      · cases h
  | arg :: args, .key av0 :: bs, ps, rt, resTy, h => by
    cases arg with
    | ty _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | row _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | key k0 =>
      simp only [wrapPolyBinders, applyPolyArgsRel] at h
      split at h
      · rcases h3 : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT1, σK1, σR1⟩
        have hw := substAll_wrapPolyBinders bs Ty.tvar (substKeyEnv0 k0) idRowSubst (.arrow ps rt)
        rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
        change applyPolyArgsRel 0 [] [] args (substAll Ty.tvar (substKeyEnv0 k0) idRowSubst (wrapPolyBinders bs (.arrow ps rt))) = some resTy at h
        rw [hw] at h
        have ih := applyPolyArgsRel_wrapPolyBinders_shape h
        rw [substPolyBinders_length] at ih
        rcases ih with ⟨hlen, hshape⟩ | ⟨hlt, hshape⟩
        · exact Or.inl ⟨congrArg (· + 1) hlen, hshape⟩
        · exact Or.inr ⟨Nat.succ_lt_succ hlt, hshape⟩
      · cases h
  | arg :: args, .row av0 :: bs, ps, rt, resTy, h => by
    cases arg with
    | ty _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | key _ => simp [wrapPolyBinders, applyPolyArgsRel] at h
    | row s0 =>
      simp only [wrapPolyBinders, applyPolyArgsRel] at h
      split at h
      · rcases h3 : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT1, σK1, σR1⟩
        have hw := substAll_wrapPolyBinders bs Ty.tvar ColKey.kvar (substRowEnv0 s0) (.arrow ps rt)
        rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
        change applyPolyArgsRel 0 [] [] args (substAll Ty.tvar ColKey.kvar (substRowEnv0 s0) (wrapPolyBinders bs (.arrow ps rt))) = some resTy at h
        rw [hw] at h
        have ih := applyPolyArgsRel_wrapPolyBinders_shape h
        rw [substPolyBinders_length] at ih
        rcases ih with ⟨hlen, hshape⟩ | ⟨hlt, hshape⟩
        · exact Or.inl ⟨congrArg (· + 1) hlen, hshape⟩
        · exact Or.inr ⟨Nat.succ_lt_succ hlt, hshape⟩
      · cases h
termination_by pArgs _ _ _ _ _ => pArgs.length

theorem applyPolyArgsRel_append_ty {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {argTy : Ty} (hsep : SepTy ΓK ΓR argTy = true)
    (hfree : freeFrom tvars ΓK.length ΓR.length argTy = true)
    (hnm : noSurfaceMeth argTy = true) :
    ∀ {pArgs : List PolyArg} {u b : Ty},
      applyPolyArgsRel tvars ΓK ΓR pArgs u = some (.forall_ b) →
      applyPolyArgsRel tvars ΓK ΓR (pArgs ++ [.ty argTy]) u = some (substTy0 argTy b)
  | [], _, _, h => by
    simp [applyPolyArgsRel] at h; subst h
    simp [applyPolyArgsRel, hsep, hfree, hnm]
  | .ty _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_ty hsep hfree hnm h
    · cases h
  | .key _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_ty hsep hfree hnm h
    · cases h
  | .row _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_ty hsep hfree hnm h
    · cases h

theorem applyPolyArgsRel_append_key {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {k : ColKey} {avoid : List ColKey}
    (hwk : WfColKey ΓK.length k = true)
    (hap : avoid.all (KeyApart ΓK k) = true) :
    ∀ {pArgs : List PolyArg} {u b : Ty},
      applyPolyArgsRel tvars ΓK ΓR pArgs u = some (.forallKey avoid b) →
      applyPolyArgsRel tvars ΓK ΓR (pArgs ++ [.key k]) u = some (substKey0 k b)
  | [], _, _, h => by
    simp [applyPolyArgsRel] at h; subst h
    simp [applyPolyArgsRel, hwk, hap]
  | .ty _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_key hwk hap h
    · cases h
  | .key _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_key hwk hap h
    · cases h
  | .row _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_key hwk hap h
    · cases h

theorem applyPolyArgsRel_append_row {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {sch : Schema} {avoid : List ColKey}
    (hsep : SepSchema ΓK ΓR sch = true)
    (hfree : freeFromSchema tvars ΓK.length ΓR.length sch = true)
    (hord : sch.ordered = false)
    (hap : avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) = true) :
    ∀ {pArgs : List PolyArg} {u b : Ty},
      applyPolyArgsRel tvars ΓK ΓR pArgs u = some (.forallRow avoid b) →
      applyPolyArgsRel tvars ΓK ΓR (pArgs ++ [.row sch]) u = some (substRow0 sch b)
  | [], _, _, h => by
    simp [applyPolyArgsRel] at h; subst h
    simp [applyPolyArgsRel, hsep, hfree, hord, hap]
  | .ty _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_row hsep hfree hord hap h
    · cases h
  | .key _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_row hsep hfree hord hap h
    · cases h
  | .row _ :: _, u, _, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc; simp [List.cons_append, applyPolyArgsRel, hc]; exact applyPolyArgsRel_append_row hsep hfree hord hap h
    · cases h

private def isQuantOrArrow : Ty → Bool
  | .arrow _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _ | .top | .union _ _ => true
  | _ => false

private theorem recLam_resTy_not_nonFn {pArgs : List PolyArg} {pbs : List PolyBinder} {ps : List Ty} {rt resTy T : Ty}
    (happ : applyPolyArgsRel 0 [] [] pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy)
    (hsub : SepSub [] [] resTy T)
    (hnot : isQuantOrArrow T = false) : False := by
  have hsh := sub_to_subHead (sepSub_to_sub hsub)
  rcases applyPolyArgsRel_wrapPolyBinders_shape happ with ⟨_, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
  · cases T <;> simp [isQuantOrArrow] at hnot <;> cases hsh
  · cases T <;> simp [isQuantOrArrow] at hnot <;> cases hsh
  · cases T <;> simp [isQuantOrArrow] at hnot <;> cases hsh
  · cases T <;> simp [isQuantOrArrow] at hnot <;> cases hsh

theorem canonical_num {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v .num) :
    ∃ nv, v = .lit (.num nv) := by
  cases val_typing_inv hv ht with
  | cvi_num _ => exact ⟨_, rfl⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs => exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_str {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v .str) :
    ∃ s, v = .lit (.str s) := by
  cases val_typing_inv hv ht with
  | cvi_str _ => exact ⟨_, rfl⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs => exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_singStr {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {k : ColKey}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.singStr k)) :
    ∃ s, k = .lit s ∧ v = .lit (.str s) := by
  cases val_typing_inv hv ht with
  | @cvi_str s _ hs =>
    have heq := sepSub_singStr_inv hs
    exact ⟨s, heq.symm, rfl⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs => exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_bool {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v .bool) :
    ∃ b, v = .lit (.bool b) := by
  cases val_typing_inv hv ht with
  | cvi_bool _ => exact ⟨_, rfl⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs => exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_nothing {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v .nothing) :
    v = .lit .nothing := by
  cases val_typing_inv hv ht with
  | cvi_nothing _ => rfl
  | cvi_recLam _ _ _ _ _ _ happ _ hs => exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

private theorem hasTypeBodies_get_body {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} :
    ∀ {sig : List RecSig} {bodies : List Expr} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      sig.length = bodies.length →
      sig[idx]? = some (pbs, ps, rt) →
      HasTypeBodies Δ D ST tvars ΓK ΓR Γ_rec sig bodies →
      ∃ fbody, bodies[idx]? = some fbody ∧
        checkPolyBindersWf ΓK.length pbs = true ∧
        HasType Δ D ST
          (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).1
          (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.1
          (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.1
          (ps ++ (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.2) fbody rt
  | [], _, _, _, _, _, _, hsig, _ => by simp at hsig
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, fbody :: _, 0, _, _, _, _, hsig, .cons hpb hb _ => by
    cases hsig; exact ⟨fbody, rfl, hpb, hb⟩
  | _ :: ss, _ :: bs, _ + 1, _, _, _, hlen, hsig, .cons _ _ hbs =>
    hasTypeBodies_get_body (sig := ss) (bodies := bs) (by simp at hlen; exact hlen) hsig hbs

theorem canonical_arrow {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {paramTys : List Ty} {retTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.arrow paramTys retTy)) :
    (∃ ps body, v = .lam ps body ∧ ps.length = paramTys.length) ∨
    (∃ sig bodies idx pArgs pbs ps rt fbody,
      v = .recLam sig bodies idx pArgs ∧
      sig.length = bodies.length ∧
      sig[idx]? = some (pbs, ps, rt) ∧
      bodies[idx]? = some fbody ∧
      pArgs.length = pbs.length ∧
      ps.length = paramTys.length) := by
  cases val_typing_inv hv ht with
  | cvi_lam _ _ _ hs =>
    exact Or.inl ⟨_, _, rfl, (sepSub_arrow_inv hs).2.2⟩
  | @cvi_recLam sig bodies idx pArgs pbs ps rt resTy _ hlen hsig _ _ _ _ happ hbodies hs =>
    rcases applyPolyArgsRel_wrapPolyBinders_shape happ with ⟨hpLen, ps', rt', rfl⟩ | ⟨_, ⟨b, rfl⟩ | ⟨av, b, rfl⟩ | ⟨av, b, rfl⟩⟩
    · obtain ⟨fbody, hbody, _, _⟩ := hasTypeBodies_get_body hlen hsig hbodies
      have hlenPs' := (sepSub_arrow_inv hs).2.2
      have hps_len : ps'.length = ps.length := by
        have haux : ∀ {args : List PolyArg} {bs : List PolyBinder} {p0 : List Ty} {r0 : Ty},
            applyPolyArgsRel 0 [] [] args (wrapPolyBinders bs (.arrow p0 r0)) = some (.arrow ps' rt') →
            ps'.length = p0.length := by
          intro args bs p0 r0 ha
          induction args generalizing bs p0 r0 with
          | nil =>
            cases bs with
            | nil => simp [wrapPolyBinders, applyPolyArgsRel] at ha; exact congrArg List.length ha.1.symm
            | cons pb _ => cases pb <;> simp [wrapPolyBinders, applyPolyArgsRel] at ha
          | cons arg rest ih =>
            cases bs with
            | nil => cases arg <;> simp [wrapPolyBinders, applyPolyArgsRel] at ha
            | cons pb bs' =>
              cases pb with
              | ty =>
                cases arg with
                | ty a0 =>
                  simp only [wrapPolyBinders, applyPolyArgsRel] at ha
                  split at ha
                  · rcases h3 : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs' with ⟨σT1, σK1, σR1⟩
                    have hw := substAll_wrapPolyBinders bs' (substTyEnv0 a0) ColKey.kvar idRowSubst (.arrow p0 r0)
                    rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
                    change applyPolyArgsRel 0 [] [] rest (substAll (substTyEnv0 a0) ColKey.kvar idRowSubst (wrapPolyBinders bs' (.arrow p0 r0))) = some _ at ha
                    rw [hw] at ha
                    exact (ih ha).trans (List.length_map _)
                  · cases ha
                | _ => simp [wrapPolyBinders, applyPolyArgsRel] at ha
              | key _ =>
                cases arg with
                | key k0 =>
                  simp only [wrapPolyBinders, applyPolyArgsRel] at ha
                  split at ha
                  · rcases h3 : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs' with ⟨σT1, σK1, σR1⟩
                    have hw := substAll_wrapPolyBinders bs' Ty.tvar (substKeyEnv0 k0) idRowSubst (.arrow p0 r0)
                    rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
                    change applyPolyArgsRel 0 [] [] rest (substAll Ty.tvar (substKeyEnv0 k0) idRowSubst (wrapPolyBinders bs' (.arrow p0 r0))) = some _ at ha
                    rw [hw] at ha
                    exact (ih ha).trans (List.length_map _)
                  · cases ha
                | _ => simp [wrapPolyBinders, applyPolyArgsRel] at ha
              | row _ =>
                cases arg with
                | row s0 =>
                  simp only [wrapPolyBinders, applyPolyArgsRel] at ha
                  split at ha
                  · rcases h3 : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs' with ⟨σT1, σK1, σR1⟩
                    have hw := substAll_wrapPolyBinders bs' Ty.tvar ColKey.kvar (substRowEnv0 s0) (.arrow p0 r0)
                    rw [h3] at hw; simp only [substAll, substAllList_eq_map] at hw
                    change applyPolyArgsRel 0 [] [] rest (substAll Ty.tvar ColKey.kvar (substRowEnv0 s0) (wrapPolyBinders bs' (.arrow p0 r0))) = some _ at ha
                    rw [hw] at ha
                    exact (ih ha).trans (List.length_map _)
                  · cases ha
                | _ => simp [wrapPolyBinders, applyPolyArgsRel] at ha
        exact haux happ
      exact Or.inr ⟨sig, bodies, idx, pArgs, pbs, ps, rt, fbody, rfl, hlen, hsig, hbody, hpLen, hps_len.symm.trans hlenPs'⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_forall {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {bodyTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.forall_ bodyTy)) :
    (∃ body, v = .tyLam body) ∨
    (∃ sig bodies idx pArgs pbs ps rt,
      v = .recLam sig bodies idx pArgs ∧
      sig[idx]? = some (pbs, ps, rt) ∧
      pArgs.length < pbs.length) := by
  cases val_typing_inv hv ht with
  | cvi_tyLam _ _ _ => exact Or.inl ⟨_, rfl⟩
  | cvi_recLam _ hsig _ _ _ _ happ _ hs =>
    rcases applyPolyArgsRel_wrapPolyBinders_shape happ with ⟨_, _, _, rfl⟩ | ⟨hlt, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
    · exact Or.inr ⟨_, _, _, _, _, _, _, rfl, hsig, hlt⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_forallKey {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {avoid : List ColKey} {bodyTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.forallKey avoid bodyTy)) :
    (∃ av body, v = .keyLam av body) ∨
    (∃ sig bodies idx pArgs pbs ps rt,
      v = .recLam sig bodies idx pArgs ∧
      sig[idx]? = some (pbs, ps, rt) ∧
      pArgs.length < pbs.length) := by
  cases val_typing_inv hv ht with
  | cvi_keyLam _ _ _ _ => exact Or.inl ⟨_, _, rfl⟩
  | cvi_recLam _ hsig _ _ _ _ happ _ hs =>
    rcases applyPolyArgsRel_wrapPolyBinders_shape happ with ⟨_, _, _, rfl⟩ | ⟨hlt, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
    · exact Or.inr ⟨_, _, _, _, _, _, _, rfl, hsig, hlt⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_forallRow {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {avoid : List ColKey} {bodyTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.forallRow avoid bodyTy)) :
    (∃ av body, v = .rowLam av body) ∨
    (∃ sig bodies idx pArgs pbs ps rt,
      v = .recLam sig bodies idx pArgs ∧
      sig[idx]? = some (pbs, ps, rt) ∧
      pArgs.length < pbs.length) := by
  cases val_typing_inv hv ht with
  | cvi_rowLam _ _ _ _ => exact Or.inl ⟨_, _, rfl⟩
  | cvi_recLam _ hsig _ _ _ _ happ _ hs =>
    rcases applyPolyArgsRel_wrapPolyBinders_shape happ with ⟨_, _, _, rfl⟩ | ⟨hlt, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
    · cases sub_to_subHead (sepSub_to_sub hs)
    · exact Or.inr ⟨_, _, _, _, _, _, _, rfl, hsig, hlt⟩
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_mu {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {body : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.mu body)) :
    ∃ muTy inner, v = .fold muTy inner ∧ isVal inner = true := by
  cases val_typing_inv hv ht with
  | cvi_fold hvIn _ _ _ _ => exact ⟨_, _, rfl, hvIn⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_tuple {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {ts : List Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.tuple ts)) :
    ∃ id vs, v = .tuple (some id) vs ∧ (∀ x ∈ vs, isVal x = true) ∧ vs.length = ts.length := by
  cases val_typing_inv hv ht with
  | cvi_tuple hvl hargs hs =>
    exact ⟨_, _, rfl, isValList_to_forall hvl, (hasTypeArgs_length hargs).trans (sepSub_tuple_inv hs).2⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_record {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {fts : List (PString × Ty)}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.record fts)) :
    ∃ id vfs, v = .record (some id) vfs ∧ isValFields vfs = true := by
  cases val_typing_inv hv ht with
  | cvi_record hvf _ _ _ => exact ⟨_, _, rfl, hvf⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_openRec {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {s : Schema}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.openRec s)) :
    ∃ id vfs, v = .record (some id) vfs ∧ isValFields vfs = true := by
  cases val_typing_inv hv ht with
  | cvi_record hvf _ _ _ => exact ⟨_, _, rfl, hvf⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_row {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {s : Schema}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.row s)) :
    ∃ id vfs, v = .rowLit (some id) vfs ∧ isValFields vfs = true := by
  cases val_typing_inv hv ht with
  | cvi_rowLit hvf _ _ _ _ => exact ⟨_, _, rfl, hvf⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_table {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {s : Schema}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.table s)) :
    ∃ id cols hintTys rows, v = .tableLit (some id) cols hintTys rows ∧ isValRows rows = true := by
  cases val_typing_inv hv ht with
  | cvi_tableLit hvr _ _ _ _ _ _ _ => exact ⟨_, _, _, _, rfl, hvr⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs => cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_data {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {adtId : Nat} {args : List (Variance × Ty)}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.data adtId args)) :
    ∃ varIdx cTyArgs id vs adt vdecl,
      v = .adtCtor adtId varIdx cTyArgs (some id) vs ∧
      isValList vs = true ∧
      Δ[adtId]? = some adt ∧
      adt.variants[varIdx]? = some vdecl := by
  cases val_typing_inv hv ht with
  | cvi_adtCtor hvl hadt hvar _ _ _ _ _ hs =>
    obtain ⟨rfl, _⟩ := sepSub_data_inv hs
    exact ⟨_, _, _, _, _, _, rfl, hvl, hadt, hvar⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs =>
    cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_ref {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {t : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.ref t)) :
    ∃ loc t0, v = .refVal loc ∧ ST[loc]? = some (.refTy t0) ∧ SepSub [] [] t0 t ∧ SepSub [] [] t t0 := by
  cases val_typing_inv hv ht with
  | cvi_refVal hloc _ _ _ hs =>
    obtain ⟨h1, h2⟩ := sepSub_ref_inv hs
    exact ⟨_, _, rfl, hloc, h1, h2⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead (sepSub_to_sub hs)

theorem canonical_rawArray {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {t : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v (.rawArray t)) :
    ∃ loc t0, v = .arrVal loc ∧ ST[loc]? = some (.arrTy t0) ∧ SepSub [] [] t0 t ∧ SepSub [] [] t t0 := by
  cases val_typing_inv hv ht with
  | cvi_arrVal hloc _ _ _ hs =>
    obtain ⟨h1, h2⟩ := sepSub_rawArray_inv hs
    exact ⟨_, _, rfl, hloc, h1, h2⟩
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact False.elim (recLam_resTy_not_nonFn happ hs rfl)
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs | cvi_meth _ _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead (sepSub_to_sub hs)

private theorem primArgMatch_of_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {t : Ty}
    (hv : isVal v = true) (ht : HasType Δ D ST 0 [] [] [] v t)
    (ht_in : t = .num ∨ t = .str ∨ t = .bool ∨ t = .record [] ∨ t = .top) :
    PrimArgMatch v t := by
  rcases ht_in with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨nv, rfl⟩ := canonical_num hv ht; exact .num nv
  · obtain ⟨s, rfl⟩ := canonical_str hv ht; exact .str s
  · obtain ⟨b, rfl⟩ := canonical_bool hv ht; exact .bool b
  · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hv ht; exact .recEmpty hvf
  · exact .top hv

private theorem δ_ty_arg_shapes (p : Prim) :
    ∀ t ∈ (δ_ty p).1, t = .num ∨ t = .str ∨ t = .bool ∨ t = .record [] ∨ t = .top := by
  cases p <;> intro t ht <;> simp [δ_ty] at ht <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem hasTypeArgs_to_primArgMatch {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {vs : List Expr} {ts : List Ty},
      (∀ v ∈ vs, isVal v = true) →
      (∀ t ∈ ts, t = .num ∨ t = .str ∨ t = .bool ∨ t = .record [] ∨ t = .top) →
      HasTypeArgs Δ D ST 0 [] [] [] vs ts →
      List.Forall₂ PrimArgMatch vs ts
  | [], [], _, _, .nil => .nil
  | v :: _, t :: _, hvs, hts, .cons hv hrest =>
    .cons (primArgMatch_of_typed (hvs v List.mem_cons_self) hv (hts t List.mem_cons_self))
      (hasTypeArgs_to_primArgMatch (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
        (fun u hu => hts u (List.mem_cons_of_mem _ hu)) hrest)

theorem δ_sound {Δ : Adts} {D : Defs} {ST : StoreTy} {σ : Store} (p : Prim) {vs : List Expr} {paramTys : List Ty} {retTy : Ty}
    (hδ : δ_ty p = (paramTys, retTy))
    (hvs : ∀ v ∈ vs, isVal v = true)
    (ht : HasTypeArgs Δ D ST 0 [] [] [] vs paramTys) :
    ∃ res, δ_step Δ σ p vs = some res ∧
      (∀ v', res = .ok v' → isVal v' = true ∧ HasType Δ D ST 0 [] [] [] v' retTy) := by
  have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
  have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
  have hmatch := hasTypeArgs_to_primArgMatch hvs (by rw [← hp1]; exact δ_ty_arg_shapes p) ht
  rw [← hp1] at hmatch
  obtain ⟨res, hstep, hok⟩ := δ_step_typed Δ σ p hmatch
  refine ⟨res, hstep, fun v' hr => ?_⟩
  obtain ⟨hval', hret⟩ := hok v' hr
  rw [hp2] at hret
  refine ⟨hval', ?_⟩
  cases hret with
  | num nv => exact .t_lit_num
  | str s => exact .t_subsumption .t_lit_str rfl .sep_sing_str
  | bool b => exact .t_lit_bool
  | nothing => exact .t_lit_nothing

theorem val_no_step {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' : Nat} {e : Expr} {out : StepOutcome}
    (hs : Step Δ D σ alloc e σ' alloc' out) : isVal e = false := by
  induction hs <;> try rfl
  case s_fold_step ih => simpa [isVal] using ih
  case s_fold_err ih => simpa [isVal] using ih
  case s_tuple_elem_step optId vs e0 _ rest _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvl : isValList (vs ++ e0 :: rest) with
      | false => simp [isVal, hvl]
      | true =>
        have hm : e0 ∈ vs ++ e0 :: rest := by simp
        have hve := isValList_to_forall hvl e0 hm
        rw [ih] at hve; cases hve
  case s_tuple_elem_err optId vs e0 rest _ _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvl : isValList (vs ++ e0 :: rest) with
      | false => simp [isVal, hvl]
      | true =>
        have hve := isValList_to_forall hvl e0 (by simp)
        rw [ih] at hve; cases hve
  case s_record_field_step optId vfs k e0 _ rest _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvf : isValFields (vfs ++ (k, e0) :: rest) with
      | false => simp [isVal, hvf]
      | true =>
        have hve := isValFields_to_forall_val hvf (k, e0) (by simp)
        rw [ih] at hve; cases hve
  case s_record_field_err optId vfs k e0 rest _ _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvf : isValFields (vfs ++ (k, e0) :: rest) with
      | false => simp [isVal, hvf]
      | true =>
        have hve := isValFields_to_forall_val hvf (k, e0) (by simp)
        rw [ih] at hve; cases hve
  case s_rowLit_field_step optId vfs k e0 _ rest _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvf : isValFields (vfs ++ (k, e0) :: rest) with
      | false => simp [isVal, hvf]
      | true =>
        have hve := isValFields_to_forall_val hvf (k, e0) (by simp)
        rw [ih] at hve; cases hve
  case s_rowLit_field_err optId vfs k e0 rest _ _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvf : isValFields (vfs ++ (k, e0) :: rest) with
      | false => simp [isVal, hvf]
      | true =>
        have hve := isValFields_to_forall_val hvf (k, e0) (by simp)
        rw [ih] at hve; cases hve
  case s_tableLit_cell_step optId _ _ vrows vs e0 _ restCells restRows _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvr : isValRows (vrows ++ (vs ++ e0 :: restCells) :: restRows) with
      | false => simp [isVal, hvr]
      | true =>
        have hve := isValRows_to_forall_val hvr (vs ++ e0 :: restCells) (by simp) e0 (by simp)
        rw [ih] at hve; cases hve
  case s_tableLit_cell_err optId _ _ vrows vs e0 restCells restRows _ _ _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvr : isValRows (vrows ++ (vs ++ e0 :: restCells) :: restRows) with
      | false => simp [isVal, hvr]
      | true =>
        have hve := isValRows_to_forall_val hvr (vs ++ e0 :: restCells) (by simp) e0 (by simp)
        rw [ih] at hve; cases hve
  case s_adtCtor_arg_step _ _ _ optId vs e0 _ rest _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvl : isValList (vs ++ e0 :: rest) with
      | false => simp [isVal, hvl]
      | true =>
        have hve := isValList_to_forall hvl e0 (by simp)
        rw [ih] at hve; cases hve
  case s_adtCtor_arg_err _ _ _ optId vs e0 rest _ _ _ _ ih =>
    cases optId with
    | none => rfl
    | some _ =>
      cases hvl : isValList (vs ++ e0 :: rest) with
      | false => simp [isVal, hvl]
      | true =>
        have hve := isValList_to_forall hvl e0 (by simp)
        rw [ih] at hve; cases hve


theorem hasTypeArgs_focus {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {vs : List Expr} {e : Expr} {rest : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ (vs ++ e :: rest) ts →
      ∃ t, HasType Δ D ST tvars ΓK ΓR Γ e t ∧
        ∀ e', HasType Δ D ST tvars ΓK ΓR Γ e' t → HasTypeArgs Δ D ST tvars ΓK ΓR Γ (vs ++ e' :: rest) ts
  | [], _, _, _ :: _, .cons he hrest =>
    ⟨_, he, fun _ he' => .cons he' hrest⟩
  | _ :: _, _, _, _ :: _, .cons hv htail => by
    obtain ⟨t, he, hplug⟩ := hasTypeArgs_focus htail
    exact ⟨t, he, fun e' he' => .cons hv (hplug e' he')⟩

theorem hasTypeFields_focus {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {vfs : List (PString × Expr)} {k : PString} {e : Expr} {rest : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ (vfs ++ (k, e) :: rest) fts →
      ∃ t, HasType Δ D ST tvars ΓK ΓR Γ e t ∧
        ∀ e', HasType Δ D ST tvars ΓK ΓR Γ e' t → HasTypeFields Δ D ST tvars ΓK ΓR Γ (vfs ++ (k, e') :: rest) fts
  | [], _, _, _, (_, _) :: _, .cons he hrest =>
    ⟨_, he, fun _ he' => .cons he' hrest⟩
  | (_, _) :: _, _, _, _, (_, _) :: _, .cons hv htail => by
    obtain ⟨t, he, hplug⟩ := hasTypeFields_focus htail
    exact ⟨t, he, fun e' he' => .cons hv (hplug e' he')⟩

theorem hasTypeRows_focus {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {vrows : List (List Expr)} {vs : List Expr} {e : Expr} {restCells : List Expr}
      {restRows : List (List Expr)} {colTys : List Ty},
      HasTypeRows Δ D ST tvars ΓK ΓR Γ (vrows ++ (vs ++ e :: restCells) :: restRows) colTys →
      ∃ t, HasType Δ D ST tvars ΓK ΓR Γ e t ∧
        ∀ e', HasType Δ D ST tvars ΓK ΓR Γ e' t →
          HasTypeRows Δ D ST tvars ΓK ΓR Γ (vrows ++ (vs ++ e' :: restCells) :: restRows) colTys
  | [], _, _, _, _, _, .cons hrow hrest => by
    obtain ⟨t, he, hplug⟩ := hasTypeArgs_focus hrow
    exact ⟨t, he, fun e' he' => .cons (hplug e' he') hrest⟩
  | _ :: _, _, _, _, _, _, .cons hv htail => by
    obtain ⟨t, he, hplug⟩ := hasTypeRows_focus htail
    exact ⟨t, he, fun e' he' => .cons hv (hplug e' he')⟩

theorem hasTypeSelectCols_focus {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {vs : List Expr} {e : Expr} {rest : List Expr} {ks : List ColKey},
      HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ (vs ++ e :: rest) ks →
      ∃ k, HasType Δ D ST tvars ΓK ΓR Γ e (.singStr k) ∧
        ∀ e', HasType Δ D ST tvars ΓK ΓR Γ e' (.singStr k) →
          HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ (vs ++ e' :: rest) ks
  | [], _, _, _ :: _, .cons he hrest =>
    ⟨_, he, fun _ he' => .cons he' hrest⟩
  | _ :: _, _, _, _ :: _, .cons hv htail => by
    obtain ⟨k, he, hplug⟩ := hasTypeSelectCols_focus htail
    exact ⟨k, he, fun e' he' => .cons hv (hplug e' he')⟩

theorem hasTypeArgs_append {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es1 es2 : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es1 ts1 →
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es2 ts2 →
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ (es1 ++ es2) (ts1 ++ ts2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h hs, h2 => .cons h (hasTypeArgs_append hs h2)

theorem hasTypeRows_append {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {colTys : List Ty} :
    ∀ {r1 r2 : List (List Expr)},
      HasTypeRows Δ D ST tvars ΓK ΓR Γ r1 colTys →
      HasTypeRows Δ D ST tvars ΓK ΓR Γ r2 colTys →
      HasTypeRows Δ D ST tvars ΓK ΓR Γ (r1 ++ r2) colTys
  | [], _, .nil, h2 => h2
  | _ :: _, _, .cons h hs, h2 => .cons h (hasTypeRows_append hs h2)

theorem hasTypeArgs_cov {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {ts1 ts2 : List Ty},
      freeFromList 0 0 0 ts2 = true →
      SepCovList [] [] ts1 ts2 →
      HasTypeArgs Δ D ST 0 [] [] [] es ts1 →
      HasTypeArgs Δ D ST 0 [] [] [] es ts2
  | [], [], [], _, .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, hf, .cons hsub hcov, .cons he hes => by
    simp [freeFromList] at hf
    exact .cons (.t_subsumption he hf.1 hsub) (hasTypeArgs_cov hf.2 hcov hes)

theorem hasTypeArgs_contra {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {ps1 ps2 : List Ty},
      freeFromList 0 0 0 ps1 = true →
      SepContraList [] [] ps1 ps2 →
      HasTypeArgs Δ D ST 0 [] [] [] es ps2 →
      HasTypeArgs Δ D ST 0 [] [] [] es ps1
  | _, [], [], _, .nil, .nil => .nil
  | _, _ :: _, _ :: _, hf, .cons hsub hcon, .cons he hes => by
    simp [freeFromList] at hf
    exact .cons (.t_subsumption he hf.1 hsub) (hasTypeArgs_contra hf.2 hcon hes)

theorem hasTypeRows_cov {Δ : Adts} {D : Defs} {ST : StoreTy} {ts1 ts2 : List Ty}
    (hf : freeFromList 0 0 0 ts2 = true)
    (hcov : SepCovList [] [] ts1 ts2) :
    ∀ {rows : List (List Expr)},
      HasTypeRows Δ D ST 0 [] [] [] rows ts1 →
      HasTypeRows Δ D ST 0 [] [] [] rows ts2
  | [], .nil => .nil
  | _ :: _, .cons hr hrs => .cons (hasTypeArgs_cov hf hcov hr) (hasTypeRows_cov hf hcov hrs)

private theorem hasTypeFields_snd_args {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ (fs.map Prod.snd) (fts.map Prod.snd)
  | [], [], .nil => .nil
  | (_, _) :: _, (_, _) :: _, .cons h hs => .cons h (hasTypeFields_snd_args hs)

theorem hasTypeFields_lookup {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {ft : Ty},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      lookupField fts k = some ft →
      ∃ fv, lookupFieldExpr fs k = some fv ∧ HasType Δ D ST tvars ΓK ΓR Γ fv ft
  | [], [], _, _, .nil, hlk => by simp [lookupField] at hlk
  | (k', e) :: _, (_, _) :: _, k, _, .cons he hrest, hlk => by
    simp only [lookupField] at hlk
    simp only [lookupFieldExpr]
    split at hlk
    · rename_i heq; simp [heq]; cases hlk; exact he
    · rename_i hne; simp [hne]; exact hasTypeFields_lookup hrest hlk

theorem hasTypeFields_lookup_rev {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {fv : Expr},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      lookupFieldExpr fs k = some fv →
      ∃ ft, lookupField fts k = some ft ∧ HasType Δ D ST tvars ΓK ΓR Γ fv ft
  | [], [], _, _, .nil, hlk => by simp [lookupFieldExpr] at hlk
  | (k', _) :: _, (_, t) :: _, k, _, .cons he hrest, hlk => by
    simp only [lookupFieldExpr] at hlk
    simp only [lookupField]
    split at hlk
    · rename_i heq; simp [heq]; cases hlk; exact he
    · rename_i hne; simp [hne]; exact hasTypeFields_lookup_rev hrest hlk

theorem hasTypeFields_lookup_none {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      lookupFieldExpr fs k = none →
      lookupField fts k = none
  | [], [], _, .nil, _ => rfl
  | (_, _) :: _, (_, _) :: _, k, .cons _ hrest, hlk => by
    simp only [lookupFieldExpr] at hlk
    simp only [lookupField]
    split at hlk
    · cases hlk
    · rename_i hne; simp [hne]; exact hasTypeFields_lookup_none hrest hlk

theorem hasTypeBranches_find {Δ : Adts} {D : Defs} {ST : StoreTy}
    {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} :
    ∀ {branches : List (Nat × Expr)} {varIdx : Nat} {body : Expr},
      HasTypeBranches Δ D ST 0 [] [] [] adt tyArgs retTy branches →
      findCasesBranch branches varIdx = some body →
      ∃ vdecl, adt.variants[varIdx]? = some vdecl ∧
        HasType Δ D ST 0 [] [] (instantiateVariantFields vdecl tyArgs) body retTy
  | [], _, _, .nil, hf => by simp [findCasesBranch] at hf
  | (vIdx, _) :: _, target, _, .cons hvar hb hrest, hf => by
    simp only [findCasesBranch] at hf
    split at hf
    · rename_i heq
      have hvt : vIdx = target := LawfulBEq.eq_of_beq heq
      subst hvt; cases hf
      exact ⟨_, hvar, by simpa using hb⟩
    · exact hasTypeBranches_find hrest hf

theorem branchesCoverAll_find_some {numVars varIdx : Nat} {branches : List (Nat × Expr)}
    (hlt : varIdx < numVars) (hcov : branchesCoverAll numVars branches = true) :
    ∃ body, findCasesBranch branches varIdx = some body := by
  have hm : varIdx ∈ List.range numVars := List.mem_range.mpr hlt
  have hany : branches.any (fun b => b.1 == varIdx) = true := List.all_eq_true.mp hcov varIdx hm
  clear hcov hm hlt
  induction branches with
  | nil => simp at hany
  | cons hd tl ih =>
    rcases hd with ⟨vIdx, b⟩
    dsimp only [List.any_cons, findCasesBranch] at hany ⊢
    cases heq : (vIdx == varIdx) with
    | true => simp
    | false =>
      simp only [heq, Bool.false_or] at hany
      exact ih hany

private theorem nonMethVal_not_sub_meth {Δ : Adts} {D : Defs} {ST : StoreTy} {fv : Expr} {ft0 selfTy fnTy : Ty}
    (hv : isVal fv = true)
    (hnmv : ∀ s b, fv ≠ .methVal s b)
    (hft : HasType Δ D ST 0 [] [] [] fv ft0)
    (hsub : SepSub [] [] ft0 (.meth selfTy fnTy)) : False := by
  have hsub' : SepSub [] [] (unfoldRefineSpine ft0) (.meth selfTy fnTy) := sepSub_unfoldRefineSpine hsub
  cases val_typing_inv hv hft with
  | cvi_meth _ _ _ _ _ => exact hnmv _ _ rfl
  | cvi_recLam _ _ _ _ _ _ happ _ hs =>
    exact recLam_resTy_not_nonFn happ (.sep_trans hs hsub') rfl
  | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs
  | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
  | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
  | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs =>
    cases sub_to_subHead (sepSub_to_sub (.sep_trans hs hsub'))

inductive WellTypedCell (Δ : Adts) (D : Defs) (ST : StoreTy) : CellTy → StoreCell → Prop where
  | wt_ref_none {t} :
      SepTy [] [] t = true →
      freeFrom 0 0 0 t = true →
      noSurfaceMeth t = true →
      WellTypedCell Δ D ST (.refTy t) (.refCell t none)
  | wt_ref_some {t v} :
      SepTy [] [] t = true →
      freeFrom 0 0 0 t = true →
      noSurfaceMeth t = true →
      isVal v = true →
      HasType Δ D ST 0 [] [] [] v t →
      WellTypedCell Δ D ST (.refTy t) (.refCell t (some v))
  | wt_arr {t vs} :
      SepTy [] [] t = true →
      freeFrom 0 0 0 t = true →
      noSurfaceMeth t = true →
      (∀ v ∈ vs, isVal v = true) →
      HasTypeArgs Δ D ST 0 [] [] [] vs (List.replicate vs.length t) →
      WellTypedCell Δ D ST (.arrTy t) (.arrCell t vs)

def WellTypedStore (Δ : Adts) (D : Defs) (ST : StoreTy) (σ : Store) : Prop :=
  ST.length = σ.length ∧
  ∀ (loc : Nat) (ct : CellTy),
    ST[loc]? = some ct →
    ∃ cell, σ[loc]? = some cell ∧ WellTypedCell Δ D ST ct cell

theorem wellTypedStore_empty {Δ : Adts} {D : Defs} : WellTypedStore Δ D [] [] :=
  ⟨rfl, fun _ _ h => by simp at h⟩

private theorem wellTypedCell_storeExt {Δ : Adts} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') {ct : CellTy} {cell : StoreCell}
    (hc : WellTypedCell Δ D ST ct cell) : WellTypedCell Δ D ST' ct cell := by
  cases hc with
  | wt_ref_none h1 h2 h3 => exact .wt_ref_none h1 h2 h3
  | wt_ref_some h1 h2 h3 hv ht => exact .wt_ref_some h1 h2 h3 hv (hasType_storeExt hext ht)
  | wt_arr h1 h2 h3 hvs hts => exact .wt_arr h1 h2 h3 hvs (hasTypeArgs_storeExt hext hts)

private theorem pickRecordFields_lookup {Δ : Adts} {D : Defs} {ST : StoreTy}
    {vfs : List (PString × Expr)} :
    ∀ {vfsAct : List (PString × Expr)} {fts0 : List (PString × Ty)} {k : PString} {ft0 : Ty},
      pickRecordFields vfs (fts0.map Prod.fst) = some vfsAct →
      HasTypeFields Δ D ST 0 [] [] [] vfsAct fts0 →
      lookupField fts0 k = some ft0 →
      ∃ fv, lookupFieldExpr vfs k = some fv ∧ HasType Δ D ST 0 [] [] [] fv ft0
  | _, [], _, _, _, _, hlk => by simp [lookupField] at hlk
  | (_, va0) :: _, (k0, t0) :: frest, k, ft0, hpick, .cons hft hrest, hlk => by
    simp only [List.map_cons, pickRecordFields] at hpick
    cases hlkv : lookupFieldExpr vfs k0 with
    | none => simp [hlkv] at hpick
    | some v0 =>
      cases hpr : pickRecordFields vfs (frest.map Prod.fst) with
      | none => simp [hlkv, hpr] at hpick
      | some arest =>
        simp [hlkv, hpr] at hpick
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hpick
        simp only [lookupField] at hlk
        by_cases heq : (k0 == k) = true
        · simp [heq] at hlk; subst hlk
          have hk := LawfulBEq.eq_of_beq heq; subst hk
          exact ⟨va0, hlkv, hft⟩
        · simp [heq] at hlk
          exact pickRecordFields_lookup hpr hrest hlk

private theorem subHead_mu_noMuSpine_implies_record_sub {b : Ty} {fts0 : List (PString × Ty)}
    (hsepRec : SepTy [] [] (.record fts0) = true) :
    ∀ {u : Ty}, SubHead (.mu b) u → SepTy [] [] u = true → noMuOrTvarOnUnionSpine u = true →
      SepSub [] [] (.record fts0) u
  | .top, _, _, _ => .sep_top hsepRec rfl
  | .mu _, _, _, hnm => by simp [noMuOrTvarOnUnionSpine] at hnm
  | .union _ _, .sh_union_l hl, hsepU, hnm => by
    simp [SepTy] at hsepU; simp [noMuOrTvarOnUnionSpine] at hnm
    exact .sep_union_l hsepU.2 (subHead_mu_noMuSpine_implies_record_sub hsepRec hl hsepU.1 hnm.1)
  | .union _ _, .sh_union_r hr, hsepU, hnm => by
    simp [SepTy] at hsepU; simp [noMuOrTvarOnUnionSpine] at hnm
    exact .sep_union_r hsepU.1 (subHead_mu_noMuSpine_implies_record_sub hsepRec hr hsepU.2 hnm.2)
  | .num, h, _, _ | .str, h, _, _ | .singStr _, h, _, _ | .bool, h, _, _ | .nothing, h, _, _ | .bot, h, _, _
  | .tvar _, h, _, _ | .arrow _ _, h, _, _ | .meth _ _, h, _, _ | .forall_ _, h, _, _
  | .forallKey _ _, h, _, _ | .forallRow _ _, h, _, _ | .tuple _, h, _, _ | .ref _, h, _, _
  | .rawArray _, h, _, _ | .record _, h, _, _ | .openRec _, h, _, _ | .table _, h, _, _
  | .row _, h, _, _ | .data _ _, h, _, _ | .refine _ _ _ _, h, _, _ => by cases h

theorem bindMethodSelf_typed_of_validSelf {Δ : Adts} {D : Defs} {ST : StoreTy}
    {mSelf : Ty} {mBody : Expr} {mFnTy : Ty}
    {recVal : Expr} {fts0 : List (PString × Ty)} {selfTy : Ty}
    (hwfAdts : WfAdts Δ)
    (hsepS : SepTy [] [] mSelf = true)
    (hvalS : validMethSelfTy mSelf = true)
    (hfS : freeFrom 0 0 0 mSelf = true)
    (hbody : HasType Δ D ST 0 [] [] [mSelf] mBody mFnTy)
    (hrec0 : HasType Δ D ST 0 [] [] [] recVal (.record fts0))
    (hselfSub : SepSub [] [] selfTy mSelf)
    (hvself : SepSub [] [] (.record fts0) selfTy ∨
      ∃ muBody, SepSub [] [] (.mu muBody) selfTy ∧ SepSub [] [] (.record fts0) (substTy0 (.mu muBody) muBody)) :
    HasType Δ D ST 0 [] [] [] (bindMethodSelf Δ recVal mSelf mBody) mFnTy := by
  have hsubstSelf : ∀ {sv : Expr}, HasType Δ D ST 0 [] [] [] sv mSelf →
      HasType Δ D ST 0 [] [] [] (substList Δ [sv] mBody) mFnTy := by
    intro sv hsv
    exact typing_substList hwfAdts rfl (.cons hsv .nil) (by simpa using hbody)
  have hsepRec0 : SepTy [] [] (.record fts0) = true := hasType_sepTy hrec0 rfl rfl
  rcases hvself with hdir | ⟨muBody, hmu, hunf⟩
  · have hrecM : SepSub [] [] (.record fts0) mSelf := .sep_trans hdir hselfSub
    cases mSelf with
    | mu b => cases sub_to_subHead (sepSub_to_sub hrecM)
    | num | str | singStr _ | bool | nothing | top | bot | tvar _ | arrow _ _ | meth _ _
    | forall_ _ | forallKey _ _ | forallRow _ _ | tuple _ | record _ | openRec _ | table _
    | row _ | ref _ | rawArray _ | data _ _ | refine _ _ _ _ | union _ _ =>
      exact hsubstSelf (.t_subsumption hrec0 hfS hrecM)
  · have hmuM : SepSub [] [] (.mu muBody) mSelf := .sep_trans hmu hselfSub
    cases mSelf with
    | mu b =>
      have heq : muBody = b := sub_mu_inv (sepSub_to_sub hmuM)
      subst heq
      have hfUnf : freeFrom 0 0 0 (substTy0 (.mu muBody) muBody) = true :=
        freeFrom_substTy0 (by simpa [freeFrom] using hfS) hfS
      exact hsubstSelf (.t_fold hsepS hfS (.t_subsumption hrec0 hfUnf hunf))
    | num | str | singStr _ | bool | nothing | top | bot | tvar _ | arrow _ _ | meth _ _
    | forall_ _ | forallKey _ _ | forallRow _ _ | tuple _ | record _ | openRec _ | table _
    | row _ | ref _ | rawArray _ | data _ _ | refine _ _ _ _ | union _ _ =>
      have hnoMu : noMuOrTvarOnUnionSpine _ = true := hvalS
      have hrecM : SepSub [] [] (.record fts0) _ :=
        subHead_mu_noMuSpine_implies_record_sub hsepRec0 (sub_to_subHead (sepSub_to_sub hmuM)) hsepS hnoMu
      exact hsubstSelf (.t_subsumption hrec0 hfS hrecM)

private theorem lookupFieldExpr_mem :
    ∀ {fs : List (PString × Expr)} {k : PString} {v : Expr},
      lookupFieldExpr fs k = some v → (k, v) ∈ fs
  | [], _, _, h => by simp [lookupFieldExpr] at h
  | (k', _) :: _, _, _, h => by
    simp only [lookupFieldExpr] at h
    split at h
    · rename_i heq; have hk := LawfulBEq.eq_of_beq heq; subst hk; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupFieldExpr_mem h)

theorem validSelfSep_sub_left {ΓK ΓR : List (List ColKey)} {rec1 rec2 selfTy : Ty}
    (hsub : SepSub ΓK ΓR rec1 rec2)
    (hv : ValidSelfSep ΓK ΓR rec2 selfTy) :
    ValidSelfSep ΓK ΓR rec1 selfTy := by
  rcases hv with hdir | ⟨muBody, hmu, hunf⟩
  · exact Or.inl (.sep_trans hsub hdir)
  · exact Or.inr ⟨muBody, hmu, .sep_trans hsub hunf⟩

theorem getField_val_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {t : Ty} {fv : Expr}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some t)
    (hlk_vfs : lookupFieldExpr vfs k = some fv) :
    HasType Δ D ST 0 [] [] [] fv t := by
  have hfRec : freeFrom 0 0 0 (.record fts) = true := hasType_freeFrom hrec rfl
  have hfT : freeFrom 0 0 0 t = true := freeFrom_of_lookupField hfRec hlk_fts
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k t hlk_fts
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    exact .t_subsumption hft0 hfT hsub0

theorem getField_noMeth_not_methVal {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {t : Ty}
    {mSelf : Ty} {mBody : Expr}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some t)
    (hnm_t : noSurfaceMeth t = true)
    (hlk_vfs : lookupFieldExpr vfs k = some (.methVal mSelf mBody)) : False := by
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k t hlk_fts
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    cases val_typing_inv rfl hft0 with
    | cvi_meth _ _ _ _ hm_ft0 =>
      exact subHead_meth_not_noSurfaceMeth
        (sub_to_subHead (sepSub_to_sub (.sep_trans hm_ft0 (sepSub_unfoldRefineSpine hsub0))))
        (by rwa [noSurfaceMeth_unfoldRefineSpine])

theorem getField_methRule_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString}
    {selfTy fnTy : Ty}
    {mSelf : Ty} {mBody : Expr}
    (hwfAdts : WfAdts Δ)
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some (.meth selfTy fnTy))
    (hvself : ValidSelfSep [] [] (.record fts) selfTy)
    (hlk_vfs : lookupFieldExpr vfs k = some (.methVal mSelf mBody)) :
    HasType Δ D ST 0 [] [] [] (bindMethodSelf Δ (.record (some id) vfs) mSelf mBody) fnTy := by
  have hfRec : freeFrom 0 0 0 (.record fts) = true := hasType_freeFrom hrec rfl
  have hfM : freeFrom 0 0 0 (.meth selfTy fnTy) = true := freeFrom_of_lookupField hfRec hlk_fts
  have hfFn : freeFrom 0 0 0 fnTy = true := by
    simp [freeFrom] at hfM; exact hfM.2
  have hvf : isValFields vfs = true := forall_to_isValFields hvs
  have hvRec : isVal (.record (some id) vfs) = true := by simp [isVal, hvf]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨hnw0, hdV, hdF0, hpick0, htop0⟩ := hconj
    have hrec0 : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record _) :=
      .t_record_val hvf hnw0 hdV hdF0 hpick0 htop0 hfs0
    obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k (.meth selfTy fnTy) hlk_fts
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    cases val_typing_inv rfl hft0 with
    | cvi_meth hvalConj hfS _ hbody hm_ft0 =>
      obtain ⟨hsepS, hvalS⟩ := hvalConj
      obtain ⟨hselfSub, hfnSub⟩ := sepSub_meth_inv (.sep_trans hm_ft0 (sepSub_unfoldRefineSpine hsub0))
      have hvself0 := validSelfSep_sub_left hsub hvself
      have hbind := bindMethodSelf_typed_of_validSelf hwfAdts hsepS hvalS hfS hbody hrec0 hselfSub hvself0
      exact .t_subsumption hbind hfFn hfnSub

theorem getField_methRule_not_nonMethVal {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString}
    {selfTy fnTy : Ty} {fv : Expr}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some (.meth selfTy fnTy))
    (hlk_vfs : lookupFieldExpr vfs k = some fv)
    (hnmv : ∀ s body, fv ≠ .methVal s body) : False := by
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k (.meth selfTy fnTy) hlk_fts
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    have hvFv : isVal fv = true := hvs (k, fv) (lookupFieldExpr_mem hlk_vfs)
    exact nonMethVal_not_sub_meth hvFv hnmv hft0 hsub0

theorem getField_open_lookup_exists {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {s : Schema} {k : PString} {t : Ty}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.openRec s))
    (hlk_s : lookupColKey s.entries (.lit k) = some t) :
    ∃ fv, lookupFieldExpr vfs k = some fv := by
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨_, _, _, _, hobj, hinv⟩ := sepSub_rec_to_open_inv hsub
    obtain ⟨tFull, hlkF, _, _⟩ := hinv (.lit k) t hlk_s
    obtain ⟨ft0, hlk0, _⟩ := hobj k tFull hlkF
    obtain ⟨fv0, hlkv0, _⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    exact ⟨fv0, hlkv0⟩

theorem getField_open_val_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {s : Schema} {k : PString} {t : Ty} {fv : Expr}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.openRec s))
    (hlk_s : lookupColKey s.entries (.lit k) = some t)
    (hlk_vfs : lookupFieldExpr vfs k = some fv)
    (hnmv : ∀ s body, fv ≠ .methVal s body) :
    HasType Δ D ST 0 [] [] [] fv t := by
  have hfRec : freeFrom 0 0 0 (.openRec s) = true := hasType_freeFrom hrec rfl
  have hfEs : freeFromKeyFields 0 0 0 s.entries = true := by
    cases s; simp [freeFrom, freeFromSchema] at hfRec; exact hfRec.1
  have hfT : freeFrom 0 0 0 t = true := freeFrom_of_lookupColKey hfEs hlk_s
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨_, _, _, _, hobj, hinv⟩ := sepSub_rec_to_open_inv hsub
    obtain ⟨tFull, hlkF, hsFt, _⟩ := hinv (.lit k) t hlk_s
    obtain ⟨ft0, hlk0, hcase⟩ := hobj k tFull hlkF
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    have hvFv : isVal fv = true := hvs (k, fv) (lookupFieldExpr_mem hlk_vfs)
    rcases hcase with hsub0 | ⟨_, _, hmeth, _, _⟩
    · exact .t_subsumption hft0 hfT (.sep_trans hsub0 hsFt)
    · exact False.elim (nonMethVal_not_sub_meth hvFv hnmv hft0 hmeth)

theorem getField_open_meth_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {s : Schema} {k : PString} {t : Ty}
    {mSelf : Ty} {mBody : Expr}
    (hwfAdts : WfAdts Δ)
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.openRec s))
    (hlk_s : lookupColKey s.entries (.lit k) = some t)
    (hnm_t : noSurfaceMeth t = true)
    (hlk_vfs : lookupFieldExpr vfs k = some (.methVal mSelf mBody)) :
    HasType Δ D ST 0 [] [] [] (bindMethodSelf Δ (.record (some id) vfs) mSelf mBody) t := by
  have hfRec : freeFrom 0 0 0 (.openRec s) = true := hasType_freeFrom hrec rfl
  have hfEs : freeFromKeyFields 0 0 0 s.entries = true := by
    cases s; simp [freeFrom, freeFromSchema] at hfRec; exact hfRec.1
  have hfT : freeFrom 0 0 0 t = true := freeFrom_of_lookupColKey hfEs hlk_s
  have hvf : isValFields vfs = true := forall_to_isValFields hvs
  have hvRec : isVal (.record (some id) vfs) = true := by simp [isVal, hvf]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨hnw0, hdV, hdF0, hpick0, htop0⟩ := hconj
    have hrec0 : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record _) :=
      .t_record_val hvf hnw0 hdV hdF0 hpick0 htop0 hfs0
    have hsepF0 : SepTyFields [] [] _ = true := hasTypeFields_sepTy hfs0 rfl rfl
    obtain ⟨_, esFull, hsepFull, hlitFull, hobj, hinv⟩ := sepSub_rec_to_open_inv hsub
    have hpwFull : pairwiseKeyApart [] (esFull.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hsepFull; exact hsepFull.1.1.1.1
    have hsubFull := sepRecToOpenRel_to_witness_sub hsepF0 hsepFull hlitFull hpwFull rfl hobj
    obtain ⟨tFull, hlkF, hsFt, _⟩ := hinv (.lit k) t hlk_s
    obtain ⟨ft0, hlk0, hcase⟩ := hobj k tFull hlkF
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    cases val_typing_inv rfl hft0 with
    | cvi_meth hvalConj hfS _ hbody hm_ft0 =>
      obtain ⟨hsepS, hvalS⟩ := hvalConj
      rcases hcase with hsub0 | ⟨selfTy, fnTy, hmeth, hvself, hfn⟩
      · exact False.elim (subHead_meth_not_noSurfaceMeth
          (sub_to_subHead (sepSub_to_sub (.sep_trans hm_ft0 (sepSub_unfoldRefineSpine (.sep_trans hsub0 hsFt)))))
          (by rwa [noSurfaceMeth_unfoldRefineSpine]))
      · obtain ⟨hselfSub, hfnSub⟩ := sepSub_meth_inv (.sep_trans hm_ft0 (sepSub_unfoldRefineSpine hmeth))
        have hvself0 := validSelfSep_sub_left hsubFull hvself
        have hbind := bindMethodSelf_typed_of_validSelf hwfAdts hsepS hvalS hfS hbody hrec0 hselfSub hvself0
        exact .t_subsumption hbind hfT (.sep_trans hfnSub (.sep_trans hfn hsFt))

theorem getField_lookup_exists {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {t : Ty}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some t) :
    ∃ fv, lookupFieldExpr vfs k = some fv := by
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨ft0, hlk0, _⟩ := sepSub_record_inv hsub k t hlk_fts
    obtain ⟨fv0, hlkv0, _⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    exact ⟨fv0, hlkv0⟩

theorem getFieldDirect_not_meth {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {fts : List (PString × Ty)} {k : PString} {t : Ty}
    {mSelf : Ty} {mBody : Expr}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrec : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts))
    (hlk_fts : lookupField fts k = some t)
    (hnm_t : nonMethFieldTy t = true)
    (hlk_vfs : lookupFieldExpr vfs k = some (.methVal mSelf mBody)) : False := by
  have hvRec : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvRec hrec with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨_, _, _, hpick0, _⟩ := hconj
    obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k t hlk_fts
    obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
    rw [hlk_vfs] at hlkv0; cases hlkv0
    cases val_typing_inv rfl hft0 with
    | cvi_meth _ _ _ _ hm_ft0 =>
      exact subHead_meth_not_nonMethFieldTy
        (sub_to_subHead (sepSub_to_sub (.sep_trans hm_ft0 (sepSub_unfoldRefineSpine hsub0))))
        (by rwa [nonMethFieldTy_unfoldRefineSpine])

private theorem lookupFieldExpr_mem_fst :
    ∀ {fs : List (PString × Expr)} {k : PString} {v : Expr},
      lookupFieldExpr fs k = some v → k ∈ fs.map Prod.fst
  | [], _, _, h => by simp [lookupFieldExpr] at h
  | (k', _) :: rest, k, _, h => by
    simp only [lookupFieldExpr] at h
    split at h
    · rename_i heq; have hk := LawfulBEq.eq_of_beq heq; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupFieldExpr_mem_fst h)

private theorem lookupFieldExpr_none_not_mem :
    ∀ {fs : List (PString × Expr)} {k : PString},
      lookupFieldExpr fs k = none → k ∉ fs.map Prod.fst
  | [], _, _, hm => by cases hm
  | (k', _) :: rest, k, h, hm => by
    simp only [lookupFieldExpr] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; simp at h
    | inr hmem =>
      split at h
      · cases h
      · exact lookupFieldExpr_none_not_mem h hmem

private theorem distinctStrings_append {l1 l2 : List PString}
    (hd1 : distinctStrings l1 = true)
    (hd2 : distinctStrings l2 = true)
    (hdisj : ∀ x ∈ l2, x ∉ l1) :
    distinctStrings (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact hd2
  | cons x xs ih =>
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd1
    simp only [List.cons_append, distinctStrings, List.contains_append, Bool.or_eq_false_iff,
      Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨hd1.1, ?_⟩, ih hd1.2 (fun y hy hm => hdisj y hy (List.mem_cons_of_mem _ hm))⟩
    cases hc : l2.contains x with
    | false => rfl
    | true =>
      have hm : x ∈ l2 := List.contains_iff_mem.mp hc
      exact False.elim (hdisj x hm List.mem_cons_self)

private theorem replaceRecExtendFields_fst (uvs : List (PString × Expr)) :
    ∀ (vfs : List (PString × Expr)), (replaceRecExtendFields uvs vfs).map Prod.fst = vfs.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => congrArg (k :: ·) (replaceRecExtendFields_fst uvs rest)

private theorem appendRecExtendFields_fst_props (vfs : List (PString × Expr)) :
    ∀ {uvs : List (PString × Expr)},
      distinctStrings (uvs.map Prod.fst) = true →
      distinctStrings ((appendRecExtendFields vfs uvs).map Prod.fst) = true ∧
      (∀ x ∈ (appendRecExtendFields vfs uvs).map Prod.fst, x ∈ uvs.map Prod.fst ∧ x ∉ vfs.map Prod.fst)
  | [], _ => ⟨rfl, fun _ hm => by cases hm⟩
  | (k, _) :: rest, hd => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd
    obtain ⟨hd_rest, hmem_rest⟩ := appendRecExtendFields_fst_props vfs hd.2
    simp only [appendRecExtendFields]
    cases hlk : lookupFieldExpr vfs k with
    | some _ =>
      exact ⟨hd_rest, fun x hx => ⟨List.mem_cons_of_mem _ (hmem_rest x hx).1, (hmem_rest x hx).2⟩⟩
    | none =>
      have hnot_vfs := lookupFieldExpr_none_not_mem hlk
      have hnot_app : ((appendRecExtendFields vfs rest).map Prod.fst).contains k = false := by
        cases hc : ((appendRecExtendFields vfs rest).map Prod.fst).contains k with
        | false => rfl
        | true =>
          have hm_app : k ∈ (appendRecExtendFields vfs rest).map Prod.fst := List.contains_iff_mem.mp hc
          have hm_rest := (hmem_rest k hm_app).1
          have hc_rest := list_contains_of_mem hm_rest
          rw [hc_rest] at hd; cases hd.1
      refine ⟨by simp only [List.map_cons, distinctStrings, hnot_app, hd_rest]; rfl, ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact ⟨List.mem_cons_self, hnot_vfs⟩
      | inr hm => exact ⟨List.mem_cons_of_mem _ (hmem_rest x hm).1, (hmem_rest x hm).2⟩

private theorem isValFields_replaceRecExtend
    {uvs : List (PString × Expr)} (huvs : ∀ p ∈ uvs, isVal p.2 = true) :
    ∀ {vfs : List (PString × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) →
      isValFields (replaceRecExtendFields uvs vfs) = true
  | [], _ => rfl
  | (k, fv) :: rest, hvs => by
    have hvTail := isValFields_replaceRecExtend huvs
      (fun p hp => hvs p (List.mem_cons_of_mem _ hp))
    have hv0 : isVal fv = true := hvs (k, fv) List.mem_cons_self
    simp only [replaceRecExtendFields, isValFields, hvTail, Bool.and_true]
    cases hlu : lookupFieldExpr uvs k with
    | some uv => exact huvs (k, uv) (lookupFieldExpr_mem hlu)
    | none => exact hv0

private theorem isValFields_appendRecExtend (vfs : List (PString × Expr)) :
    ∀ {uvs : List (PString × Expr)}, (∀ p ∈ uvs, isVal p.2 = true) →
      isValFields (appendRecExtendFields vfs uvs) = true
  | [], _ => rfl
  | (k, uv) :: rest, huvs => by
    have hvTail := isValFields_appendRecExtend vfs (fun p hp => huvs p (List.mem_cons_of_mem _ hp))
    simp only [appendRecExtendFields]
    cases lookupFieldExpr vfs k with
    | some _ => exact hvTail
    | none => simp [isValFields, huvs (k, uv) List.mem_cons_self, hvTail]

private theorem isValFields_append_both :
    ∀ {l1 l2 : List (PString × Expr)}, isValFields l1 = true → isValFields l2 = true →
      isValFields (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => by
    simp [isValFields] at h1
    simp [isValFields, h1.1, isValFields_append_both h1.2 h2]

private theorem lookupFieldExpr_append_eq {f1 f2 : List (PString × Expr)} {k : PString} :
    lookupFieldExpr (f1 ++ f2) k = match lookupFieldExpr f1 k with | some v => some v | none => lookupFieldExpr f2 k := by
  induction f1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.cons_append, lookupFieldExpr]
    split <;> simp [ih]

private theorem lookupFieldExpr_replaceRecExtend
    (uvs : List (PString × Expr)) (k : PString) :
    ∀ (vfs : List (PString × Expr)),
      lookupFieldExpr (replaceRecExtendFields uvs vfs) k =
        match lookupFieldExpr vfs k with
        | none => none
        | some fv =>
          match lookupFieldExpr uvs k with
          | some uv => some uv
          | none => some fv
  | [] => rfl
  | (k0, _) :: rest => by
    simp only [replaceRecExtendFields, lookupFieldExpr]
    by_cases heq : (k0 == k) = true
    · have hk := LawfulBEq.eq_of_beq heq; subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
      cases lookupFieldExpr uvs k0 <;> rfl
    · simp [heq, lookupFieldExpr_replaceRecExtend uvs k rest]

private theorem lookupFieldExpr_appendRecExtend_of_none {vfs : List (PString × Expr)} {k : PString}
    (hnone : lookupFieldExpr vfs k = none) :
    ∀ (uvs : List (PString × Expr)),
      lookupFieldExpr (appendRecExtendFields vfs uvs) k = lookupFieldExpr uvs k
  | [] => rfl
  | (k0, _) :: rest => by
    simp only [appendRecExtendFields]
    by_cases heq : (k0 == k) = true
    · have hk := LawfulBEq.eq_of_beq heq; subst hk
      simp [hnone, lookupFieldExpr]
    · cases lookupFieldExpr vfs k0 with
      | some _ => simp [lookupFieldExpr, heq, lookupFieldExpr_appendRecExtend_of_none hnone rest]
      | none => simp [lookupFieldExpr, heq, lookupFieldExpr_appendRecExtend_of_none hnone rest]

private def dedupStrings : List PString → List PString
  | [] => []
  | s :: rest =>
    let tail := dedupStrings rest
    if tail.contains s then tail else s :: tail

private theorem dedupStrings_props :
    ∀ (xs : List PString),
      distinctStrings (dedupStrings xs) = true ∧
      ∀ x, x ∈ dedupStrings xs ↔ x ∈ xs
  | [] => ⟨rfl, fun _ => Iff.rfl⟩
  | s :: rest => by
    obtain ⟨hd, hiff⟩ := dedupStrings_props rest
    simp only [dedupStrings]
    cases hc : (dedupStrings rest).contains s with
    | true =>
      refine ⟨hd, fun x => ⟨fun hx => List.mem_cons_of_mem _ ((hiff x).mp hx), fun hx => ?_⟩⟩
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact List.contains_iff_mem.mp hc
      | inr hr => exact (hiff x).mpr hr
    | false =>
      change distinctStrings (s :: dedupStrings rest) = true ∧ ∀ x, x ∈ s :: dedupStrings rest ↔ x ∈ s :: rest
      refine ⟨by simp only [distinctStrings, hc, hd]; rfl, fun x => ?_⟩
      simp only [List.mem_cons, hiff]

private theorem buildMidRecFields {Δ : Adts} {D : Defs} {ST : StoreTy}
    {merged : List (PString × Expr)} {targetFs : List (PString × Ty)}
    (hex : ∀ k ∈ targetFs.map Prod.fst,
      ∃ midTy fv,
        lookupFieldExpr merged k = some fv ∧
        HasType Δ D ST 0 [] [] [] fv midTy ∧
        ∀ t_target, (k, t_target) ∈ targetFs → SepSub [] [] midTy t_target) :
    ∀ {ks : List PString},
      distinctStrings ks = true →
      (∀ k ∈ ks, k ∈ targetFs.map Prod.fst) →
      ∃ midFts act,
        midFts.map Prod.fst = ks ∧
        pickRecordFields merged (midFts.map Prod.fst) = some act ∧
        HasTypeFields Δ D ST 0 [] [] [] act midFts ∧
        ∀ k ∈ ks, ∀ t_target, (k, t_target) ∈ targetFs →
          ∃ mt, lookupField midFts k = some mt ∧ SepSub [] [] mt t_target
  | [], _, _ =>
    ⟨[], [], rfl, rfl, .nil, fun _ hm => by cases hm⟩
  | k :: rest, hdist, hsub => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨midTy, fv, hlkv, hfv, hsubT⟩ := hex k (hsub k List.mem_cons_self)
    obtain ⟨restFts, restAct, hfstR, hpickR, hfsR, hrelR⟩ :=
      buildMidRecFields hex hdist.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    refine ⟨(k, midTy) :: restFts, (k, fv) :: restAct,
      congrArg (k :: ·) hfstR,
      by simp [pickRecordFields, hlkv, hpickR],
      .cons hfv hfsR,
      ?_⟩
    intro x hx t_target hxt
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      exact ⟨midTy, by simp [lookupField], hsubT t_target hxt⟩
    | inr hxr =>
      have hne : (k == x) = false := by
        cases hb : (k == x)
        · rfl
        · have he := LawfulBEq.eq_of_beq hb; subst he
          rw [list_contains_of_mem hxr] at hdist; cases hdist.1
      obtain ⟨mt, hlkR, hcR⟩ := hrelR x hxr t_target hxt
      exact ⟨mt, by simp [lookupField, hne, hlkR], hcR⟩

private theorem hasTypeFields_lookup_some {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {uvs : List (PString × Expr)} {updTys : List (PString × Ty)} {k : PString} {ut : Ty},
      HasTypeFields Δ D ST 0 [] [] [] uvs updTys →
      lookupField updTys k = some ut →
      ∃ uv, lookupFieldExpr uvs k = some uv ∧ HasType Δ D ST 0 [] [] [] uv ut
  | [], [], _, _, .nil, h => by simp [lookupField] at h
  | (k0, uv0) :: _, (_, _) :: _, k, ut, .cons huv hrest, h => by
    simp only [lookupField, lookupFieldExpr] at h ⊢
    by_cases heq : (k0 == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨uv0, by simp [heq], huv⟩
    · simp [heq] at h ⊢; exact hasTypeFields_lookup_some hrest h

private theorem hasTypeFields_lookupExpr_none {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {uvs : List (PString × Expr)} {updTys : List (PString × Ty)} {k : PString},
      HasTypeFields Δ D ST 0 [] [] [] uvs updTys →
      lookupField updTys k = none →
      lookupFieldExpr uvs k = none
  | [], [], _, .nil, _ => rfl
  | (k0, _) :: _, (_, _) :: _, k, .cons _ hrest, h => by
    simp only [lookupField, lookupFieldExpr] at h ⊢
    by_cases heq : (k0 == k) = true
    · simp [heq] at h
    · simp [heq] at h ⊢; exact hasTypeFields_lookupExpr_none hrest h

private theorem lookupFieldExpr_mergeRecExtend_upd
    {vfs uvs : List (PString × Expr)} {k : PString} {uv : Expr}
    (hlu : lookupFieldExpr uvs k = some uv) :
    lookupFieldExpr (mergeRecExtend vfs uvs) k = some uv := by
  unfold mergeRecExtend
  rw [lookupFieldExpr_append_eq, lookupFieldExpr_replaceRecExtend]
  cases hlv : lookupFieldExpr vfs k with
  | some _ => simp [hlu]
  | none => exact (lookupFieldExpr_appendRecExtend_of_none hlv uvs).trans hlu

private theorem lookupFieldExpr_mergeRecExtend_kept
    {vfs uvs : List (PString × Expr)} {k : PString} {fv : Expr}
    (hlv : lookupFieldExpr vfs k = some fv)
    (hnu : lookupFieldExpr uvs k = none) :
    lookupFieldExpr (mergeRecExtend vfs uvs) k = some fv := by
  unfold mergeRecExtend
  rw [lookupFieldExpr_append_eq, lookupFieldExpr_replaceRecExtend, hlv, hnu]

private theorem hasTypeFields_lookupExpr_some {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {uvs : List (PString × Expr)} {updTys : List (PString × Ty)} {k : PString} {uv : Expr},
      HasTypeFields Δ D ST 0 [] [] [] uvs updTys →
      lookupFieldExpr uvs k = some uv →
      ∃ ut, HasType Δ D ST 0 [] [] [] uv ut
  | [], [], _, _, .nil, h => by simp [lookupFieldExpr] at h
  | (k0, _) :: _, (_, ut0) :: _, k, _, .cons huv hrest, h => by
    simp only [lookupFieldExpr] at h
    by_cases heq : (k0 == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨ut0, huv⟩
    · simp [heq] at h
      exact hasTypeFields_lookupExpr_some hrest h

private theorem noWrapperBVarFields_append_both :
    ∀ {l1 l2 : List (PString × Expr)},
      noWrapperBVarFields l1 = true → noWrapperBVarFields l2 = true →
      noWrapperBVarFields (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => by
    simp [noWrapperBVarFields] at h1
    simp [noWrapperBVarFields, h1.1, noWrapperBVarFields_append_both h1.2 h2]

private theorem noWrapperBVarFields_mergeRecExtend {Δ : Adts} {D : Defs} {ST : StoreTy}
    {vfs uvs : List (PString × Expr)} {updTys : List (PString × Ty)}
    (hnw0 : noWrapperBVarFields vfs = true)
    (hupds : HasTypeFields Δ D ST 0 [] [] [] uvs updTys) :
    noWrapperBVarFields (mergeRecExtend vfs uvs) = true := by
  have hrep : ∀ {l : List (PString × Expr)}, noWrapperBVarFields l = true →
      noWrapperBVarFields (replaceRecExtendFields uvs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, _⟩
      simp [noWrapperBVarFields] at hl
      simp only [replaceRecExtendFields, noWrapperBVarFields, ih hl.2, Bool.and_true]
      cases hlu : lookupFieldExpr uvs k with
      | some uv =>
        obtain ⟨_, huv⟩ := hasTypeFields_lookupExpr_some hupds hlu
        exact hasType_noWrapperBVar huv
      | none => exact hl.1
  have happ : ∀ (l : List (PString × Expr)) {lt : List (PString × Ty)},
      HasTypeFields Δ D ST 0 [] [] [] l lt →
      noWrapperBVarFields (appendRecExtendFields vfs l) = true := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons p rest ih =>
      rcases p with ⟨k, _⟩
      intro lt hlt
      cases hlt with
      | cons huv hrest =>
        simp only [appendRecExtendFields]
        cases lookupFieldExpr vfs k with
        | some _ => exact ih hrest
        | none => simp [noWrapperBVarFields, hasType_noWrapperBVar huv, ih hrest]
  exact noWrapperBVarFields_append_both (hrep hnw0) (happ uvs hupds)

private theorem filterTypedRecordVals_append :
    ∀ (l1 l2 : List (PString × Expr)),
      filterTypedRecordVals (l1 ++ l2) = filterTypedRecordVals l1 ++ filterTypedRecordVals l2
  | [], _ => rfl
  | (_, _) :: rest, l2 => by
    simp only [List.cons_append, filterTypedRecordVals]
    split <;> simp [filterTypedRecordVals_append rest l2]

private theorem hasTypeArgs_append_top {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {xs ys : List Expr},
      HasTypeArgs Δ D ST 0 [] [] [] xs (List.replicate xs.length .top) →
      HasTypeArgs Δ D ST 0 [] [] [] ys (List.replicate ys.length .top) →
      HasTypeArgs Δ D ST 0 [] [] [] (xs ++ ys) (List.replicate (xs ++ ys).length .top)
  | [], _, .nil, h2 => h2
  | _ :: _, _, .cons hx hxs, h2 => .cons hx (hasTypeArgs_append_top hxs h2)

private theorem filterTypedRecordVals_mergeRecExtend_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {vfs uvs : List (PString × Expr)} {updTys : List (PString × Ty)}
    (huvs : ∀ p ∈ uvs, isVal p.2 = true)
    (htop0 : HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals vfs)
      (List.replicate (filterTypedRecordVals vfs).length .top))
    (hupds : HasTypeFields Δ D ST 0 [] [] [] uvs updTys) :
    HasTypeArgs Δ D ST 0 [] [] []
      (filterTypedRecordVals (mergeRecExtend vfs uvs))
      (List.replicate (filterTypedRecordVals (mergeRecExtend vfs uvs)).length .top) := by
  have hrep : ∀ {l : List (PString × Expr)},
      HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals l)
        (List.replicate (filterTypedRecordVals l).length .top) →
      HasTypeArgs Δ D ST 0 [] [] []
        (filterTypedRecordVals (replaceRecExtendFields uvs l))
        (List.replicate (filterTypedRecordVals (replaceRecExtendFields uvs l)).length .top) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons p rest ih =>
      rcases p with ⟨k, fv⟩
      have htail : HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals rest)
          (List.replicate (filterTypedRecordVals rest).length .top) := by
        simp only [filterTypedRecordVals] at hl
        split at hl
        · exact hl
        · cases hl with | cons _ hr => exact hr
      have hfv_opt : (isFuncVal fv || isMethVal fv) = false → HasType Δ D ST 0 [] [] [] fv .top := by
        intro hnf
        simp only [filterTypedRecordVals, hnf] at hl
        cases hl with | cons hx _ => exact hx
      simp only [replaceRecExtendFields]
      cases hlu : lookupFieldExpr uvs k with
      | some uv =>
        simp only [filterTypedRecordVals]
        cases hnu : isFuncVal uv || isMethVal uv with
        | true =>
          simp only [↓reduceIte]
          exact ih htail
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
          obtain ⟨_, huvTy⟩ := hasTypeFields_lookupExpr_some hupds hlu
          exact .cons (hasType_val_nonFuncMeth_top (huvs (k, uv) (lookupFieldExpr_mem hlu)) hnu huvTy) (ih htail)
      | none =>
        simp only [filterTypedRecordVals]
        cases hnf : isFuncVal fv || isMethVal fv with
        | true =>
          simp only [↓reduceIte]
          exact ih htail
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
          exact .cons (hfv_opt hnf) (ih htail)
  have happ : ∀ (l : List (PString × Expr)) {lt : List (PString × Ty)},
      (∀ p ∈ l, isVal p.2 = true) →
      HasTypeFields Δ D ST 0 [] [] [] l lt →
      HasTypeArgs Δ D ST 0 [] [] []
        (filterTypedRecordVals (appendRecExtendFields vfs l))
        (List.replicate (filterTypedRecordVals (appendRecExtendFields vfs l)).length .top) := by
    intro l
    induction l with
    | nil => intros; exact .nil
    | cons p rest ih =>
      rcases p with ⟨k, uv⟩
      intro lt hvl hlt
      cases hlt with
      | cons huv hrest =>
        have hvUv : isVal uv = true := hvl (k, uv) List.mem_cons_self
        have hvRest := ih (fun q hq => hvl q (List.mem_cons_of_mem _ hq)) hrest
        simp only [appendRecExtendFields]
        cases lookupFieldExpr vfs k with
        | some _ => exact hvRest
        | none =>
          simp only [filterTypedRecordVals]
          cases hnu : isFuncVal uv || isMethVal uv with
          | true =>
            simp only [↓reduceIte]
            exact hvRest
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
            exact .cons (hasType_val_nonFuncMeth_top hvUv hnu huv) hvRest
  unfold mergeRecExtend
  rw [filterTypedRecordVals_append]
  exact hasTypeArgs_append_top (hrep htop0) (happ uvs huvs hupds)

theorem mergeRecExtend_rec_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {vfs uvs : List (PString × Expr)} {baseFs updTys : List (PString × Ty)}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (huvs : ∀ p ∈ uvs, isVal p.2 = true)
    (hdistU : distinctStrings (uvs.map Prod.fst) = true)
    (hbase : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record baseFs))
    (hupds : HasTypeFields Δ D ST 0 [] [] [] uvs updTys) :
    HasType Δ D ST 0 [] [] []
      (.record (some alloc) (mergeRecExtend vfs uvs))
      (.record (recExtendFields baseFs updTys)) := by
  have hdistTysU : distinctStrings (updTys.map Prod.fst) = true :=
    (hasTypeFields_fst_eq hupds) ▸ hdistU
  have hfTarget : freeFrom 0 0 0 (.record (recExtendFields baseFs updTys)) = true :=
    hasType_freeFrom (.t_recExtend_rec hdistU hbase hupds) rfl
  have hsepUpd : SepTyFields [] [] updTys = true := hasTypeFields_sepTy hupds rfl rfl
  have hvf : isValFields vfs = true := forall_to_isValFields hvs
  have hvBase : isVal (.record (some id) vfs) = true := by simp [isVal, hvf]
  cases val_typing_inv hvBase hbase with
  | cvi_record _ hconj hfs0 hsubBase =>
    obtain ⟨hnw0, hdistV, hdF0, hpick0, htop0⟩ := hconj
    let merged := mergeRecExtend vfs uvs
    have hvfMerged : isValFields merged = true :=
      isValFields_append_both
        (isValFields_replaceRecExtend huvs hvs)
        (isValFields_appendRecExtend vfs huvs)
    obtain ⟨hdistApp, hmemApp⟩ := appendRecExtendFields_fst_props vfs hdistU
    have hdistMerged : distinctStrings (merged.map Prod.fst) = true := by
      dsimp only [merged]; unfold mergeRecExtend
      rw [List.map_append, replaceRecExtendFields_fst]
      exact distinctStrings_append hdistV hdistApp (fun x hx => (hmemApp x hx).2)
    have hmemBase := sepSub_record_mem_inv hdF0 hsubBase
    let targetFs := recExtendFields baseFs updTys
    have hrep_mem : ∀ {bfs : List (PString × Ty)} {k : PString} {t : Ty},
        (∀ q ∈ bfs, q ∈ baseFs) →
        (k, t) ∈ replaceRecordFields updTys bfs →
        (∃ ut, lookupField updTys k = some ut ∧ t = ut) ∨ (lookupField updTys k = none ∧ (k, t) ∈ baseFs) := by
      intro bfs k t hsubB hrp
      induction bfs with
      | nil => cases hrp
      | cons hd tl ih =>
        rcases hd with ⟨kb, tb⟩
        simp only [replaceRecordFields] at hrp
        cases hlu : lookupField updTys kb with
        | some ut =>
          simp only [hlu] at hrp
          cases List.mem_cons.mp hrp with
          | inl heq => cases heq; exact Or.inl ⟨t, hlu, rfl⟩
          | inr hm => exact ih (fun q hq => hsubB q (List.mem_cons_of_mem _ hq)) hm
        | none =>
          simp only [hlu] at hrp
          cases List.mem_cons.mp hrp with
          | inl heq => cases heq; exact Or.inr ⟨hlu, hsubB (k, t) List.mem_cons_self⟩
          | inr hm => exact ih (fun q hq => hsubB q (List.mem_cons_of_mem _ hq)) hm
    have happ_mem : ∀ {l : List (PString × Ty)} {k : PString} {t : Ty},
        (k, t) ∈ appendNewRecordFields baseFs l → (k, t) ∈ l := by
      intro l k t hl
      induction l with
      | nil => simp [appendNewRecordFields] at hl
      | cons hd tl ih =>
        rcases hd with ⟨ku, _⟩
        simp only [appendNewRecordFields] at hl
        cases hlb : lookupField baseFs ku with
        | some _ => simp only [hlb] at hl; exact List.mem_cons_of_mem _ (ih hl)
        | none =>
          simp only [hlb] at hl
          cases List.mem_cons.mp hl with
          | inl heq => cases heq; exact List.mem_cons_self
          | inr hm => exact List.mem_cons_of_mem _ (ih hm)
    have htarget_mem : ∀ {k : PString} {t : Ty}, (k, t) ∈ targetFs →
        (∃ ut, lookupField updTys k = some ut ∧ t = ut) ∨ (lookupField updTys k = none ∧ (k, t) ∈ baseFs) := by
      intro k t hkt
      cases List.mem_append.mp hkt with
      | inl hrp => exact hrep_mem (fun _ hq => hq) hrp
      | inr hap =>
        have hmu := happ_mem hap
        exact Or.inl ⟨t, lookupField_of_mem_distinct hdistTysU hmu, rfl⟩
    have hexMid : ∀ k ∈ targetFs.map Prod.fst,
        ∃ midTy fv,
          lookupFieldExpr merged k = some fv ∧
          HasType Δ D ST 0 [] [] [] fv midTy ∧
          ∀ t_target, (k, t_target) ∈ targetFs → SepSub [] [] midTy t_target := by
      intro k hk_fst
      obtain ⟨⟨k_pair, t_first⟩, hm_first, hkeq⟩ := List.mem_map.mp hk_fst
      dsimp at hkeq; subst k_pair
      cases hlu : lookupField updTys k with
      | some ut =>
        obtain ⟨uv, hluE, huv⟩ := hasTypeFields_lookup_some hupds hlu
        refine ⟨ut, uv, lookupFieldExpr_mergeRecExtend_upd hluE, huv, ?_⟩
        intro t_target hkt
        rcases htarget_mem hkt with ⟨ut', hlu', rfl⟩ | ⟨hnone, _⟩
        · rw [hlu] at hlu'; cases hlu'
          exact .sep_refl (sepTy_of_lookupField hsepUpd hlu)
        · rw [hlu] at hnone; cases hnone
      | none =>
        have hnoneUE : lookupFieldExpr uvs k = none := hasTypeFields_lookupExpr_none hupds hlu
        have hmB_first : (k, t_first) ∈ baseFs := by
          rcases htarget_mem hm_first with ⟨_, hlu', _⟩ | ⟨_, hmB⟩
          · rw [hlu] at hlu'; cases hlu'
          · exact hmB
        obtain ⟨ft0, hlk0, _⟩ := hmemBase (k, t_first) hmB_first
        obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
        refine ⟨ft0, fv0, lookupFieldExpr_mergeRecExtend_kept hlkv0 hnoneUE, hft0, ?_⟩
        intro t_target hkt
        have hmB : (k, t_target) ∈ baseFs := by
          rcases htarget_mem hkt with ⟨_, hlu', _⟩ | ⟨_, hmB⟩
          · rw [hlu] at hlu'; cases hlu'
          · exact hmB
        obtain ⟨ft0', hlk0', hsubT⟩ := hmemBase (k, t_target) hmB
        rw [hlk0] at hlk0'; cases hlk0'
        exact hsubT
    obtain ⟨hdKs, hiffKs⟩ := dedupStrings_props (targetFs.map Prod.fst)
    obtain ⟨midFts, act, hfstMid, hpickMid, hfsMid, hrelMid⟩ :=
      buildMidRecFields hexMid hdKs (fun k hk => (hiffKs k).mp hk)
    have hdMid : distinctStrings (midFts.map Prod.fst) = true := hfstMid ▸ hdKs
    have hrecMid : HasType Δ D ST 0 [] [] [] (.record (some alloc) merged) (.record midFts) :=
      .t_record_val hvfMerged
        (noWrapperBVarFields_mergeRecExtend hnw0 hupds)
        hdistMerged hdMid hpickMid
        (filterTypedRecordVals_mergeRecExtend_typed huvs htop0 hupds)
        hfsMid
    have hsepMid : SepTyFields [] [] midFts = true := hasTypeFields_sepTy hfsMid rfl rfl
    have hrfMid : SepRecFields [] [] midFts targetFs :=
      list_rel_to_sepRecFields midFts targetFs (fun p hp => by
        obtain ⟨mt, hlkM, hsubM⟩ := hrelMid p.1 ((hiffKs p.1).mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) p.2 hp
        exact ⟨mt, hlkM, hsubM⟩)
    exact .t_subsumption hrecMid hfTarget (.sep_record hsepMid hrfMid)

private theorem openOverrideFields_lookup {ΓK ΓR : List (List ColKey)} {sObj : Schema} :
    ∀ {updTys : List (PString × Ty)} {k : PString} {uTy : Ty},
      OpenOverrideFields ΓK ΓR sObj updTys →
      lookupField updTys k = some uTy →
      ∃ tDecl, lookupColKey sObj.entries (.lit k) = some tDecl ∧
        ((noSurfaceMeth uTy = true ∧ SepSub ΓK ΓR uTy tDecl) ∨
         (∃ selfU fnTy, uTy = .meth selfU fnTy ∧
           ValidSelfSep ΓK ΓR (.openRec sObj) selfU ∧
           SepSub ΓK ΓR fnTy tDecl))
  | [], _, _, .nil, h => by simp [lookupField] at h
  | (k0, _) :: _, k, _, .cons_val hlk hnm hsub hrest, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hk := LawfulBEq.eq_of_beq heq; subst hk; cases h
      exact ⟨_, hlk, Or.inl ⟨hnm, hsub⟩⟩
    · exact openOverrideFields_lookup hrest h
  | (k0, .meth _ _) :: _, k, _, .cons_meth hlk hvself hsub hrest, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hk := LawfulBEq.eq_of_beq heq; subst hk; cases h
      exact ⟨_, hlk, Or.inr ⟨_, _, rfl, hvself, hsub⟩⟩
    · exact openOverrideFields_lookup hrest h

theorem mergeRecExtend_open_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {vfs uvs : List (PString × Expr)}
    {s : Schema} {updTys : List (PString × Ty)}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (huvs : ∀ p ∈ uvs, isVal p.2 = true)
    (hdistU : distinctStrings (uvs.map Prod.fst) = true)
    (hsepS : SepSchema [] [] s = true)
    (hovr : OpenOverrideFields [] [] (s.withOrdered false) updTys)
    (hbase : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.openRec s))
    (hupds : HasTypeFields Δ D ST 0 [] [] [] uvs updTys) :
    HasType Δ D ST 0 [] [] []
      (.record (some alloc) (mergeRecExtend vfs uvs))
      (.openRec (s.withOrdered false)) := by
  have hfTarget : freeFrom 0 0 0 (.openRec (s.withOrdered false)) = true :=
    hasType_freeFrom (.t_recExtend_open hdistU hsepS hovr hbase hupds) rfl
  have hsepTarget : SepSchema [] [] (s.withOrdered false) = true :=
    sepSchema_withOrdered hsepS
  have hvBase : isVal (.record (some id) vfs) = true := by
    simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hvBase hbase with
  | cvi_record _ hconj hfs0 hsubBase =>
    obtain ⟨hnw0, hdistV, _, hpick0, htop0⟩ := hconj
    obtain ⟨hcS, esFull, hsepFull, hlitFull, hobj0, hinv0⟩ := sepSub_rec_to_open_inv hsubBase
    have hpwFull : pairwiseKeyApart [] (esFull.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hsepFull; exact hsepFull.1.1.1.1
    have hpwS : pairwiseKeyApart [] (s.entries.map Prod.fst) = true := by
      cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
    have hsubFullToS : SepSub [] [] (.openRec (.mk esFull .closed false)) (.openRec (s.withOrdered false)) := by
      rcases s with ⟨esS, tlS, ordS⟩
      simp [Schema.tail] at hcS; subst hcS
      refine .sep_open_closed_inv hsepFull hsepTarget (forall_to_sepKeyLookupInv esFull esS (fun k2 t2 hm2 => ?_))
      exact hinv0 k2 t2 (lookupColKey_of_mem_pairwise rfl hpwS hm2)
    let merged := mergeRecExtend vfs uvs
    have hvfMerged : isValFields merged = true :=
      isValFields_append_both
        (isValFields_replaceRecExtend huvs hvs)
        (isValFields_appendRecExtend vfs huvs)
    obtain ⟨hdistApp, hmemApp⟩ := appendRecExtendFields_fst_props vfs hdistU
    have hdistMerged : distinctStrings (merged.map Prod.fst) = true := by
      dsimp only [merged]; unfold mergeRecExtend
      rw [List.map_append, replaceRecExtendFields_fst]
      exact distinctStrings_append hdistV hdistApp (fun x hx => (hmemApp x hx).2)
    let fullFts := keyFieldsToFields esFull
    have hfull_map : fullFts.map (fun (k, t) => (ColKey.lit k, t)) = esFull := by
      have haux : ∀ {l : List (ColKey × Ty)},
          (∀ ck t, (ck, t) ∈ l → ∃ str, ck = .lit str) →
          (keyFieldsToFields l).map (fun (k, t) => (ColKey.lit k, t)) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨ck, t⟩
          obtain ⟨str, rfl⟩ := hl ck t List.mem_cons_self
          simp [keyFieldsToFields, ih (fun c t' hm => hl c t' (List.mem_cons_of_mem _ hm))]
      exact haux hlitFull
    have hdFull : distinctStrings (fullFts.map Prod.fst) = true := by
      have hpw_lit : pairwiseKeyApart [] ((fullFts.map Prod.fst).map ColKey.lit) = true := by
        have hfn : ((fullFts.map (fun (k, t) => (ColKey.lit k, t))).map Prod.fst) =
            (fullFts.map Prod.fst).map ColKey.lit := by
          rw [List.map_map, List.map_map]; rfl
        rw [← hfn, hfull_map]; exact hpwFull
      have haux : ∀ {ks : List PString}, pairwiseKeyApart [] (ks.map ColKey.lit) = true → distinctStrings ks = true := by
        intro ks hpwK
        induction ks with
        | nil => rfl
        | cons k0 rest ih =>
          simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_map, List.all_eq_true] at hpwK
          have hnc : rest.contains k0 = false := by
            cases hc : rest.contains k0 with
            | false => rfl
            | true =>
              have hka := hpwK.1 k0 (List.contains_iff_mem.mp hc)
              simp [Function.comp, KeyApart] at hka
          simp only [distinctStrings, hnc, ih hpwK.2]; rfl
      exact haux hpw_lit
    have hbuildMid : ∀ {rem : List (PString × Ty)},
        distinctStrings (rem.map Prod.fst) = true →
        (∀ p ∈ rem, lookupColKey esFull (.lit p.1) = some p.2) →
        ∃ midFts act,
          midFts.map Prod.fst = rem.map Prod.fst ∧
          pickRecordFields merged (midFts.map Prod.fst) = some act ∧
          HasTypeFields Δ D ST 0 [] [] [] act midFts ∧
          ∀ p ∈ rem, SepObjFieldRel [] [] midFts esFull p.1 p.2 := by
      intro rem hdRem hmemRem
      induction rem with
      | nil => exact ⟨[], [], rfl, rfl, .nil, fun _ hm => by cases hm⟩
      | cons hd rest ih =>
        rcases hd with ⟨k, tFull⟩
        simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdRem
        have hlkF : lookupColKey esFull (.lit k) = some tFull := hmemRem (k, tFull) List.mem_cons_self
        obtain ⟨restFts, restAct, hfstR, hpickR, hfsR, hobjR⟩ :=
          ih hdRem.2 (fun p hp => hmemRem p (List.mem_cons_of_mem _ hp))
        have hhead : ∃ midTy fv,
            lookupFieldExpr merged k = some fv ∧
            HasType Δ D ST 0 [] [] [] fv midTy ∧
            (SepSub [] [] midTy tFull ∨
              ∃ selfTy fnTy, SepSub [] [] midTy (.meth selfTy fnTy) ∧
                ValidSelfSep [] [] (.openRec (.mk esFull .closed false)) selfTy ∧
                SepSub [] [] fnTy tFull) := by
          cases hlu : lookupField updTys k with
          | some uTy =>
            obtain ⟨uv, hluE, huv⟩ := hasTypeFields_lookup_some hupds hlu
            obtain ⟨tDecl, hlkDecl, hcaseOvr⟩ := openOverrideFields_lookup hovr hlu
            have hlkDeclS : lookupColKey s.entries (.lit k) = some tDecl := by
              cases s; exact hlkDecl
            obtain ⟨tFull', hlkF', _, hsDeclF⟩ := hinv0 (.lit k) tDecl hlkDeclS
            rw [hlkF] at hlkF'; cases hlkF'
            rcases hcaseOvr with ⟨_, hsubU⟩ | ⟨selfU, fnU, rfl, hvselfU, hfnU⟩
            · exact ⟨uTy, uv, lookupFieldExpr_mergeRecExtend_upd hluE, huv,
                Or.inl (.sep_trans hsubU hsDeclF)⟩
            · have hsepU : SepTy [] [] (.meth selfU fnU) = true := hasType_sepTy huv rfl rfl
              exact ⟨.meth selfU fnU, uv, lookupFieldExpr_mergeRecExtend_upd hluE, huv,
                Or.inr ⟨selfU, fnU, .sep_refl hsepU,
                  validSelfSep_sub_left hsubFullToS hvselfU,
                  .sep_trans hfnU hsDeclF⟩⟩
          | none =>
            have hnoneUE : lookupFieldExpr uvs k = none := hasTypeFields_lookupExpr_none hupds hlu
            obtain ⟨ft0, hlk0, hcase0⟩ := hobj0 k tFull hlkF
            obtain ⟨fv0, hlkv0, hft0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
            exact ⟨ft0, fv0, lookupFieldExpr_mergeRecExtend_kept hlkv0 hnoneUE, hft0, hcase0⟩
        obtain ⟨midTy, fv, hlkv, hfv, hcaseH⟩ := hhead
        refine ⟨(k, midTy) :: restFts, (k, fv) :: restAct,
          congrArg (k :: ·) hfstR,
          by simp [pickRecordFields, hlkv, hpickR],
          .cons hfv hfsR,
          ?_⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq =>
          subst heq
          exact ⟨midTy, by simp [lookupField], hcaseH⟩
        | inr hpr =>
          have hne : (k == p.1) = false := by
            cases hb : (k == p.1)
            · rfl
            · have he := LawfulBEq.eq_of_beq hb; subst he
              have hmFst : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hpr, rfl⟩
              rw [list_contains_of_mem hmFst] at hdRem; cases hdRem.1
          obtain ⟨mt, hlkR, hcR⟩ := hobjR p hpr
          exact ⟨mt, by simp [lookupField, hne, hlkR], hcR⟩
    obtain ⟨midFts, act, hfstMid, hpickMid, hfsMid, hobjMid⟩ := hbuildMid hdFull (fun p hp => by
      have hm_es : (ColKey.lit p.1, p.2) ∈ esFull := by
        rw [← hfull_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      exact lookupColKey_of_mem_pairwise rfl hpwFull hm_es)
    have hdMid : distinctStrings (midFts.map Prod.fst) = true := hfstMid ▸ hdFull
    have hrecMid : HasType Δ D ST 0 [] [] [] (.record (some alloc) merged) (.record midFts) :=
      .t_record_val hvfMerged
        (noWrapperBVarFields_mergeRecExtend hnw0 hupds)
        hdistMerged hdMid hpickMid
        (filterTypedRecordVals_mergeRecExtend_typed huvs htop0 hupds)
        hfsMid
    have hsepMid : SepTyFields [] [] midFts = true := hasTypeFields_sepTy hfsMid rfl rfl
    have hsubMidToFull : SepSub [] [] (.record midFts) (.openRec (.mk esFull .closed false)) := by
      refine sepRecToOpenRel_to_witness_sub hsepMid hsepFull hlitFull hpwFull rfl (fun str tFull hlkF => ?_)
      have hm_es : (ColKey.lit str, tFull) ∈ esFull := lookupColKey_mem hlkF
      rw [← hfull_map] at hm_es
      obtain ⟨⟨str', tFull'⟩, hp, heq⟩ := List.mem_map.mp hm_es
      cases heq
      exact hobjMid (str, tFull) hp
    exact .t_subsumption hrecMid hfTarget (.sep_trans hsubMidToFull hsubFullToS)

private theorem applyInstFieldVal_props (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty) (fv : Expr) :
    isVal (applyInstFieldVal Δ pArgs ps fv) = true ∧
    noWrapperBVar (applyInstFieldVal Δ pArgs ps fv) = true ∧
    (isFuncVal (applyInstFieldVal Δ pArgs ps fv) || isMethVal (applyInstFieldVal Δ pArgs ps fv)) = true := by
  cases fv <;> exact ⟨rfl, rfl, rfl⟩

private theorem applyInstFields_fst (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ (vfs : List (PString × Expr)), (applyInstFields Δ insts vfs).map Prod.fst = vfs.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => congrArg (k :: ·) (applyInstFields_fst Δ insts rest)

private theorem isValFields_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)}, isValFields vfs = true → isValFields (applyInstFields Δ insts vfs) = true
  | [], _ => rfl
  | (k, fv) :: rest, h => by
    simp only [isValFields, Bool.and_eq_true] at h
    simp only [applyInstFields, isValFields, isValFields_applyInstFields Δ insts h.2, Bool.and_true]
    cases lookupFieldInst insts k with
    | none => exact h.1
    | some pair => exact (applyInstFieldVal_props Δ pair.1 pair.2 fv).1

private theorem noWrapperBVarFields_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)}, noWrapperBVarFields vfs = true →
      noWrapperBVarFields (applyInstFields Δ insts vfs) = true
  | [], _ => rfl
  | (k, fv) :: rest, h => by
    simp only [noWrapperBVarFields, Bool.and_eq_true] at h
    simp only [applyInstFields, noWrapperBVarFields, noWrapperBVarFields_applyInstFields Δ insts h.2, Bool.and_true]
    cases lookupFieldInst insts k with
    | none => exact h.1
    | some pair => exact (applyInstFieldVal_props Δ pair.1 pair.2 fv).2.1

private theorem filterTypedRecordVals_applyInstFields_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)},
      HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals vfs)
        (List.replicate (filterTypedRecordVals vfs).length .top) →
      HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals (applyInstFields Δ insts vfs))
        (List.replicate (filterTypedRecordVals (applyInstFields Δ insts vfs)).length .top)
  | [], _ => .nil
  | (k, fv) :: rest, hl => by
    have htail : HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals rest)
        (List.replicate (filterTypedRecordVals rest).length .top) := by
      simp only [filterTypedRecordVals] at hl
      split at hl
      · exact hl
      · cases hl with | cons _ hr => exact hr
    have ih := filterTypedRecordVals_applyInstFields_typed insts htail
    simp only [applyInstFields]
    cases lookupFieldInst insts k with
    | some pair =>
      have hfm := (applyInstFieldVal_props Δ pair.1 pair.2 fv).2.2
      simp only [filterTypedRecordVals, hfm, ↓reduceIte]
      exact ih
    | none =>
      simp only [filterTypedRecordVals] at hl ⊢
      cases hnf : isFuncVal fv || isMethVal fv with
      | true => simp only [↓reduceIte]; exact ih
      | false =>
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        cases hl with | cons hx _ => exact .cons hx ih

private theorem lookupFieldExpr_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) (k : PString) :
    ∀ (vfs : List (PString × Expr)),
      lookupFieldExpr (applyInstFields Δ insts vfs) k =
        match lookupFieldExpr vfs k with
        | none => none
        | some fv =>
          match lookupFieldInst insts k with
          | some (pArgs, ps) => some (applyInstFieldVal Δ pArgs ps fv)
          | none => some fv
  | [] => rfl
  | (k0, _) :: rest => by
    simp only [applyInstFields, lookupFieldExpr]
    by_cases heq : (k0 == k) = true
    · have hk := LawfulBEq.eq_of_beq heq; subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
      cases lookupFieldInst insts k0 <;> rfl
    · simp [heq, lookupFieldExpr_applyInstFields Δ insts k rest]

private theorem wrapPolyApps_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ (pArgs : List PolyArg) {e : Expr} {u res : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ e u →
      applyPolyArgsRel tvars ΓK ΓR pArgs u = some res →
      HasType Δ D ST tvars ΓK ΓR Γ (wrapPolyApps e pArgs) res
  | [], _, _, _, he, h => by simp [applyPolyArgsRel] at h; subst h; exact he
  | .ty argTy :: rest, _, u, _, he, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact wrapPolyApps_typed rest (.t_tyApp he hc.1.1 hc.1.2 hc.2) h
    · cases h
  | .key k :: rest, _, u, _, he, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact wrapPolyApps_typed rest (.t_keyApp he hc.1 hc.2) h
    · cases h
  | .row sch :: rest, _, u, _, he, h => by
    cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact wrapPolyApps_typed rest (.t_rowApp he hc.1.1.1 hc.1.1.2 hc.1.2 hc.2) h
    · cases h

private theorem range_bvars_typed_aux {Δ : Adts} {D : Defs} {ST : StoreTy}
    (Γ : List Ty) :
    ∀ (off : Nat) (rem : List Ty),
      (∀ (j : Nat) (t : Ty), rem[j]? = some t → Γ[off + j]? = some t) →
      HasTypeArgs Δ D ST 0 [] [] Γ ((List.range rem.length).map (fun j => Expr.bvar (off + j))) rem
  | _, [], _ => .nil
  | off, t0 :: rs, hget => by
    have hrng : List.range (t0 :: rs).length = 0 :: (List.range rs.length).map (· + 1) :=
      List.range_succ_eq_map
    rw [hrng]
    simp only [List.map_cons, Nat.add_zero, List.map_map]
    refine .cons (.t_bvar (hget 0 t0 rfl)) ?_
    have heqFn : ((fun j => Expr.bvar (off + j)) ∘ (· + 1)) = (fun j => Expr.bvar ((off + 1) + j)) := by
      funext j; dsimp; congr 1; omega
    rw [heqFn]
    exact range_bvars_typed_aux Γ (off + 1) rs (fun j t hj => by
      have h1 := hget (j + 1) t hj
      have ha : (off + 1) + j = off + (j + 1) := by omega
      rw [ha]; exact h1)

private theorem range_bvars_typed {Δ : Adts} {D : Defs} {ST : StoreTy} (ps : List Ty) :
    HasTypeArgs Δ D ST 0 [] [] ps ((List.range ps.length).map Expr.bvar) ps := by
  simpa using range_bvars_typed_aux ps 0 ps (fun j t hj => by simpa using hj)

private theorem applyInstFieldVal_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {pArgs : List PolyArg} {ps : List Ty} {fv : Expr} {ft ft' : Ty}
    (hv : isVal fv = true)
    (hfF : freeFrom 0 0 0 ft = true)
    (hsepF : SepTy [] [] ft = true)
    (hfv : HasType Δ D ST 0 [] [] [] fv ft)
    (hi : instOneFieldTyRel 0 [] [] pArgs ps ft = some ft') :
    HasType Δ D ST 0 [] [] [] (applyInstFieldVal Δ pArgs ps fv) ft' := by
  rcases instOneFieldTyRel_inv hi with ⟨selfTy, fnTy, retTy, rfl, rfl, happ⟩ | ⟨retTy, hnmF, rfl, happ⟩
  · cases val_typing_inv hv hfv with
    | @cvi_meth self0 fnBody0 fn0 _ hval0 hfS0 _ hbody0 hsub0 =>
      obtain ⟨hsubSelf, hsubFn⟩ := sepSub_meth_inv hsub0
      simp only [freeFrom, Bool.and_eq_true] at hfF
      simp only [SepTy, Bool.and_eq_true] at hsepF
      have hbodyFn : HasType Δ D ST 0 [] [] [self0] fnBody0 fnTy :=
        .t_subsumption hbody0 hfF.2 hsubFn
      have hwrapped : HasType Δ D ST 0 [] [] [self0] (wrapPolyApps fnBody0 pArgs) (.arrow ps retTy) :=
        wrapPolyApps_typed pArgs hbodyFn happ
      have hmeth0 : HasType Δ D ST 0 [] [] [] (.methVal self0 (wrapPolyApps fnBody0 pArgs)) (.meth self0 (.arrow ps retTy)) :=
        .t_methVal hval0.1 hval0.2 hfS0 rfl hwrapped
      have hfArr : freeFrom 0 0 0 (.arrow ps retTy) = true :=
        freeFrom_applyPolyArgsRel hfF.2 happ
      have hsepArr : SepTy [] [] (.arrow ps retTy) = true :=
        sepTy_applyPolyArgsRel rfl hsepF.1.2 happ
      have hfTarget : freeFrom 0 0 0 (.meth selfTy (.arrow ps retTy)) = true := by
        change (freeFrom 0 0 0 selfTy && freeFrom 0 0 0 (.arrow ps retTy)) = true
        rw [hfF.1, hfArr]; rfl
      exact .t_subsumption hmeth0 hfTarget (.sep_meth rfl rfl hsubSelf (.sep_refl hsepArr))
    | cvi_recLam _ _ _ _ _ _ happR _ hs =>
      exact False.elim (recLam_resTy_not_nonFn happR hs rfl)
    | cvi_num hs | cvi_str hs | cvi_bool hs | cvi_nothing hs | cvi_lam _ _ _ hs
    | cvi_tyLam _ _ hs | cvi_keyLam _ _ _ hs | cvi_rowLam _ _ _ hs | cvi_fold _ _ _ _ hs
    | cvi_tuple _ _ hs | cvi_record _ _ _ hs | cvi_rowLit _ _ _ _ hs | cvi_tableLit _ _ _ _ _ _ _ hs
    | cvi_refVal _ _ _ _ hs | cvi_arrVal _ _ _ _ hs | cvi_adtCtor _ _ _ _ _ _ _ _ hs =>
      cases sub_to_subHead (sepSub_to_sub hs)
  · have hnmv : ∀ s b, fv ≠ .methVal s b := by
      intro s b heq; subst heq
      cases val_typing_inv hv hfv with
      | cvi_meth _ _ _ _ hs =>
        exact subHead_meth_not_noSurfaceMeth (sub_to_subHead (sepSub_to_sub hs))
          (by rwa [noSurfaceMeth_unfoldRefineSpine])
    have hdef : applyInstFieldVal Δ pArgs ps fv =
        .lam ps (.app (wrapPolyApps (rename Δ (fun i => i + ps.length) fv) pArgs)
          ((List.range ps.length).map Expr.bvar)) := by
      cases fv <;> first | rfl | exact False.elim (hnmv _ _ rfl)
    rw [hdef]
    have hfArr : freeFrom 0 0 0 (.arrow ps retTy) = true :=
      freeFrom_applyPolyArgsRel hfF happ
    have hsepArr : SepTy [] [] (.arrow ps retTy) = true :=
      sepTy_applyPolyArgsRel rfl hsepF happ
    simp only [freeFrom, Bool.and_eq_true] at hfArr
    simp only [SepTy, Bool.and_eq_true] at hsepArr
    have hren : RenValid [] ps (fun i => i + ps.length) := by
      intro i t hi; simp at hi
    have hshifted : HasType Δ D ST 0 [] [] ps (rename Δ (fun i => i + ps.length) fv) ft :=
      typing_rename hfv hren
    have hwrapped : HasType Δ D ST 0 [] [] ps
        (wrapPolyApps (rename Δ (fun i => i + ps.length) fv) pArgs) (.arrow ps retTy) :=
      wrapPolyApps_typed pArgs hshifted happ
    have hargs : HasTypeArgs Δ D ST 0 [] [] ps ((List.range ps.length).map Expr.bvar) ps :=
      range_bvars_typed ps
    have happE : HasType Δ D ST 0 [] [] ps
        (.app (wrapPolyApps (rename Δ (fun i => i + ps.length) fv) pArgs)
          ((List.range ps.length).map Expr.bvar)) retTy :=
      .t_app hwrapped hargs
    exact .t_lam hsepArr.1 hfArr.1 (by simpa using happE)

private theorem applyInstFieldTysRel_fst {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      outFts.map Prod.fst = fts.map Prod.fst
  | [], _, h => by simp [applyInstFieldTysRel] at h; subst h; rfl
  | (k, ft) :: rest, _, h => by
    simp only [applyInstFieldTysRel] at h
    cases hr : applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h; dsimp only at h
      have ih := applyInstFieldTysRel_fst hr
      cases hlk : lookupFieldInst insts k with
      | none => rw [hlk] at h; cases h; exact congrArg (k :: ·) ih
      | some pair =>
        rw [hlk] at h; rcases pair with ⟨pArgs, ps⟩; dsimp only at h
        cases hi : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' => rw [hi] at h; cases h; exact congrArg (k :: ·) ih

theorem instFields_val_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {insts : List FieldPolyInst}
    {fts outFts : List (PString × Ty)}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hdistF : distinctStrings (fts.map Prod.fst) = true)
    (happ : applyInstFieldTysRel 0 [] [] insts fts = some outFts)
    (he : HasType Δ D ST 0 [] [] [] (.record (some id) vfs) (.record fts)) :
    HasType Δ D ST 0 [] [] []
      (.record (some id) (applyInstFields Δ insts vfs))
      (.record outFts) := by
  have hfRec : freeFrom 0 0 0 (.record fts) = true := hasType_freeFrom he rfl
  have hsepRec : SepTy [] [] (.record fts) = true := hasType_sepTy he rfl rfl
  have hvf : isValFields vfs = true := forall_to_isValFields hvs
  have hvRec : isVal (.record (some id) vfs) = true := by simp [isVal, hvf]
  cases val_typing_inv hvRec he with
  | cvi_record _ hconj hfs0 hsub =>
    obtain ⟨hnw0, hdistV, _, hpick0, htop0⟩ := hconj
    let vfs' := applyInstFields Δ insts vfs
    have hvf' : isValFields vfs' = true := isValFields_applyInstFields Δ insts hvf
    have hnw' : noWrapperBVarFields vfs' = true := noWrapperBVarFields_applyInstFields Δ insts hnw0
    have hdistV' : distinctStrings (vfs'.map Prod.fst) = true := by
      dsimp only [vfs']; rw [applyInstFields_fst]; exact hdistV
    have hdistOut : distinctStrings (outFts.map Prod.fst) = true := by
      rw [applyInstFieldTysRel_fst happ]; exact hdistF
    have htop' : HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals vfs')
        (List.replicate (filterTypedRecordVals vfs').length .top) :=
      filterTypedRecordVals_applyInstFields_typed insts htop0
    have hbuild : ∀ {rem remOut : List (PString × Ty)},
        (∀ p ∈ rem, lookupField fts p.1 = some p.2) →
        applyInstFieldTysRel 0 [] [] insts rem = some remOut →
        ∃ act,
          pickRecordFields vfs' (remOut.map Prod.fst) = some act ∧
          HasTypeFields Δ D ST 0 [] [] [] act remOut := by
      intro rem
      induction rem with
      | nil =>
        intro remOut _ ha
        simp [applyInstFieldTysRel] at ha; subst ha
        exact ⟨[], rfl, .nil⟩
      | cons hd tl ih =>
        rcases hd with ⟨k, ft⟩
        intro remOut hmem ha
        have hlkFts : lookupField fts k = some ft := hmem (k, ft) List.mem_cons_self
        have hfFt : freeFrom 0 0 0 ft = true := freeFrom_of_lookupField hfRec hlkFts
        have hsepFt : SepTy [] [] ft = true := sepTy_of_lookupField hsepRec hlkFts
        obtain ⟨ft0, hlk0, hsub0⟩ := sepSub_record_inv hsub k ft hlkFts
        obtain ⟨fv, hlkv, hfv0⟩ := pickRecordFields_lookup hpick0 hfs0 hlk0
        have hfv : HasType Δ D ST 0 [] [] [] fv ft := .t_subsumption hfv0 hfFt hsub0
        have hvFv : isVal fv = true := hvs (k, fv) (lookupFieldExpr_mem hlkv)
        simp only [applyInstFieldTysRel] at ha
        cases hr : applyInstFieldTysRel 0 [] [] insts tl with
        | none => rw [hr] at ha; cases ha
        | some restOut =>
          rw [hr] at ha; dsimp only at ha
          obtain ⟨restAct, hpickR, hfsR⟩ :=
            ih (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hr
          have hlkv' := lookupFieldExpr_applyInstFields Δ insts k vfs
          rw [hlkv] at hlkv'
          cases hlkI : lookupFieldInst insts k with
          | none =>
            rw [hlkI] at ha hlkv'; cases ha
            exact ⟨(k, fv) :: restAct,
              by simp [List.map_cons, pickRecordFields, vfs', hlkv', hpickR],
              .cons hfv hfsR⟩
          | some pair =>
            rw [hlkI] at ha hlkv'; rcases pair with ⟨pArgs, ps⟩; dsimp only at ha hlkv'
            cases hi : instOneFieldTyRel 0 [] [] pArgs ps ft with
            | none => rw [hi] at ha; cases ha
            | some ft' =>
              rw [hi] at ha; cases ha
              exact ⟨(k, applyInstFieldVal Δ pArgs ps fv) :: restAct,
                by simp [List.map_cons, pickRecordFields, vfs', hlkv', hpickR],
                .cons (applyInstFieldVal_typed hvFv hfFt hsepFt hfv hi) hfsR⟩
    obtain ⟨act', hpick', hfs'⟩ :=
      hbuild (fun p hp => lookupField_of_mem_distinct hdistF hp) happ
    exact .t_record_val hvf' hnw' hdistV' hdistOut hpick' htop' hfs'

theorem sepSchemaSub_closed_of_spec
    {es1 : List (ColKey × Ty)} {ord1 : Bool} {s2 : Schema}
    (hs1 : SepSchema [] [] (.mk es1 .closed ord1) = true)
    (hs2 : SepSchema [] [] s2 = true)
    (hfree2 : freeFromSchema 0 0 0 s2 = true)
    (hord : s2.ordered = true → ord1 = true ∧ es1.map Prod.fst = s2.entries.map Prod.fst)
    (hpres : s2.tail = .closed → ∀ p ∈ es1, (lookupColKey s2.entries p.1).isSome = true)
    (hlk : ∀ k2 t2, lookupColKey s2.entries k2 = some t2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub [] [] t1 t2)
    (hsl : ∀ u2, s2.tail = .slush u2 →
      ∀ k1 t1, lookupColKey s2.entries k1 = none → lookupColKey es1 k1 = some t1 → SepSub [] [] t1 u2) :
    SepSchemaSub [] [] (.mk es1 .closed ord1) s2 := by
  rcases s2 with ⟨es2, tl2, ord2⟩
  have hpw1 : pairwiseKeyApart [] (es1.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
  have hpw2 : pairwiseKeyApart [] (es2.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
  have hkl : SepKeyLookup [] [] es1 es2 :=
    forall_to_sepKeyLookup es1 es2 (fun k2 t2 hm2 => hlk k2 t2 (lookupColKey_of_mem_pairwise rfl hpw2 hm2))
  cases tl2 with
  | rvar r => simp [freeFromSchema, freeFromRowTail] at hfree2
  | closed =>
    cases ord2 with
    | true =>
      obtain ⟨rfl, hk⟩ := hord rfl
      exact .ordered hs1 hs2 hk
        (distinct_lookup_to_sepCovList (distinctColKeys_of_pairwise rfl hpw1) (distinctColKeys_of_pairwise rfl hpw2) hk hlk)
    | false =>
      exact .unordered_closed hs1 hs2 (hpres rfl) hkl
  | slush u2 =>
    have hnot_ord : !ord2 = true := by simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.2
    have hord2_f : ord2 = false := by cases ord2 <;> simp at hnot_ord ⊢
    subst hord2_f
    exact .unordered_slush hs1 hs2 hkl
      (forall_to_sepSlushDropped_aux (hsl u2 rfl) es1 (fun _ hp => hp)) .closed

theorem sepSchemaRel_closed_spec
    {es1 : List (ColKey × Ty)} {ord1 : Bool} {s2 : Schema}
    (hrel : SepSchemaRel [] [] (.mk es1 .closed ord1) s2) :
    (s2.ordered = true → ord1 = true ∧ es1.map Prod.fst = s2.entries.map Prod.fst) ∧
    (s2.tail = .closed → ∀ p ∈ es1, (lookupColKey s2.entries p.1).isSome = true) ∧
    (∀ k2 t2, lookupColKey s2.entries k2 = some t2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ SepSub [] [] t1 t2) ∧
    (∀ u2, s2.tail = .slush u2 →
      ∀ k1 t1, lookupColKey s2.entries k1 = none → lookupColKey es1 k1 = some t1 → SepSub [] [] t1 u2) := by
  obtain ⟨hs1, hs2, hsub, hlk, hsl⟩ := hrel
  refine ⟨?_, ?_, hlk, fun u2 htl => (hsl u2 htl).1⟩
  · intro hord2
    cases hsub with
    | refl => exact ⟨hord2, rfl⟩
    | ordered hk _ => exact ⟨rfl, hk⟩
    | unordered_closed _ _ => cases hord2
    | unordered_slush _ _ _ => cases hord2
  · intro _ p hp
    cases hsub with
    | refl => exact isSome_lookupColKey_of_mem hp
    | @ordered _ es2 hk _ =>
      have hk2 : p.1 ∈ es2.map Prod.fst := hk ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨⟨k2, v2⟩, hm2, heq⟩ := List.mem_map.mp hk2
      dsimp at heq; subst heq
      exact isSome_lookupColKey_of_mem (p := (p.1, v2)) hm2
    | unordered_closed hpres _ => exact hpres p hp
    | unordered_slush _ _ _ => cases ‹Schema.tail _ = .closed›

private theorem hasTypeRows_get? {Δ : Adts} {D : Defs} {ST : StoreTy} {colTys : List Ty} :
    ∀ {rows : List (List Expr)} {i : Nat} {r : List Expr},
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      rows[i]? = some r →
      HasTypeArgs Δ D ST 0 [] [] [] r colTys
  | [], _, _, .nil, hg => by simp at hg
  | _ :: _, 0, _, .cons hr _, hg => by cases hg; exact hr
  | _ :: _, _ + 1, _, .cons _ hrs, hg => hasTypeRows_get? hrs hg

private theorem zip_typed_fields {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {cols : List PString} {r : List Expr} {colTys : List Ty},
      cols.length = colTys.length →
      HasTypeArgs Δ D ST 0 [] [] [] r colTys →
      HasTypeFields Δ D ST 0 [] [] [] (cols.zip r) (cols.zip colTys)
  | [], [], [], _, .nil => .nil
  | [], _ :: _, _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _, [], hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _ :: _, hlen, .cons h hs =>
    .cons h (zip_typed_fields (Nat.succ.inj hlen) hs)

private theorem zip_fst_eq_of_len {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: _, _ :: _, hlen => congrArg (x :: ·) (zip_fst_eq_of_len (Nat.succ.inj hlen))

private theorem zip_snd_eq_of_len {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: _, y :: _, hlen => congrArg (y :: ·) (zip_snd_eq_of_len (Nat.succ.inj hlen))

private theorem zip_fst_snd_self {α β : Type} :
    ∀ (ps : List (α × β)), (ps.map Prod.fst).zip (ps.map Prod.snd) = ps
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (zip_fst_snd_self rest)

private theorem noSurfaceMethFields_zip :
    ∀ {cols : List PString} {colTys : List Ty},
      noSurfaceMethList colTys = true → noSurfaceMethFields (cols.zip colTys) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, hnm => by
    simp [noSurfaceMethList] at hnm
    simp [noSurfaceMethFields, hnm.1, noSurfaceMethFields_zip hnm.2]

private theorem sepKeyFields_zip_lit :
    ∀ {cols : List PString} {colTys : List Ty},
      SepTyList [] [] colTys = true →
      SepKeyFields [] [] ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, hs => by
    simp [SepTyList] at hs
    simp [SepKeyFields, hs.1, sepKeyFields_zip_lit hs.2]

private theorem pairwiseKeyApart_map_lit :
    ∀ {cols : List PString},
      distinctStrings cols = true →
      pairwiseKeyApart [] (cols.map ColKey.lit) = true
  | [], _ => rfl
  | c :: cs, hd => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_map]
    refine ⟨?_, pairwiseKeyApart_map_lit hd.2⟩
    rw [List.all_eq_true]
    intro x hx
    simp only [Function.comp, KeyApart, bne_iff_ne]
    intro heq
    subst heq
    have hc := list_contains_of_mem hx
    rw [hc] at hd; cases hd.1

private theorem sepSchema_zip_lit_closed {cols : List PString} {colTys : List Ty}
    (hdist : distinctStrings cols = true)
    (hlen : cols.length = colTys.length)
    (hsepC : SepTyList [] [] colTys = true)
    (hnmC : noSurfaceMethList colTys = true)
    (ord : Bool) :
    SepSchema [] [] (.mk ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) .closed ord) = true := by
  have hfst : ((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cols.map ColKey.lit := by
    rw [List.map_map]
    have h1 : (Prod.fst ∘ fun (p : PString × Ty) => (ColKey.lit p.1, p.2)) = ColKey.lit ∘ Prod.fst := rfl
    rw [h1, ← List.map_map, zip_fst_eq_of_len hlen]
  have hnm : noSurfaceMethKeyFields ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) = true := by
    rw [noSurfaceMethKeyFields_map_lit]
    exact noSurfaceMethFields_zip hnmC
  simp only [SepSchema, SepRowTail, hfst, Bool.and_eq_true]
  exact ⟨⟨⟨⟨pairwiseKeyApart_map_lit hdist, hnm⟩, sepKeyFields_zip_lit hsepC⟩, trivial⟩, trivial⟩

private theorem colKey_lit_beq (c k : PString) : (ColKey.lit c == ColKey.lit k) = (c == k) := by
  cases hb : (c == k) with
  | true => have h := LawfulBEq.eq_of_beq hb; subst h; simp
  | false =>
    cases hb2 : (ColKey.lit c == ColKey.lit k) with
    | false => rfl
    | true => have h := LawfulBEq.eq_of_beq hb2; cases h; simp at hb

private theorem findColIdx_lookupColKey :
    ∀ {cols : List PString} {colTys : List Ty} {k : PString} {j : Nat},
      cols.length = colTys.length →
      findColIdx cols k = some j →
      ∃ ct, colTys[j]? = some ct ∧
        lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) (.lit k) = some ct
  | [], [], _, _, _, hf => by simp [findColIdx] at hf
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | c :: cs, t :: ts, k, j, hlen, hf => by
    simp only [findColIdx] at hf
    by_cases heq : (c == k) = true
    · simp [heq] at hf; subst hf
      exact ⟨t, rfl, by simp [lookupColKey, colKey_lit_beq, heq]⟩
    · simp [heq] at hf
      cases hfc : findColIdx cs k with
      | none => simp [hfc] at hf
      | some j' =>
        simp [hfc] at hf; subst hf
        obtain ⟨ct, hget, hlk⟩ := findColIdx_lookupColKey (Nat.succ.inj hlen) hfc
        exact ⟨ct, hget, by simp [lookupColKey, colKey_lit_beq, heq, hlk]⟩

private theorem getElem_lookupColKey :
    ∀ {cols : List PString} {colTys : List Ty} {j : Nat},
      distinctStrings cols = true →
      (hlen : cols.length = colTys.length) →
      (hj : j < cols.length) →
      lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) (.lit cols[j]) =
        some (colTys[j]'(hlen ▸ hj))
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | c :: _, t :: _, 0, _, _, _ => by simp [lookupColKey]
  | c :: cs, _ :: ts, j + 1, hdist, hlen, hj => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    have hmem : cs[j] ∈ cs := List.getElem_mem hj'
    have hne : (c == cs[j]) = false := by
      cases hb : (c == cs[j])
      · rfl
      · have heq := LawfulBEq.eq_of_beq hb
        rw [← heq] at hmem
        rw [list_contains_of_mem hmem] at hdist; cases hdist.1
    simp [lookupColKey, colKey_lit_beq, hne, getElem_lookupColKey hdist.2 (Nat.succ.inj hlen) hj']

private theorem lookupColKey_zip_lit_mem :
    ∀ {cols : List PString} {colTys : List Ty} {k : ColKey} {ct : Ty},
      lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) k = some ct →
      ∃ s, k = .lit s ∧ s ∈ cols ∧ ct ∈ colTys
  | [], _, _, _, hlk => by simp [lookupColKey] at hlk
  | _ :: _, [], _, _, hlk => by simp [lookupColKey] at hlk
  | c :: cs, t :: ts, k, ct, hlk => by
    simp only [List.zip_cons_cons, List.map_cons, lookupColKey] at hlk
    split at hlk
    · rename_i heq
      have hk := LawfulBEq.eq_of_beq heq
      cases hlk
      exact ⟨c, hk.symm, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨s, hk, hs, ht⟩ := lookupColKey_zip_lit_mem hlk
      exact ⟨s, hk, List.mem_cons_of_mem _ hs, List.mem_cons_of_mem _ ht⟩

private theorem mem_split_list {α : Type} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ pre post, l = pre ++ a :: post
  | [], _, hm => by cases hm
  | x :: xs, a, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact ⟨[], xs, rfl⟩
    | inr h =>
      obtain ⟨pre, post, rfl⟩ := mem_split_list h
      exact ⟨x :: pre, post, rfl⟩

private theorem distinctStrings_erase_mid :
    ∀ {pre post : List PString} {a : PString},
      distinctStrings (pre ++ a :: post) = true →
      distinctStrings (pre ++ post) = true ∧ a ∉ pre ++ post
  | [], post, a, hd => by
    simp only [List.nil_append, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    refine ⟨hd.2, fun hm => ?_⟩
    simp only [List.nil_append] at hm
    rw [list_contains_of_mem hm] at hd; cases hd.1
  | x :: pre, post, a, hd => by
    simp only [List.cons_append, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hd_sub, hna_sub⟩ := distinctStrings_erase_mid hd.2
    have hxa : x ≠ a := by
      intro heq; subst heq
      have hc : (pre ++ x :: post).contains x = true := list_contains_of_mem (by simp)
      rw [hc] at hd; cases hd.1
    have hnot_contains : (pre ++ post).contains x = false := by
      cases hc : (pre ++ post).contains x with
      | false => rfl
      | true =>
        have hm : x ∈ pre ++ post := List.mem_of_elem_eq_true hc
        have hm' : x ∈ pre ++ a :: post := by
          cases List.mem_append.mp hm with
          | inl h1 => exact List.mem_append_left _ h1
          | inr h2 => exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        rw [list_contains_of_mem hm'] at hd; cases hd.1
    refine ⟨by simp only [List.cons_append, distinctStrings, hnot_contains, hd_sub]; rfl, fun hm => ?_⟩
    cases List.mem_cons.mp hm with
    | inl heq => exact hxa heq.symm
    | inr hm' => exact hna_sub hm'

private theorem distinctStrings_subset_symm :
    ∀ {l1 l2 : List PString},
      distinctStrings l1 = true →
      distinctStrings l2 = true →
      l1.length = l2.length →
      (∀ x ∈ l1, x ∈ l2) →
      ∀ y ∈ l2, y ∈ l1
  | [], [], _, _, _, _ => fun _ hm => by cases hm
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | a :: as, l2, hd1, hd2, hlen, hsub => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd1
    obtain ⟨pre, post, rfl⟩ := mem_split_list (hsub a List.mem_cons_self)
    obtain ⟨hd2', _⟩ := distinctStrings_erase_mid hd2
    have hlen' : as.length = (pre ++ post).length := by
      simp [List.length_append] at hlen ⊢; omega
    have hsub' : ∀ x ∈ as, x ∈ pre ++ post := by
      intro x hx
      have hne : x ≠ a := by
        intro heq; subst heq
        rw [list_contains_of_mem hx] at hd1; cases hd1.1
      have hm2 := hsub x (List.mem_cons_of_mem _ hx)
      cases List.mem_append.mp hm2 with
      | inl hpre => exact List.mem_append_left _ hpre
      | inr hcons =>
        cases List.mem_cons.mp hcons with
        | inl heq => exact False.elim (hne heq)
        | inr hpost => exact List.mem_append_right _ hpost
    have ih := distinctStrings_subset_symm hd1.2 hd2' hlen' hsub'
    intro y hy
    cases List.mem_append.mp hy with
    | inl hpre => exact List.mem_cons_of_mem _ (ih y (List.mem_append_left _ hpre))
    | inr hcons =>
      cases List.mem_cons.mp hcons with
      | inl heq => subst heq; exact List.mem_cons_self
      | inr hpost => exact List.mem_cons_of_mem _ (ih y (List.mem_append_right _ hpost))

private def projectTys (colTys : List Ty) : List Nat → Option (List Ty)
  | [] => some []
  | j :: js =>
    match colTys[j]?, projectTys colTys js with
    | some ct, some cts => some (ct :: cts)
    | _, _ => none

private theorem projectRow_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {row : List Expr} {colTys : List Ty}
    (hrow : HasTypeArgs Δ D ST 0 [] [] [] row colTys) :
    ∀ {idxs : List Nat} {outRow : List Expr} {outTys : List Ty},
      projectRow row idxs = some outRow →
      projectTys colTys idxs = some outTys →
      HasTypeArgs Δ D ST 0 [] [] [] outRow outTys
  | [], _, _, hr, ht => by
    simp [projectRow] at hr; simp [projectTys] at ht
    subst hr; subst ht; exact .nil
  | j :: js, _, _, hr, ht => by
    simp only [projectRow] at hr
    simp only [projectTys] at ht
    cases hrj : row[j]? with
    | none => simp [hrj] at hr
    | some cell =>
      cases htj : colTys[j]? with
      | none => simp [htj] at ht
      | some ct =>
        cases hrr : projectRow row js with
        | none => simp [hrj, hrr] at hr
        | some restR =>
          cases htr : projectTys colTys js with
          | none => simp [htj, htr] at ht
          | some restT =>
            simp [hrj, hrr] at hr; simp [htj, htr] at ht
            subst hr; subst ht
            exact .cons (hasTypeArgs_get? hrow hrj htj) (projectRow_typed hrow hrr htr)

private theorem projectRows_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {colTys outTys : List Ty} {idxs : List Nat}
    (ht : projectTys colTys idxs = some outTys) :
    ∀ {rows outRows : List (List Expr)},
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      projectRows rows idxs = some outRows →
      HasTypeRows Δ D ST 0 [] [] [] outRows outTys
  | [], _, .nil, hp => by simp [projectRows] at hp; subst hp; exact .nil
  | r :: rs, _, .cons hr hrs, hp => by
    simp only [projectRows] at hp
    cases hpr : projectRow r idxs with
    | none => simp [hpr] at hp
    | some r' =>
      cases hprs : projectRows rs idxs with
      | none => simp [hpr, hprs] at hp
      | some rs' =>
        simp [hpr, hprs] at hp; subst hp
        exact .cons (projectRow_typed hr hpr ht) (projectRows_typed ht hrs hprs)

private theorem evalTableColIdxs_projectTys
    {cols : List PString} {colTys : List Ty}
    (hlen : cols.length = colTys.length)
    (hsepC : SepTyList [] [] colTys = true)
    (hfC : freeFromList 0 0 0 colTys = true)
    (hnmC : noSurfaceMethList colTys = true) :
    ∀ {targetCols : List PString} {idxs : List Nat},
      evalTableColIdxs cols targetCols = some idxs →
      ∃ outTys,
        projectTys colTys idxs = some outTys ∧
        targetCols.length = outTys.length ∧
        SepTyList [] [] outTys = true ∧
        freeFromList 0 0 0 outTys = true ∧
        noSurfaceMethList outTys = true ∧
        (∀ x ∈ targetCols, x ∈ cols) ∧
        (∀ t ∈ outTys, t ∈ colTys) ∧
        (∀ c ct, distinctStrings targetCols = true →
          lookupColKey ((targetCols.zip outTys).map (fun (x, y) => (.lit x, y))) (.lit c) = some ct →
          lookupColKey ((cols.zip colTys).map (fun (x, y) => (.lit x, y))) (.lit c) = some ct)
  | [], _, hev => by
    simp [evalTableColIdxs] at hev; subst hev
    exact ⟨[], rfl, rfl, rfl, rfl, rfl, (fun _ hm => by cases hm), (fun _ hm => by cases hm),
      (fun _ _ _ hlk => by simp [lookupColKey] at hlk)⟩
  | tc :: tcs, _, hev => by
    simp only [evalTableColIdxs] at hev
    cases hfc : findColIdx cols tc with
    | none => simp [hfc] at hev
    | some j =>
      cases hrest : evalTableColIdxs cols tcs with
      | none => simp [hfc, hrest] at hev
      | some js =>
        simp [hfc, hrest] at hev; subst hev
        obtain ⟨ct0, hget0, hlk0⟩ := findColIdx_lookupColKey hlen hfc
        obtain ⟨s0, hkeq0, htc_mem, hct0_mem⟩ := lookupColKey_zip_lit_mem hlk0
        cases hkeq0
        obtain ⟨restTys, hprojRest, hlenRest, hsepRest, hfRest, hnmRest, hmemCols, hmemTys, hlkRest⟩ :=
          evalTableColIdxs_projectTys hlen hsepC hfC hnmC hrest
        refine ⟨ct0 :: restTys, by simp [projectTys, hget0, hprojRest], congrArg (· + 1) hlenRest,
          by simp [SepTyList, sepTy_of_getElem hsepC hget0, hsepRest],
          by simp [freeFromList, freeFrom_of_getElem hfC hget0, hfRest],
          by simp [noSurfaceMethList, noSurfaceMeth_of_getElem hnmC hget0, hnmRest],
          (fun x hx => by cases List.mem_cons.mp hx with | inl h => subst h; exact htc_mem | inr h => exact hmemCols x h),
          (fun t ht => by cases List.mem_cons.mp ht with | inl h => subst h; exact hct0_mem | inr h => exact hmemTys t h),
          ?_⟩
        intro c ct hdT hlkT
        simp only [distinctStrings, Bool.and_eq_true] at hdT
        simp only [List.zip_cons_cons, List.map_cons, lookupColKey] at hlkT
        by_cases heq : (ColKey.lit tc == ColKey.lit c) = true
        · simp [heq] at hlkT
          have hc_eq : tc = c := by have h := LawfulBEq.eq_of_beq heq; cases h; rfl
          subst hc_eq; subst hlkT
          exact hlk0
        · simp [heq] at hlkT
          exact hlkRest c ct hdT.2 hlkT

private theorem zipWith_union_props :
    ∀ {ts1 ts2 : List Ty},
      ts1.length = ts2.length →
      SepTyList [] [] ts1 = true →
      SepTyList [] [] ts2 = true →
      freeFromList 0 0 0 ts1 = true →
      freeFromList 0 0 0 ts2 = true →
      noSurfaceMethList ts1 = true →
      noSurfaceMethList ts2 = true →
      (List.zipWith Ty.union ts1 ts2).length = ts1.length ∧
      SepTyList [] [] (List.zipWith Ty.union ts1 ts2) = true ∧
      freeFromList 0 0 0 (List.zipWith Ty.union ts1 ts2) = true ∧
      noSurfaceMethList (List.zipWith Ty.union ts1 ts2) = true ∧
      SepCovList [] [] ts1 (List.zipWith Ty.union ts1 ts2) ∧
      SepCovList [] [] ts2 (List.zipWith Ty.union ts1 ts2)
  | [], [], _, _, _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl, .nil, .nil⟩
  | t1 :: r1, t2 :: r2, hlen, hs1, hs2, hf1, hf2, hn1, hn2 => by
    simp [SepTyList] at hs1 hs2
    simp [freeFromList] at hf1 hf2
    simp [noSurfaceMethList] at hn1 hn2
    obtain ⟨hl, hs, hf, hn, hc1, hc2⟩ :=
      zipWith_union_props (Nat.succ.inj hlen) hs1.2 hs2.2 hf1.2 hf2.2 hn1.2 hn2.2
    exact ⟨congrArg (· + 1) hl,
      by simp [SepTyList, SepTy, hs1.1, hs2.1, hs],
      by simp [freeFromList, freeFrom, hf1.1, hf2.1, hf],
      by simp [noSurfaceMethList, noSurfaceMeth, hn1.1, hn2.1, hn],
      .cons (.sep_union_l hs2.1 (.sep_refl hs1.1)) hc1,
      .cons (.sep_union_r hs1.1 (.sep_refl hs2.1)) hc2⟩

private theorem lookupColKey_zip_union :
    ∀ {cols : List PString} {ts1 ts2 : List Ty} {k : ColKey},
      cols.length = ts1.length →
      cols.length = ts2.length →
      lookupColKey ((cols.zip (List.zipWith Ty.union ts1 ts2)).map (fun (c, t) => (.lit c, t))) k =
        match lookupColKey ((cols.zip ts1).map (fun (c, t) => (.lit c, t))) k,
              lookupColKey ((cols.zip ts2).map (fun (c, t) => (.lit c, t))) k with
        | some u1, some u2 => some (.union u1 u2)
        | _, _ => none
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl1, _ => by simp at hl1
  | _ :: _, [], _, _, hl1, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, hl2 => by simp at hl2
  | c :: cs, t1 :: r1, t2 :: r2, k, hl1, hl2 => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, lookupColKey]
    by_cases heq : (ColKey.lit c == k) = true
    · simp [heq]
    · simp [heq, lookupColKey_zip_union (Nat.succ.inj hl1) (Nat.succ.inj hl2)]

private theorem tableLit_union_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {alloc : Nat} {cols : List PString} {hintTys colTys1 colTys2 : List Ty}
    {rows1 rows2 : List (List Expr)} {s : Schema}
    (hdist : distinctStrings cols = true)
    (hlen1 : cols.length = colTys1.length)
    (hlen2 : cols.length = colTys2.length)
    (hsep1 : SepTyList [] [] colTys1 = true)
    (hsep2 : SepTyList [] [] colTys2 = true)
    (hf1 : freeFromList 0 0 0 colTys1 = true)
    (hf2 : freeFromList 0 0 0 colTys2 = true)
    (hnm1 : noSurfaceMethList colTys1 = true)
    (hnm2 : noSurfaceMethList colTys2 = true)
    (hr1 : HasTypeRows Δ D ST 0 [] [] [] rows1 colTys1)
    (hr2 : HasTypeRows Δ D ST 0 [] [] [] rows2 colTys2)
    (hsepS : SepSchema [] [] s = true)
    (hfS : freeFromSchema 0 0 0 s = true)
    (hrel1 : SepSchemaRel [] [] (.mk ((cols.zip colTys1).map (fun (c, t) => (.lit c, t))) .closed true) s)
    (hrel2 : SepSchemaRel [] [] (.mk ((cols.zip colTys2).map (fun (c, t) => (.lit c, t))) .closed false) (s.withOrdered false)) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols hintTys (rows1 ++ rows2)) (.table s) := by
  obtain ⟨hlU, hsU, hfU, hnU, hcov1, hcov2⟩ :=
    zipWith_union_props (hlen1.symm.trans hlen2) hsep1 hsep2 hf1 hf2 hnm1 hnm2
  have hlenU : cols.length = (List.zipWith Ty.union colTys1 colTys2).length := hlen1.trans hlU.symm
  have hrowsU : HasTypeRows Δ D ST 0 [] [] [] (rows1 ++ rows2) (List.zipWith Ty.union colTys1 colTys2) :=
    hasTypeRows_append (hasTypeRows_cov hfU hcov1 hr1) (hasTypeRows_cov hfU hcov2 hr2)
  have htRaw : HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols hintTys (rows1 ++ rows2))
      (.table (.mk ((cols.zip (List.zipWith Ty.union colTys1 colTys2)).map (fun (c, t) => (.lit c, t))) .closed true)) :=
    .t_tableLit (hintTys := hintTys) hdist hlenU hsU hfU hnU hrowsU
  obtain ⟨hord1, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec hrel1
  obtain ⟨_, _, hlk2, hsl2⟩ := sepSchemaRel_closed_spec hrel2
  have hfst_eq : ((cols.zip (List.zipWith Ty.union colTys1 colTys2)).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst =
      ((cols.zip colTys1).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst := by
    have hf : ∀ {ys : List Ty}, cols.length = ys.length →
        ((cols.zip ys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cols.map ColKey.lit := by
      intro ys hy
      rw [List.map_map]
      have hfn : (Prod.fst ∘ fun (p : PString × Ty) => (ColKey.lit p.1, p.2)) = ColKey.lit ∘ Prod.fst := rfl
      rw [hfn, ← List.map_map, zip_fst_eq_of_len hy]
    rw [hf hlenU, hf hlen1]
  have hsOut := sepSchema_zip_lit_closed hdist hlenU hsU hnU true
  have hsubSch : SepSchemaSub [] []
      (.mk ((cols.zip (List.zipWith Ty.union colTys1 colTys2)).map (fun (c, t) => (.lit c, t))) .closed true) s := by
    refine sepSchemaSub_closed_of_spec hsOut hsepS hfS ?_ ?_ ?_ ?_
    · intro hordS
      exact ⟨rfl, hfst_eq.trans (hord1 hordS).2⟩
    · intro htl p hp
      have hp1_fst : p.1 ∈ ((cols.zip colTys1).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst :=
        hfst_eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨q1, hq1, hkeq⟩ := List.mem_map.mp hp1_fst
      rw [← hkeq]
      exact hpres1 htl q1 hq1
    · intro k2 t2 hlkS
      have hlkS' : lookupColKey (s.withOrdered false).entries k2 = some t2 := by cases s; exact hlkS
      obtain ⟨u1, hu1, hs_u1⟩ := hlk1 k2 t2 hlkS
      obtain ⟨u2, hu2, hs_u2⟩ := hlk2 k2 t2 hlkS'
      refine ⟨.union u1 u2, ?_, .sep_union_elim hs_u1 hs_u2⟩
      rw [lookupColKey_zip_union hlen1 hlen2, hu1, hu2]
    · intro u2 htlS k1 t1 hnoneS hlkU
      rw [lookupColKey_zip_union hlen1 hlen2] at hlkU
      cases hu1 : lookupColKey ((cols.zip colTys1).map (fun (c, t) => (.lit c, t))) k1 with
      | none => simp [hu1] at hlkU
      | some a1 =>
        cases hu2 : lookupColKey ((cols.zip colTys2).map (fun (c, t) => (.lit c, t))) k1 with
        | none => simp [hu1, hu2] at hlkU
        | some a2 =>
          simp [hu1, hu2] at hlkU; subst hlkU
          have htlS' : (s.withOrdered false).tail = .slush u2 := by cases s; exact htlS
          have hnoneS' : lookupColKey (s.withOrdered false).entries k1 = none := by cases s; exact hnoneS
          exact .sep_union_elim (hsl1 u2 htlS k1 a1 hnoneS hu1) (hsl2 u2 htlS' k1 a2 hnoneS' hu2)
  exact .t_subsumption htRaw hfS (.sep_table hsubSch)

private theorem noSurfaceMethList_append :
    ∀ {ts1 ts2 : List Ty},
      noSurfaceMethList ts1 = true → noSurfaceMethList ts2 = true → noSurfaceMethList (ts1 ++ ts2) = true
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => by
    simp [noSurfaceMethList] at h1 ⊢
    exact ⟨h1.1, noSurfaceMethList_append h1.2 h2⟩

private theorem mem_zip_of_mem_snd {α β : Type} :
    ∀ {xs : List α} {ys : List β} {y : β},
      xs.length = ys.length → y ∈ ys → ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hm => by cases hm
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hm => by cases hm
  | x :: _, _ :: _, _, hlen, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact ⟨x, List.mem_cons_self⟩
    | inr h =>
      obtain ⟨x', hx'⟩ := mem_zip_of_mem_snd (Nat.succ.inj hlen) h
      exact ⟨x', List.mem_cons_of_mem _ hx'⟩

private theorem dropIdxList_subset {α : Type} :
    ∀ (j : Nat) {xs : List α} {x : α}, x ∈ dropIdxList j xs → x ∈ xs
  | 0, [], _, hx => by cases hx
  | _ + 1, [], _, hx => by cases hx
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | j + 1, _ :: _, _, hx => by
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact List.mem_cons_self
    | inr h => exact List.mem_cons_of_mem _ (dropIdxList_subset j h)

private theorem hasTypeFields_freeFrom0 {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST 0 [] [] [] fs fts →
      freeFromFields 0 0 0 fts = true
  | [], [], .nil => rfl
  | (_, _) :: _, (_, t) :: _, .cons h hs => by
    have ht : freeFrom 0 0 0 t = true := hasType_freeFrom h rfl
    simp [freeFromFields, ht, hasTypeFields_freeFrom0 hs]

private theorem rowLit_val_inv {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {T : Ty}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (ht : HasType Δ D ST 0 [] [] [] (.rowLit (some id) vfs) T) :
    ∃ fts0,
      distinctStrings (vfs.map Prod.fst) = true ∧
      noSurfaceMethFields fts0 = true ∧
      HasTypeFields Δ D ST 0 [] [] [] vfs fts0 ∧
      SepSub [] [] (.row (.mk (fts0.map (fun (k, t) => (.lit k, t))) .closed false)) (unfoldRefineSpine T) := by
  have hv : isVal (.rowLit (some id) vfs) = true := by simp [isVal, forall_to_isValFields hvs]
  cases val_typing_inv hv ht with
  | cvi_rowLit _ hdist hnm hfs hsub => exact ⟨_, hdist, hnm, hfs, hsub⟩

private theorem tableLit_val_inv {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)} {T : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (ht : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) T) :
    ∃ colTys,
      distinctStrings cols = true ∧
      cols.length = colTys.length ∧
      SepTyList [] [] colTys = true ∧
      freeFromList 0 0 0 colTys = true ∧
      noSurfaceMethList colTys = true ∧
      HasTypeRows Δ D ST 0 [] [] [] rows colTys ∧
      SepSub [] [] (.table (.mk ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) .closed true)) (unfoldRefineSpine T) := by
  have hv : isVal (.tableLit (some id) cols hintTys rows) = true := by simp [isVal, forall_to_isValRows hrowsV]
  cases val_typing_inv hv ht with
  | cvi_tableLit _ hdist hlen hsC hfC hnC hrows hsub =>
    exact ⟨_, hdist, hlen, hsC, hfC, hnC, hrows, hsub⟩

theorem rowLit1_alloc_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {alloc : Nat} {s : PString} {v : Expr} {k : ColKey} {valTy : Ty}
    (hnm : noSurfaceMeth valTy = true)
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str s)) (.singStr k))
    (hval : HasType Δ D ST 0 [] [] [] v valTy) :
    HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) [(s, v)]) (.row (.mk [(k, valTy)] .closed false)) := by
  obtain ⟨s', hkeq, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hkeq
  exact .t_rowLit rfl (by simp [noSurfaceMethFields, hnm]) (.cons hval .nil)

theorem rowLit1_alloc_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {alloc : Nat} {s : PString} {v : Expr} {valTy : Ty}
    (hnm : noSurfaceMeth valTy = true)
    (hval : HasType Δ D ST 0 [] [] [] v valTy) :
    HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) [(s, v)]) (.row (.mk [] (.slush valTy) false)) := by
  have hsepV : SepTy [] [] valTy = true := hasType_sepTy hval rfl rfl
  have hfV : freeFrom 0 0 0 valTy = true := hasType_freeFrom hval rfl
  have ht0 : HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) [(s, v)])
      (.row (.mk [(.lit s, valTy)] .closed false)) :=
    .t_rowLit rfl (by simp [noSurfaceMethFields, hnm]) (.cons hval .nil)
  have hs0 : SepSchema [] [] (.mk [(.lit s, valTy)] .closed false) = true := hasType_sepTy ht0 rfl rfl
  have hs1 : SepSchema [] [] (.mk [] (.slush valTy) false) = true := by
    simp [SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hsepV, hnm]
  have hsch := sepSchemaSub_to_empty_slush (s := .mk [(.lit s, valTy)] .closed false) hs0 hsepV hnm
    (fun t ht => by simp [Schema.entries] at ht; subst ht; exact .sep_refl hsepV) .closed
  exact .t_subsumption ht0 (by simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hfV])
    (.sep_row hs0 hs1 hsch)

theorem rowGet_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {k : PString} {fv : Expr}
    {s : Schema} {ck : ColKey} {t : Ty}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hlkv : lookupFieldExpr vfs k = some fv)
    (hsepS : SepSchema [] [] s = true)
    (hlkS : lookupColKey s.entries ck = some t)
    (hrow : HasType Δ D ST 0 [] [] [] (.rowLit (some id) vfs) (.row s))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck)) :
    HasType Δ D ST 0 [] [] [] fv t := by
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  have hfRow : freeFrom 0 0 0 (.row s) = true := hasType_freeFrom hrow rfl
  have hfT : freeFrom 0 0 0 t = true := by
    rcases s with ⟨es, tl, ord⟩
    exact freeFrom_of_lookupColKey (by simp [freeFrom, freeFromSchema] at hfRow; exact hfRow.1) hlkS
  obtain ⟨fts0, _, _, hfs0, hsub⟩ := rowLit_val_inv hvs hrow
  have hrel := sepSub_row_inv hsub
  have hlkS' : lookupColKey (s.withOrdered false).entries (.lit k) = some t := by cases s; exact hlkS
  obtain ⟨t0, hlk0, hsub0⟩ := hrel.2.2.2.1 (.lit k) t hlkS'
  simp only [Schema.withOrdered, Schema.entries, lookupColKey_map_lit] at hlk0
  obtain ⟨fv0, hlkv0, hft0⟩ := hasTypeFields_lookup hfs0 hlk0
  rw [hlkv] at hlkv0; cases hlkv0
  exact .t_subsumption hft0 hfT hsub0

theorem rowGet_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {k : PString} {fv : Expr} {u : Ty}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hlkv : lookupFieldExpr vfs k = some fv)
    (hrow : HasType Δ D ST 0 [] [] [] (.rowLit (some id) vfs) (.row (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] fv u := by
  have hfRow : freeFrom 0 0 0 (.row (.mk [] (.slush u) false)) = true := hasType_freeFrom hrow rfl
  have hfU : freeFrom 0 0 0 u = true := by simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using hfRow
  obtain ⟨fts0, _, _, hfs0, hsub⟩ := rowLit_val_inv hvs hrow
  have hrel := sepSub_row_inv hsub
  obtain ⟨ft0, hlk0, hft0⟩ := hasTypeFields_lookup_rev hfs0 hlkv
  have hlk0_ck : lookupColKey ((Schema.mk (fts0.map (fun (k, t) => (.lit k, t))) .closed false).withOrdered false).entries (.lit k) = some ft0 := by
    simp [Schema.withOrdered, Schema.entries, lookupColKey_map_lit, hlk0]
  have hsl := (hrel.2.2.2.2 u rfl).1 (.lit k) ft0 rfl hlk0_ck
  exact .t_subsumption hft0 hfU hsl

private theorem lookupColKey_none_of_keyApartFromClosed {es : List (ColKey × Ty)} {k : ColKey}
    (hap : KeyApartFromSchema [] [] k (.mk es .closed false) = true) :
    lookupColKey es k = none := by
  simp only [KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true] at hap
  apply lookupColKey_none_of_apart (ΓK := []) rfl
  intro x hx
  obtain ⟨⟨k0, t0⟩, hp, rfl⟩ := List.mem_map.mp hx
  rw [keyApart_symm]
  exact hap.1 (k0, t0) hp

theorem rowGet_slush_apart_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {vfs : List (PString × Expr)} {k : PString} {fv : Expr}
    {es : List (ColKey × Ty)} {u : Ty} {ord : Bool} {ck : ColKey}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hlkv : lookupFieldExpr vfs k = some fv)
    (hap : KeyApartFromSchema [] [] ck (.mk es .closed false) = true)
    (hrow : HasType Δ D ST 0 [] [] [] (.rowLit (some id) vfs) (.row (.mk es (.slush u) ord)))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck)) :
    HasType Δ D ST 0 [] [] [] fv u := by
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  have hfRow : freeFrom 0 0 0 (.row (.mk es (.slush u) ord)) = true := hasType_freeFrom hrow rfl
  have hfU : freeFrom 0 0 0 u = true := by
    simp [freeFrom, freeFromSchema, freeFromRowTail] at hfRow; exact hfRow.2
  obtain ⟨fts0, _, _, hfs0, hsub⟩ := rowLit_val_inv hvs hrow
  have hrel := sepSub_row_inv hsub
  obtain ⟨ft0, hlk0, hft0⟩ := hasTypeFields_lookup_rev hfs0 hlkv
  have hlk0_ck : lookupColKey ((Schema.mk (fts0.map (fun (k, t) => (.lit k, t))) .closed false).withOrdered false).entries (.lit k) = some ft0 := by
    simp [Schema.withOrdered, Schema.entries, lookupColKey_map_lit, hlk0]
  have hsl := (hrel.2.2.2.2 u rfl).1 (.lit k) ft0 (lookupColKey_none_of_keyApartFromClosed hap) hlk0_ck
  exact .t_subsumption hft0 hfU hsl

theorem tableEmpty1_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {alloc : Nat} {s : PString} {k : ColKey} {valTy : Ty}
    (hsepV : SepTy [] [] valTy = true)
    (hfV : freeFrom 0 0 0 valTy = true)
    (hnmV : noSurfaceMeth valTy = true)
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str s)) (.singStr k)) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) [s] [valTy] []) (.table (.mk [(k, valTy)] .closed true)) := by
  obtain ⟨s', hkeq, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hkeq
  exact .t_tableLit (colTys := [valTy]) rfl rfl (by simp [SepTyList, hsepV]) (by simp [freeFromList, hfV])
    (by simp [noSurfaceMethList, hnmV]) .nil

theorem tableEmpty1_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {alloc : Nat} {s : PString} {valTy : Ty}
    (hsepV : SepTy [] [] valTy = true)
    (hfV : freeFrom 0 0 0 valTy = true)
    (hnmV : noSurfaceMeth valTy = true) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) [s] [valTy] []) (.table (.mk [] (.slush valTy) false)) := by
  have ht0 : HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) [s] [valTy] [])
      (.table (.mk [(.lit s, valTy)] .closed true)) :=
    .t_tableLit (colTys := [valTy]) rfl rfl (by simp [SepTyList, hsepV]) (by simp [freeFromList, hfV])
      (by simp [noSurfaceMethList, hnmV]) .nil
  have hs0 : SepSchema [] [] (.mk [(.lit s, valTy)] .closed true) = true := hasType_sepTy ht0 rfl rfl
  have hsch := sepSchemaSub_to_empty_slush (s := .mk [(.lit s, valTy)] .closed true) hs0 hsepV hnmV
    (fun t ht => by simp [Schema.entries] at ht; subst ht; exact .sep_refl hsepV) .closed
  exact .t_subsumption ht0 (by simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hfV])
    (.sep_table hsch)

private theorem fields_snd_props :
    ∀ {fts : List (PString × Ty)},
      SepTyFields [] [] fts = true →
      freeFromFields 0 0 0 fts = true →
      noSurfaceMethFields fts = true →
      SepTyList [] [] (fts.map Prod.snd) = true ∧
      freeFromList 0 0 0 (fts.map Prod.snd) = true ∧
      noSurfaceMethList (fts.map Prod.snd) = true
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | (_, _) :: _, hs, hf, hn => by
    simp [SepTyFields] at hs; simp [freeFromFields] at hf; simp [noSurfaceMethFields] at hn
    obtain ⟨s2, f2, n2⟩ := fields_snd_props hs.2 hf.2 hn.2
    exact ⟨by simp [SepTyList, hs.1, s2], by simp [freeFromList, hf.1, f2], by simp [noSurfaceMethList, hn.1, n2]⟩

theorem tableEmptyFromRow_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {vfs : List (PString × Expr)} {hintTys : List Ty} {s : Schema}
    (hvs : ∀ p ∈ vfs, isVal p.2 = true)
    (hrow : HasType Δ D ST 0 [] [] [] (.rowLit (some id) vfs) (.row s)) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) (vfs.map Prod.fst) hintTys [])
      (.table (s.withOrdered false)) := by
  have hsepS : SepSchema [] [] (s.withOrdered false) = true := sepSchema_withOrdered (hasType_sepTy hrow rfl rfl)
  have hfRow : freeFromSchema 0 0 0 s = true := hasType_freeFrom hrow rfl
  have hfOut : freeFromSchema 0 0 0 (s.withOrdered false) = true := by cases s; exact hfRow
  obtain ⟨fts0, hdistV, hnm0, hfs0, hsub⟩ := rowLit_val_inv hvs hrow
  have hfst := hasTypeFields_fst_eq hfs0
  have hsep0 := hasTypeFields_sepTy hfs0 rfl rfl
  have hf0 := hasTypeFields_freeFrom0 hfs0
  obtain ⟨hsC, hfC, hnC⟩ := fields_snd_props hsep0 hf0 hnm0
  have hlenC : (vfs.map Prod.fst).length = (fts0.map Prod.snd).length := by
    rw [hfst, List.length_map, List.length_map]
  have hzipEq : (vfs.map Prod.fst).zip (fts0.map Prod.snd) = fts0 := by
    rw [hfst]; exact zip_fst_snd_self fts0
  have ht0 : HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) (vfs.map Prod.fst) hintTys [])
      (.table (.mk (fts0.map (fun (k, t) => (.lit k, t))) .closed true)) := by
    have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
      (alloc := some alloc) (cols := vfs.map Prod.fst) (hintTys := hintTys)
      (rows := []) (colTys := fts0.map Prod.snd) hdistV hlenC hsC hfC hnC .nil
    rwa [hzipEq] at ht
  have hrel := sepSub_row_inv hsub
  simp only [Schema.withOrdered] at hrel
  obtain ⟨_, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec hrel
  have hsTrue : SepSchema [] [] (.mk (fts0.map (fun (k, t) => (.lit k, t))) .closed true) = true :=
    hasType_sepTy ht0 rfl rfl
  have hsch := sepSchemaSub_closed_of_spec hsTrue hsepS hfOut
    (fun hord => by cases s; simp [Schema.withOrdered, Schema.ordered] at hord)
    hpres1 hlk1 hsl1
  exact .t_subsumption ht0 hfOut (.sep_table hsch)

theorem tableEmpty_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)} {s : Schema}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s)) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols hintTys []) (.table s) := by
  have hfS : freeFrom 0 0 0 (.table s) = true := hasType_freeFrom htbl rfl
  obtain ⟨colTys, hdist, hlen, hsepC, hfC, hnmC, _, hsub⟩ := tableLit_val_inv hrowsV htbl
  exact .t_subsumption (.t_tableLit (hintTys := hintTys) (colTys := colTys) hdist hlen hsepC hfC hnmC .nil) hfS hsub

theorem tableRowN_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {nv : NumVal} {outFs : List (PString × Expr)} {s : Schema}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableRowN cols rows nv = .ok outFs)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s)) :
    HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) outFs) (.row (s.withOrdered false)) := by
  have hsepS : SepSchema [] [] (s.withOrdered false) = true := sepSchema_withOrdered (hasType_sepTy htbl rfl rfl)
  have hfTbl : freeFromSchema 0 0 0 s = true := hasType_freeFrom htbl rfl
  have hfOut : freeFromSchema 0 0 0 (s.withOrdered false) = true := by cases s; exact hfTbl
  unfold evalTableRowN at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => simp [hci] at hev
  | ok i =>
    simp only [hci] at hev
    cases hri : rows[i]? with
    | none => simp [hri] at hev
    | some r =>
      simp [hri] at hev; subst hev
      obtain ⟨colTys, hdist, hlen, hsepC, _, hnmC, hrows, hsub⟩ := tableLit_val_inv hrowsV htbl
      have hrTyped := hasTypeRows_get? hrows hri
      have hlenR : cols.length = r.length := hlen.trans (hasTypeArgs_length hrTyped).symm
      have hdistOut : distinctStrings ((cols.zip r).map Prod.fst) = true := by
        rw [zip_fst_eq_of_len hlenR]; exact hdist
      have hfsTyped := zip_typed_fields hlen hrTyped
      have htRow0 : HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) (cols.zip r))
          (.row (.mk ((cols.zip colTys).map (fun (k, t) => (.lit k, t))) .closed false)) :=
        .t_rowLit hdistOut (noSurfaceMethFields_zip hnmC) hfsTyped
      have hrel := sepSub_table_inv hsub
      obtain ⟨_, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec hrel
      have hs0 := sepSchema_zip_lit_closed hdist hlen hsepC hnmC false
      have hsch := sepSchemaSub_closed_of_spec hs0 hsepS hfOut
        (fun hord => by cases s; simp [Schema.withOrdered, Schema.ordered] at hord)
        (fun htl p hp => by cases s; exact hpres1 htl p hp)
        (fun k2 t2 hlk2 => by cases s; exact hlk1 k2 t2 hlk2)
        (fun u2 htl2 k1 t1 hn2 hl1 => by cases s; exact hsl1 u2 htl2 k1 t1 hn2 hl1)
      exact .t_subsumption htRow0 hfOut (.sep_row hs0 hsepS (by cases s; exact hsch))

theorem tableCell_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {nv : NumVal} {k : PString} {cell : Expr} {s : Schema} {ck : ColKey} {t : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableCell cols rows nv k = .ok cell)
    (hlkS : lookupColKey s.entries ck = some t)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck)) :
    HasType Δ D ST 0 [] [] [] cell t := by
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  have hfTbl : freeFrom 0 0 0 (.table s) = true := hasType_freeFrom htbl rfl
  have hfT : freeFrom 0 0 0 t = true := by
    rcases s with ⟨es, tl, ord⟩
    exact freeFrom_of_lookupColKey (by simp [freeFrom, freeFromSchema] at hfTbl; exact hfTbl.1) hlkS
  unfold evalTableCell at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => simp [hci] at hev
  | ok i =>
    simp only [hci] at hev
    cases hfc : findColIdx cols k with
    | none => cases hri : rows[i]? <;> simp [hri, hfc] at hev
    | some j =>
      cases hri : rows[i]? with
      | none => simp [hri, hfc] at hev
      | some r =>
        simp only [hri, hfc] at hev
        cases hrj : r[j]? with
        | none => simp [hrj] at hev
        | some cval =>
          simp [hrj] at hev; subst hev
          obtain ⟨colTys, _, hlen, _, _, _, hrows, hsub⟩ := tableLit_val_inv hrowsV htbl
          obtain ⟨ct0, hget0, hlk0⟩ := findColIdx_lookupColKey hlen hfc
          have hcell0 := hasTypeArgs_get? (hasTypeRows_get? hrows hri) hrj hget0
          obtain ⟨_, _, hlk1, _⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub)
          obtain ⟨t1, hlk1_k, hsub1⟩ := hlk1 (.lit k) t hlkS
          rw [hlk0] at hlk1_k; cases hlk1_k
          exact .t_subsumption hcell0 hfT hsub1

theorem tableCell_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {nv : NumVal} {k : PString} {cell : Expr} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableCell cols rows nv k = .ok cell)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] cell u := by
  have hfTbl : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  have hfU : freeFrom 0 0 0 u = true := by simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using hfTbl
  unfold evalTableCell at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => simp [hci] at hev
  | ok i =>
    simp only [hci] at hev
    cases hfc : findColIdx cols k with
    | none => cases hri : rows[i]? <;> simp [hri, hfc] at hev
    | some j =>
      cases hri : rows[i]? with
      | none => simp [hri, hfc] at hev
      | some r =>
        simp only [hri, hfc] at hev
        cases hrj : r[j]? with
        | none => simp [hrj] at hev
        | some cval =>
          simp [hrj] at hev; subst hev
          obtain ⟨colTys, _, hlen, _, _, _, hrows, hsub⟩ := tableLit_val_inv hrowsV htbl
          obtain ⟨ct0, hget0, hlk0⟩ := findColIdx_lookupColKey hlen hfc
          have hcell0 := hasTypeArgs_get? (hasTypeRows_get? hrows hri) hrj hget0
          obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub)
          have hsl := hsl1 u rfl (.lit k) ct0 rfl hlk0
          exact .t_subsumption hcell0 hfU hsl

theorem tableCell_slush_apart_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {nv : NumVal} {k : PString} {cell : Expr}
    {es : List (ColKey × Ty)} {u : Ty} {ord : Bool} {ck : ColKey}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableCell cols rows nv k = .ok cell)
    (hap : KeyApartFromSchema [] [] ck (.mk es .closed false) = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk es (.slush u) ord)))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck)) :
    HasType Δ D ST 0 [] [] [] cell u := by
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  have hfTbl : freeFrom 0 0 0 (.table (.mk es (.slush u) ord)) = true := hasType_freeFrom htbl rfl
  have hfU : freeFrom 0 0 0 u = true := by
    simp [freeFrom, freeFromSchema, freeFromRowTail] at hfTbl; exact hfTbl.2
  unfold evalTableCell at hev
  cases hci : checkExactIndex nv rows.length with
  | error _ => simp [hci] at hev
  | ok i =>
    simp only [hci] at hev
    cases hfc : findColIdx cols k with
    | none => cases hri : rows[i]? <;> simp [hri, hfc] at hev
    | some j =>
      cases hri : rows[i]? with
      | none => simp [hri, hfc] at hev
      | some r =>
        simp only [hri, hfc] at hev
        cases hrj : r[j]? with
        | none => simp [hrj] at hev
        | some cval =>
          simp [hrj] at hev; subst hev
          obtain ⟨colTys, _, hlen, _, _, _, hrows, hsub⟩ := tableLit_val_inv hrowsV htbl
          obtain ⟨ct0, hget0, hlk0⟩ := findColIdx_lookupColKey hlen hfc
          have hcell0 := hasTypeArgs_get? (hasTypeRows_get? hrows hri) hrj hget0
          obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub)
          have hsl := hsl1 u rfl (.lit k) ct0 (lookupColKey_none_of_keyApartFromClosed hap) hlk0
          exact .t_subsumption hcell0 hfU hsl

theorem tableCellIndex_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {rnv cnv : NumVal} {cell : Expr} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableCellIndex cols rows rnv cnv = .ok cell)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] cell u := by
  have hfTbl : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  have hfU : freeFrom 0 0 0 u = true := by simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using hfTbl
  have hj_bound : ∀ {nv : NumVal} {len j : Nat}, checkExactIndex nv len = .ok j → j < len := by
    intro nv len j hc
    cases nv with
    | rough _ => simp [checkExactIndex] at hc
    | exact n d =>
      simp only [checkExactIndex] at hc
      split at hc
      · cases hc
      · split at hc
        · cases hc
        · split at hc
          · rename_i hlt; cases hc; exact hlt
          · cases hc
  unfold evalTableCellIndex at hev
  cases hri_chk : checkExactIndex rnv rows.length with
  | error _ => simp [hri_chk] at hev
  | ok i =>
    simp only [hri_chk] at hev
    cases hci_chk : checkExactIndex cnv cols.length with
    | error _ => simp [hci_chk] at hev
    | ok j =>
      simp only [hci_chk] at hev
      have hj_lt : j < cols.length := hj_bound hci_chk
      cases hri : rows[i]? with
      | none => simp [hri] at hev
      | some r =>
        simp only [hri] at hev
        cases hrj : r[j]? with
        | none => simp [hrj] at hev
        | some cval =>
          simp [hrj] at hev; subst hev
          obtain ⟨colTys, hdist, hlen, _, _, _, hrows, hsub⟩ := tableLit_val_inv hrowsV htbl
          have hlk0 := getElem_lookupColKey hdist hlen hj_lt
          have hget0 : colTys[j]? = some (colTys[j]'(hlen ▸ hj_lt)) := List.getElem?_eq_getElem (hlen ▸ hj_lt)
          have hcell0 := hasTypeArgs_get? (hasTypeRows_get? hrows hri) hrj hget0
          obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub)
          have hsl := hsl1 u rfl (.lit cols[j]) _ rfl hlk0
          exact .t_subsumption hcell0 hfU hsl

theorem tableRow_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {vs : List Expr} {outFs : List (PString × Expr)} {es : List (ColKey × Ty)}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableRow cols vs = .ok outFs)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk es .closed true)))
    (hargs : HasTypeArgs Δ D ST 0 [] [] [] vs (es.map Prod.snd)) :
    HasType Δ D ST 0 [] [] [] (.rowLit (some alloc) outFs) (.row (.mk es .closed false)) := by
  unfold evalTableRow at hev
  split at hev
  · rename_i hlen_beq
    cases hev
    have hlen_vs : cols.length = vs.length := LawfulBEq.eq_of_beq hlen_beq
    have hlen_es : cols.length = (es.map Prod.snd).length := hlen_vs.trans (hasTypeArgs_length hargs)
    have hsepEs : SepSchema [] [] (.mk es .closed true) = true := hasType_sepTy htbl rfl rfl
    have hnm_es : noSurfaceMethKeyFields es = true := by
      simp only [SepSchema, Bool.and_eq_true] at hsepEs; exact hsepEs.1.1.1.2
    obtain ⟨colTys, hdist, hlen0, _, _, _, _, hsub⟩ := tableLit_val_inv hrowsV htbl
    obtain ⟨hord, _, _, _⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub)
    have hfst0 : ((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cols.map ColKey.lit := by
      rw [List.map_map]
      have hfn : (Prod.fst ∘ fun (p : PString × Ty) => (ColKey.lit p.1, p.2)) = ColKey.lit ∘ Prod.fst := rfl
      rw [hfn, ← List.map_map, zip_fst_eq_of_len hlen0]
    have hes_fst : es.map Prod.fst = cols.map ColKey.lit := (hord rfl).2.symm.trans hfst0
    have hmap_eq : (cols.zip (es.map Prod.snd)).map (fun (k, t) => (ColKey.lit k, t)) = es := by
      have haux : ∀ {cs : List PString} {ps : List (ColKey × Ty)},
          ps.map Prod.fst = cs.map ColKey.lit →
          (cs.zip (ps.map Prod.snd)).map (fun (k, t) => (ColKey.lit k, t)) = ps := by
        intro cs ps hps
        induction cs generalizing ps with
        | nil => cases ps <;> simp at hps ⊢
        | cons c cs' ih =>
          cases ps with
          | nil => simp at hps
          | cons p ps' =>
            rcases p with ⟨ck, ct⟩
            simp at hps
            obtain ⟨rfl, hps'⟩ := hps
            simp [ih hps']
      exact haux hes_fst
    have hdistOut : distinctStrings ((cols.zip vs).map Prod.fst) = true := by
      rw [zip_fst_eq_of_len hlen_vs]; exact hdist
    have hnmFts : noSurfaceMethFields (cols.zip (es.map Prod.snd)) = true := by
      rw [← noSurfaceMethKeyFields_map_lit, hmap_eq]; exact hnm_es
    have ht := HasType.t_rowLit (Δ := Δ) (D := D) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
      (alloc := some alloc) (fs := cols.zip vs) (fts := cols.zip (es.map Prod.snd))
      hdistOut hnmFts (zip_typed_fields hlen_es hargs)
    rwa [hmap_eq] at ht
  · cases hev

theorem tableAddRow_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols : List PString} {hintTys : List Ty} {rows outRows : List (List Expr)}
    {vfs : List (PString × Expr)} {s : Schema}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hvfsV : ∀ p ∈ vfs, isVal p.2 = true)
    (hev : evalTableAddRow cols rows vfs = .ok outRows)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols hintTys rows) (.table s))
    (hrow : HasType Δ D ST 0 [] [] [] (.rowLit (some id2) vfs) (.row (s.withOrdered false))) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols hintTys outRows) (.table s) := by
  unfold evalTableAddRow at hev
  split at hev
  · rename_i hcols_eq
    cases hev
    have hvfs_fst : vfs.map Prod.fst = cols := LawfulBEq.eq_of_beq hcols_eq
    have hsepS : SepSchema [] [] s = true := hasType_sepTy htbl rfl rfl
    have hfS : freeFromSchema 0 0 0 s = true := hasType_freeFrom htbl rfl
    obtain ⟨colTys1, hdist, hlen1, hsep1, hf1, hnm1, hr1, hsub1⟩ := tableLit_val_inv hrowsV htbl
    obtain ⟨fts2, _, hnm2, hfs2, hsub2⟩ := rowLit_val_inv hvfsV hrow
    have hfts2_fst : fts2.map Prod.fst = cols := (hasTypeFields_fst_eq hfs2).symm.trans hvfs_fst
    have hsepFts2 := hasTypeFields_sepTy hfs2 rfl rfl
    have hfFts2 := hasTypeFields_freeFrom0 hfs2
    obtain ⟨hsep2, hf2, hnm2L⟩ := fields_snd_props hsepFts2 hfFts2 hnm2
    have hlen2 : cols.length = (fts2.map Prod.snd).length := by
      rw [← hfts2_fst, List.length_map, List.length_map]
    have hr2 : HasTypeRows Δ D ST 0 [] [] [] [vfs.map Prod.snd] (fts2.map Prod.snd) :=
      .cons (hasTypeFields_snd_args hfs2) .nil
    have hzip2 : cols.zip (fts2.map Prod.snd) = fts2 := by
      rw [← hfts2_fst]; exact zip_fst_snd_self fts2
    have hrel2 : SepSchemaRel [] [] (.mk ((cols.zip (fts2.map Prod.snd)).map (fun (c, t) => (.lit c, t))) .closed false) (s.withOrdered false) := by
      rw [hzip2]
      have hr := sepSub_row_inv hsub2
      cases s; exact hr
    exact tableLit_union_typed hdist hlen1 hlen2 hsep1 hsep2 hf1 hf2 hnm1 hnm2L hr1 hr2 hsepS hfS
      (sepSub_table_inv hsub1) hrel2
  · cases hev

theorem tableStack_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols1 cols2 : List PString} {hint1 hint2 : List Ty}
    {rows1 rows2 outRows : List (List Expr)} {s : Schema}
    (hrows1V : ∀ r ∈ rows1, ∀ v ∈ r, isVal v = true)
    (hrows2V : ∀ r ∈ rows2, ∀ v ∈ r, isVal v = true)
    (hev : evalTableStack cols1 rows1 cols2 rows2 = .ok outRows)
    (ht1 : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols1 hint1 rows1) (.table s))
    (ht2 : HasType Δ D ST 0 [] [] [] (.tableLit (some id2) cols2 hint2 rows2) (.table s)) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols1 hint1 outRows) (.table s) := by
  unfold evalTableStack at hev
  split at hev
  · cases hev
  · rename_i hlen_not_ne
    have hlen12 : cols1.length = cols2.length := by
      simp at hlen_not_ne; exact hlen_not_ne
    cases hevc : evalTableColIdxs cols2 cols1 with
    | none => simp [hevc] at hev
    | some perm =>
      simp only [hevc] at hev
      cases hpr : projectRows rows2 perm with
      | none => simp [hpr] at hev
      | some rows2' =>
        simp [hpr] at hev; subst hev
        have hsepS : SepSchema [] [] s = true := hasType_sepTy ht1 rfl rfl
        have hfS : freeFromSchema 0 0 0 s = true := hasType_freeFrom ht1 rfl
        obtain ⟨colTys1, hdist1, hlen1, hsep1, hf1, hnm1, hr1, hsub1⟩ := tableLit_val_inv hrows1V ht1
        obtain ⟨colTys2, hdist2, hlen2, hsep2, hf2, hnm2, hr2, hsub2⟩ := tableLit_val_inv hrows2V ht2
        obtain ⟨outTys2, hprojT, hlenOut2, hsepOut2, hfOut2, hnmOut2, hsubCols, _, hlkPerm⟩ :=
          evalTableColIdxs_projectTys hlen2 hsep2 hf2 hnm2 hevc
        have hr2' := projectRows_typed hprojT hr2 hpr
        have hsymCols := distinctStrings_subset_symm hdist1 hdist2 hlen12 hsubCols
        have hlkEq : ∀ k,
            lookupColKey ((cols1.zip outTys2).map (fun (c, t) => (.lit c, t))) k =
            lookupColKey ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t))) k := by
          intro k
          cases h1 : lookupColKey ((cols1.zip outTys2).map (fun (c, t) => (.lit c, t))) k with
          | some ct =>
            obtain ⟨sc, rfl, _, _⟩ := lookupColKey_zip_lit_mem h1
            exact (hlkPerm sc ct hdist1 h1).symm
          | none =>
            cases h2 : lookupColKey ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t))) k with
            | none => rfl
            | some ct2 =>
              obtain ⟨sc, rfl, hsc2, _⟩ := lookupColKey_zip_lit_mem h2
              have hsc1 : sc ∈ cols1 := hsymCols sc hsc2
              have hsc_in_fst : ColKey.lit sc ∈ ((cols1.zip outTys2).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst := by
                rw [List.map_map]
                have hfn : (Prod.fst ∘ fun (p : PString × Ty) => (ColKey.lit p.1, p.2)) = ColKey.lit ∘ Prod.fst := rfl
                rw [hfn, ← List.map_map, zip_fst_eq_of_len hlenOut2]
                exact List.mem_map.mpr ⟨sc, hsc1, rfl⟩
              obtain ⟨⟨_, ct1⟩, hm1, hkeq⟩ := List.mem_map.mp hsc_in_fst
              dsimp at hkeq; subst hkeq
              have his1 := isSome_lookupColKey_of_mem hm1
              rw [h1] at his1; cases his1
        obtain ⟨_, hpres2, hlk2, hsl2⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub2)
        have hsOut2 := sepSchema_zip_lit_closed hdist1 hlenOut2 hsepOut2 hnmOut2 false
        have hsepSu : SepSchema [] [] (s.withOrdered false) = true := sepSchema_withOrdered hsepS
        have hfSu : freeFromSchema 0 0 0 (s.withOrdered false) = true := by cases s; exact hfS
        have hsch2 : SepSchemaSub [] []
            (.mk ((cols1.zip outTys2).map (fun (c, t) => (.lit c, t))) .closed false) (s.withOrdered false) := by
          refine sepSchemaSub_closed_of_spec hsOut2 hsepSu hfSu
            (fun hord => by cases s; simp [Schema.withOrdered, Schema.ordered] at hord)
            (fun htl p hp => ?_)
            (fun k2 t2 hlkS => ?_)
            (fun u2 htlS k1 t1 hnS hl1 => ?_)
          · have hpw1 := pairwiseKeyApart_map_lit hdist1
            have hfst1 : ((cols1.zip outTys2).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cols1.map ColKey.lit := by
              rw [List.map_map]
              have hfn : (Prod.fst ∘ fun (q : PString × Ty) => (ColKey.lit q.1, q.2)) = ColKey.lit ∘ Prod.fst := rfl
              rw [hfn, ← List.map_map, zip_fst_eq_of_len hlenOut2]
            have hlk_p := lookupColKey_of_mem_pairwise rfl (hfst1 ▸ hpw1) hp
            rw [hlkEq] at hlk_p
            cases s; exact hpres2 htl p (lookupColKey_mem hlk_p)
          · cases s
            obtain ⟨t1, hlk_t1, hsub_t1⟩ := hlk2 k2 t2 hlkS
            exact ⟨t1, by rwa [hlkEq], hsub_t1⟩
          · rw [hlkEq] at hl1
            cases s
            exact hsl2 u2 htlS k1 t1 hnS hl1
        exact tableLit_union_typed hdist1 hlen1 hlenOut2 hsep1 hsepOut2 hf1 hfOut2 hnm1 hnmOut2 hr1 hr2'
          hsepS hfS (sepSub_table_inv hsub1) (sepSchemaSub_to_rel hsch2)

private theorem zip_append_eq_of_len {α β : Type} :
    ∀ {a1 a2 : List α} {b1 b2 : List β},
      a1.length = b1.length →
      (a1 ++ a2).zip (b1 ++ b2) = a1.zip b1 ++ a2.zip b2
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen
  | _ :: _, _, _ :: _, _, hlen =>
    congrArg (_ :: ·) (zip_append_eq_of_len (Nat.succ.inj hlen))

private theorem hconcatRows_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {ts1 ts2 : List Ty} :
    ∀ {rs1 rs2 outRows : List (List Expr)},
      HasTypeRows Δ D ST 0 [] [] [] rs1 ts1 →
      HasTypeRows Δ D ST 0 [] [] [] rs2 ts2 →
      hconcatRows rs1 rs2 = some outRows →
      HasTypeRows Δ D ST 0 [] [] [] outRows (ts1 ++ ts2)
  | [], [], _, .nil, .nil, hh => by simp [hconcatRows] at hh; subst hh; exact .nil
  | _ :: _, [], _, _, _, hh => by simp [hconcatRows] at hh
  | [], _ :: _, _, _, _, hh => by simp [hconcatRows] at hh
  | _ :: rs1, _ :: rs2, _, .cons hr1 hrs1, .cons hr2 hrs2, hh => by
    simp only [hconcatRows] at hh
    cases hrest : hconcatRows rs1 rs2 with
    | none => simp [hrest] at hh
    | some rest =>
      simp [hrest] at hh; subst hh
      exact .cons (hasTypeArgs_append hr1 hr2) (hconcatRows_typed hrs1 hrs2 hrest)

theorem tableHConcat_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols1 cols2 : List PString} {hint1 hint2 : List Ty}
    {rows1 rows2 outRows : List (List Expr)} {s1 : Schema} {es2 : List (ColKey × Ty)} {ord2 : Bool}
    (hrows1V : ∀ r ∈ rows1, ∀ v ∈ r, isVal v = true)
    (hrows2V : ∀ r ∈ rows2, ∀ v ∈ r, isVal v = true)
    (hev : evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows)
    (hsep1 : SepSchema [] [] s1 = true)
    (hsep2 : SepSchema [] [] (.mk es2 .closed ord2) = true)
    (hap : es2.all (fun (k2, _) => KeyApartFromSchema [] [] k2 s1) = true)
    (ht1 : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols1 hint1 rows1) (.table s1))
    (ht2 : HasType Δ D ST 0 [] [] [] (.tableLit (some id2) cols2 hint2 rows2) (.table (.mk es2 .closed ord2))) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows)
      (.table (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2))) := by
  rcases s1 with ⟨es1, tl1, ord1⟩
  have hsepOut : SepSchema [] [] (.mk (es1 ++ es2) tl1 (ord1 && ord2)) = true :=
    hasType_sepTy (.t_tableHConcat_static hsep1 hsep2 hap ht1 ht2) rfl rfl
  have hfOut : freeFrom 0 0 0 (.table (.mk (es1 ++ es2) tl1 (ord1 && ord2))) = true :=
    hasType_freeFrom (.t_tableHConcat_static hsep1 hsep2 hap ht1 ht2) rfl
  unfold evalTableHConcat at hev
  split at hev
  · cases hev
  · rename_i hdisj_not
    have hdisj_all : cols2.all (fun c => !(cols1.contains c)) = true := by
      simpa using hdisj_not
    have hdisj : ∀ x ∈ cols2, x ∉ cols1 := by
      intro x hx hm1
      have hc : (!cols1.contains x) = true := List.all_eq_true.mp hdisj_all x hx
      rw [list_contains_of_mem hm1] at hc; cases hc
    cases hhc : hconcatRows rows1 rows2 with
    | none => simp [hhc] at hev
    | some outRs =>
      simp [hhc] at hev; subst hev
      obtain ⟨colTys1, hdist1, hlen1, hsC1, hfC1, hnC1, hr1, hsub1⟩ := tableLit_val_inv hrows1V ht1
      obtain ⟨colTys2, hdist2, hlen2, hsC2, hfC2, hnC2, hr2, hsub2⟩ := tableLit_val_inv hrows2V ht2
      have hdist12 := distinctStrings_append hdist1 hdist2 hdisj
      have hlen12 : (cols1 ++ cols2).length = (colTys1 ++ colTys2).length := by
        rw [List.length_append, List.length_append, hlen1, hlen2]
      have hsC12 := sepTyList_append hsC1 hsC2
      have hfC12 := freeFromList_append hfC1 hfC2
      have hnC12 := noSurfaceMethList_append hnC1 hnC2
      have hr12 := hconcatRows_typed hr1 hr2 hhc
      have htRaw : HasType Δ D ST 0 [] [] []
          (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRs)
          (.table (.mk (((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) ++
            ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t)))) .closed true)) := by
        have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
          (alloc := some alloc) (cols := cols1 ++ cols2) (hintTys := hint1 ++ hint2)
          (rows := outRs) (colTys := colTys1 ++ colTys2) hdist12 hlen12 hsC12 hfC12 hnC12 hr12
        rwa [zip_append_eq_of_len hlen1, List.map_append] at ht
      have hsRaw : SepSchema [] []
          (.mk (((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) ++
            ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t)))) .closed true) = true :=
        hasType_sepTy htRaw rfl rfl
      obtain ⟨hord1, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
      obtain ⟨hord2, hpres2, hlk2, _⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub2)
      have hsch := sepSchemaSub_closed_of_spec hsRaw hsepOut hfOut ?_ ?_ ?_ ?_
      · exact .t_subsumption htRaw hfOut (.sep_table hsch)
      · intro hordOut
        refine ⟨rfl, ?_⟩
        simp only [Schema.ordered, Bool.and_eq_true] at hordOut
        simp only [Schema.entries, List.map_append]
        rw [(hord1 hordOut.1).2, (hord2 hordOut.2).2]
        rfl
      · intro htl p hp
        simp only [Schema.entries]
        cases List.mem_append.mp hp with
        | inl hp1 =>
          have his1 := hpres1 htl p hp1
          cases hlk : lookupColKey es1 p.1 with
          | none => simp [Schema.entries, hlk] at his1
          | some _ => simp [lookupColKey_append, hlk]
        | inr hp2 =>
          have his2 := hpres2 rfl p hp2
          cases hlk : lookupColKey es2 p.1 with
          | none => simp [Schema.entries, hlk] at his2
          | some _ =>
            cases h1 : lookupColKey es1 p.1 <;> simp [lookupColKey_append, h1, hlk]
      · intro k2 t2 hlkOut
        simp only [Schema.entries, lookupColKey_append] at hlkOut ⊢
        cases hls1 : lookupColKey es1 k2 with
        | some t2_1 =>
          simp [hls1] at hlkOut; subst hlkOut
          obtain ⟨t1, hlk_1, hsub_1⟩ := hlk1 k2 t2_1 hls1
          exact ⟨t1, by simp [hlk_1], hsub_1⟩
        | none =>
          simp [hls1] at hlkOut
          obtain ⟨t1, hlk_2, hsub_2⟩ := hlk2 k2 t2 hlkOut
          obtain ⟨sc2, rfl, hsc2_in, _⟩ := lookupColKey_zip_lit_mem hlk_2
          have hnone1 : lookupColKey ((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) (.lit sc2) = none := by
            cases hl1 : lookupColKey ((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) (.lit sc2) with
            | none => rfl
            | some ct1 =>
              obtain ⟨sc1, hkeq, hsc1_in, _⟩ := lookupColKey_zip_lit_mem hl1
              cases hkeq
              exact False.elim (hdisj sc2 hsc2_in hsc1_in)
          exact ⟨t1, by simp [hnone1, hlk_2], hsub_2⟩
      · intro u2 htlS k1 t1 hnoneOut hlk12
        simp only [Schema.entries, lookupColKey_append] at hnoneOut hlk12
        cases hls1 : lookupColKey es1 k1 with
        | some _ => simp [hls1] at hnoneOut
        | none =>
          simp only [hls1] at hnoneOut
          cases hl0_1 : lookupColKey ((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) k1 with
          | some ct1 =>
            simp [hl0_1] at hlk12; subst hlk12
            exact hsl1 u2 htlS k1 ct1 hls1 hl0_1
          | none =>
            simp [hl0_1] at hlk12
            have his2 := hpres2 rfl (k1, t1) (lookupColKey_mem hlk12)
            simp [Schema.entries, hnoneOut] at his2

theorem tableHConcat_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols1 cols2 : List PString} {hint1 hint2 : List Ty}
    {rows1 rows2 outRows : List (List Expr)} {es1 : List (ColKey × Ty)} {u : Ty}
    (hrows1V : ∀ r ∈ rows1, ∀ v ∈ r, isVal v = true)
    (hrows2V : ∀ r ∈ rows2, ∀ v ∈ r, isVal v = true)
    (hev : evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows)
    (hsep1 : SepSchema [] [] (.mk es1 (.slush u) false) = true)
    (ht1 : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols1 hint1 rows1) (.table (.mk es1 (.slush u) false)))
    (ht2 : HasType Δ D ST 0 [] [] [] (.tableLit (some id2) cols2 hint2 rows2) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows)
      (.table (.mk es1 (.slush u) false)) := by
  have hfOut : freeFrom 0 0 0 (.table (.mk es1 (.slush u) false)) = true := hasType_freeFrom ht1 rfl
  unfold evalTableHConcat at hev
  split at hev
  · cases hev
  · rename_i hdisj_not
    have hdisj_all : cols2.all (fun c => !(cols1.contains c)) = true := by simpa using hdisj_not
    have hdisj : ∀ x ∈ cols2, x ∉ cols1 := by
      intro x hx hm1
      have hc : (!cols1.contains x) = true := List.all_eq_true.mp hdisj_all x hx
      rw [list_contains_of_mem hm1] at hc; cases hc
    cases hhc : hconcatRows rows1 rows2 with
    | none => simp [hhc] at hev
    | some outRs =>
      simp [hhc] at hev; subst hev
      obtain ⟨colTys1, hdist1, hlen1, hsC1, hfC1, hnC1, hr1, hsub1⟩ := tableLit_val_inv hrows1V ht1
      obtain ⟨colTys2, hdist2, hlen2, hsC2, hfC2, hnC2, hr2, hsub2⟩ := tableLit_val_inv hrows2V ht2
      have hdist12 := distinctStrings_append hdist1 hdist2 hdisj
      have hlen12 : (cols1 ++ cols2).length = (colTys1 ++ colTys2).length := by
        rw [List.length_append, List.length_append, hlen1, hlen2]
      have hsC12 := sepTyList_append hsC1 hsC2
      have hfC12 := freeFromList_append hfC1 hfC2
      have hnC12 := noSurfaceMethList_append hnC1 hnC2
      have hr12 := hconcatRows_typed hr1 hr2 hhc
      have htRaw : HasType Δ D ST 0 [] [] []
          (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRs)
          (.table (.mk (((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) ++
            ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t)))) .closed true)) := by
        have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
          (alloc := some alloc) (cols := cols1 ++ cols2) (hintTys := hint1 ++ hint2)
          (rows := outRs) (colTys := colTys1 ++ colTys2) hdist12 hlen12 hsC12 hfC12 hnC12 hr12
        rwa [zip_append_eq_of_len hlen1, List.map_append] at ht
      have hsRaw : SepSchema [] []
          (.mk (((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) ++
            ((cols2.zip colTys2).map (fun (c, t) => (.lit c, t)))) .closed true) = true :=
        hasType_sepTy htRaw rfl rfl
      obtain ⟨_, _, hlk1, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
      obtain ⟨_, _, _, hsl2⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub2)
      have hsch := sepSchemaSub_closed_of_spec hsRaw hsep1 hfOut
        (fun hord => by cases hord)
        (fun htl => by cases htl)
        (fun k2 t2 hlkEs1 => by
          obtain ⟨t1, hl0_1, hsub_1⟩ := hlk1 k2 t2 hlkEs1
          exact ⟨t1, by simp [lookupColKey_append, hl0_1], hsub_1⟩)
        (fun u2 htlU k1 t1 hnoneEs1 hlk12 => by
          cases htlU
          rw [lookupColKey_append] at hlk12
          cases hl0_1 : lookupColKey ((cols1.zip colTys1).map (fun (c, t) => (.lit c, t))) k1 with
          | some ct1 =>
            simp [hl0_1] at hlk12; subst hlk12
            exact hsl1 u rfl k1 ct1 hnoneEs1 hl0_1
          | none =>
            simp [hl0_1] at hlk12
            exact hsl2 u rfl k1 t1 rfl hlk12)
      exact .t_subsumption htRaw hfOut (.sep_table hsch)

private def replaceAtIdx {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, x, _ :: xs => x :: xs
  | j + 1, x, y :: xs => y :: replaceAtIdx j x xs

private theorem replaceAtIdx_props {vt : Ty}
    (hsV : SepTy [] [] vt = true) (hfV : freeFrom 0 0 0 vt = true) (hnV : noSurfaceMeth vt = true) :
    ∀ (j : Nat) {ts : List Ty},
      SepTyList [] [] ts = true →
      freeFromList 0 0 0 ts = true →
      noSurfaceMethList ts = true →
      (replaceAtIdx j vt ts).length = ts.length ∧
      SepTyList [] [] (replaceAtIdx j vt ts) = true ∧
      freeFromList 0 0 0 (replaceAtIdx j vt ts) = true ∧
      noSurfaceMethList (replaceAtIdx j vt ts) = true ∧
      (∀ t ∈ replaceAtIdx j vt ts, t = vt ∨ t ∈ ts)
  | 0, [], _, _, _ => ⟨rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | _ + 1, [], _, _, _ => ⟨rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | 0, _ :: ts, hs, hf, hn => by
    simp [SepTyList] at hs; simp [freeFromList] at hf; simp [noSurfaceMethList] at hn
    exact ⟨rfl, by simp [replaceAtIdx, SepTyList, hsV, hs.2],
      by simp [replaceAtIdx, freeFromList, hfV, hf.2],
      by simp [replaceAtIdx, noSurfaceMethList, hnV, hn.2],
      fun t ht => by cases List.mem_cons.mp ht with | inl h => exact Or.inl h | inr h => exact Or.inr (List.mem_cons_of_mem _ h)⟩
  | j + 1, t0 :: ts, hs, hf, hn => by
    simp [SepTyList] at hs; simp [freeFromList] at hf; simp [noSurfaceMethList] at hn
    obtain ⟨hl, hs', hf', hn', hm'⟩ := replaceAtIdx_props hsV hfV hnV j hs.2 hf.2 hn.2
    exact ⟨congrArg (· + 1) hl,
      by simp [replaceAtIdx, SepTyList, hs.1, hs'],
      by simp [replaceAtIdx, freeFromList, hf.1, hf'],
      by simp [replaceAtIdx, noSurfaceMethList, hn.1, hn'],
      fun t ht => by
        cases List.mem_cons.mp ht with
        | inl h => exact Or.inr (h ▸ List.mem_cons_self)
        | inr h =>
          cases hm' t h with
          | inl hv => exact Or.inl hv
          | inr hm0 => exact Or.inr (List.mem_cons_of_mem _ hm0)⟩

private theorem replaceColInRow_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {vt : Ty}
    (hv : HasType Δ D ST 0 [] [] [] v vt) :
    ∀ {j : Nat} {r outR : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST 0 [] [] [] r ts →
      replaceColInRow j v r = some outR →
      HasTypeArgs Δ D ST 0 [] [] [] outR (replaceAtIdx j vt ts)
  | _, [], _, [], .nil, hr => by simp [replaceColInRow] at hr
  | 0, _ :: _, _, _ :: _, .cons _ hrest, hr => by
    simp [replaceColInRow] at hr; subst hr
    exact .cons hv hrest
  | j + 1, c :: cs, _, _ :: _, .cons hc hrest, hr => by
    simp only [replaceColInRow] at hr
    cases hsub : replaceColInRow j v cs with
    | none => simp [hsub] at hr
    | some cs' =>
      simp [hsub] at hr; subst hr
      exact .cons hc (replaceColInRow_typed hv hrest hsub)

private theorem replaceColInRows_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {j : Nat} {vt : Ty} {colTys : List Ty} :
    ∀ {rows vRows outRows : List (List Expr)},
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      HasTypeRows Δ D ST 0 [] [] [] vRows [vt] →
      replaceColInRows j rows vRows = some outRows →
      HasTypeRows Δ D ST 0 [] [] [] outRows (replaceAtIdx j vt colTys)
  | [], [], _, .nil, .nil, hr => by simp [replaceColInRows] at hr; subst hr; exact .nil
  | [], _ :: _, _, .nil, .cons _ _, hr => by simp [replaceColInRows] at hr
  | _ :: _, [], _, .cons _ _, .nil, hr => by simp [replaceColInRows] at hr
  | r :: rs, vr :: vrs, _, .cons hrow hrows, .cons hvr hvrs, hr => by
    cases vr with
    | nil => cases hvr
    | cons v vr_tail =>
      cases vr_tail with
      | cons _ _ => cases hvr with | cons _ hnil => cases hnil
      | nil =>
        cases hvr with
        | cons hv hnil =>
          cases hnil
          simp only [replaceColInRows] at hr
          cases h1 : replaceColInRow j v r with
          | none => simp [h1] at hr
          | some r' =>
            cases h2 : replaceColInRows j rs vrs with
            | none => simp [h1, h2] at hr
            | some rs' =>
              simp [h1, h2] at hr; subst hr
              exact .cons (replaceColInRow_typed hv hrow h1) (replaceColInRows_typed hrows hvrs h2)

private theorem zip_replaceAtIdx_eq :
    ∀ {cols : List PString} {colTys : List Ty} {k : PString} {j : Nat} {vt : Ty},
      distinctStrings cols = true →
      cols.length = colTys.length →
      findColIdx cols k = some j →
      ((cols.zip (replaceAtIdx j vt colTys)).map (fun (c, t) => (.lit c, t))) =
        replaceColEntries (.lit k) vt ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))
  | [], [], _, _, _, _, _, hf => by simp [findColIdx] at hf
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | c :: cs, t :: ts, k, j, vt, hd, hlen, hf => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [findColIdx] at hf
    by_cases heq : (c == k) = true
    · simp [heq] at hf; subst hf
      have hk := LawfulBEq.eq_of_beq heq; subst hk
      have hnone : ∀ {l1 : List PString} {l2 : List Ty},
          (∀ x ∈ l1, x ∈ cs) →
          replaceColEntries (.lit c) vt ((l1.zip l2).map (fun (x, y) => (.lit x, y))) =
            (l1.zip l2).map (fun (x, y) => (.lit x, y)) := by
        intro l1 l2 hsub
        induction l1 generalizing l2 with
        | nil => rfl
        | cons x xs ih =>
          cases l2 with
          | nil => rfl
          | cons y ys =>
            have hx_cs := hsub x List.mem_cons_self
            have hne : (ColKey.lit x == ColKey.lit c) = false := by
              cases hb : (ColKey.lit x == ColKey.lit c)
              · rfl
              · have hxc : x = c := by have h := LawfulBEq.eq_of_beq hb; cases h; rfl
                subst hxc; rw [list_contains_of_mem hx_cs] at hd; cases hd.1
            simp [replaceColEntries, hne, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]
      simp [replaceAtIdx, replaceColEntries, hnone (fun _ hx => hx)]
    · simp [heq] at hf
      cases hfc : findColIdx cs k with
      | none => simp [hfc] at hf
      | some j' =>
        simp [hfc] at hf; subst hf
        have hne : (ColKey.lit c == ColKey.lit k) = false := by
          cases hb : (ColKey.lit c == ColKey.lit k)
          · rfl
          · have hck : c = k := by have h := LawfulBEq.eq_of_beq hb; cases h; rfl
            subst hck; simp at heq
        simp [replaceAtIdx, replaceColEntries, hne, zip_replaceAtIdx_eq hd.2 (Nat.succ.inj hlen) hfc]

private theorem lookupColKey_replaceColEntries (target : ColKey) (vTy : Ty) :
    ∀ (es : List (ColKey × Ty)) (k : ColKey),
      lookupColKey (replaceColEntries target vTy es) k =
        if target == k then
          if (lookupColKey es target).isSome then some vTy else none
        else lookupColKey es k
  | [], k => by cases (target == k) <;> rfl
  | (ek, et) :: rest, k => by
    have ih := lookupColKey_replaceColEntries target vTy rest k
    by_cases h1 : (ek == target) = true
    · have hek_t := LawfulBEq.eq_of_beq h1; subst hek_t
      by_cases h2 : (ek == k) = true
      · simp [replaceColEntries, lookupColKey, h2]
      · simp [replaceColEntries, lookupColKey, h2, ih]
    · by_cases h2 : (ek == k) = true
      · have hek_k := LawfulBEq.eq_of_beq h2; subst hek_k
        have htk : (target == ek) = false := by
          cases hb : (target == ek)
          · rfl
          · have hte := LawfulBEq.eq_of_beq hb; subst hte; simp at h1
        simp [replaceColEntries, lookupColKey, h1, htk]
      · simp [replaceColEntries, lookupColKey, h1, h2, ih]

private theorem replaceColEntries_fst (target : ColKey) (vTy : Ty) :
    ∀ (es : List (ColKey × Ty)), (replaceColEntries target vTy es).map Prod.fst = es.map Prod.fst
  | [] => rfl
  | (ek, et) :: rest => by
    simp only [replaceColEntries]
    split <;> simp [replaceColEntries_fst target vTy rest]

theorem tableReplaceCol_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols vCols : List PString} {hintTys vHints outHints : List Ty}
    {rows vRows outRows : List (List Expr)} {k : PString}
    {s : Schema} {ck kv : ColKey} {vTy : Ty} {ordv : Bool}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hvRowsV : ∀ r ∈ vRows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outHints, outRows))
    (hsepS : SepSchema [] [] s = true)
    (his : (lookupColKey s.entries ck).isSome = true)
    (hnmV : noSurfaceMeth vTy = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols hintTys rows) (.table s))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck))
    (hvals : HasType Δ D ST 0 [] [] [] (.tableLit (some id2) vCols vHints vRows) (.table (.mk [(kv, vTy)] .closed ordv))) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) cols outHints outRows)
      (.table (.mk (replaceColEntries ck vTy s.entries) s.tail s.ordered)) := by
  rcases s with ⟨es, tl, ord⟩
  have hsepOut : SepSchema [] [] (.mk (replaceColEntries ck vTy es) tl ord) = true :=
    hasType_sepTy (.t_tableReplaceCol_static hsepS his hnmV htbl hcol hvals) rfl rfl
  have hfOut : freeFrom 0 0 0 (.table (.mk (replaceColEntries ck vTy es) tl ord)) = true :=
    hasType_freeFrom (.t_tableReplaceCol_static hsepS his hnmV htbl hcol hvals) rfl
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  unfold evalTableReplaceCol at hev
  cases hfc : findColIdx cols k with
  | none => simp [hfc] at hev
  | some j =>
    simp only [hfc] at hev
    split at hev
    · cases hev
    · rename_i hvlen_not_ne
      have hvlen : vCols.length = 1 := by simp at hvlen_not_ne; exact hvlen_not_ne
      cases hrcr : replaceColInRows j rows vRows with
      | none => simp [hrcr] at hev
      | some outRs =>
        simp only [hrcr, Except.ok.injEq, Prod.mk.injEq] at hev
        obtain ⟨_, rfl⟩ := hev
        obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
        obtain ⟨vColTys, _, hvlenC, hsVC, hfVC, hnVC, hvrows, hsub2⟩ := tableLit_val_inv hvRowsV hvals
        have hvColTys_len : vColTys.length = 1 := hvlenC.symm.trans hvlen
        cases vCols with
        | nil => simp at hvlen
        | cons vc vcs_tail =>
          cases vcs_tail with
          | cons _ _ => simp at hvlen
          | nil =>
            cases vColTys with
            | nil => simp at hvColTys_len
            | cons vt0 vts_tail =>
              cases vts_tail with
              | cons _ _ => simp at hvColTys_len
              | nil =>
                simp [SepTyList] at hsVC; simp [freeFromList] at hfVC; simp [noSurfaceMethList] at hnVC
                obtain ⟨hlR, hsR, hfR, hnR, _⟩ := replaceAtIdx_props hsVC hfVC hnVC j hsC hfC hnC
                have houtRowsTyped := replaceColInRows_typed hrows hvrows hrcr
                have htRaw : HasType Δ D ST 0 [] [] []
                    (.tableLit (some alloc) cols outHints outRs)
                    (.table (.mk (replaceColEntries (.lit k) vt0 ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))) .closed true)) := by
                  have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                    (alloc := some alloc) (cols := cols) (hintTys := outHints) (rows := outRs)
                    (colTys := replaceAtIdx j vt0 colTys) hdist (hlen.trans hlR.symm) hsR hfR hnR houtRowsTyped
                  rwa [zip_replaceAtIdx_eq hdist hlen hfc] at ht
                have hsRaw : SepSchema [] []
                    (.mk (replaceColEntries (.lit k) vt0 ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))) .closed true) = true :=
                  hasType_sepTy htRaw rfl rfl
                obtain ⟨hord1, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
                obtain ⟨_, _, hlk2, _⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub2)
                obtain ⟨vt0', hlk_vt0, hsub_vt⟩ := hlk2 kv vTy (by simp [Schema.entries, lookupColKey])
                have hvt_eq : vt0' = vt0 := by
                  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, lookupColKey] at hlk_vt0
                  split at hlk_vt0
                  · cases hlk_vt0; rfl
                  · cases hlk_vt0
                subst vt0'
                obtain ⟨_, _, hlk0_k⟩ := findColIdx_lookupColKey hlen hfc
                have his0_k : (lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) (.lit k)).isSome = true := by
                  simp [hlk0_k]
                have hsch := sepSchemaSub_closed_of_spec hsRaw hsepOut hfOut ?_ ?_ ?_ ?_
                · exact .t_subsumption htRaw hfOut (.sep_table hsch)
                · intro hordS
                  refine ⟨rfl, ?_⟩
                  simp only [Schema.entries, replaceColEntries_fst]
                  exact (hord1 hordS).2
                · intro htl p hp
                  have hp_fst : p.1 ∈ ((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst := by
                    rw [← replaceColEntries_fst (.lit k) vt0]
                    exact List.mem_map.mpr ⟨p, hp, rfl⟩
                  obtain ⟨q, hq, hkeq⟩ := List.mem_map.mp hp_fst
                  simp only [Schema.entries] at his ⊢
                  rw [lookupColKey_replaceColEntries]
                  cases heq : (ColKey.lit k == p.1) with
                  | true => simp [his]
                  | false => rw [← hkeq]; exact hpres1 htl q hq
                · intro k2 t2 hlkOut
                  simp only [Schema.entries] at his hlkOut
                  rw [lookupColKey_replaceColEntries] at hlkOut ⊢
                  cases heq : (ColKey.lit k == k2) with
                  | true =>
                    simp [heq, his, his0_k] at hlkOut ⊢
                    subst t2; exact hsub_vt
                  | false =>
                    simp [heq] at hlkOut ⊢
                    exact hlk1 k2 t2 hlkOut
                · intro u2 htlS k1 t1 hnoneOut hlkRep
                  simp only [Schema.entries] at his hnoneOut
                  rw [lookupColKey_replaceColEntries] at hnoneOut hlkRep
                  cases heq : (ColKey.lit k == k1) with
                  | true => simp [heq, his] at hnoneOut
                  | false =>
                    simp [heq] at hnoneOut hlkRep
                    exact hsl1 u2 htlS k1 t1 hnoneOut hlkRep

theorem tableReplaceCol_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id1 id2 alloc : Nat} {cols vCols : List PString} {hintTys vHints outHints : List Ty}
    {rows vRows outRows : List (List Expr)} {k : PString} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hvRowsV : ∀ r ∈ vRows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outHints, outRows))
    (hsepU : SepTy [] [] u = true)
    (hnmU : noSurfaceMeth u = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id1) cols hintTys rows) (.table (.mk [] (.slush u) false)))
    (hvals : HasType Δ D ST 0 [] [] [] (.tableLit (some id2) vCols vHints vRows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols outHints outRows) (.table (.mk [] (.slush u) false)) := by
  have hfOut : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  unfold evalTableReplaceCol at hev
  cases hfc : findColIdx cols k with
  | none => simp [hfc] at hev
  | some j =>
    simp only [hfc] at hev
    split at hev
    · cases hev
    · rename_i hvlen_not_ne
      have hvlen : vCols.length = 1 := by simp at hvlen_not_ne; exact hvlen_not_ne
      cases hrcr : replaceColInRows j rows vRows with
      | none => simp [hrcr] at hev
      | some outRs =>
        simp only [hrcr, Except.ok.injEq, Prod.mk.injEq] at hev
        obtain ⟨_, rfl⟩ := hev
        obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
        obtain ⟨vColTys, _, hvlenC, hsVC, hfVC, hnVC, hvrows, hsub2⟩ := tableLit_val_inv hvRowsV hvals
        have hvColTys_len : vColTys.length = 1 := hvlenC.symm.trans hvlen
        cases vCols with
        | nil => simp at hvlen
        | cons vc vcs_tail =>
          cases vcs_tail with
          | cons _ _ => simp at hvlen
          | nil =>
            cases vColTys with
            | nil => simp at hvColTys_len
            | cons vt0 vts_tail =>
              cases vts_tail with
              | cons _ _ => simp at hvColTys_len
              | nil =>
                simp [SepTyList] at hsVC; simp [freeFromList] at hfVC; simp [noSurfaceMethList] at hnVC
                obtain ⟨hlR, hsR, hfR, hnR, hmR⟩ := replaceAtIdx_props hsVC hfVC hnVC j hsC hfC hnC
                have houtRowsTyped := replaceColInRows_typed hrows hvrows hrcr
                have htRaw : HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) cols outHints outRs)
                    (.table (.mk ((cols.zip (replaceAtIdx j vt0 colTys)).map (fun (c, t) => (.lit c, t))) .closed true)) :=
                  .t_tableLit hdist (hlen.trans hlR.symm) hsR hfR hnR houtRowsTyped
                have hsRaw := hasType_sepTy htRaw rfl rfl
                obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
                obtain ⟨_, _, _, hsl2⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub2)
                have hsub_vt0 : SepSub [] [] vt0 u := hsl2 u rfl (.lit vc) vt0 rfl (by simp [lookupColKey])
                have hcolSub : ∀ ct ∈ colTys, SepSub [] [] ct u := by
                  intro ct hct
                  obtain ⟨c0, hc0⟩ := mem_zip_of_mem_snd hlen hct
                  have hm_es0 : (ColKey.lit c0, ct) ∈ (cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t)) :=
                    List.mem_map.mpr ⟨(c0, ct), hc0, rfl⟩
                  have hpw0 : pairwiseKeyApart [] (((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
                    have hs0 := sepSchema_zip_lit_closed hdist hlen hsC hnC true
                    simp only [SepSchema, Bool.and_eq_true] at hs0; exact hs0.1.1.1.1
                  exact hsl1 u rfl (.lit c0) ct rfl (lookupColKey_of_mem_pairwise rfl hpw0 hm_es0)
                have hsch := sepSchemaSub_to_empty_slush hsRaw hsepU hnmU
                  (fun t ht => by
                    obtain ⟨⟨k0, t'⟩, hm0, heq⟩ := List.mem_map.mp ht
                    dsimp at heq; subst t'
                    obtain ⟨⟨c0, t''⟩, hm_z, heq2⟩ := List.mem_map.mp hm0
                    cases heq2
                    have ht_in : t ∈ replaceAtIdx j vt0 colTys := by
                      rw [← zip_snd_eq_of_len (hlen.trans hlR.symm)]
                      exact List.mem_map.mpr ⟨(c0, t), hm_z, rfl⟩
                    cases hmR t ht_in with
                    | inl hvt => subst hvt; exact hsub_vt0
                    | inr hct => exact hcolSub t hct)
                  .closed
                exact .t_subsumption htRaw hfOut (.sep_table hsch)

private theorem dropIdxList_props :
    ∀ (j : Nat) {cols : List PString} {colTys : List Ty},
      distinctStrings cols = true →
      cols.length = colTys.length →
      SepTyList [] [] colTys = true →
      freeFromList 0 0 0 colTys = true →
      noSurfaceMethList colTys = true →
      distinctStrings (dropIdxList j cols) = true ∧
      (dropIdxList j cols).length = (dropIdxList j colTys).length ∧
      SepTyList [] [] (dropIdxList j colTys) = true ∧
      freeFromList 0 0 0 (dropIdxList j colTys) = true ∧
      noSurfaceMethList (dropIdxList j colTys) = true ∧
      (∀ t ∈ dropIdxList j colTys, t ∈ colTys)
  | 0, [], [], _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | _ + 1, [], [], _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | _, [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _, _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | 0, _ :: cs, _ :: ts, hd, hlen, hs, hf, hn => by
    simp only [distinctStrings, Bool.and_eq_true] at hd
    simp [SepTyList] at hs; simp [freeFromList] at hf; simp [noSurfaceMethList] at hn
    exact ⟨hd.2, Nat.succ.inj hlen, hs.2, hf.2, hn.2, fun t ht => List.mem_cons_of_mem _ ht⟩
  | j + 1, c :: cs, t0 :: ts, hd, hlen, hs, hf, hn => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp [SepTyList] at hs; simp [freeFromList] at hf; simp [noSurfaceMethList] at hn
    obtain ⟨hd', hl', hs', hf', hn', hm'⟩ := dropIdxList_props j hd.2 (Nat.succ.inj hlen) hs.2 hf.2 hn.2
    have hnot_c : (dropIdxList j cs).contains c = false := by
      cases hc : (dropIdxList j cs).contains c with
      | false => rfl
      | true =>
        have hmc := dropIdxList_subset j (List.contains_iff_mem.mp hc)
        rw [list_contains_of_mem hmc] at hd; cases hd.1
    exact ⟨by simp only [dropIdxList, distinctStrings, hnot_c, hd']; rfl,
      congrArg (· + 1) hl',
      by simp [dropIdxList, SepTyList, hs.1, hs'],
      by simp [dropIdxList, freeFromList, hf.1, hf'],
      by simp [dropIdxList, noSurfaceMethList, hn.1, hn'],
      fun t ht => by
        cases List.mem_cons.mp ht with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem _ (hm' t h)⟩

private theorem dropIdxList_row_typed {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ (j : Nat) {r : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST 0 [] [] [] r ts →
      HasTypeArgs Δ D ST 0 [] [] [] (dropIdxList j r) (dropIdxList j ts)
  | _, [], [], .nil => by simp [dropIdxList]; exact .nil
  | 0, _ :: _, _ :: _, .cons _ hs => hs
  | j + 1, _ :: _, _ :: _, .cons h hs => .cons h (dropIdxList_row_typed j hs)

private theorem dropIdxList_rows_typed {Δ : Adts} {D : Defs} {ST : StoreTy} (j : Nat) {colTys : List Ty} :
    ∀ {rows : List (List Expr)},
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      HasTypeRows Δ D ST 0 [] [] [] (rows.map (dropIdxList j)) (dropIdxList j colTys)
  | [], .nil => .nil
  | _ :: _, .cons hr hrs => .cons (dropIdxList_row_typed j hr) (dropIdxList_rows_typed j hrs)

private theorem zip_dropIdxList_eq :
    ∀ {cols : List PString} {colTys : List Ty} {k : PString} {j : Nat},
      distinctStrings cols = true →
      cols.length = colTys.length →
      findColIdx cols k = some j →
      (((dropIdxList j cols).zip (dropIdxList j colTys)).map (fun (c, t) => (.lit c, t))) =
        dropColEntries (.lit k) ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))
  | [], [], _, _, _, _, hf => by simp [findColIdx] at hf
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | c :: cs, t :: ts, k, j, hd, hlen, hf => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [findColIdx] at hf
    by_cases heq : (c == k) = true
    · simp [heq] at hf; subst hf
      have hk := LawfulBEq.eq_of_beq heq; subst hk
      have hnone : ∀ {l1 : List PString} {l2 : List Ty},
          (∀ x ∈ l1, x ∈ cs) →
          dropColEntries (.lit c) ((l1.zip l2).map (fun (x, y) => (.lit x, y))) =
            (l1.zip l2).map (fun (x, y) => (.lit x, y)) := by
        intro l1 l2 hsub
        induction l1 generalizing l2 with
        | nil => rfl
        | cons x xs ih =>
          cases l2 with
          | nil => rfl
          | cons y ys =>
            have hx_cs := hsub x List.mem_cons_self
            have hne : (ColKey.lit x == ColKey.lit c) = false := by
              cases hb : (ColKey.lit x == ColKey.lit c)
              · rfl
              · have hxc : x = c := by have h := LawfulBEq.eq_of_beq hb; cases h; rfl
                subst hxc; rw [list_contains_of_mem hx_cs] at hd; cases hd.1
            simp [dropColEntries, hne, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]
      simp [dropIdxList, dropColEntries, hnone (fun _ hx => hx)]
    · simp [heq] at hf
      cases hfc : findColIdx cs k with
      | none => simp [hfc] at hf
      | some j' =>
        simp [hfc] at hf; subst hf
        have hne : (ColKey.lit c == ColKey.lit k) = false := by
          cases hb : (ColKey.lit c == ColKey.lit k)
          · rfl
          · have hck : c = k := by have h := LawfulBEq.eq_of_beq hb; cases h; rfl
            subst hck; simp at heq
        simp [dropIdxList, dropColEntries, hne, zip_dropIdxList_eq hd.2 (Nat.succ.inj hlen) hfc]

private theorem lookupColKey_dropColEntries (target : ColKey) :
    ∀ (es : List (ColKey × Ty)) (k : ColKey),
      lookupColKey (dropColEntries target es) k =
        if target == k then none else lookupColKey es k
  | [], k => by cases (target == k) <;> rfl
  | (ek, et) :: rest, k => by
    have ih := lookupColKey_dropColEntries target rest k
    by_cases h1 : (ek == target) = true
    · have hek_t := LawfulBEq.eq_of_beq h1; subst hek_t
      by_cases h2 : (ek == k) = true
      · simp [dropColEntries, h2, ih]
      · simp [dropColEntries, lookupColKey, h2, ih]
    · by_cases h2 : (ek == k) = true
      · have hek_k := LawfulBEq.eq_of_beq h2; subst hek_k
        have htk : (target == ek) = false := by
          cases hb : (target == ek)
          · rfl
          · have hte := LawfulBEq.eq_of_beq hb; subst hte; simp at h1
        simp [dropColEntries, lookupColKey, h1, htk]
      · simp [dropColEntries, lookupColKey, h1, h2, ih]

private theorem dropColEntries_fst_eq_filter (target : ColKey) :
    ∀ (es : List (ColKey × Ty)),
      (dropColEntries target es).map Prod.fst = (es.map Prod.fst).filter (fun ek => !(ek == target))
  | [] => rfl
  | (ek, _) :: rest => by
    simp only [dropColEntries, List.map_cons, List.filter_cons]
    by_cases h : (ek == target) = true
    · simp [h, dropColEntries_fst_eq_filter target rest]
    · simp [h, dropColEntries_fst_eq_filter target rest]

theorem tableDrop_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys outHints : List Ty}
    {rows outRows : List (List Expr)} {k : PString} {s : Schema} {ck : ColKey}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableDrop cols hintTys rows k = .ok (outCols, outHints, outRows))
    (hsepS : SepSchema [] [] s = true)
    (his : (lookupColKey s.entries ck).isSome = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s))
    (hcol : HasType Δ D ST 0 [] [] [] (.lit (.str k)) (.singStr ck)) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) outCols outHints outRows)
      (.table (.mk (dropColEntries ck s.entries) s.tail s.ordered)) := by
  rcases s with ⟨es, tl, ord⟩
  have hsepOut : SepSchema [] [] (.mk (dropColEntries ck es) tl ord) = true :=
    hasType_sepTy (.t_tableDrop_static hsepS his htbl hcol) rfl rfl
  have hfOut : freeFrom 0 0 0 (.table (.mk (dropColEntries ck es) tl ord)) = true :=
    hasType_freeFrom (.t_tableDrop_static hsepS his htbl hcol) rfl
  obtain ⟨k', hck, hveq⟩ := canonical_singStr rfl hcol
  cases hveq; subst hck
  unfold evalTableDrop at hev
  cases hfc : findColIdx cols k with
  | none => simp [hfc] at hev
  | some j =>
    simp [hfc] at hev
    obtain ⟨rfl, rfl, rfl⟩ := hev
    obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
    obtain ⟨hdD, hlD, hsD, hfD, hnD, _⟩ := dropIdxList_props j hdist hlen hsC hfC hnC
    have htRaw : HasType Δ D ST 0 [] [] []
        (.tableLit (some alloc) (dropIdxList j cols) (dropIdxList j hintTys) (rows.map (dropIdxList j)))
        (.table (.mk (dropColEntries (.lit k) ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))) .closed true)) := by
      have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
        (alloc := some alloc) (cols := dropIdxList j cols) (hintTys := dropIdxList j hintTys)
        (rows := rows.map (dropIdxList j)) (colTys := dropIdxList j colTys)
        hdD hlD hsD hfD hnD (dropIdxList_rows_typed j hrows)
      rwa [zip_dropIdxList_eq hdist hlen hfc] at ht
    have hsRaw := hasType_sepTy htRaw rfl rfl
    obtain ⟨hord1, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
    have hsch := sepSchemaSub_closed_of_spec hsRaw hsepOut hfOut ?_ ?_ ?_ ?_
    · exact .t_subsumption htRaw hfOut (.sep_table hsch)
    · intro hordS
      refine ⟨rfl, ?_⟩
      simp only [Schema.entries, dropColEntries_fst_eq_filter]
      rw [(hord1 hordS).2]
      rfl
    · intro htl p hp
      have hmem_aux : ∀ {l : List (ColKey × Ty)}, p ∈ dropColEntries (.lit k) l → p ∈ l ∧ (p.1 == .lit k) = false := by
        intro l hl
        induction l with
        | nil => simp [dropColEntries] at hl
        | cons hd tl0 ih =>
          rcases hd with ⟨ek, et⟩
          simp only [dropColEntries] at hl
          by_cases heq : (ek == .lit k) = true
          · simp [heq] at hl; exact ⟨List.mem_cons_of_mem _ (ih hl).1, (ih hl).2⟩
          · simp [heq] at hl
            cases hl with
            | inl he =>
              subst he
              exact ⟨List.mem_cons_self, by
                cases hb : (ek == .lit k) with
                | false => rfl
                | true => exact False.elim (heq hb)⟩
            | inr hm => exact ⟨List.mem_cons_of_mem _ (ih hm).1, (ih hm).2⟩
      have hmem_orig := hmem_aux hp
      have hne_sym : (ColKey.lit k == p.1) = false := by
        cases hb : (ColKey.lit k == p.1)
        · rfl
        · have hk := LawfulBEq.eq_of_beq hb; rw [← hk, beq_self_eq_true] at hmem_orig; cases hmem_orig.2
      simp only [Schema.entries]
      rw [lookupColKey_dropColEntries]
      simp [hne_sym]
      exact hpres1 htl p hmem_orig.1
    · intro k2 t2 hlkOut
      simp only [Schema.entries] at hlkOut
      rw [lookupColKey_dropColEntries] at hlkOut ⊢
      cases heq : (ColKey.lit k == k2) with
      | true => simp [heq] at hlkOut
      | false =>
        simp [heq] at hlkOut ⊢
        exact hlk1 k2 t2 hlkOut
    · intro u2 htlS k1 t1 hnoneOut hlkDrop
      simp only [Schema.entries] at hnoneOut
      rw [lookupColKey_dropColEntries] at hnoneOut hlkDrop
      cases heq : (ColKey.lit k == k1) with
      | true => simp [heq] at hlkDrop
      | false =>
        simp [heq] at hnoneOut hlkDrop
        exact hsl1 u2 htlS k1 t1 hnoneOut hlkDrop

theorem tableDrop_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys outHints : List Ty}
    {rows outRows : List (List Expr)} {k : PString} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableDrop cols hintTys rows k = .ok (outCols, outHints, outRows))
    (hsepU : SepTy [] [] u = true)
    (hnmU : noSurfaceMeth u = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) outCols outHints outRows) (.table (.mk [] (.slush u) false)) := by
  have hfOut : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  unfold evalTableDrop at hev
  cases hfc : findColIdx cols k with
  | none => simp [hfc] at hev
  | some j =>
    simp [hfc] at hev
    obtain ⟨rfl, rfl, rfl⟩ := hev
    obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
    obtain ⟨hdD, hlD, hsD, hfD, hnD, hmD⟩ := dropIdxList_props j hdist hlen hsC hfC hnC
    have htRaw : HasType Δ D ST 0 [] [] []
        (.tableLit (some alloc) (dropIdxList j cols) (dropIdxList j hintTys) (rows.map (dropIdxList j)))
        (.table (.mk (((dropIdxList j cols).zip (dropIdxList j colTys)).map (fun (c, t) => (.lit c, t))) .closed true)) :=
      .t_tableLit hdD hlD hsD hfD hnD (dropIdxList_rows_typed j hrows)
    have hsRaw := hasType_sepTy htRaw rfl rfl
    obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
    have hcolSub : ∀ ct ∈ colTys, SepSub [] [] ct u := by
      intro ct hct
      obtain ⟨c0, hc0⟩ := mem_zip_of_mem_snd hlen hct
      have hm_es0 : (ColKey.lit c0, ct) ∈ (cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t)) :=
        List.mem_map.mpr ⟨(c0, ct), hc0, rfl⟩
      have hpw0 : pairwiseKeyApart [] (((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
        have hs0 := sepSchema_zip_lit_closed hdist hlen hsC hnC true
        simp only [SepSchema, Bool.and_eq_true] at hs0; exact hs0.1.1.1.1
      exact hsl1 u rfl (.lit c0) ct rfl (lookupColKey_of_mem_pairwise rfl hpw0 hm_es0)
    have hsch := sepSchemaSub_to_empty_slush hsRaw hsepU hnmU
      (fun t ht => by
        obtain ⟨⟨_, t'⟩, hm0, heq⟩ := List.mem_map.mp ht
        dsimp at heq; subst t'
        obtain ⟨⟨c0, t''⟩, hm_z, heq2⟩ := List.mem_map.mp hm0
        cases heq2
        have ht_in : t ∈ dropIdxList j colTys := by
          rw [← zip_snd_eq_of_len hlD]
          exact List.mem_map.mpr ⟨(c0, t), hm_z, rfl⟩
        exact hcolSub t (hmD t ht_in))
      .closed
    exact .t_subsumption htRaw hfOut (.sep_table hsch)

private theorem renameColNames_props (kOld kNew : PString) :
    ∀ {cols : List PString},
      distinctStrings cols = true →
      cols.contains kNew = false →
      distinctStrings (renameColNames kOld kNew cols) = true ∧
      (renameColNames kOld kNew cols).length = cols.length ∧
      (∀ x ∈ renameColNames kOld kNew cols, x = kNew ∨ x ∈ cols)
  | [], _, _ => ⟨rfl, rfl, fun _ hm => by cases hm⟩
  | c :: cs, hd, hnn => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [List.contains_cons, Bool.or_eq_false_iff] at hnn
    obtain ⟨hd', hl', hm'⟩ := renameColNames_props kOld kNew hd.2 hnn.2
    by_cases heq : (c == kOld) = true
    · have hc_old := LawfulBEq.eq_of_beq heq; subst hc_old
      have hnot_new : (renameColNames c kNew cs).contains kNew = false := by
        cases hc : (renameColNames c kNew cs).contains kNew with
        | false => rfl
        | true =>
          have hm_ren : kNew ∈ renameColNames c kNew cs := List.contains_iff_mem.mp hc
          have haux : ∀ {l : List PString}, l.contains c = false → l.contains kNew = false →
              kNew ∉ renameColNames c kNew l := by
            intro l hnc hnk hmem
            induction l with
            | nil => cases hmem
            | cons z zs ihz =>
              simp only [List.contains_cons, Bool.or_eq_false_iff] at hnc hnk
              have hzc : (z == c) = false := by
                cases hb : (z == c)
                · rfl
                · have hze := LawfulBEq.eq_of_beq hb; subst hze; simp at hnc
              simp only [renameColNames, hzc, Bool.false_eq_true, ↓reduceIte] at hmem
              cases List.mem_cons.mp hmem with
              | inl hz => subst hz; simp at hnk
              | inr hr => exact ihz hnc.2 hnk.2 hr
          exact False.elim (haux hd.1 hnn.2 hm_ren)
      refine ⟨by simp only [renameColNames, beq_self_eq_true, ↓reduceIte, distinctStrings, hnot_new, hd']; rfl,
        by simp [renameColNames, hl'],
        fun x hx => by
          simp only [renameColNames, beq_self_eq_true, ↓reduceIte] at hx
          cases List.mem_cons.mp hx with
          | inl hx_eq => exact Or.inl hx_eq
          | inr hx_in =>
            cases hm' x hx_in with
            | inl hn => exact Or.inl hn
            | inr hc_in => exact Or.inr (List.mem_cons_of_mem _ hc_in)⟩
    · have hnot_c : (renameColNames kOld kNew cs).contains c = false := by
        cases hc : (renameColNames kOld kNew cs).contains c with
        | false => rfl
        | true =>
          cases hm' c (List.contains_iff_mem.mp hc) with
          | inl hc_new => subst hc_new; simp at hnn
          | inr hc_cs => rw [list_contains_of_mem hc_cs] at hd; cases hd.1
      refine ⟨by simp only [renameColNames, heq, Bool.false_eq_true, ↓reduceIte, distinctStrings, hnot_c, hd']; rfl,
        by simp [renameColNames, heq, hl'],
        fun x hx => by
          simp only [renameColNames, heq, Bool.false_eq_true, ↓reduceIte] at hx
          cases List.mem_cons.mp hx with
          | inl hx_eq => subst hx_eq; exact Or.inr List.mem_cons_self
          | inr hx_in =>
            cases hm' x hx_in with
            | inl hn => exact Or.inl hn
            | inr hc_in => exact Or.inr (List.mem_cons_of_mem _ hc_in)⟩

private theorem zip_renameColNames_eq (kOld kNew : PString) :
    ∀ (cols : List PString) (colTys : List Ty),
      ((renameColNames kOld kNew cols).zip colTys).map (fun (c, t) => (.lit c, t)) =
        renameColEntries (.lit kOld) (.lit kNew) ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))
  | [], _ => rfl
  | _ :: _, [] => by simp [renameColNames, renameColEntries]
  | c :: cs, t :: ts => by
    have hbeq : (ColKey.lit c == ColKey.lit kOld) = (c == kOld) := by
      cases hb : (c == kOld) with
      | true => have h := LawfulBEq.eq_of_beq hb; subst h; simp
      | false =>
        cases hb2 : (ColKey.lit c == ColKey.lit kOld) with
        | false => rfl
        | true => have h := LawfulBEq.eq_of_beq hb2; cases h; simp at hb
    simp only [renameColNames, List.zip_cons_cons, List.map_cons, renameColEntries, hbeq]
    split <;> simp [zip_renameColNames_eq kOld kNew cs ts]

private theorem lookupColKey_renameColEntries {kOld kNew : ColKey} :
    ∀ {es : List (ColKey × Ty)},
      distinctColKeys (es.map Prod.fst) = true →
      lookupColKey es kNew = none →
      ∀ (k : ColKey),
        lookupColKey (renameColEntries kOld kNew es) k =
          if kNew == k then lookupColKey es kOld
          else if kOld == k then none
          else lookupColKey es k
  | [], _, _, k => by
    cases (kNew == k) <;> cases (kOld == k) <;> rfl
  | (ek, et) :: rest, hd, hnn, k => by
    simp only [List.map_cons, distinctColKeys, Bool.and_eq_true, Bool.not_eq_true'] at hd
    simp only [lookupColKey] at hnn
    have hek_not_new : (ek == kNew) = false := by
      cases hb : (ek == kNew)
      · rfl
      · simp [hb] at hnn
    simp only [hek_not_new, Bool.false_eq_true, ↓reduceIte] at hnn
    have ih := lookupColKey_renameColEntries (kOld := kOld) (kNew := kNew) hd.2 hnn k
    by_cases h1 : (ek == kOld) = true
    · have hek_old := LawfulBEq.eq_of_beq h1; subst hek_old
      by_cases hnk : (kNew == k) = true
      · simp [renameColEntries, lookupColKey, hnk]
      · by_cases hok : (ek == k) = true
        · simp [renameColEntries, lookupColKey, hnk, hok, ih]
        · simp [renameColEntries, lookupColKey, hnk, hok, ih]
    · by_cases hnk : (kNew == k) = true
      · have hkn := LawfulBEq.eq_of_beq hnk; subst hkn
        simp [renameColEntries, lookupColKey, h1, hek_not_new, ih]
      · by_cases hok : (kOld == k) = true
        · have hko := LawfulBEq.eq_of_beq hok; subst hko
          simp [renameColEntries, lookupColKey, h1, hnk, ih]
        · simp [renameColEntries, lookupColKey, h1, hnk, hok, ih]

private theorem renameColEntries_fst (kOld kNew : ColKey) :
    ∀ (es : List (ColKey × Ty)),
      (renameColEntries kOld kNew es).map Prod.fst =
        (es.map Prod.fst).map (fun ek => if ek == kOld then kNew else ek)
  | [] => rfl
  | (ek, _) :: rest => by
    by_cases h : (ek == kOld) = true <;>
      simp only [renameColEntries, List.map_cons, h, Bool.false_eq_true, ↓reduceIte, renameColEntries_fst kOld kNew rest]

theorem tableRename_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {kOld kNew : PString} {s : Schema} {ckOld ckNew : ColKey}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableRename cols kOld kNew = .ok outCols)
    (hsepS : SepSchema [] [] s = true)
    (his : (lookupColKey s.entries ckOld).isSome = true)
    (hap : KeyApartFromSchema [] [] ckNew s = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s))
    (hold : HasType Δ D ST 0 [] [] [] (.lit (.str kOld)) (.singStr ckOld))
    (hnew : HasType Δ D ST 0 [] [] [] (.lit (.str kNew)) (.singStr ckNew)) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) outCols hintTys rows)
      (.table (.mk (renameColEntries ckOld ckNew s.entries) s.tail s.ordered)) := by
  rcases s with ⟨es, tl, ord⟩
  have hsepOut : SepSchema [] [] (.mk (renameColEntries ckOld ckNew es) tl ord) = true :=
    hasType_sepTy (.t_tableRename_static hsepS his hap htbl hold hnew) rfl rfl
  have hfOut : freeFrom 0 0 0 (.table (.mk (renameColEntries ckOld ckNew es) tl ord)) = true :=
    hasType_freeFrom (.t_tableRename_static hsepS his hap htbl hold hnew) rfl
  obtain ⟨_, hcko, hvo⟩ := canonical_singStr rfl hold; cases hvo; subst hcko
  obtain ⟨_, hckn, hvn⟩ := canonical_singStr rfl hnew; cases hvn; subst hckn
  unfold evalTableRename at hev
  split at hev
  · cases hev
  · split at hev
    · cases hev
    · rename_i _ hnNew
      cases hev
      have hnotNew : cols.contains kNew = false := by
        cases hb : cols.contains kNew with
        | false => rfl
        | true => exact False.elim (hnNew hb)
      obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
      obtain ⟨hdR, hlR, _⟩ := renameColNames_props kOld kNew hdist hnotNew
      have htRaw : HasType Δ D ST 0 [] [] []
          (.tableLit (some alloc) (renameColNames kOld kNew cols) hintTys rows)
          (.table (.mk (renameColEntries (.lit kOld) (.lit kNew) ((cols.zip colTys).map (fun (c, t) => (.lit c, t)))) .closed true)) := by
        have ht := HasType.t_tableLit (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
          (alloc := some alloc) (cols := renameColNames kOld kNew cols) (hintTys := hintTys)
          (rows := rows) (colTys := colTys) hdR (hlR.trans hlen) hsC hfC hnC hrows
        rwa [zip_renameColNames_eq] at ht
      have hsRaw := hasType_sepTy htRaw rfl rfl
      obtain ⟨hord1, hpres1, hlk1, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
      have hpwS : pairwiseKeyApart [] (es.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.1.1
      have hpw0 : pairwiseKeyApart [] (((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
        have hs0 := sepSchema_zip_lit_closed hdist hlen hsC hnC true
        simp only [SepSchema, Bool.and_eq_true] at hs0; exact hs0.1.1.1.1
      have hnoneS_new : lookupColKey es (.lit kNew) = none := by
        cases hl : lookupColKey es (.lit kNew) with
        | none => rfl
        | some tn =>
          have hm := lookupColKey_mem hl
          simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hap
          have hka := hap.1 (.lit kNew, tn) hm
          simp [KeyApart] at hka
      have hnone0_new : lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) (.lit kNew) = none := by
        cases hl : lookupColKey ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) (.lit kNew) with
        | none => rfl
        | some tn =>
          obtain ⟨sc, hkeq, hsc_in, _⟩ := lookupColKey_zip_lit_mem hl
          cases hkeq
          rw [list_contains_of_mem hsc_in] at hnotNew; cases hnotNew
      have hdS := distinctColKeys_of_pairwise rfl hpwS
      have hd0 := distinctColKeys_of_pairwise rfl hpw0
      have hsch := sepSchemaSub_closed_of_spec hsRaw hsepOut hfOut ?_ ?_ ?_ ?_
      · exact .t_subsumption htRaw hfOut (.sep_table hsch)
      · intro hordS
        refine ⟨rfl, ?_⟩
        simp only [Schema.entries, renameColEntries_fst]
        rw [(hord1 hordS).2]
        rfl
      · intro htl p hp
        simp only [Schema.entries] at his ⊢
        rw [lookupColKey_renameColEntries hdS hnoneS_new]
        have hmem_aux : ∀ {l : List (ColKey × Ty)}, p ∈ renameColEntries (.lit kOld) (.lit kNew) l →
            p.1 = .lit kNew ∨ (p.1 ≠ .lit kOld ∧ p ∈ l) := by
          intro l hl
          induction l with
          | nil => simp [renameColEntries] at hl
          | cons hd tl0 ih =>
            rcases hd with ⟨ek, et⟩
            simp only [renameColEntries] at hl
            by_cases heq : (ek == .lit kOld) = true
            · simp [heq] at hl
              cases hl with
              | inl he => subst he; exact Or.inl rfl
              | inr hm =>
                cases ih hm with
                | inl hn => exact Or.inl hn
                | inr hrest => exact Or.inr ⟨hrest.1, List.mem_cons_of_mem _ hrest.2⟩
            · simp [heq] at hl
              cases hl with
              | inl he =>
                subst he
                exact Or.inr ⟨fun hko => by subst hko; simp at heq, List.mem_cons_self⟩
              | inr hm =>
                cases ih hm with
                | inl hn => exact Or.inl hn
                | inr hrest => exact Or.inr ⟨hrest.1, List.mem_cons_of_mem _ hrest.2⟩
        cases hmem_aux hp with
        | inl hnew_eq =>
          rw [hnew_eq]; simp [his]
        | inr horig =>
          cases hnk : (ColKey.lit kNew == p.1) with
          | true => simp [his]
          | false =>
            have hok : (ColKey.lit kOld == p.1) = false := by
              cases hb : (ColKey.lit kOld == p.1)
              · rfl
              · exact False.elim (horig.1 (LawfulBEq.eq_of_beq hb).symm)
            simp [hok]
            exact hpres1 htl p horig.2
      · intro k2 t2 hlkOut
        simp only [Schema.entries] at hlkOut
        rw [lookupColKey_renameColEntries hdS hnoneS_new] at hlkOut
        rw [lookupColKey_renameColEntries hd0 hnone0_new]
        cases hnk : (ColKey.lit kNew == k2) with
        | true =>
          simp [hnk] at hlkOut ⊢
          exact hlk1 (.lit kOld) t2 hlkOut
        | false =>
          cases hok : (ColKey.lit kOld == k2) with
          | true => simp [hnk, hok] at hlkOut
          | false =>
            simp [hnk, hok] at hlkOut ⊢
            exact hlk1 k2 t2 hlkOut
      · intro u2 htlS k1 t1 hnoneOut hlkRen
        simp only [Schema.entries] at his hnoneOut
        rw [lookupColKey_renameColEntries hdS hnoneS_new] at hnoneOut
        rw [lookupColKey_renameColEntries hd0 hnone0_new] at hlkRen
        cases hnk : (ColKey.lit kNew == k1) with
        | true =>
          simp [hnk] at hnoneOut
          rw [hnoneOut] at his; cases his
        | false =>
          cases hok : (ColKey.lit kOld == k1) with
          | true => simp [hnk, hok] at hlkRen
          | false =>
            simp [hnk, hok] at hnoneOut hlkRen
            exact hsl1 u2 htlS k1 t1 hnoneOut hlkRen

theorem tableRename_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys : List Ty} {rows : List (List Expr)}
    {kOld kNew : PString} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableRename cols kOld kNew = .ok outCols)
    (hsepU : SepTy [] [] u = true)
    (hnmU : noSurfaceMeth u = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] [] (.tableLit (some alloc) outCols hintTys rows) (.table (.mk [] (.slush u) false)) := by
  have hfOut : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  unfold evalTableRename at hev
  split at hev
  · cases hev
  · split at hev
    · cases hev
    · rename_i _ hnNew
      cases hev
      have hnotNew : cols.contains kNew = false := by
        cases hb : cols.contains kNew with
        | false => rfl
        | true => exact False.elim (hnNew hb)
      obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
      obtain ⟨hdR, hlR, _⟩ := renameColNames_props kOld kNew hdist hnotNew
      have htRaw : HasType Δ D ST 0 [] [] []
          (.tableLit (some alloc) (renameColNames kOld kNew cols) hintTys rows)
          (.table (.mk (((renameColNames kOld kNew cols).zip colTys).map (fun (c, t) => (.lit c, t))) .closed true)) :=
        .t_tableLit hdR (hlR.trans hlen) hsC hfC hnC hrows
      have hsRaw := hasType_sepTy htRaw rfl rfl
      obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
      have hcolSub : ∀ ct ∈ colTys, SepSub [] [] ct u := by
        intro ct hct
        obtain ⟨c0, hc0⟩ := mem_zip_of_mem_snd hlen hct
        have hm_es0 : (ColKey.lit c0, ct) ∈ (cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t)) :=
          List.mem_map.mpr ⟨(c0, ct), hc0, rfl⟩
        have hpw0 : pairwiseKeyApart [] (((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
          have hs0 := sepSchema_zip_lit_closed hdist hlen hsC hnC true
          simp only [SepSchema, Bool.and_eq_true] at hs0; exact hs0.1.1.1.1
        exact hsl1 u rfl (.lit c0) ct rfl (lookupColKey_of_mem_pairwise rfl hpw0 hm_es0)
      have hsch := sepSchemaSub_to_empty_slush hsRaw hsepU hnmU
        (fun t ht => by
          obtain ⟨⟨_, t'⟩, hm0, heq⟩ := List.mem_map.mp ht
          dsimp at heq; subst t'
          obtain ⟨⟨c0, t''⟩, hm_z, heq2⟩ := List.mem_map.mp hm0
          cases heq2
          have ht_in : t ∈ colTys := by
            rw [← zip_snd_eq_of_len (hlR.trans hlen)]
            exact List.mem_map.mpr ⟨(c0, t), hm_z, rfl⟩
          exact hcolSub t ht_in)
        .closed
      exact .t_subsumption htRaw hfOut (.sep_table hsch)

private theorem extractStrList_selectCols {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {vs : List Expr} {ks : List ColKey} {cs : List PString},
      HasTypeSelectCols Δ D ST 0 [] [] [] vs ks →
      extractStrList vs = some cs →
      ks = cs.map ColKey.lit
  | [], [], _, .nil, hex => by simp [extractStrList] at hex; subst hex; rfl
  | e :: es, k :: ks, _, .cons he hrest, hex => by
    have ⟨s, he_eq⟩ : ∃ s, e = .lit (.str s) := by
      cases e with
      | lit l =>
        cases l with
        | str s => exact ⟨s, rfl⟩
        | _ => simp [extractStrList] at hex
      | _ => simp [extractStrList] at hex
    subst he_eq
    obtain ⟨s', hck, hveq⟩ := canonical_singStr rfl he
    cases hveq; subst hck
    simp only [extractStrList] at hex
    cases hex' : extractStrList es with
    | none => simp [hex'] at hex
    | some ss =>
      simp [hex'] at hex; subst hex
      exact congrArg (ColKey.lit s :: ·) (extractStrList_selectCols hrest hex')

private theorem selectLookupCols_spec {es : List (ColKey × Ty)} :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols es ks = some outEs →
      outEs.map Prod.fst = ks ∧
      (∀ k t, (k, t) ∈ outEs → lookupColKey es k = some t)
  | [], _, hs => by
    simp [selectLookupCols] at hs; subst hs
    exact ⟨rfl, fun _ _ hm => by cases hm⟩
  | k :: ks, _, hs => by
    simp only [selectLookupCols] at hs
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at hs
    | some t0 =>
      cases hrest : selectLookupCols es ks with
      | none => simp [hlk, hrest] at hs
      | some rest =>
        simp [hlk, hrest] at hs; subst hs
        obtain ⟨hfst, hmem⟩ := selectLookupCols_spec hrest
        refine ⟨congrArg (k :: ·) hfst, fun k' t' hm => ?_⟩
        cases List.mem_cons.mp hm with
        | inl he => cases he; exact hlk
        | inr hr => exact hmem k' t' hr

theorem tableSelect_static_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys outHints : List Ty}
    {rows outRows : List (List Expr)} {vs : List Expr}
    {s : Schema} {ks : List ColKey} {outEs : List (ColKey × Ty)}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableSelect cols hintTys rows vs = .ok (outCols, outHints, outRows))
    (hsepS : SepSchema [] [] s = true)
    (hne : vs ≠ [])
    (hpw : pairwiseKeyApart [] ks = true)
    (hsel : selectLookupCols s.entries ks = some outEs)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table s))
    (hcols : HasTypeSelectCols Δ D ST 0 [] [] [] vs ks) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) outCols outHints outRows)
      (.table (.mk outEs .closed true)) := by
  have hsepOut : SepSchema [] [] (.mk outEs .closed true) = true :=
    hasType_sepTy (.t_tableSelect_static hsepS hne hpw hsel htbl hcols) rfl rfl
  have hfOut : freeFrom 0 0 0 (.table (.mk outEs .closed true)) = true :=
    hasType_freeFrom (.t_tableSelect_static hsepS hne hpw hsel htbl hcols) rfl
  unfold evalTableSelect at hev
  cases hex : extractStrList vs with
  | none => simp [hex] at hev
  | some cs =>
    simp only [hex] at hev
    split at hev
    · cases hev
    · rename_i hcond
      have hdistCs : distinctStrings cs = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
        cases hb : distinctStrings cs with
        | true => rfl
        | false => exact False.elim (hcond.2 hb)
      cases hevc : evalTableColIdxs cols cs with
      | none => simp [hevc] at hev
      | some idxs =>
        simp only [hevc] at hev
        cases hpr : projectRows rows idxs with
        | none => simp [hpr] at hev
        | some outRs =>
          simp only [hpr, Except.ok.injEq, Prod.mk.injEq] at hev
          obtain ⟨rfl, _, rfl⟩ := hev
          have hks_eq := extractStrList_selectCols hcols hex
          subst hks_eq
          obtain ⟨houtEs_fst, houtEs_mem⟩ := selectLookupCols_spec hsel
          obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
          obtain ⟨outTys, hprojT, hlenOut, hsOut, hfOutT, hnOut, _, _, hlkProj⟩ :=
            evalTableColIdxs_projectTys hlen hsC hfC hnC hevc
          have houtRowsTyped := projectRows_typed hprojT hrows hpr
          have htRaw : HasType Δ D ST 0 [] [] []
              (.tableLit (some alloc) cs outHints outRs)
              (.table (.mk ((cs.zip outTys).map (fun (c, t) => (.lit c, t))) .closed true)) :=
            .t_tableLit hdistCs hlenOut hsOut hfOutT hnOut houtRowsTyped
          have hsRaw := hasType_sepTy htRaw rfl rfl
          obtain ⟨_, _, hlk1, _⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
          have hfstRaw : ((cs.zip outTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cs.map ColKey.lit := by
            rw [List.map_map]
            have hfn : (Prod.fst ∘ fun (p : PString × Ty) => (ColKey.lit p.1, p.2)) = ColKey.lit ∘ Prod.fst := rfl
            rw [hfn, ← List.map_map, zip_fst_eq_of_len hlenOut]
          have hsch := sepSchemaSub_closed_of_spec hsRaw hsepOut hfOut
            (fun _ => ⟨rfl, hfstRaw.trans houtEs_fst.symm⟩)
            (fun _ p hp => by
              have hk_in : p.1 ∈ outEs.map Prod.fst :=
                houtEs_fst.symm ▸ hfstRaw ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
              obtain ⟨⟨k2, v2⟩, hm2, heq⟩ := List.mem_map.mp hk_in
              dsimp at heq; subst heq
              exact isSome_lookupColKey_of_mem (p := (p.1, v2)) hm2)
            (fun k2 t2 hlkOutEs => by
              have hlkS := houtEs_mem k2 t2 (lookupColKey_mem hlkOutEs)
              obtain ⟨t1, hlk0_1, hsub_1⟩ := hlk1 k2 t2 hlkS
              have hk2_in : k2 ∈ cs.map ColKey.lit :=
                houtEs_fst ▸ List.mem_map.mpr ⟨(k2, t2), lookupColKey_mem hlkOutEs, rfl⟩
              obtain ⟨sc, hsc_in, rfl⟩ := List.mem_map.mp hk2_in
              have hsc_in_raw : ColKey.lit sc ∈ ((cs.zip outTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst :=
                hfstRaw.symm ▸ List.mem_map.mpr ⟨sc, hsc_in, rfl⟩
              obtain ⟨⟨_, ct_raw⟩, hm_raw, hkeq⟩ := List.mem_map.mp hsc_in_raw
              dsimp at hkeq; subst hkeq
              have hpwRaw := hfstRaw ▸ pairwiseKeyApart_map_lit hdistCs
              have hlkRaw := lookupColKey_of_mem_pairwise rfl hpwRaw hm_raw
              have hlk0_proj := hlkProj sc ct_raw hdistCs hlkRaw
              rw [hlk0_1] at hlk0_proj; cases hlk0_proj
              exact ⟨t1, hlkRaw, hsub_1⟩)
            (fun _ htl => by cases htl)
          exact .t_subsumption htRaw hfOut (.sep_table hsch)

theorem tableSelect_slush_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {id alloc : Nat} {cols outCols : List PString} {hintTys outHints : List Ty}
    {rows outRows : List (List Expr)} {vs : List Expr} {u : Ty}
    (hrowsV : ∀ r ∈ rows, ∀ v ∈ r, isVal v = true)
    (hev : evalTableSelect cols hintTys rows vs = .ok (outCols, outHints, outRows))
    (hsepU : SepTy [] [] u = true)
    (hnmU : noSurfaceMeth u = true)
    (htbl : HasType Δ D ST 0 [] [] [] (.tableLit (some id) cols hintTys rows) (.table (.mk [] (.slush u) false))) :
    HasType Δ D ST 0 [] [] []
      (.tableLit (some alloc) outCols outHints outRows)
      (.table (.mk [] (.slush u) false)) := by
  have hfOut : freeFrom 0 0 0 (.table (.mk [] (.slush u) false)) = true := hasType_freeFrom htbl rfl
  unfold evalTableSelect at hev
  cases hex : extractStrList vs with
  | none => simp [hex] at hev
  | some cs =>
    simp only [hex] at hev
    split at hev
    · cases hev
    · rename_i hcond
      have hdistCs : distinctStrings cs = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
        cases hb : distinctStrings cs with
        | true => rfl
        | false => exact False.elim (hcond.2 hb)
      cases hevc : evalTableColIdxs cols cs with
      | none => simp [hevc] at hev
      | some idxs =>
        simp only [hevc] at hev
        cases hpr : projectRows rows idxs with
        | none => simp [hpr] at hev
        | some outRs =>
          simp only [hpr, Except.ok.injEq, Prod.mk.injEq] at hev
          obtain ⟨rfl, _, rfl⟩ := hev
          obtain ⟨colTys, hdist, hlen, hsC, hfC, hnC, hrows, hsub1⟩ := tableLit_val_inv hrowsV htbl
          obtain ⟨outTys, hprojT, hlenOut, hsOut, hfOutT, hnOut, _, hmOutTys, _⟩ :=
            evalTableColIdxs_projectTys hlen hsC hfC hnC hevc
          have houtRowsTyped := projectRows_typed hprojT hrows hpr
          have htRaw : HasType Δ D ST 0 [] [] []
              (.tableLit (some alloc) cs outHints outRs)
              (.table (.mk ((cs.zip outTys).map (fun (c, t) => (.lit c, t))) .closed true)) :=
            .t_tableLit hdistCs hlenOut hsOut hfOutT hnOut houtRowsTyped
          have hsRaw := hasType_sepTy htRaw rfl rfl
          obtain ⟨_, _, _, hsl1⟩ := sepSchemaRel_closed_spec (sepSub_table_inv hsub1)
          have hcolSub : ∀ ct ∈ colTys, SepSub [] [] ct u := by
            intro ct hct
            obtain ⟨c0, hc0⟩ := mem_zip_of_mem_snd hlen hct
            have hm_es0 : (ColKey.lit c0, ct) ∈ (cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t)) :=
              List.mem_map.mpr ⟨(c0, ct), hc0, rfl⟩
            have hpw0 : pairwiseKeyApart [] (((cols.zip colTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
              have hs0 := sepSchema_zip_lit_closed hdist hlen hsC hnC true
              simp only [SepSchema, Bool.and_eq_true] at hs0; exact hs0.1.1.1.1
            exact hsl1 u rfl (.lit c0) ct rfl (lookupColKey_of_mem_pairwise rfl hpw0 hm_es0)
          have hsch := sepSchemaSub_to_empty_slush hsRaw hsepU hnmU
            (fun t ht => by
              obtain ⟨⟨_, t'⟩, hm0, heq⟩ := List.mem_map.mp ht
              dsimp at heq; subst t'
              obtain ⟨⟨c0, t''⟩, hm_z, heq2⟩ := List.mem_map.mp hm0
              cases heq2
              have ht_in : t ∈ outTys := by
                rw [← zip_snd_eq_of_len hlenOut]
                exact List.mem_map.mpr ⟨(c0, t), hm_z, rfl⟩
              exact hcolSub t (hmOutTys t ht_in))
            .closed
          exact .t_subsumption htRaw hfOut (.sep_table hsch)

private theorem sepSub_substTy0 {argTy b1 b2 : Ty}
    (hsepA : SepTy [] [] argTy = true)
    (hnmA : noSurfaceMeth argTy = true)
    (hsub : SepSub [] [] b1 b2) :
    SepSub [] [] (substTy0 argTy b1) (substTy0 argTy b2) :=
  sepSub_substAll hsub (substTyEnv0 argTy) ColKey.kvar idRowSubst (allSubstValid_substTy0 rfl hsepA hnmA)

private theorem sepSub_substKey0 {av : List ColKey} {k : ColKey} {b1 b2 : Ty}
    (hap : av.all (KeyApart [] k) = true)
    (hsub : SepSub [shiftKeyList 1 av] [] b1 b2) :
    SepSub [] [] (substKey0 k b1) (substKey0 k b2) :=
  sepSub_substAll hsub Ty.tvar (substKeyEnv0 k) idRowSubst (allSubstValid_substKey0 rfl hap)

private theorem sepSub_substRow0 {av : List ColKey} {sch : Schema} {b1 b2 : Ty}
    (hsepSch : SepSchema [] [] sch = true)
    (hap : av.all (fun ak => KeyApartFromSchema [] [] ak sch) = true)
    (hsub : SepSub [] [av] b1 b2) :
    SepSub [] [] (substRow0 sch b1) (substRow0 sch b2) :=
  sepSub_substAll hsub Ty.tvar ColKey.kvar (substRowEnv0 sch) (allSubstValid_substRow0 rfl hsepSch hap)

private theorem sepCovList_getElem? {ts1 ts2 : List Ty} :
    ∀ {idx : Nat} {t1 t2 : Ty},
      SepCovList [] [] ts1 ts2 →
      ts1[idx]? = some t1 →
      ts2[idx]? = some t2 →
      SepSub [] [] t1 t2
  | 0, _, _, .cons h _, h1, h2 => by cases h1; cases h2; exact h
  | _ + 1, _, _, .cons _ hs, h1, h2 => sepCovList_getElem? hs h1 h2

private theorem instantiateVariantFields_cov {Δ : Adts} {adt : AdtDecl} {vdecl : VariantDecl}
    {cTyArgs tyArgs : List Ty}
    (hwfAdts : WfAdts Δ)
    (hadt : adt ∈ Δ)
    (hvar : vdecl ∈ adt.variants)
    (hlen1 : cTyArgs.length = adt.variances.length)
    (hlen2 : tyArgs.length = adt.variances.length)
    (hsep1 : SepTyList [] [] cTyArgs = true)
    (hsep2 : SepTyList [] [] tyArgs = true)
    (hnm1 : noSurfaceMethList cTyArgs = true)
    (hnm2 : noSurfaceMethList tyArgs = true)
    (hf2 : freeFromList 0 0 0 tyArgs = true)
    (hdas : SepDataArgs [] [] (adt.variances.zip cTyArgs) (adt.variances.zip tyArgs)) :
    freeFromList 0 0 0 (instantiateVariantFields vdecl tyArgs) = true ∧
    SepCovList [] [] (instantiateVariantFields vdecl cTyArgs) (instantiateVariantFields vdecl tyArgs) := by
  have hfInst : freeFromList 0 0 0 (instantiateVariantFields vdecl tyArgs) = true :=
    freeFromList_substTyList_any hf2 (fun p hp =>
      hlen2 ▸ wfTy_to_freeFrom (wfAdts_variant_field_props hwfAdts hadt hvar hp).1)
  refine ⟨hfInst, ?_⟩
  unfold instantiateVariantFields
  have haux : ∀ {fs : List (PString × Ty)}, (∀ p ∈ fs, p ∈ vdecl.fields) →
      SepCovList [] [] (fs.map (fun (_, ft) => substTyList cTyArgs ft))
                       (fs.map (fun (_, ft) => substTyList tyArgs ft)) := by
    intro fs hsub
    induction fs with
    | nil => exact .nil
    | cons hd tl ih =>
      rcases hd with ⟨fnm, ft⟩
      obtain ⟨hwfFt, _, hchkFt⟩ := wfAdts_variant_field_props hwfAdts hadt hvar (hsub (fnm, ft) List.mem_cons_self)
      have hsubOne := variance_substTyList_sepSub hlen1.symm hlen2.symm hsep1 hsep2 hnm1 hnm2 hwfFt hdas hchkFt
      exact .cons hsubOne (ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)))
  exact haux (fun _ hp => hp)

private theorem sigRecTys_getElem? {sig : List RecSig} {idx : Nat}
    {pbs : List PolyBinder} {ps : List Ty} {rt : Ty}
    (h : sig[idx]? = some (pbs, ps, rt)) :
    (sigRecTys sig)[idx]? = some (wrapPolyBinders pbs (.arrow ps rt)) := by
  simp [sigRecTys, h]

private theorem getElem?_append_singleton_self {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem wellTypedStore_append {Δ : Adts} {D : Defs} {ST : StoreTy} {σ : Store}
    {ct0 : CellTy} {cell0 : StoreCell}
    (hwt : WellTypedStore Δ D ST σ)
    (hc0 : WellTypedCell Δ D (ST ++ [ct0]) ct0 cell0) :
    WellTypedStore Δ D (ST ++ [ct0]) (σ ++ [cell0]) := by
  refine ⟨by simp [hwt.1], fun loc ct hloc => ?_⟩
  rw [List.getElem?_append] at hloc
  split at hloc
  · rename_i hlt
    obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc ct hloc
    have hltσ : loc < σ.length := hwt.1 ▸ hlt
    exact ⟨cell, by rw [List.getElem?_append_left hltσ]; exact hσloc,
      wellTypedCell_storeExt (storeTyExt_append ST [ct0]) hwtc⟩
  · rename_i hge
    cases hd : loc - ST.length with
    | zero =>
      have heqLoc : loc = ST.length := by omega
      subst heqLoc
      rw [hd] at hloc; simp at hloc; subst hloc
      exact ⟨cell0, by rw [hwt.1, getElem?_append_singleton_self], hc0⟩
    | succ m =>
      rw [hd] at hloc; simp at hloc

private theorem wellTypedStore_set {Δ : Adts} {D : Defs} {ST : StoreTy} {σ : Store}
    {loc : Nat} {ct0 : CellTy} {cell0 : StoreCell}
    (hwt : WellTypedStore Δ D ST σ)
    (hloc0 : ST[loc]? = some ct0)
    (hc0 : WellTypedCell Δ D ST ct0 cell0) :
    WellTypedStore Δ D ST (σ.set loc cell0) := by
  have hltST : loc < ST.length := by
    cases h : decide (loc < ST.length) with
    | true => exact of_decide_eq_true h
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false h))] at hloc0
      cases hloc0
  have hltσ : loc < σ.length := hwt.1 ▸ hltST
  refine ⟨by rw [List.length_set, hwt.1], fun i ct hi => ?_⟩
  by_cases heq : loc = i
  · subst heq
    rw [hloc0] at hi; cases hi
    exact ⟨cell0, List.getElem?_set_self hltσ, hc0⟩
  · obtain ⟨cell, hσi, hci⟩ := hwt.2 i ct hi
    exact ⟨cell, by rw [List.getElem?_set_ne heq]; exact hσi, hci⟩

private theorem hasTypeFields_storeExt {Δ : Adts} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST tvars ΓK ΓR Γ fs fts →
      HasTypeFields Δ D ST' tvars ΓK ΓR Γ fs fts
  | _, _, _, _, [], [], .nil => .nil
  | _, _, _, _, _ :: _, _ :: _, .cons h hs => .cons (hasType_storeExt hext h) (hasTypeFields_storeExt hext hs)

private theorem hasTypeRows_storeExt {Δ : Adts} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {rows : List (List Expr)} {colTys : List Ty},
      HasTypeRows Δ D ST tvars ΓK ΓR Γ rows colTys →
      HasTypeRows Δ D ST' tvars ΓK ΓR Γ rows colTys
  | _, _, _, _, [], _, .nil => .nil
  | _, _, _, _, _ :: _, _, .cons h hs => .cons (hasTypeArgs_storeExt hext h) (hasTypeRows_storeExt hext hs)

private theorem hasTypeSelectCols_storeExt {Δ : Adts} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {es : List Expr} {ks : List ColKey},
      HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ es ks →
      HasTypeSelectCols Δ D ST' tvars ΓK ΓR Γ es ks
  | _, _, _, _, [], [], .nil => .nil
  | _, _, _, _, _ :: _, _ :: _, .cons h hs => .cons (hasType_storeExt hext h) (hasTypeSelectCols_storeExt hext hs)

private theorem hasTypeBranches_storeExt {Δ : Adts} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} {branches : List (Nat × Expr)},
      HasTypeBranches Δ D ST tvars ΓK ΓR Γ adt tyArgs retTy branches →
      HasTypeBranches Δ D ST' tvars ΓK ΓR Γ adt tyArgs retTy branches
  | _, _, _, _, _, _, _, [], .nil => .nil
  | _, _, _, _, _, _, _, _ :: _, .cons hvar hb hbs =>
    .cons hvar (hasType_storeExt hext hb) (hasTypeBranches_storeExt hext hbs)

private theorem hasTypeArgs_replicate {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {t : Ty}
    (hv : HasType Δ D ST 0 [] [] [] v t) :
    ∀ (cnt : Nat),
      HasTypeArgs Δ D ST 0 [] [] [] (List.replicate cnt v) (List.replicate (List.replicate cnt v).length t)
  | 0 => .nil
  | n + 1 => by
    simp only [List.replicate, List.length_cons, List.length_replicate]
    have ih := hasTypeArgs_replicate hv n
    rw [List.length_replicate] at ih
    exact .cons hv ih

private theorem isVal_replicate {v : Expr} (hv : isVal v = true) :
    ∀ {cnt : Nat} {x : Expr}, x ∈ List.replicate cnt v → isVal x = true
  | 0, _, hm => by simp at hm
  | _ + 1, _, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hv
    | inr h => exact isVal_replicate hv h

private theorem isVal_list_set {v : Expr} (hv : isVal v = true) :
    ∀ {vs : List Expr} (i : Nat), (∀ x ∈ vs, isVal x = true) → ∀ x ∈ vs.set i v, isVal x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: rest, 0, hvs, x, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hv
    | inr h => exact hvs x (List.mem_cons_of_mem _ h)
  | u :: rest, j + 1, hvs, x, hm => by
    cases List.mem_cons.mp hm with
    | inl h => rw [h]; exact hvs u List.mem_cons_self
    | inr h => exact isVal_list_set hv j (fun y hy => hvs y (List.mem_cons_of_mem _ hy)) x h

private theorem hasTypeArgs_list_set {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {t0 : Ty}
    (hv : HasType Δ D ST 0 [] [] [] v t0) :
    ∀ {vs : List Expr} (i : Nat),
      HasTypeArgs Δ D ST 0 [] [] [] vs (List.replicate vs.length t0) →
      HasTypeArgs Δ D ST 0 [] [] [] (vs.set i v) (List.replicate (vs.set i v).length t0)
  | [], _, .nil => .nil
  | _ :: rest, 0, .cons _ hrest => by
    simp only [List.set, List.length_cons, List.replicate]
    exact .cons hv hrest
  | _ :: rest, j + 1, .cons hx hrest => by
    simp only [List.set, List.length_cons, List.replicate]
    have ih := hasTypeArgs_list_set hv j hrest
    exact .cons hx ih

private theorem replicate_getElem? {α : Type} (a : α) :
    ∀ (n i : Nat), i < n → (List.replicate n a)[i]? = some a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, j + 1, h => replicate_getElem? a m j (Nat.lt_of_succ_lt_succ h)

private theorem evalRawArrayGet_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {t0 : Ty}
    {vs : List Expr} {nv : NumVal} {v : Expr}
    (hvsTy : HasTypeArgs Δ D ST 0 [] [] [] vs (List.replicate vs.length t0))
    (hev : evalRawArrayGet vs nv = .ok v) :
    HasType Δ D ST 0 [] [] [] v t0 := by
  unfold evalRawArrayGet at hev
  cases hchk : checkExactIndex nv vs.length with
  | error _ => rw [hchk] at hev; cases hev
  | ok i =>
    rw [hchk] at hev; simp only at hev
    cases hget : vs[i]? with
    | none => rw [hget] at hev; cases hev
    | some w =>
      rw [hget] at hev; cases hev
      have hlt : i < vs.length := by
        cases h : decide (i < vs.length) with
        | true => exact of_decide_eq_true h
        | false =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false h))] at hget
          cases hget
      exact hasTypeArgs_get? hvsTy hget (replicate_getElem? t0 vs.length i hlt)

private theorem step_err_store_eq {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {out : StepOutcome} (hs : Step Δ D σ alloc e σ' alloc' out) :
    ∀ {err optV}, out = .err err optV → σ' = σ := by
  induction hs <;> intro _ _ hout <;> cases hout <;> try rfl
  all_goals (rename_i ih; exact ih rfl)

private theorem not_isValList_of_false {e : Expr} (he : isVal e = false) :
    ∀ (vs rest : List Expr), isValList (vs ++ e :: rest) = false
  | [], _ => by simp [isValList, he]
  | _ :: vs, rest => by simp [isValList, not_isValList_of_false he vs rest]

private theorem not_isValFields_of_false {k : PString} {e : Expr} (he : isVal e = false) :
    ∀ (vfs rest : List (PString × Expr)), isValFields (vfs ++ (k, e) :: rest) = false
  | [], _ => by simp [isValFields, he]
  | (_, _) :: vfs, rest => by simp [isValFields, not_isValFields_of_false he vfs rest]

private theorem not_isValRows_of_false {e : Expr} (he : isVal e = false) :
    ∀ (vrows : List (List Expr)) (vs restCells : List Expr) (restRows : List (List Expr)),
      isValRows (vrows ++ (vs ++ e :: restCells) :: restRows) = false
  | [], vs, restCells, _ => by simp [isValRows, not_isValList_of_false he vs restCells]
  | _ :: vrows, vs, restCells, restRows => by
    simp [isValRows, not_isValRows_of_false he vrows vs restCells restRows]

private theorem isVal_tuple_false {optId : Option Nat} {es : List Expr}
    (h : isValList es = false) : isVal (.tuple optId es) = false := by
  cases optId <;> simp [isVal, h]

private theorem isVal_record_false {optId : Option Nat} {fs : List (PString × Expr)}
    (h : isValFields fs = false) : isVal (.record optId fs) = false := by
  cases optId <;> simp [isVal, h]

private theorem isVal_rowLit_false {optId : Option Nat} {fs : List (PString × Expr)}
    (h : isValFields fs = false) : isVal (.rowLit optId fs) = false := by
  cases optId <;> simp [isVal, h]

private theorem isVal_tableLit_false {optId : Option Nat} {cols : List PString} {tys : List Ty}
    {rows : List (List Expr)}
    (h : isValRows rows = false) : isVal (.tableLit optId cols tys rows) = false := by
  cases optId <;> simp [isVal, h]

private theorem isVal_adtCtor_false {a v : Nat} {ts : List Ty} {optId : Option Nat} {es : List Expr}
    (h : isValList es = false) : isVal (.adtCtor a v ts optId es) = false := by
  cases optId <;> simp [isVal, h]

theorem step_not_val {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {out : StepOutcome} (hs : Step Δ D σ alloc e σ' alloc' out) : isVal e = false := by
  induction hs with
  | s_fold_step _ ih | s_fold_err _ ih => exact ih
  | s_tuple_elem_step _ _ ih | s_tuple_elem_err _ _ ih =>
    exact isVal_tuple_false (not_isValList_of_false ih _ _)
  | s_record_field_step _ _ ih | s_record_field_err _ _ ih =>
    exact isVal_record_false (not_isValFields_of_false ih _ _)
  | s_rowLit_field_step _ _ ih | s_rowLit_field_err _ _ ih =>
    exact isVal_rowLit_false (not_isValFields_of_false ih _ _)
  | s_tableLit_cell_step _ _ _ ih | s_tableLit_cell_err _ _ _ ih =>
    exact isVal_tableLit_false (not_isValRows_of_false ih _ _ _ _)
  | s_adtCtor_arg_step _ _ ih | s_adtCtor_arg_err _ _ ih =>
    exact isVal_adtCtor_false (not_isValList_of_false ih _ _)
  | _ => rfl

set_option maxHeartbeats 2000000 in
private theorem step_err_some_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {σ σ' : Store} {alloc alloc' : Nat} {e : Expr} {T : Ty} {err : DynErr} {v : Expr}
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' (.err err (some v))) :
    isVal v = true ∧ HasType Δ D ST 0 [] [] [] v .top := by
  suffices hmain : ∀ {tvars ΓK ΓR Γ e0 U},
      HasType Δ D ST tvars ΓK ΓR Γ e0 U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 err0 v0}, Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top from
    hmain ht rfl rfl rfl rfl hs
  intro tvars ΓK ΓR Γ e0 U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e0 _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 err0 v0}, Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top)
    (fun tvars ΓK ΓR Γ es _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 vs e0 rest err0 v0}, es = vs ++ e0 :: rest →
        Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top)
    (fun tvars ΓK ΓR Γ fs _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 vfs k e0 rest err0 v0}, fs = vfs ++ (k, e0) :: rest →
        Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top)
    (fun tvars ΓK ΓR Γ rows _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 vrows vs e0 restCells restRows err0 v0},
        rows = vrows ++ (vs ++ e0 :: restCells) :: restRows →
        Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top)
    (fun tvars ΓK ΓR Γ es _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ1 σ2 a1 a2 vs e0 rest err0 v0}, es = vs ++ e0 :: rest →
        Step Δ D σ1 a1 e0 σ2 a2 (.err err0 (some v0)) →
        isVal v0 = true ∧ HasType Δ D ST 0 [] [] [] v0 .top)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_bvar => intros; rename_i hs0; cases hs0
  case t_gvar => intros; rename_i hs0; cases hs0
  case t_lit_num => intros; rename_i hs0; cases hs0
  case t_lit_str => intros; rename_i hs0; cases hs0
  case t_lit_bool => intros; rename_i hs0; cases hs0
  case t_lit_nothing => intros; rename_i hs0; cases hs0
  case t_lam => intros; rename_i hs0; cases hs0
  case t_recLam => intros; rename_i hs0; cases hs0
  case t_letrec => intros; rename_i hs0; cases hs0
  case t_methVal => intros; rename_i hs0; cases hs0
  case t_tyLam => intros; rename_i hs0; cases hs0
  case t_tyApp =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tyApp_err hse => exact ihe rfl rfl rfl rfl hse
  case t_keyLam => intros; rename_i hs0; cases hs0
  case t_keyApp =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_keyApp_err hse => exact ihe rfl rfl rfl rfl hse
  case t_rowLam => intros; rename_i hs0; cases hs0
  case t_rowApp =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_rowApp_err hse => exact ihe rfl rfl rfl rfl hse
  case t_fold =>
    intro _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_fold_err hse => exact ihe rfl rfl rfl rfl hse
  case t_unfold =>
    intro _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_unfold_err hse => exact ihe rfl rfl rfl rfl hse
  case t_tuple =>
    intro _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tuple_elem_err _ hse => exact ihArgs rfl rfl rfl rfl rfl hse
  case t_tupleGet =>
    intro _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tupleGet_err hse => exact ihe rfl rfl rfl rfl hse
  case t_record =>
    intro _ _ _ _ _ _ _ _ _ ihFs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_record_field_err _ hse => exact ihFs rfl rfl rfl rfl rfl hse
  case t_record_val =>
    intro _ _ _ _ _ _ _ _ hvf; intros; rename_i hs0
    have hns := val_no_step hs0
    simp [isVal, hvf] at hns
  case t_getField =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_getField_err hse => exact ihe rfl rfl rfl rfl hse
  case t_getFieldDirect =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_getFieldDirect_err hse => exact ihe rfl rfl rfl rfl hse
  case t_getField_meth =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_getField_err hse => exact ihe rfl rfl rfl rfl hse
  case t_getField_open =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_getField_err hse => exact ihe rfl rfl rfl rfl hse
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihBase ihUpds htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_recExtend_base_err hsb => exact ihBase rfl rfl rfl rfl hsb
    | s_recExtend_upd_err _ _ hsu => exact ihUpds rfl rfl rfl rfl rfl hsu
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihBase ihUpds htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_recExtend_base_err hsb => exact ihBase rfl rfl rfl rfl hsb
    | s_recExtend_upd_err _ _ hsu => exact ihUpds rfl rfl rfl rfl rfl hsu
  case t_instFields =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_instFields_err hse => exact ihe rfl rfl rfl rfl hse
  case t_rowLit =>
    intro _ _ _ _ _ _ _ _ _ _ ihFs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_rowLit_field_err _ hse => exact ihFs rfl rfl rfl rfl rfl hse
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihCol ihVal htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowLit1_col_err hsc => exact ihCol rfl rfl rfl rfl hsc
    | s_rowLit1_val_err _ hsv => exact ihVal rfl rfl rfl rfl hsv
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ _ _ _ ihCol ihVal htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowLit1_col_err hsc => exact ihCol rfl rfl rfl rfl hsc
    | s_rowLit1_val_err _ hsv => exact ihVal rfl rfl rfl rfl hsv
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihRow ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_err hsr => exact ihRow rfl rfl rfl rfl hsr
    | s_rowGet_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_err hsr => exact ihRow rfl rfl rfl rfl hsr
    | s_rowGet_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihRow ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_err hsr => exact ihRow rfl rfl rfl rfl hsr
    | s_rowGet_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowHas_row_err hsr => exact ihRow rfl rfl rfl rfl hsr
    | s_rowHas_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_rowColCount_err hsr => exact ihRow rfl rfl rfl rfl hsr
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihRow ihIdx htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowColNameN_row_err hsr => exact ihRow rfl rfl rfl rfl hsr
    | s_rowColNameN_idx_err _ hsi => exact ihIdx rfl rfl rfl rfl hsi
  case t_tableLit =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihRows htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableLit_cell_err _ _ hse => exact ihRows rfl rfl rfl rfl rfl hse
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableEmpty1_err hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ _ _ _ _ ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableEmpty1_err hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ _ ihRow htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableEmptyFromRow_err hsr => exact ihRow rfl rfl rfl rfl hsr
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableLen_err hst => exact ihTbl rfl rfl rfl rfl hst
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableColCount_err hst => exact ihTbl rfl rfl rfl rfl hst
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableColNameN_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableColNameN_idx_err _ hsi => exact ihIdx rfl rfl rfl rfl hsi
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihIdx htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRowN_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableRowN_idx_err _ hsi => exact ihIdx rfl rfl rfl rfl hsi
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableCell_ridx_err _ hsr => exact ihRIdx rfl rfl rfl rfl hsr
    | s_tableCell_col_err _ _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableCell_ridx_err _ hsr => exact ihRIdx rfl rfl rfl rfl hsr
    | s_tableCell_col_err _ _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableCell_ridx_err _ hsr => exact ihRIdx rfl rfl rfl rfl hsr
    | s_tableCell_col_err _ _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihRIdx ihCIdx htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCellIndex_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableCellIndex_ridx_err _ hsr => exact ihRIdx rfl rfl rfl rfl hsr
    | s_tableCellIndex_cidx_err _ _ hsc => exact ihCIdx rfl rfl rfl rfl hsc
  case t_tableRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRow_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableRow_arg_err _ _ hsa => exact ihArgs rfl rfl rfl rfl rfl hsa
  case t_tableEmpty =>
    intro _ _ _ _ _ _ _ ihTbl htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tableEmpty_err hst => exact ihTbl rfl rfl rfl rfl hst
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ _ _ ihTbl ihRow htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableAddRow_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableAddRow_row_err _ hsr => exact ihRow rfl rfl rfl rfl hsr
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableStack_t1_err hs1 => exact ih1 rfl rfl rfl rfl hs1
    | s_tableStack_t2_err _ hs2 => exact ih2 rfl rfl rfl rfl hs2
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableHConcat_t1_err hs1 => exact ih1 rfl rfl rfl rfl hs1
    | s_tableHConcat_t2_err _ hs2 => exact ih2 rfl rfl rfl rfl hs2
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableHConcat_t1_err hs1 => exact ih1 rfl rfl rfl rfl hs1
    | s_tableHConcat_t2_err _ hs2 => exact ih2 rfl rfl rfl rfl hs2
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCol ihVals htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableReplaceCol_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableReplaceCol_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
    | s_tableReplaceCol_vals_err _ _ hsv => exact ihVals rfl rfl rfl rfl hsv
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCol ihVals htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableReplaceCol_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableReplaceCol_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
    | s_tableReplaceCol_vals_err _ _ hsv => exact ihVals rfl rfl rfl rfl hsv
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableDrop_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableDrop_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCol htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableDrop_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableDrop_col_err _ hsc => exact ihCol rfl rfl rfl rfl hsc
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihOld ihNew htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRename_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableRename_old_err _ hso => exact ihOld rfl rfl rfl rfl hso
    | s_tableRename_new_err _ _ hsn => exact ihNew rfl rfl rfl rfl hsn
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihOld ihNew htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRename_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableRename_old_err _ hso => exact ihOld rfl rfl rfl rfl hso
    | s_tableRename_new_err _ _ hsn => exact ihNew rfl rfl rfl rfl hsn
  case t_tableSelect_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCols htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableSelect_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableSelect_col_err _ _ hsc => exact ihCols rfl rfl rfl rfl rfl hsc
  case t_tableSelect_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihTbl ihCols htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableSelect_tbl_err hst => exact ihTbl rfl rfl rfl rfl hst
    | s_tableSelect_col_err _ _ hsc => exact ihCols rfl rfl rfl rfl rfl hsc
  case t_refVal => intros; rename_i hs0; cases hs0
  case t_allocRef =>
    intro _ _ _ _ _ _ _ _ _ _ ihInit htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_allocRef_err hsi => exact ihInit rfl rfl rfl rfl hsi
  case t_allocUninit => intros; rename_i hs0; cases hs0
  case t_deref =>
    intro _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_deref_err hse => exact ihe rfl rfl rfl rfl hse
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ihr ihv htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_setRef_ref_err hsr => exact ihr rfl rfl rfl rfl hsr
    | s_setRef_val_err _ hsv => exact ihv rfl rfl rfl rfl hsv
  case t_arrVal => intros; rename_i hs0; cases hs0
  case t_rawArrayLit =>
    intro _ _ _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_rawArrayLit_elem_err _ hse => exact ihArgs rfl rfl rfl rfl rfl hse
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihI ihC htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayOf_init_err hsi => exact ihI rfl rfl rfl rfl hsi
    | s_rawArrayOf_cnt_err _ hsc => exact ihC rfl rfl rfl rfl hsc
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ iha ihi htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayGet_arr_err hsa => exact iha rfl rfl rfl rfl hsa
    | s_rawArrayGet_idx_err _ hsi => exact ihi rfl rfl rfl rfl hsi
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ iha ihi ihv htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArraySet_arr_err hsa => exact iha rfl rfl rfl rfl hsa
    | s_rawArraySet_idx_err _ hsi => exact ihi rfl rfl rfl rfl hsi
    | s_rawArraySet_val_err _ _ hsv => exact ihv rfl rfl rfl rfl hsv
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_rawArrayLen_err hsa => exact iha rfl rfl rfl rfl hsa
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_adtCtor_arg_err _ hsa => exact ihArgs rfl rfl rfl rfl rfl hsa
  case t_cases_exhaustive =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihScrut _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_cases_err hss => exact ihScrut rfl rfl rfl rfl hss
  case t_cases_else =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihScrut _ _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_cases_err hss => exact ihScrut rfl rfl rfl rfl hss
  case t_isAdt =>
    intro _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_isAdt_err hse => exact ihe rfl rfl rfl rfl hse
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_isVariant_err hse => exact ihe rfl rfl rfl rfl hse
  case t_asTag =>
    intro _ _ _ _ _ _ _ _ _ _ ihs _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_asTag_err hss => exact ihs rfl rfl rfl rfl hss
  case t_app =>
    intro _ _ _ _ _ _ _ _ _ _ ihFn ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_app_fn_err hfs => exact ihFn rfl rfl rfl rfl hfs
    | s_app_arg_err _ _ hsa => exact ihArgs rfl rfl rfl rfl rfl hsa
  case t_primApp =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_prim_arg_err _ hsa => exact ihArgs rfl rfl rfl rfl rfl hsa
  case t_structEq2 =>
    intro _ _ _ _ p _ e1 e2 _ _ _ _ _ _ _ _ ih1 ih2 htv hgk hgr hg _ _ _ _ err0 v0 hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hmem2 : ∀ {a b e : Expr} {vs rest : List Expr}, [a, b] = vs ++ e :: rest → e = a ∨ e = b := by
      intro a b e vs rest h
      cases vs with
      | nil => simp at h; exact Or.inl h.1.symm
      | cons _ vs1 =>
        cases vs1 with
        | nil => simp at h; exact Or.inr h.2.1.symm
        | cons _ _ => simp at h
    generalize hes : ([e1, e2] : List Expr) = es at hs0
    cases hs0 with
    | s_prim_arg_err _ hsa =>
      rcases hmem2 hes with rfl | rfl
      · exact ih1 rfl rfl rfl rfl hsa
      · exact ih2 rfl rfl rfl rfl hsa
  case t_structWithin3 =>
    intro _ _ _ _ p _ tol e1 e2 _ _ _ _ _ _ _ _ _ ihTol ih1 ih2 htv hgk hgr hg _ _ _ _ err0 v0 hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hmem3 : ∀ {a b c e : Expr} {vs rest : List Expr}, [a, b, c] = vs ++ e :: rest → e = a ∨ e = b ∨ e = c := by
      intro a b c e vs rest h
      cases vs with
      | nil => simp at h; exact Or.inl h.1.symm
      | cons _ vs1 =>
        cases vs1 with
        | nil => simp at h; exact Or.inr (Or.inl h.2.1.symm)
        | cons _ vs2 =>
          cases vs2 with
          | nil => simp at h; exact Or.inr (Or.inr h.2.2.1.symm)
          | cons _ _ => simp at h
    generalize hes : ([tol, e1, e2] : List Expr) = es at hs0
    cases hs0 with
    | s_prim_arg_err _ hsa =>
      rcases hmem3 hes with rfl | rfl | rfl
      · exact ihTol rfl rfl rfl rfl hsa
      · exact ih1 rfl rfl rfl rfl hsa
      · exact ih2 rfl rfl rfl rfl hsa
  case t_eqStep =>
    intro _ _ _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_eqStep_arg_err _ hsa => exact ihArgs rfl rfl rfl rfl rfl hsa
  case t_let =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ihVal _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_let_err hsv => exact ihVal rfl rfl rfl rfl hsv
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihCond _ _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_if_err hsc => exact ihCond rfl rfl rfl rfl hsc
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_seq_err hs1 => exact ih1 rfl rfl rfl rfl hs1
  case t_sub =>
    intro _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_sub_err hse => exact ih rfl rfl rfl rfl hse
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ihB _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with | s_tryCatch_host _ hsb => exact ihB rfl rfl rfl rfl hsb
  case t_raise =>
    intro _ _ _ _ _ he ihe htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_raise_err hse => exact ihe rfl rfl rfl rfl hse
    | s_raise_val hv => exact ⟨hv, he⟩
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihVal _ htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_refineCast_err hsv => exact ihVal rfl rfl rfl rfl hsv
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihCond htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_refineCheck_err _ hsc => exact ihCond rfl rfl rfl rfl hsc
    | s_refineCheck_false _ => exact ⟨rfl, .t_subsumption .t_lit_str rfl (.sep_top rfl rfl)⟩
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ _ _ _ htv hgk hgr hg _ _ _ _ _ _ hs0
    rw [step_not_val hs0] at hv; cases hv
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg _ _ _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    exact ih rfl rfl rfl rfl hs0
  case nil =>
    intros; rename_i vs _ _ _ _ heq _
    cases vs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes htv hgk hgr hg _ _ _ _ vs _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vs with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      exact ihe rfl rfl rfl rfl hs0
    | cons _ _ =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      exact ihes rfl rfl rfl rfl heq' hs0
  case nil =>
    intros; rename_i vfs _ _ _ _ _ heq _
    cases vfs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ihe ihfs htv hgk hgr hg _ _ _ _ vfs _ _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vfs with
    | nil =>
      simp at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact ihe rfl rfl rfl rfl hs0
    | cons _ _ =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      exact ihfs rfl rfl rfl rfl heq' hs0
  case nil =>
    intros; rename_i vrows _ _ _ _ _ _ heq _
    cases vrows <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ _ ihr ihrs htv hgk hgr hg _ _ _ _ vrows _ _ _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vrows with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      exact ihr rfl rfl rfl rfl rfl hs0
    | cons _ _ =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      exact ihrs rfl rfl rfl rfl heq' hs0
  case nil =>
    intros; rename_i vs _ _ _ _ heq _
    cases vs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ihe ihes htv hgk hgr hg _ _ _ _ vs _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vs with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      exact ihe rfl rfl rfl rfl hs0
    | cons _ _ =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      exact ihes rfl rfl rfl rfl heq' hs0
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  exact h

private def ErrPayloadValid (Δ : Adts) (D : Defs) (ST : StoreTy) : Option Expr → Prop
  | none => True
  | some v => isVal v = true ∧ HasType Δ D ST 0 [] [] [] v .top

private theorem preservation_err {Δ : Adts} {D : Defs} {ST : StoreTy} {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {T : Ty} {err : DynErr} {optV : Option Expr}
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' (.err err optV)) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧ ErrPayloadValid Δ D ST' optV := by
  have hσeq : σ' = σ := step_err_store_eq hs rfl
  subst hσeq
  refine ⟨ST, storeTyExt_refl ST, hwt, ?_⟩
  cases optV with
  | none => trivial
  | some v => exact step_err_some_typed ht hs

private theorem catchPayload_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    (err : DynErr) :
    ∀ (optV : Option Expr),
      ErrPayloadValid Δ D ST optV →
      HasType Δ D ST 0 [] [] [] (match optV with | some v => v | none => .lit (.str err.toWireName)) .top
  | none, _ => .t_subsumption .t_lit_str rfl (.sep_top rfl rfl)
  | some _, hpay => hpay.2

private theorem peelFold_adt_typing {Δ : Adts} {D : Defs} {ST : StoreTy} {adtId : Nat}
    (hvalid : validGroundTag Δ (.adt0 adtId) = true)
    (v : Expr) {T : Ty} {w : Expr}
    (hv : isVal v = true)
    (ht : HasType Δ D ST 0 [] [] [] v T)
    (hext : extractGroundVal (.adt0 adtId) v = some w) :
    HasType Δ D ST 0 [] [] [] w (.data adtId []) := by
  cases v with
  | fold _ inner =>
    cases val_typing_inv hv ht with
    | cvi_fold hvInner _ _ htInner _ =>
      exact peelFold_adt_typing hvalid inner hvInner htInner hext
  | adtCtor a varIdx tyArgs alloc vs =>
    cases alloc with
    | none => simp [extractGroundVal, peelFold] at hext
    | some id =>
      cases val_typing_inv hv ht with
      | cvi_adtCtor _ hadt hvar hlen hsepA hfA hnmA hargs _ =>
        simp only [extractGroundVal, peelFold] at hext
        split at hext
        · rename_i heq
          simp only [Option.some.injEq] at hext
          have ha : a = adtId := beq_iff_eq.mp heq
          subst ha; subst hext
          simp only [validGroundTag, hadt, List.isEmpty_iff] at hvalid
          have hnil : tyArgs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hvalid]; rfl)
          subst hnil
          have ht0 := HasType.t_adtCtor (alloc := some id) hadt hvar hlen hsepA hfA hnmA hargs
          rw [hvalid] at ht0
          exact ht0
        · simp at hext
  | _ => simp [extractGroundVal, peelFold] at hext
termination_by sizeOf v

private theorem extractGroundVal_typing {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tag : GroundTag} {v w : Expr}
    (hvalid : validGroundTag Δ tag = true)
    (hv : isVal v = true)
    (ht : HasType Δ D ST 0 [] [] [] v .top)
    (hext : extractGroundVal tag v = some w) :
    HasType Δ D ST 0 [] [] [] w tag.toTy := by
  cases tag with
  | num =>
    simp only [extractGroundVal] at hext
    split at hext <;> simp at hext
    subst hext; exact .t_lit_num
  | str =>
    simp only [extractGroundVal] at hext
    split at hext <;> simp at hext
    subst hext; exact .t_subsumption .t_lit_str rfl .sep_sing_str
  | bool =>
    simp only [extractGroundVal] at hext
    split at hext <;> simp at hext
    subst hext; exact .t_lit_bool
  | nothing =>
    simp only [extractGroundVal] at hext
    split at hext <;> simp at hext
    subst hext; exact .t_lit_nothing
  | adt0 adtId =>
    exact peelFold_adt_typing hvalid v hv ht hext

private theorem isStructEq2Prim_δ_ty {p : Prim} {isNow : Bool}
    (h : isStructEq2Prim p = some isNow) : δ_ty p = ([.top, .top], .bool) := by
  cases p <;> cases h <;> rfl

private theorem isStructWithin3Prim_δ_ty {p : Prim} {isNow : Bool}
    (h : isStructWithin3Prim p = some isNow) : δ_ty p = ([.num, .top, .top], .bool) := by
  cases p <;> cases h <;> rfl

private theorem unpack_hasTypeArgs5 {Δ : Adts} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {args : List Expr} {t1 t2 t3 t4 t5 : Ty} :
    HasTypeArgs Δ D ST tvars ΓK ΓR Γ args [t1, t2, t3, t4, t5] →
    ∃ v1 v2 v3 v4 v5,
      args = [v1, v2, v3, v4, v5] ∧
      HasType Δ D ST tvars ΓK ΓR Γ v1 t1 ∧
      HasType Δ D ST tvars ΓK ΓR Γ v2 t2 ∧
      HasType Δ D ST tvars ΓK ΓR Γ v3 t3 ∧
      HasType Δ D ST tvars ΓK ΓR Γ v4 t4 ∧
      HasType Δ D ST tvars ΓK ΓR Γ v5 t5
  | .cons ht1 (.cons ht2 (.cons ht3 (.cons ht4 (.cons ht5 .nil)))) =>
    ⟨_, _, _, _, _, rfl, ht1, ht2, ht3, ht4, ht5⟩

private theorem step_primApp_step_inv {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' : Nat}
    {p : Prim} {args : List Expr} {outE : Expr} :
    Step Δ D σ alloc (.primApp p args) σ' alloc' (.step outE) →
    (∃ vs e0 e0' rest, args = vs ++ e0 :: rest ∧ outE = .primApp p (vs ++ e0' :: rest) ∧
      Step Δ D σ alloc e0 σ' alloc' (.step e0')) ∨
    (σ' = σ ∧ alloc' = alloc ∧ (∀ v ∈ args, isVal v = true) ∧ δ_step Δ σ p args = some (.ok outE))
  | .s_prim_arg_step _ hsa => Or.inl ⟨_, _, _, _, rfl, rfl, hsa⟩
  | .s_prim_ok hvs hok => Or.inr ⟨rfl, rfl, hvs, hok⟩

set_option maxHeartbeats 1600000 in
private theorem evalEqStepCore_some (Δ : Adts) (D : Defs) (σ : Store) (alloc sId rId mId : Nat)
    {v1 v2 : Expr} (isNow : Bool) (nkVal tolVal : NumVal)
    (hv1 : isVal v1 = true) (hv2 : isVal v2 = true) :
    ∃ r, evalEqStepCore Δ D σ alloc sId rId mId
      [v1, v2, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)] = some r := by
  dsimp only [evalEqStepCore]
  have hnv : (!(isVal v1 && isVal v2)) = false := by simp [hv1, hv2]
  rw [hnv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases exactInt? nkVal with
  | none => exact ⟨_, rfl⟩
  | some nk =>
    dsimp only
    cases (nk < 0 || nk > 3) with
    | true => exact ⟨_, rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases (nk != 0 && numIsNeg tolVal) with
      | true => exact ⟨_, rfl⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (isFuncVal (peelValToClosed v1) && isFuncVal (peelValToClosed v2)) with
        | true => exact ⟨_, rfl⟩
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases (isMethVal (peelValToClosed v1) && isMethVal (peelValToClosed v2)) with
          | true => exact ⟨_, rfl⟩
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            generalize peelValToClosed v1 = u1
            generalize peelValToClosed v2 = u2
            cases u1 <;> first
              | exact ⟨_, rfl⟩
              | (cases u2 <;>
                  try ((try cases ‹Lit›) <;> (try cases ‹Lit›) <;> (try cases ‹Option Nat›) <;> (try cases ‹Option Nat›) <;> exact ⟨_, rfl⟩))
            case lit.lit la lb =>
              cases la <;> cases lb <;> try exact ⟨_, rfl⟩
              case num.num n1 n2 =>
                dsimp only
                cases eqStepNumLeaf nk tolVal n1 n2 with
                | error _ => exact ⟨_, rfl⟩
                | ok p =>
                  rcases p with ⟨ans, rsn⟩
                  cases ans <;> exact ⟨_, rfl⟩
            case refVal.refVal l1 l2 =>
              dsimp only
              cases (!isNow) with
              | true => exact ⟨_, rfl⟩
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                cases (l1 == l2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  cases σ[l1]? with
                  | none =>
                    cases σ[l2]? with
                    | none => exact ⟨_, rfl⟩
                    | some c2 =>
                      cases c2 with
                      | arrCell _ _ => exact ⟨_, rfl⟩
                      | refCell _ o2 => cases o2 <;> exact ⟨_, rfl⟩
                  | some c1 =>
                    cases c1 with
                    | arrCell _ _ =>
                      cases σ[l2]? with
                      | none => exact ⟨_, rfl⟩
                      | some c2 =>
                        cases c2 with
                        | arrCell _ _ => exact ⟨_, rfl⟩
                        | refCell _ o2 => cases o2 <;> exact ⟨_, rfl⟩
                    | refCell _ o1 =>
                      cases o1 with
                      | none => exact ⟨_, rfl⟩
                      | some _ =>
                        cases σ[l2]? with
                        | none => exact ⟨_, rfl⟩
                        | some c2 =>
                          cases c2 with
                          | arrCell _ _ => exact ⟨_, rfl⟩
                          | refCell _ o2 => cases o2 <;> exact ⟨_, rfl⟩
            case arrVal.arrVal l1 l2 =>
              dsimp only
              cases (!isNow) with
              | true => exact ⟨_, rfl⟩
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                cases (l1 == l2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  cases σ[l1]? with
                  | none => exact ⟨_, rfl⟩
                  | some c1 =>
                    cases c1 with
                    | refCell _ _ => exact ⟨_, rfl⟩
                    | arrCell _ es1 =>
                      cases σ[l2]? with
                      | none => exact ⟨_, rfl⟩
                      | some c2 =>
                        cases c2 with
                        | refCell _ _ => exact ⟨_, rfl⟩
                        | arrCell _ es2 =>
                          dsimp only
                          cases (es1.length != es2.length) <;> exact ⟨_, rfl⟩
            case tuple.tuple id1? es1 id2? es2 =>
              cases id1? <;> cases id2? <;> try exact ⟨_, rfl⟩
              case some.some id1 id2 =>
                dsimp only
                cases (id1 == id2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  cases (es1.length != es2.length) <;> exact ⟨_, rfl⟩
            case record.record id1? fs1 id2? fs2 =>
              cases id1? <;> cases id2? <;> try exact ⟨_, rfl⟩
              case some.some id1 id2 =>
                dsimp only
                cases (id1 == id2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  cases (!sameRecordKeySet fs1 fs2) with
                  | true => exact ⟨_, rfl⟩
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true]
                    cases alignRecordChildPairs fs2 fs1 <;> exact ⟨_, rfl⟩
            case rowLit.rowLit id1? fs1 id2? fs2 =>
              cases id1? <;> cases id2? <;> try exact ⟨_, rfl⟩
              case some.some id1 id2 =>
                dsimp only
                cases (id1 == id2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  cases (fs1.map Prod.fst != fs2.map Prod.fst) <;> exact ⟨_, rfl⟩
            case tableLit.tableLit id1? cols1 _ rows1 id2? cols2 _ rows2 =>
              cases id1? <;> cases id2? <;> try exact ⟨_, rfl⟩
              case some.some id1 id2 =>
                dsimp only
                cases (id1 == id2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  cases (cols1 != cols2 || rows1.length != rows2.length) with
                  | true => exact ⟨_, rfl⟩
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true]
                    cases flattenTableChildPairs rows1 rows2 <;> exact ⟨_, rfl⟩
            case adtCtor.adtCtor a1 c1 tyArgs1 id1? args1 a2 c2 tyArgs2 id2? args2 =>
              cases id1? <;> cases id2? <;> try exact ⟨_, rfl⟩
              case some.some id1 id2 =>
                dsimp only
                cases (a1 != a2) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  cases (c1 == c2 && (((Δ[a1]?.bind (fun d => d.variants[c1]?)).map (·.isSingleton)) == some true || id1 == id2)) with
                  | true => exact ⟨_, rfl⟩
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true]
                    cases Δ[a1]? with
                    | none =>
                      dsimp only
                      cases (c1 != c2 || args1.length != args2.length) <;> exact ⟨_, rfl⟩
                    | some adt =>
                      dsimp only
                      cases adt.equalsHook with
                      | none =>
                        dsimp only
                        cases (c1 != c2 || args1.length != args2.length) <;> exact ⟨_, rfl⟩
                      | some hk =>
                        dsimp only
                        cases (hk.eqResAdtId == rId && hk.eqModeAdtId == mId &&
                          tyArgs1.length == adt.variances.length &&
                          tyArgs2.length == adt.variances.length &&
                          (D[hk.defIdx]?).isSome) with
                        | true => exact ⟨_, rfl⟩
                        | false =>
                          rw [ite_eq_right Bool.false_ne_true]
                          cases (c1 != c2 || args1.length != args2.length) <;> exact ⟨_, rfl⟩

private theorem evalEqStep_total {Δ : Adts} {D : Defs} {ST : StoreTy}
    (σ : Store) (alloc sId rId mId : Nat) {args : List Expr}
    (hvs : ∀ v ∈ args, isVal v = true)
    (hargs : HasTypeArgs Δ D ST 0 [] [] [] args [.top, .top, .bool, .num, .num]) :
    ∃ σ' alloc' res, evalEqStep Δ D σ alloc sId rId mId args = some (σ', alloc', res) := by
  obtain ⟨v1, v2, v3, v4, v5, rfl, _, _, ht3, ht4, ht5⟩ := unpack_hasTypeArgs5 hargs
  have hv1 : isVal v1 = true := hvs v1 (by simp)
  have hv2 : isVal v2 = true := hvs v2 (by simp)
  obtain ⟨isNow, rfl⟩ := canonical_bool (hvs v3 (by simp)) ht3
  obtain ⟨nkVal, rfl⟩ := canonical_num (hvs v4 (by simp)) ht4
  obtain ⟨tolVal, rfl⟩ := canonical_num (hvs v5 (by simp)) ht5
  obtain ⟨r, hr⟩ := evalEqStepCore_some Δ D σ alloc sId rId mId isNow nkVal tolVal hv1 hv2
  unfold evalEqStep
  rw [hr]
  cases r with
  | ok p => exact ⟨p.1, p.2.1, .ok p.2.2, rfl⟩
  | error err => exact ⟨σ, alloc, .error err, rfl⟩

private theorem fold_typing_inv {Δ : Adts} {D : Defs} {ST : StoreTy}
    {muTy : Ty} {inner : Expr} {T : Ty}
    (ht : HasType Δ D ST 0 [] [] [] (.fold muTy inner) T) :
    ∃ U, HasType Δ D ST 0 [] [] [] inner U := by
  suffices hmain : ∀ {tv gk gr g e0 W},
      HasType Δ D ST tv gk gr g e0 W →
      ∀ m i, e0 = .fold m i → tv = 0 → gk = [] → gr = [] → g = [] →
        ∃ U, HasType Δ D ST 0 [] [] [] i U from
    hmain ht muTy inner rfl rfl rfl rfl rfl
  intro tv gk gr g e0 W h
  have hrec := @HasType.rec Δ D ST RI
    (fun tv gk gr g e0 _ _ =>
      ∀ m i, e0 = .fold m i → tv = 0 → gk = [] → gr = [] → g = [] →
        ∃ U, HasType Δ D ST 0 [] [] [] i U)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_fold =>
    intro _ _ _ _ _ _ _ _ he _ _ _ heq htv hgk hgr hg
    cases heq; subst htv; subst hgk; subst hgr; subst hg
    exact ⟨_, he⟩
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih m i heq htv hgk hgr hg
    exact ih m i heq htv hgk hgr hg
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ _ ih m i heq htv hgk hgr hg
    exact ih m i heq htv hgk hgr hg
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case t => exact h
  all_goals (intro _ _ _ _; intros; rename_i heq _ _ _ _; cases heq)

private theorem lit_len_le_maxAvoidLitLen :
    ∀ {avoid : List ColKey} {s : PString},
      ColKey.lit s ∈ avoid → s.length ≤ maxAvoidLitLen avoid
  | [], _, hm => by cases hm
  | .lit s0 :: rest, s, hm => by
    simp only [maxAvoidLitLen]
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (lit_len_le_maxAvoidLitLen h) (Nat.le_max_right _ _)
  | .kvar _ :: rest, s, hm => by
    simp only [maxAvoidLitLen]
    cases List.mem_cons.mp hm with
    | inl h => cases h
    | inr h => exact lit_len_le_maxAvoidLitLen h

private theorem wfColKeyList0_mem :
    ∀ {avoid : List ColKey} {k : ColKey},
      WfColKeyList 0 avoid = true → k ∈ avoid → WfColKey 0 k = true
  | [], _, _, hm => by cases hm
  | _ :: _, _, hw, hm => by
    simp [WfColKeyList] at hw
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hw.1
    | inr h => exact wfColKeyList0_mem hw.2 h

private theorem freshLitKey_apart {avoid : List ColKey}
    (hwav : WfColKeyList 0 avoid = true) :
    avoid.all (KeyApart [] (freshLitKey avoid)) = true := by
  refine List.all_eq_true.mpr (fun ak hak => ?_)
  have hwk := wfColKeyList0_mem hwav hak
  cases ak with
  | kvar i => simp [WfColKey] at hwk
  | lit s =>
    have hle := lit_len_le_maxAvoidLitLen hak
    simp only [freshLitKey, KeyApart, bne_iff_ne]
    intro heq
    cases heq
    have hlen : (PString.repeatUnit (maxAvoidLitLen avoid + 1) 107).length =
        maxAvoidLitLen avoid + 1 := by simp
    omega

private theorem peelValFuel_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    (hwfAdts : WfAdts Δ) :
    ∀ (fuel : Nat) {v : Expr} {T : Ty},
      (isVal v || isPolySafe v) = true →
      HasType Δ D ST 0 [] [] [] v T →
      (isVal (peelValFuel fuel v) || isPolySafe (peelValFuel fuel v)) = true ∧
      ∃ U, HasType Δ D ST 0 [] [] [] (peelValFuel fuel v) U
  | 0, _, T, hvp, ht => ⟨hvp, T, ht⟩
  | fuel + 1, .fold muTy inner, _, hvp, ht => by
    have hvpInner : (isVal inner || isPolySafe inner) = true := by
      simpa [isVal, isPolySafe] using hvp
    obtain ⟨U1, htInner⟩ := fold_typing_inv ht
    exact peelValFuel_typed hwfAdts fuel hvpInner htInner
  | fuel + 1, .tyLam body, _, _, ht => by
    cases val_typing_inv rfl ht with
    | cvi_tyLam hps hbody _ =>
      have hps' : (isVal (substTyExpr0 .bot body) || isPolySafe (substTyExpr0 .bot body)) = true := by
        simp [substTyExpr0, isPolySafe_substAllExpr, hps]
      exact peelValFuel_typed hwfAdts fuel hps' (typing_substTy0 hwfAdts hbody rfl rfl rfl)
  | fuel + 1, .keyLam avoid body, _, _, ht => by
    cases val_typing_inv rfl ht with
    | cvi_keyLam hps hwav hbody _ =>
      have hps' : (isVal (substKeyExpr0 (freshLitKey avoid) body) ||
          isPolySafe (substKeyExpr0 (freshLitKey avoid) body)) = true := by
        simp [substKeyExpr0, isPolySafe_substAllExpr, hps]
      exact peelValFuel_typed hwfAdts fuel hps'
        (typing_substKey0 hwfAdts hbody rfl (freshLitKey_apart hwav))
  | fuel + 1, .rowLam avoid body, _, _, ht => by
    cases val_typing_inv rfl ht with
    | cvi_rowLam hps _ hbody _ =>
      have hps' : (isVal (substRowExpr0 (.mk [] .closed false) body) ||
          isPolySafe (substRowExpr0 (.mk [] .closed false) body)) = true := by
        simp [substRowExpr0, isPolySafe_substAllExpr, hps]
      have hap : avoid.all (fun ak => KeyApartFromSchema [] [] ak (.mk [] .closed false)) = true :=
        List.all_eq_true.mpr (fun _ _ => rfl)
      exact peelValFuel_typed hwfAdts fuel hps'
        (typing_substRow0 hwfAdts hbody rfl rfl hap)
  | _ + 1, .bvar _, T, hvp, ht | _ + 1, .gvar _, T, hvp, ht | _ + 1, .lit _, T, hvp, ht
  | _ + 1, .lam _ _, T, hvp, ht | _ + 1, .recLam _ _ _ _, T, hvp, ht | _ + 1, .letrec _ _ _, T, hvp, ht
  | _ + 1, .methVal _ _, T, hvp, ht | _ + 1, .tyApp _ _, T, hvp, ht | _ + 1, .keyApp _ _, T, hvp, ht
  | _ + 1, .rowApp _ _, T, hvp, ht | _ + 1, .unfold _, T, hvp, ht | _ + 1, .tuple _ _, T, hvp, ht
  | _ + 1, .tupleGet _ _, T, hvp, ht | _ + 1, .record _ _, T, hvp, ht | _ + 1, .recExtend _ _, T, hvp, ht
  | _ + 1, .instFields _ _, T, hvp, ht | _ + 1, .getField _ _, T, hvp, ht | _ + 1, .getFieldDirect _ _, T, hvp, ht
  | _ + 1, .rowLit _ _, T, hvp, ht | _ + 1, .rowLit1 _ _, T, hvp, ht | _ + 1, .rowGet _ _, T, hvp, ht
  | _ + 1, .rowHas _ _, T, hvp, ht | _ + 1, .rowColCount _, T, hvp, ht | _ + 1, .rowColNameN _ _, T, hvp, ht
  | _ + 1, .tableLit _ _ _ _, T, hvp, ht | _ + 1, .tableEmpty1 _ _, T, hvp, ht
  | _ + 1, .tableEmptyFromRow _, T, hvp, ht | _ + 1, .tableLen _, T, hvp, ht
  | _ + 1, .tableColCount _, T, hvp, ht | _ + 1, .tableColNameN _ _, T, hvp, ht
  | _ + 1, .tableRowN _ _, T, hvp, ht | _ + 1, .tableCell _ _ _, T, hvp, ht
  | _ + 1, .tableCellIndex _ _ _, T, hvp, ht | _ + 1, .tableRow _ _, T, hvp, ht
  | _ + 1, .tableEmpty _, T, hvp, ht | _ + 1, .tableAddRow _ _, T, hvp, ht
  | _ + 1, .tableStack _ _, T, hvp, ht | _ + 1, .tableHConcat _ _, T, hvp, ht
  | _ + 1, .tableReplaceCol _ _ _, T, hvp, ht | _ + 1, .tableDrop _ _, T, hvp, ht
  | _ + 1, .tableRename _ _ _, T, hvp, ht | _ + 1, .tableSelect _ _, T, hvp, ht
  | _ + 1, .refVal _, T, hvp, ht | _ + 1, .allocRef _ _, T, hvp, ht | _ + 1, .allocUninit _, T, hvp, ht
  | _ + 1, .deref _, T, hvp, ht | _ + 1, .setRef _ _, T, hvp, ht | _ + 1, .arrVal _, T, hvp, ht
  | _ + 1, .rawArrayLit _ _, T, hvp, ht | _ + 1, .rawArrayOf _ _ _, T, hvp, ht
  | _ + 1, .rawArrayGet _ _, T, hvp, ht | _ + 1, .rawArraySet _ _ _, T, hvp, ht
  | _ + 1, .rawArrayLen _, T, hvp, ht | _ + 1, .adtCtor _ _ _ _ _, T, hvp, ht
  | _ + 1, .cases_ _ _ _ _ _ _, T, hvp, ht | _ + 1, .isAdt _ _, T, hvp, ht
  | _ + 1, .isVariant _ _ _, T, hvp, ht | _ + 1, .asTag _ _ _, T, hvp, ht
  | _ + 1, .app _ _, T, hvp, ht | _ + 1, .primApp _ _, T, hvp, ht | _ + 1, .eqStep _ _ _ _, T, hvp, ht
  | _ + 1, .let_ _ _ _, T, hvp, ht | _ + 1, .if_ _ _ _, T, hvp, ht | _ + 1, .seq _ _, T, hvp, ht
  | _ + 1, .sub _ _, T, hvp, ht | _ + 1, .tryCatch _ _, T, hvp, ht | _ + 1, .raise _, T, hvp, ht
  | _ + 1, .refineCast _ _ _ _, T, hvp, ht | _ + 1, .refineCheck _ _ _ _, T, hvp, ht =>
    ⟨hvp, T, ht⟩

private theorem peelValToClosed_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {v : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ)
    (hv : isVal v = true)
    (ht : HasType Δ D ST 0 [] [] [] v T) :
    (isVal (peelValToClosed v) || isPolySafe (peelValToClosed v)) = true ∧
    ∃ U, HasType Δ D ST 0 [] [] [] (peelValToClosed v) U :=
  peelValFuel_typed hwfAdts (wrapperDepth v) (by simp [hv]) ht

private def substTopTyVar (m : Nat) (a : Ty) (j : Nat) : Ty :=
  if j < m then .tvar j else if j == m then a else .tvar (j - 1)

private theorem liftTySubstAll_substTopTyVar {a : Ty} (hf : freeFrom 0 0 0 a = true) (m : Nat) :
    liftTySubstAll 1 0 0 (substTopTyVar m a) = substTopTyVar (m + 1) a := by
  funext j
  cases j with
  | zero => simp [liftTySubstAll, substTopTyVar]
  | succ k =>
    have hlt : ¬ (k + 1 < 1) := by omega
    simp only [liftTySubstAll, hlt, ↓reduceIte, Nat.add_sub_cancel]
    unfold substTopTyVar
    by_cases hkm : k < m
    · have h1 : k + 1 < m + 1 := Nat.succ_lt_succ hkm
      simp [hkm, h1, shiftAll, renameAll]
    · by_cases heq : k = m
      · subst heq
        have h1 : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        simp only [Nat.lt_irrefl, h1, ↓reduceIte, beq_self_eq_true]
        exact renameAll_closed hf _ _ _
      · have hgt1 : ¬ (k + 1 < m + 1) := by omega
        have hne1 : ((k + 1 == m + 1) = false) := beq_false_of_ne (by omega)
        have hne0 : ((k == m) = false) := beq_false_of_ne heq
        have hpos : k - 1 + 1 = k := by omega
        simp [hkm, hgt1, hne0, hne1, shiftAll, renameAll, hpos]

private theorem liftRowSubstAll1_idRowSubst :
    liftRowSubstAll 1 0 0 idRowSubst = idRowSubst := by
  funext r
  simp [liftRowSubstAll, idRowSubst, shiftSchemaAll, renameAllSchema, renameAllKeyFields, renameAllRowTail]

private theorem substAll_substTopTyVar_wrapForall {a : Ty} (hf : freeFrom 0 0 0 a = true) :
    ∀ (m n : Nat) (u : Ty),
      substAll (substTopTyVar n a) ColKey.kvar idRowSubst (wrapForall m u) =
        wrapForall m (substAll (substTopTyVar (n + m) a) ColKey.kvar idRowSubst u)
  | 0, n, u => by simp [wrapForall, wrapPolyBinders]
  | m + 1, n, u => by
    have hwf : wrapForall (m + 1) u = .forall_ (wrapForall m u) := rfl
    rw [hwf]
    simp only [substAll, liftTySubstAll_substTopTyVar hf n, liftRowSubstAll1_idRowSubst]
    rw [substAll_substTopTyVar_wrapForall hf m (n + 1) u]
    have hadd : n + 1 + m = n + (m + 1) := by omega
    rw [hadd]
    rfl

private theorem substTy0_eq_substTopTyVar0 (a u : Ty) :
    substTy0 a u = substAll (substTopTyVar 0 a) ColKey.kvar idRowSubst u := by
  unfold substTy0 substTyList
  refine substAll_ext (fun j => ?_) (fun _ => rfl) (fun _ => rfl) u
  cases j <;> rfl

private theorem applyTyArgs_wrapForall {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ (ts : List Ty) {fn : Expr} {u : Ty},
      SepTyList [] [] ts = true →
      freeFromList 0 0 0 ts = true →
      noSurfaceMethList ts = true →
      freeFrom ts.length 0 0 u = true →
      HasType Δ D ST 0 [] [] [] fn (wrapForall ts.length u) →
      HasType Δ D ST 0 [] [] [] (applyTyArgs fn ts) (substTyList ts.reverse u)
  | [], fn, u, _, _, _, hfu, hfn => by
    simp only [List.length_nil, wrapForall, List.replicate, wrapPolyBinders] at hfn
    simp only [applyTyArgs, List.reverse_nil]
    have hid : substTyList [] u = u := by
      unfold substTyList
      calc substAll (fun i => match [][i]? with | some v => v | none => .tvar (i - [ ].length)) ColKey.kvar idRowSubst u
        _ = substAll Ty.tvar ColKey.kvar idRowSubst u :=
          substAll_eq_of_freeFrom hfu (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
        _ = u := substAll_id u
    rw [hid]
    exact hfn
  | a :: rest, fn, u, hsep, hff, hnm, hfu, hfn => by
    simp only [SepTyList, Bool.and_eq_true] at hsep
    simp only [freeFromList, Bool.and_eq_true] at hff
    simp only [noSurfaceMethList, Bool.and_eq_true] at hnm
    have hfn' : HasType Δ D ST 0 [] [] [] fn (.forall_ (wrapForall rest.length u)) := hfn
    have happ1 : HasType Δ D ST 0 [] [] [] (.tyApp fn a) (substTy0 a (wrapForall rest.length u)) :=
      .t_tyApp hfn' hsep.1 hff.1 hnm.1
    rw [substTy0_eq_substTopTyVar0, substAll_substTopTyVar_wrapForall hff.1 rest.length 0 u, Nat.zero_add] at happ1
    let u' := substAll (substTopTyVar rest.length a) ColKey.kvar idRowSubst u
    have hfu' : freeFrom rest.length 0 0 u' = true := by
      refine freeFrom_substAll hfu (fun j hj => ?_)
        (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
      simp only [List.length_cons] at hj
      unfold substTopTyVar
      by_cases hjm : j < rest.length
      · simp [hjm, freeFrom]
      · have heq : j = rest.length := by omega
        subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
        exact freeFrom_mono hff.1 (Nat.zero_le _) (Nat.le_refl 0) (Nat.le_refl 0)
    have hrec := applyTyArgs_wrapForall rest hsep.2 hff.2 hnm.2 hfu' happ1
    have hcomp : substTyList rest.reverse u' = substTyList (a :: rest).reverse u := by
      simp only [List.reverse_cons]
      unfold substTyList substTy u'
      rw [substAll_substAll]
      refine substAll_eq_of_freeFrom hfu (fun j hj => ?_)
        (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
      simp only [List.length_cons] at hj
      have hlenR : rest.reverse.length = rest.length := List.length_reverse
      unfold substTopTyVar
      by_cases hjm : j < rest.length
      · have hjR : j < rest.reverse.length := hlenR ▸ hjm
        simp only [hjm, ↓reduceIte, substAll, List.getElem?_append_left hjR, List.getElem?_eq_getElem hjR]
      · have heq : j = rest.length := by omega
        subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
        rw [substAll_closed hff.1]
        have hgetA : (rest.reverse ++ [a])[rest.length]? = some a := by
          rw [← hlenR]; exact getElem?_append_singleton_self rest.reverse a
        rw [hgetA]
    rw [hcomp] at hrec
    exact hrec

private theorem freeFromVars_zip_range (vars : List Variance) (n : Nat)
    (f : Nat → Nat) (hf : ∀ i < vars.length, f i < n) :
    freeFromVars n 0 0 (vars.zip ((List.range vars.length).map (fun i => Ty.tvar (f i)))) = true := by
  have haux : ∀ (vs : List Variance) (l : List Nat),
      (∀ x ∈ l, f x < n) →
      freeFromVars n 0 0 (vs.zip (l.map (fun i => Ty.tvar (f i)))) = true := by
    intro vs
    induction vs with
    | nil => intros; rfl
    | cons _ vrest ih =>
      intro l hl
      cases l with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.zip_cons_cons, freeFromVars, freeFrom, Bool.and_eq_true]
        exact ⟨decide_eq_true (hl x List.mem_cons_self), ih xs (fun y hy => hl y (List.mem_cons_of_mem _ hy))⟩
  exact haux vars (List.range vars.length) (fun x hx => hf x (List.mem_range.mp hx))

private theorem map_getElem_eq_self (xs : List Ty) :
    (List.range xs.length).map (fun i => match xs[i]? with | some v => v | none => .bot) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem h2]

private theorem substAllVarList_zip_map (σT : Nat → Ty) :
    ∀ (vars : List Variance) (ts : List Ty),
      substAllVarList σT ColKey.kvar idRowSubst (vars.zip ts) =
        vars.zip (ts.map (substAll σT ColKey.kvar idRowSubst))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts =>
    congrArg ((v, substAll σT ColKey.kvar idRowSubst t) :: ·) (substAllVarList_zip_map σT vs ts)

private theorem getElem?_reverse_of_lt {α : Type} (xs : List α) {j : Nat} (hj : j < xs.length) :
    xs.reverse[xs.length - 1 - j]? = xs[j]? := by
  have hr : xs.length - 1 - j < xs.reverse.length := by simp; omega
  rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hj, List.getElem_reverse]
  have hidx : xs.length - 1 - (xs.length - 1 - j) = j := by omega
  simp [hidx]

private theorem applyTyArgs_expectedEqualsHookTy {Δ : Adts} {D : Defs} {ST : StoreTy}
    {a1 rId mId : Nat} {adt : AdtDecl} {tyArgs1 tyArgs2 : List Ty} {fn : Expr}
    (hl1 : tyArgs1.length = adt.variances.length)
    (hl2 : tyArgs2.length = adt.variances.length)
    (hsep1 : SepTyList [] [] tyArgs1 = true)
    (hsep2 : SepTyList [] [] tyArgs2 = true)
    (hf1 : freeFromList 0 0 0 tyArgs1 = true)
    (hf2 : freeFromList 0 0 0 tyArgs2 = true)
    (hnm1 : noSurfaceMethList tyArgs1 = true)
    (hnm2 : noSurfaceMethList tyArgs2 = true)
    (hfn : HasType Δ D ST 0 [] [] [] fn (expectedEqualsHookTy a1 adt rId mId)) :
    HasType Δ D ST 0 [] [] [] (applyTyArgs fn (tyArgs1 ++ tyArgs2))
      (.arrow
        [ .data a1 (adt.variances.zip tyArgs1)
        , .data a1 (adt.variances.zip tyArgs2)
        , .arrow [.top, .top] (.data rId [])
        , .data mId [] ]
        (.data rId [])) := by
  let k := adt.variances.length
  let ts := tyArgs1 ++ tyArgs2
  have hlenTs : ts.length = 2 * k := by simp [ts, hl1, hl2, k]; omega
  have hsepTs : SepTyList [] [] ts = true := sepTyList_append hsep1 hsep2
  have hfTs : freeFromList 0 0 0 ts = true := freeFromList_append hf1 hf2
  have hnmTs : noSurfaceMethList ts = true := by
    have haux : ∀ {l1 l2 : List Ty}, noSurfaceMethList l1 = true → noSurfaceMethList l2 = true →
        noSurfaceMethList (l1 ++ l2) = true := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => exact h2
      | cons _ _ ih => simp [noSurfaceMethList] at h1; simp [noSurfaceMethList, h1.1, ih h1.2]
    exact haux hnm1 hnm2
  let selfArgs := adt.variances.zip ((List.range k).map (fun i => Ty.tvar (2 * k - 1 - i)))
  let otherArgs := adt.variances.zip ((List.range k).map (fun i => Ty.tvar (k - 1 - i)))
  let body := Ty.arrow
    [ .data a1 selfArgs
    , .data a1 otherArgs
    , .arrow [.top, .top] (.data rId [])
    , .data mId [] ]
    (.data rId [])
  have hfBody : freeFrom ts.length 0 0 body = true := by
    rw [hlenTs]
    have hs1 : freeFromVars (2 * k) 0 0 selfArgs = true :=
      freeFromVars_zip_range adt.variances (2 * k) (fun i => 2 * k - 1 - i) (fun _ hi => by omega)
    have hs2 : freeFromVars (2 * k) 0 0 otherArgs = true :=
      freeFromVars_zip_range adt.variances (2 * k) (fun i => k - 1 - i) (fun _ hi => by omega)
    simp [body, freeFrom, freeFromList, freeFromVars, hs1, hs2]
  have hfn' : HasType Δ D ST 0 [] [] [] fn (wrapForall ts.length body) := by
    rw [hlenTs]; exact hfn
  have hinst := applyTyArgs_wrapForall ts hsepTs hfTs hnmTs hfBody hfn'
  let σ0 : Nat → Ty := fun j => match ts.reverse[j]? with | some v => v | none => .tvar (j - ts.reverse.length)
  have hselfEq : substAllVarList σ0 ColKey.kvar idRowSubst selfArgs = adt.variances.zip tyArgs1 := by
    dsimp only [selfArgs]
    rw [substAllVarList_zip_map, List.map_map]
    refine congrArg (adt.variances.zip ·) ?_
    calc (List.range k).map ((substAll σ0 ColKey.kvar idRowSubst) ∘ fun i => Ty.tvar (2 * k - 1 - i))
      _ = (List.range tyArgs1.length).map (fun i => match tyArgs1[i]? with | some v => v | none => .bot) := by
        rw [hl1]
        refine List.map_congr_left (fun i hi => ?_)
        have hik : i < k := List.mem_range.mp hi
        have hiTs : i < ts.length := by omega
        have hi1 : i < tyArgs1.length := hl1 ▸ hik
        dsimp only [Function.comp, substAll, σ0]
        have hidx : 2 * k - 1 - i = ts.length - 1 - i := by omega
        rw [hidx, getElem?_reverse_of_lt ts hiTs]
        dsimp only [ts]
        rw [List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1]
      _ = tyArgs1 := map_getElem_eq_self tyArgs1
  have hotherEq : substAllVarList σ0 ColKey.kvar idRowSubst otherArgs = adt.variances.zip tyArgs2 := by
    dsimp only [otherArgs]
    rw [substAllVarList_zip_map, List.map_map]
    refine congrArg (adt.variances.zip ·) ?_
    calc (List.range k).map ((substAll σ0 ColKey.kvar idRowSubst) ∘ fun i => Ty.tvar (k - 1 - i))
      _ = (List.range tyArgs2.length).map (fun i => match tyArgs2[i]? with | some v => v | none => .bot) := by
        rw [hl2]
        refine List.map_congr_left (fun i hi => ?_)
        have hik : i < k := List.mem_range.mp hi
        have hkiTs : k + i < ts.length := by omega
        have hi2 : i < tyArgs2.length := hl2 ▸ hik
        dsimp only [Function.comp, substAll, σ0]
        have hidx : k - 1 - i = ts.length - 1 - (k + i) := by omega
        rw [hidx, getElem?_reverse_of_lt ts hkiTs]
        dsimp only [ts]
        have hle1 : tyArgs1.length ≤ k + i := by omega
        rw [List.getElem?_append_right hle1]
        have hsub : k + i - tyArgs1.length = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi2]
      _ = tyArgs2 := map_getElem_eq_self tyArgs2
  change HasType Δ D ST 0 [] [] [] (applyTyArgs fn ts) (substAll σ0 ColKey.kvar idRowSubst body) at hinst
  simp only [body, substAll, substAllList, substAllVarList, hselfEq, hotherEq] at hinst
  exact hinst

private theorem rename_applyTyArgs_gvar (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (ts : List Ty) {fn : Expr},
      rename Δ ρ fn = fn → rename Δ ρ (applyTyArgs fn ts) = applyTyArgs fn ts
  | [], _, h => h
  | t :: ts, fn, h =>
    rename_applyTyArgs_gvar Δ ρ ts (fn := .tyApp fn t) (by simp [rename, h])

private def ValidChildElem (Δ : Adts) (D : Defs) (ST : StoreTy) (e : Expr) : Prop :=
  isVal e = true ∧ ((isFuncVal e || isMethVal e) = false → HasType Δ D ST 0 [] [] [] e .top)

private theorem validChildElem_of_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {e : Expr} {t : Ty}
    (hv : isVal e = true) (ht : HasType Δ D ST 0 [] [] [] e t) :
    ValidChildElem Δ D ST e :=
  ⟨hv, fun hn => hasType_val_nonFuncMeth_top hv hn ht⟩

private theorem hasTypeArgs_validChildElems {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {ts : List Ty},
      isValList es = true →
      HasTypeArgs Δ D ST 0 [] [] [] es ts →
      ∀ e ∈ es, ValidChildElem Δ D ST e
  | [], [], _, .nil, _, hm => by cases hm
  | _ :: _, _ :: _, hvl, .cons he hrest, x, hm => by
    simp [isValList] at hvl
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact validChildElem_of_typed hvl.1 he
    | inr h => exact hasTypeArgs_validChildElems hvl.2 hrest x h

private theorem hasTypeFields_validChildElems {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      isValFields fs = true →
      HasTypeFields Δ D ST 0 [] [] [] fs fts →
      ∀ e ∈ fs.map Prod.snd, ValidChildElem Δ D ST e
  | [], [], _, .nil, _, hm => by cases hm
  | (_, _) :: _, (_, _) :: _, hvf, .cons he hrest, x, hm => by
    simp [isValFields] at hvf
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact validChildElem_of_typed hvf.1 he
    | inr h => exact hasTypeFields_validChildElems hvf.2 hrest x h

private theorem hasTypeRows_validChildElems {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {rows : List (List Expr)} {colTys : List Ty},
      isValRows rows = true →
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      ∀ r ∈ rows, ∀ e ∈ r, ValidChildElem Δ D ST e
  | [], _, _, .nil, _, hm, _, _ => by cases hm
  | _ :: _, _, hvr, .cons hr hrest, r, hm, e, he => by
    simp [isValRows] at hvr
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hasTypeArgs_validChildElems hvr.1 hr e he
    | inr h => exact hasTypeRows_validChildElems hvr.2 hrest r h e he

private theorem hasTypeArgs_mem_replicate_top {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {x : Expr},
      HasTypeArgs Δ D ST 0 [] [] [] es (List.replicate es.length .top) →
      x ∈ es →
      HasType Δ D ST 0 [] [] [] x .top
  | [], _, .nil, hm => by cases hm
  | _ :: _, _, .cons hx hrest, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hx
    | inr h => exact hasTypeArgs_mem_replicate_top hrest h

private theorem mem_filterTypedRecordVals :
    ∀ {fs : List (PString × Expr)} {k : PString} {e : Expr},
      (k, e) ∈ fs → (isFuncVal e || isMethVal e) = false → e ∈ filterTypedRecordVals fs
  | [], _, _, hm, _ => by cases hm
  | (_, e0) :: rest, k, e, hm, hn => by
    cases List.mem_cons.mp hm with
    | inl h =>
      cases h
      simp [filterTypedRecordVals, hn]
    | inr h =>
      simp only [filterTypedRecordVals]
      split
      · exact mem_filterTypedRecordVals h hn
      · exact List.mem_cons_of_mem _ (mem_filterTypedRecordVals h hn)

private theorem recordFields_validChildElems {Δ : Adts} {D : Defs} {ST : StoreTy}
    {fs : List (PString × Expr)}
    (hvf : isValFields fs = true)
    (htop : HasTypeArgs Δ D ST 0 [] [] [] (filterTypedRecordVals fs)
      (List.replicate (filterTypedRecordVals fs).length .top)) :
    ∀ p ∈ fs, ValidChildElem Δ D ST p.2 := by
  intro ⟨k, e⟩ hp
  refine ⟨isValFields_to_forall_val hvf (k, e) hp, fun hn => ?_⟩
  exact hasTypeArgs_mem_replicate_top htop (mem_filterTypedRecordVals hp hn)

private theorem lookupExprField_mem :
    ∀ {fs : List (PString × Expr)} {k : PString} {v : Expr},
      lookupExprField fs k = some v → (k, v) ∈ fs
  | [], _, _, h => by simp [lookupExprField] at h
  | (k0, _) :: rest, k, _, h => by
    simp only [lookupExprField] at h
    by_cases heq : (k0 == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hk := LawfulBEq.eq_of_beq heq
      subst hk; subst h
      exact List.mem_cons_self
    · simp [heq] at h
      exact List.mem_cons_of_mem _ (lookupExprField_mem h)

private theorem zip_validChildPairs {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {as1 as2 : List Expr},
      (∀ e ∈ as1, ValidChildElem Δ D ST e) →
      (∀ e ∈ as2, ValidChildElem Δ D ST e) →
      ∀ p ∈ as1.zip as2, ValidChildElem Δ D ST p.1 ∧ ValidChildElem Δ D ST p.2
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | a1 :: r1, a2 :: r2, h1, h2, p, hm => by
    cases List.mem_cons.mp hm with
    | inl h =>
      subst h
      exact ⟨h1 a1 List.mem_cons_self, h2 a2 List.mem_cons_self⟩
    | inr h =>
      exact zip_validChildPairs
        (fun e he => h1 e (List.mem_cons_of_mem _ he))
        (fun e he => h2 e (List.mem_cons_of_mem _ he)) p h

private theorem alignRecordChildPairs_valid {Δ : Adts} {D : Defs} {ST : StoreTy}
    {fs2 : List (PString × Expr)}
    (h2 : ∀ q ∈ fs2, ValidChildElem Δ D ST q.2) :
    ∀ {fs1 : List (PString × Expr)} {pairs : List (Expr × Expr)},
      (∀ q ∈ fs1, ValidChildElem Δ D ST q.2) →
      alignRecordChildPairs fs2 fs1 = some pairs →
      ∀ p ∈ pairs, ValidChildElem Δ D ST p.1 ∧ ValidChildElem Δ D ST p.2
  | [], _, _, h, _, hm => by simp [alignRecordChildPairs] at h; subst h; cases hm
  | (k, a) :: rest, _, h1, h, p, hm => by
    simp only [alignRecordChildPairs] at h
    cases hlk : lookupExprField fs2 k with
    | none => simp [hlk] at h
    | some b =>
      cases htail : alignRecordChildPairs fs2 rest with
      | none => simp [hlk, htail] at h
      | some tail =>
        simp [hlk, htail] at h; subst h
        cases List.mem_cons.mp hm with
        | inl heq =>
          subst heq
          exact ⟨h1 (k, a) List.mem_cons_self, h2 (k, b) (lookupExprField_mem hlk)⟩
        | inr hmr =>
          exact alignRecordChildPairs_valid h2
            (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) htail p hmr

private theorem flattenTableChildPairs_valid {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {rows1 rows2 : List (List Expr)} {pairs : List (Expr × Expr)},
      (∀ r ∈ rows1, ∀ e ∈ r, ValidChildElem Δ D ST e) →
      (∀ r ∈ rows2, ∀ e ∈ r, ValidChildElem Δ D ST e) →
      flattenTableChildPairs rows1 rows2 = some pairs →
      ∀ p ∈ pairs, ValidChildElem Δ D ST p.1 ∧ ValidChildElem Δ D ST p.2
  | [], [], _, _, _, h, _, hm => by simp [flattenTableChildPairs] at h; subst h; cases hm
  | [], _ :: _, _, _, _, h, _, _ => by simp [flattenTableChildPairs] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [flattenTableChildPairs] at h
  | r1 :: rs1, r2 :: rs2, _, h1, h2, h, p, hm => by
    simp only [flattenTableChildPairs] at h
    split at h
    · cases h
    · cases htail : flattenTableChildPairs rs1 rs2 with
      | none => simp [htail] at h
      | some tail =>
        simp [htail] at h; subst h
        cases List.mem_append.mp hm with
        | inl hz =>
          exact zip_validChildPairs (h1 r1 List.mem_cons_self) (h2 r2 List.mem_cons_self) p hz
        | inr ht =>
          exact flattenTableChildPairs_valid
            (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
            (fun r hr => h2 r (List.mem_cons_of_mem _ hr)) htail p ht

private theorem sanitizeChildPairs_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    (pairs : List (Expr × Expr))
    (hall : ∀ p ∈ pairs, ValidChildElem Δ D ST p.1 ∧ ValidChildElem Δ D ST p.2) :
    (∀ v ∈ (sanitizeChildPairs pairs).2.1, isVal v = true) ∧
    (∀ v ∈ (sanitizeChildPairs pairs).2.2, isVal v = true) ∧
    HasTypeArgs Δ D ST 0 [] [] [] (sanitizeChildPairs pairs).2.1
      (List.replicate (sanitizeChildPairs pairs).2.1.length .top) ∧
    HasTypeArgs Δ D ST 0 [] [] [] (sanitizeChildPairs pairs).2.2
      (List.replicate (sanitizeChildPairs pairs).2.2.length .top) := by
  induction pairs with
  | nil =>
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), HasTypeArgs.nil, HasTypeArgs.nil⟩
  | cons hd rest ih0 =>
    rcases hd with ⟨a, b⟩
    obtain ⟨ha, hb⟩ := hall (a, b) List.mem_cons_self
    have ih := ih0 (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    rcases hs : sanitizeChildPairs rest with ⟨unkR, lsR, rsR⟩
    rw [hs] at ih
    obtain ⟨hvL, hvR, htL, htR⟩ := ih
    simp only [sanitizeChildPairs, hs]
    by_cases hc1 : (isFuncVal a && isFuncVal b) = true
    · simp [hc1]; exact ⟨hvL, hvR, htL, htR⟩
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc2 : (isMethVal a && isMethVal b) = true
      · simp [hc2]; exact ⟨hvL, hvR, htL, htR⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        by_cases hc3 : (isFuncVal a || isFuncVal b || isMethVal a || isMethVal b) = true
        · simp only [hc3, ↓reduceIte]
          have hn0 : HasType Δ D ST 0 [] [] [] (.lit (.bool true)) .top :=
            .t_subsumption .t_lit_bool rfl (.sep_top rfl rfl)
          have hn1 : HasType Δ D ST 0 [] [] [] (.lit (.bool false)) .top :=
            .t_subsumption .t_lit_bool rfl (.sep_top rfl rfl)
          refine ⟨?_, ?_, .cons hn0 htL, .cons hn1 htR⟩
          · intro v hv; cases List.mem_cons.mp hv with | inl h => subst h; rfl | inr h => exact hvL v h
          · intro v hv; cases List.mem_cons.mp hv with | inl h => subst h; rfl | inr h => exact hvR v h
        · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
          have hna : (isFuncVal a || isMethVal a) = false := by
            cases hfa : isFuncVal a <;> cases hma : isMethVal a <;> simp [hfa, hma] at hc3 ⊢
          have hnb : (isFuncVal b || isMethVal b) = false := by
            cases hfb : isFuncVal b <;> cases hmb : isMethVal b <;> simp [hfb, hmb] at hc3 ⊢
          refine ⟨?_, ?_, .cons (ha.2 hna) htL, .cons (hb.2 hnb) htR⟩
          · intro v hv; cases List.mem_cons.mp hv with | inl h => subst h; exact ha.1 | inr h => exact hvL v h
          · intro v hv; cases List.mem_cons.mp hv with | inl h => subst h; exact hb.1 | inr h => exact hvR v h

private theorem instantiateVariantFields_nil_eq (vd : VariantDecl) {ts : List Ty}
    (heq : vd.fields.map Prod.snd = ts) :
    instantiateVariantFields vd [] = ts.map (substTyList []) := by
  unfold instantiateVariantFields
  rw [← heq, List.map_map]
  rfl

private theorem unpack_isEqStepAdt {Δ : Adts} {sId rId mId : Nat}
    (h : isEqStepAdt Δ sId rId mId = true) :
    ∃ rAdt rv0 rv1 rv2 sAdt sv0 sv1 sv2,
      Δ[rId]? = some rAdt ∧
      rAdt.variances = [] ∧
      rAdt.variants[0]? = some rv0 ∧ instantiateVariantFields rv0 [] = [] ∧
      rAdt.variants[1]? = some rv1 ∧ instantiateVariantFields rv1 [] = [.str, .top, .top] ∧
      rAdt.variants[2]? = some rv2 ∧ instantiateVariantFields rv2 [] = [.str, .top, .top] ∧
      Δ[sId]? = some sAdt ∧
      sAdt.variances = [] ∧
      sAdt.variants[0]? = some sv0 ∧ instantiateVariantFields sv0 [] = [.data rId []] ∧
      sAdt.variants[1]? = some sv1 ∧
        instantiateVariantFields sv1 [] = [.bool, .str, .rawArray .top, .rawArray .top] ∧
      sAdt.variants[2]? = some sv2 ∧
        instantiateVariantFields sv2 [] =
          [.arrow [.arrow [.top, .top] (.data rId []), .data mId []] (.data rId [])] := by
  simp only [isEqStepAdt, isEqResAdt, Bool.and_eq_true] at h
  rcases h with ⟨⟨hr, _⟩, hs⟩
  cases hgetR : Δ[rId]? with
  | none => simp [hgetR] at hr
  | some rAdt =>
    simp only [hgetR, List.isEmpty_iff, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨hrVar, _⟩, hrVs⟩
    cases hvsR : rAdt.variants with
    | nil => simp [hvsR] at hrVs
    | cons rv0 rrest0 =>
      cases rrest0 with
      | nil => simp [hvsR] at hrVs
      | cons rv1 rrest1 =>
        cases rrest1 with
        | nil => simp [hvsR] at hrVs
        | cons rv2 rrest2 =>
          cases rrest2 with
          | cons _ _ => simp [hvsR] at hrVs
          | nil =>
            simp only [hvsR, List.isEmpty_iff, Bool.and_eq_true] at hrVs
            cases hgetS : Δ[sId]? with
            | none => simp [hgetS] at hs
            | some sAdt =>
              simp only [hgetS, List.isEmpty_iff, Bool.and_eq_true] at hs
              rcases hs with ⟨⟨hsVar, _⟩, hsVs⟩
              cases hvsS : sAdt.variants with
              | nil => simp [hvsS] at hsVs
              | cons sv0 srest0 =>
                cases srest0 with
                | nil => simp [hvsS] at hsVs
                | cons sv1 srest1 =>
                  cases srest1 with
                  | nil => simp [hvsS] at hsVs
                  | cons sv2 srest2 =>
                    cases srest2 with
                    | cons _ _ => simp [hvsS] at hsVs
                    | nil =>
                      simp only [hvsS, Bool.and_eq_true] at hsVs
                      rcases hrVs with ⟨⟨⟨⟨⟨_, hrv0_nil⟩, _⟩, hrv1_ty⟩, _⟩, hrv2_ty⟩
                      rcases hsVs with ⟨⟨⟨⟨⟨_, hsv0_ty⟩, _⟩, hsv1_ty⟩, _⟩, hsv2_ty⟩
                      have hrv0 : instantiateVariantFields rv0 [] = [] := by
                        simp [instantiateVariantFields, hrv0_nil]
                      have hrv1 : instantiateVariantFields rv1 [] = [.str, .top, .top] :=
                        instantiateVariantFields_nil_eq rv1 (tyEqList_sound hrv1_ty)
                      have hrv2 : instantiateVariantFields rv2 [] = [.str, .top, .top] :=
                        instantiateVariantFields_nil_eq rv2 (tyEqList_sound hrv2_ty)
                      have hsv0 : instantiateVariantFields sv0 [] = [.data rId []] :=
                        instantiateVariantFields_nil_eq sv0 (tyEqList_sound hsv0_ty)
                      have hsv1 : instantiateVariantFields sv1 [] = [.bool, .str, .rawArray .top, .rawArray .top] :=
                        instantiateVariantFields_nil_eq sv1 (tyEqList_sound hsv1_ty)
                      have hsv2 : instantiateVariantFields sv2 [] =
                          [.arrow [.arrow [.top, .top] (.data rId []), .data mId []] (.data rId [])] :=
                        instantiateVariantFields_nil_eq sv2 (tyEqList_sound hsv2_ty)
                      exact ⟨rAdt, rv0, rv1, rv2, sAdt, sv0, sv1, sv2,
                        rfl, hrVar, by simp [hvsR], hrv0, by simp [hvsR], hrv1, by simp [hvsR], hrv2,
                        rfl, hsVar, by simp [hvsS], hsv0, by simp [hvsS], hsv1, by simp [hvsS], hsv2⟩

set_option maxHeartbeats 1600000 in
private theorem evalEqStep_ok_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {σ σ' : Store}
    {alloc alloc' sId rId mId : Nat} {args : List Expr} {v' : Expr}
    (hwfAdts : WfAdts Δ)
    (hwfDefs : WfDefsAt Δ D ST)
    (hwfHooks : WfHooksAt Δ D)
    (hwt : WellTypedStore Δ D ST σ)
    (hstepAdt : isEqStepAdt Δ sId rId mId = true)
    (hvs : ∀ v ∈ args, isVal v = true)
    (hargs : HasTypeArgs Δ D ST 0 [] [] [] args [.top, .top, .bool, .num, .num])
    (hev : evalEqStep Δ D σ alloc sId rId mId args = some (σ', alloc', .ok v')) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧
      HasType Δ D ST' 0 [] [] [] v' (.data sId []) := by
  obtain ⟨rAdt, rv0, rv1, rv2, sAdt, sv0, sv1, sv2,
    hgetR, hrVar, hrv0_get, hrv0_f, hrv1_get, hrv1_f, hrv2_get, hrv2_f,
    hgetS, hsVar, hsv0_get, hsv0_f, hsv1_get, hsv1_f, hsv2_get, hsv2_f⟩ := unpack_isEqStepAdt hstepAdt
  obtain ⟨v1, v2, v3, v4, v5, rfl, ht1, ht2, ht3, ht4, ht5⟩ := unpack_hasTypeArgs5 hargs
  obtain ⟨isNow, rfl⟩ := canonical_bool (hvs v3 (by simp)) ht3
  obtain ⟨nkVal, rfl⟩ := canonical_num (hvs v4 (by simp)) ht4
  obtain ⟨tolVal, rfl⟩ := canonical_num (hvs v5 (by simp)) ht5
  unfold evalEqStep at hev
  cases hcore : evalEqStepCore Δ D σ alloc sId rId mId
      [v1, v2, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)] with
  | none => rw [hcore] at hev; cases hev
  | some coreRes =>
    rw [hcore] at hev
    cases coreRes with
    | error _ => cases hev
    | ok triple =>
      rcases triple with ⟨σ1, a1, outE⟩
      cases hev
      dsimp only [evalEqStepCore] at hcore
      cases hval12 : !(isVal v1 && isVal v2) with
      | true => rw [hval12] at hcore; simp at hcore
      | false =>
                              rw [hval12, ite_eq_right Bool.false_ne_true] at hcore
                              simp only [Bool.not_eq_false', Bool.and_eq_true] at hval12
                              obtain ⟨hv1, hv2⟩ := hval12
                              have hmkDoneEq : ∀ {σx ax vx},
                                  (Except.ok (σ, alloc + 1, Expr.adtCtor sId 0 [] (some alloc)
                                    [Expr.adtCtor rId 0 [] (some 0) []]) : Except DynErr (Store × Nat × Expr)) =
                                    .ok (σx, ax, vx) →
                                  ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σx ∧
                                    HasType Δ D ST' 0 [] [] [] vx (.data sId []) := by
                                intro σx ax vx hq
                                cases hq
                                have hr0 : HasType Δ D ST 0 [] [] [] (.adtCtor rId 0 [] (some 0) []) (.data rId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some 0) (args := [])
                                    hgetR hrv0_get (by simp [hrVar]) rfl rfl rfl (by rw [hrv0_f]; exact .nil)
                                  simpa [hrVar] using h0
                                have hs0 : HasType Δ D ST 0 [] [] []
                                    (.adtCtor sId 0 [] (some alloc) [.adtCtor rId 0 [] (some 0) []]) (.data sId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some alloc)
                                    hgetS hsv0_get (by simp [hsVar]) rfl rfl rfl (by rw [hsv0_f]; exact .cons hr0 .nil)
                                  simpa [hsVar] using h0
                                exact ⟨ST, storeTyExt_refl ST, hwt, hs0⟩
                              have hmkDoneNE : ∀ (rsn : PString) {σx ax vx},
                                  (Except.ok (σ, alloc + 2, Expr.adtCtor sId 0 [] (some (alloc + 1))
                                    [Expr.adtCtor rId 1 [] (some alloc) [.lit (.str rsn), v1, v2]]) :
                                      Except DynErr (Store × Nat × Expr)) = .ok (σx, ax, vx) →
                                  ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σx ∧
                                    HasType Δ D ST' 0 [] [] [] vx (.data sId []) := by
                                intro rsn σx ax vx hq
                                cases hq
                                have hstr : HasType Δ D ST 0 [] [] [] (.lit (.str rsn)) .str :=
                                  .t_subsumption .t_lit_str rfl .sep_sing_str
                                have hr1 : HasType Δ D ST 0 [] [] []
                                    (.adtCtor rId 1 [] (some alloc) [.lit (.str rsn), v1, v2]) (.data rId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some alloc)
                                    hgetR hrv1_get (by simp [hrVar]) rfl rfl rfl
                                    (by rw [hrv1_f]; exact .cons hstr (.cons ht1 (.cons ht2 .nil)))
                                  simpa [hrVar] using h0
                                have hs0 : HasType Δ D ST 0 [] [] []
                                    (.adtCtor sId 0 [] (some (alloc + 1))
                                      [.adtCtor rId 1 [] (some alloc) [.lit (.str rsn), v1, v2]]) (.data sId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some (alloc + 1))
                                    hgetS hsv0_get (by simp [hsVar]) rfl rfl rfl (by rw [hsv0_f]; exact .cons hr1 .nil)
                                  simpa [hsVar] using h0
                                exact ⟨ST, storeTyExt_refl ST, hwt, hs0⟩
                              have hmkDoneUnk : ∀ (rsn : PString) {σx ax vx},
                                  (Except.ok (σ, alloc + 2, Expr.adtCtor sId 0 [] (some (alloc + 1))
                                    [Expr.adtCtor rId 2 [] (some alloc) [.lit (.str rsn), v1, v2]]) :
                                      Except DynErr (Store × Nat × Expr)) = .ok (σx, ax, vx) →
                                  ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σx ∧
                                    HasType Δ D ST' 0 [] [] [] vx (.data sId []) := by
                                intro rsn σx ax vx hq
                                cases hq
                                have hstr : HasType Δ D ST 0 [] [] [] (.lit (.str rsn)) .str :=
                                  .t_subsumption .t_lit_str rfl .sep_sing_str
                                have hr2 : HasType Δ D ST 0 [] [] []
                                    (.adtCtor rId 2 [] (some alloc) [.lit (.str rsn), v1, v2]) (.data rId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some alloc)
                                    hgetR hrv2_get (by simp [hrVar]) rfl rfl rfl
                                    (by rw [hrv2_f]; exact .cons hstr (.cons ht1 (.cons ht2 .nil)))
                                  simpa [hrVar] using h0
                                have hs0 : HasType Δ D ST 0 [] [] []
                                    (.adtCtor sId 0 [] (some (alloc + 1))
                                      [.adtCtor rId 2 [] (some alloc) [.lit (.str rsn), v1, v2]]) (.data sId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST) (tvars := 0) (ΓK := []) (ΓR := []) (Γ := [])
                                    (tyArgs := []) (alloc := some (alloc + 1))
                                    hgetS hsv0_get (by simp [hsVar]) rfl rfl rfl (by rw [hsv0_f]; exact .cons hr2 .nil)
                                  simpa [hsVar] using h0
                                exact ⟨ST, storeTyExt_refl ST, hwt, hs0⟩
                              have hmkChildren : ∀ (trackCycle : Bool) (pairs : List (Expr × Expr)) {σx ax vx},
                                  (∀ p ∈ pairs, ValidChildElem Δ D ST p.1 ∧ ValidChildElem Δ D ST p.2) →
                                  (let (postUnk, lefts, rights) := sanitizeChildPairs pairs
                                   (Except.ok (σ ++ [StoreCell.arrCell .top lefts, StoreCell.arrCell .top rights], alloc + 1,
                                     Expr.adtCtor sId 1 [] (some alloc)
                                       [ .lit (.bool trackCycle)
                                       , .lit (.str postUnk)
                                       , .arrVal σ.length
                                       , .arrVal (σ.length + 1) ]) : Except DynErr (Store × Nat × Expr))) =
                                    .ok (σx, ax, vx) →
                                  ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σx ∧
                                    HasType Δ D ST' 0 [] [] [] vx (.data sId []) := by
                                intro trackCycle pairs σx ax vx hvalid hq
                                have hsan := sanitizeChildPairs_typed pairs hvalid
                                rcases hsP : sanitizeChildPairs pairs with ⟨postUnk, lefts, rights⟩
                                rw [hsP] at hsan hq
                                dsimp only at hsan hq
                                obtain ⟨hvL, hvR, htL, htR⟩ := hsan
                                cases hq
                                let ST1 := ST ++ [CellTy.arrTy .top]
                                let ST2 := ST1 ++ [CellTy.arrTy .top]
                                have hExt1 : StoreTyExt ST ST1 := storeTyExt_append ST [CellTy.arrTy .top]
                                have hExt2 : StoreTyExt ST1 ST2 := storeTyExt_append ST1 [CellTy.arrTy .top]
                                have hExt : StoreTyExt ST ST2 := storeTyExt_trans hExt1 hExt2
                                have hwt1 : WellTypedStore Δ D ST1 (σ ++ [.arrCell .top lefts]) :=
                                  wellTypedStore_append hwt (.wt_arr rfl rfl rfl hvL (hasTypeArgs_storeExt hExt1 htL))
                                have hwt2_assoc : WellTypedStore Δ D ST2
                                    ((σ ++ [.arrCell .top lefts]) ++ [.arrCell .top rights]) :=
                                  wellTypedStore_append hwt1 (.wt_arr rfl rfl rfl hvR (hasTypeArgs_storeExt hExt htR))
                                rw [List.append_assoc] at hwt2_assoc
                                have hlocL1 : ST1[σ.length]? = some (.arrTy .top) := by
                                  rw [← hwt.1]; exact getElem?_append_singleton_self ST (.arrTy .top)
                                have hlocL2 : ST2[σ.length]? = some (.arrTy .top) := hExt2 _ _ hlocL1
                                have hlocR2 : ST2[σ.length + 1]? = some (.arrTy .top) := by
                                  have hlen1 : (σ ++ [StoreCell.arrCell .top lefts]).length = σ.length + 1 := by simp
                                  rw [← hlen1, ← hwt1.1]
                                  exact getElem?_append_singleton_self ST1 (.arrTy .top)
                                have hstr : HasType Δ D ST2 0 [] [] [] (.lit (.str postUnk)) .str :=
                                  .t_subsumption .t_lit_str rfl .sep_sing_str
                                have htc : HasType Δ D ST2 0 [] [] [] (.lit (.bool trackCycle)) .bool := .t_lit_bool
                                have hs1 : HasType Δ D ST2 0 [] [] []
                                    (.adtCtor sId 1 [] (some alloc)
                                      [ .lit (.bool trackCycle)
                                      , .lit (.str postUnk)
                                      , .arrVal σ.length
                                      , .arrVal (σ.length + 1) ]) (.data sId []) := by
                                  have h0 := HasType.t_adtCtor (Δ := Δ) (D := D) (ST := ST2)
                                    (tvars := 0) (ΓK := []) (ΓR := []) (Γ := []) (tyArgs := []) (alloc := some alloc)
                                    hgetS hsv1_get (by simp [hsVar]) rfl rfl rfl
                                    (by rw [hsv1_f]
                                        exact .cons htc
                                          (.cons hstr (.cons (.t_arrVal hlocL2 rfl rfl rfl)
                                            (.cons (.t_arrVal hlocR2 rfl rfl rfl) .nil))))
                                  simpa [hsVar] using h0
                                exact ⟨ST2, hExt, hwt2_assoc, hs1⟩
                              obtain ⟨hvp1, U1, htu1⟩ := peelValToClosed_typed hwfAdts hv1 ht1
                              obtain ⟨hvp2, U2, htu2⟩ := peelValToClosed_typed hwfAdts hv2 ht2
                              cases hnk : exactInt? nkVal with
                              | none => rw [hnk] at hcore; cases hcore
                              | some nk =>
                                rw [hnk] at hcore
                                dsimp only at hcore
                                cases hnk1 : (nk < 0 || nk > 3) with
                                | true => rw [hnk1, ite_eq_left rfl] at hcore; cases hcore
                                | false =>
                                  rw [hnk1, ite_eq_right Bool.false_ne_true] at hcore
                                  cases hnk2 : (nk != 0 && numIsNeg tolVal) with
                                  | true => rw [hnk2, ite_eq_left rfl] at hcore; cases hcore
                                  | false =>
                                    rw [hnk2, ite_eq_right Bool.false_ne_true] at hcore
                                    cases hfn12 : (isFuncVal (peelValToClosed v1) && isFuncVal (peelValToClosed v2)) with
                                    | true =>
                                      rw [hfn12, ite_eq_left rfl] at hcore
                                      exact hmkDoneUnk _ (Option.some.inj hcore)
                                    | false =>
                                      rw [hfn12, ite_eq_right Bool.false_ne_true] at hcore
                                      cases hmt12 : (isMethVal (peelValToClosed v1) && isMethVal (peelValToClosed v2)) with
                                      | true =>
                                        rw [hmt12, ite_eq_left rfl] at hcore
                                        exact hmkDoneUnk _ (Option.some.inj hcore)
                                      | false =>
                                        rw [hmt12, ite_eq_right Bool.false_ne_true] at hcore
                                        generalize hu1_eq : peelValToClosed v1 = u1 at hcore hvp1 htu1
                                        generalize hu2_eq : peelValToClosed v2 = u2 at hcore hvp2 htu2
                                        cases u1 <;> first
                                          | exact hmkDoneNE "" (Option.some.inj hcore)
                                          | (cases u2 <;>
                                              try ((try cases ‹Lit›) <;> (try cases ‹Lit›) <;> (try cases ‹Option Nat›) <;> (try cases ‹Option Nat›) <;> exact hmkDoneNE "" (Option.some.inj hcore)))
                                        case lit.lit la lb =>
                                          cases la <;> cases lb <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case num.num n1 n2 =>
                                            dsimp only at hcore
                                            cases hleaf : eqStepNumLeaf nk tolVal n1 n2 with
                                            | error _ => rw [hleaf] at hcore; cases hcore
                                            | ok ansP =>
                                              rw [hleaf] at hcore
                                              rcases ansP with ⟨ans, rsn⟩
                                              cases ans with
                                              | eqTrue => exact hmkDoneEq (Option.some.inj hcore)
                                              | eqFalse => exact hmkDoneNE rsn (Option.some.inj hcore)
                                              | eqUnknown => exact hmkDoneUnk rsn (Option.some.inj hcore)
                                          case str.str s1 s2 =>
                                            dsimp only at hcore
                                            cases hs : (s1 == s2) with
                                            | true =>
                                              rw [hs, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hs, ite_eq_right Bool.false_ne_true] at hcore
                                              exact hmkDoneNE "" (Option.some.inj hcore)
                                          case bool.bool b1 b2 =>
                                            dsimp only at hcore
                                            cases hb : (b1 == b2) with
                                            | true =>
                                              rw [hb, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hb, ite_eq_right Bool.false_ne_true] at hcore
                                              exact hmkDoneNE "" (Option.some.inj hcore)
                                          case nothing.nothing =>
                                            exact hmkDoneEq (Option.some.inj hcore)
                                        case refVal.refVal l1 l2 =>
                                          dsimp only at hcore
                                          cases hnow : (!isNow) with
                                          | true =>
                                            rw [hnow, ite_eq_left rfl] at hcore
                                            cases hl : (l1 == l2) with
                                            | true =>
                                              rw [hl, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hl, ite_eq_right Bool.false_ne_true] at hcore
                                              exact hmkDoneNE "" (Option.some.inj hcore)
                                          | false =>
                                            rw [hnow, ite_eq_right Bool.false_ne_true] at hcore
                                            cases hl : (l1 == l2) with
                                            | true =>
                                              rw [hl, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hl, ite_eq_right Bool.false_ne_true] at hcore
                                              cases hc1 : σ[l1]? with
                                              | none =>
                                                rw [hc1] at hcore
                                                cases hc2 : σ[l2]? with
                                                | none => rw [hc2] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                | some cell2 =>
                                                  rw [hc2] at hcore
                                                  cases cell2 with
                                                  | arrCell _ _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                  | refCell _ o2 =>
                                                    cases o2 with
                                                    | none => cases hcore
                                                    | some _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                              | some cell1 =>
                                                rw [hc1] at hcore
                                                cases cell1 with
                                                | arrCell _ _ =>
                                                  cases hc2 : σ[l2]? with
                                                  | none => rw [hc2] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                  | some cell2 =>
                                                    rw [hc2] at hcore
                                                    cases cell2 with
                                                    | arrCell _ _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                    | refCell _ o2 =>
                                                      cases o2 with
                                                      | none => cases hcore
                                                      | some _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                | refCell _ o1 =>
                                                  cases o1 with
                                                  | none => cases hcore
                                                  | some a1 =>
                                                    cases hc2 : σ[l2]? with
                                                    | none => rw [hc2] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                    | some cell2 =>
                                                      rw [hc2] at hcore
                                                      cases cell2 with
                                                      | arrCell _ _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                      | refCell _ o2 =>
                                                        cases o2 with
                                                        | none => cases hcore
                                                        | some a2 =>
                                                          cases val_typing_inv rfl htu1 with
                                                          | cvi_refVal hST1 _ _ _ _ =>
                                                            cases val_typing_inv rfl htu2 with
                                                            | cvi_refVal hST2 _ _ _ _ =>
                                                              obtain ⟨_, hσ1, hwtc1⟩ := hwt.2 l1 _ hST1
                                                              obtain ⟨_, hσ2, hwtc2⟩ := hwt.2 l2 _ hST2
                                                              rw [hc1] at hσ1; cases hσ1
                                                              rw [hc2] at hσ2; cases hσ2
                                                              cases hwtc1 with
                                                              | wt_ref_some _ _ _ hva1 hta1 =>
                                                                cases hwtc2 with
                                                                | wt_ref_some _ _ _ hva2 hta2 =>
                                                                  refine hmkChildren _ [(a1, a2)] ?_ (Option.some.inj hcore)
                                                                  intro p hp
                                                                  simp at hp; subst hp
                                                                  exact ⟨validChildElem_of_typed hva1 hta1,
                                                                    validChildElem_of_typed hva2 hta2⟩
                                        case arrVal.arrVal l1 l2 =>
                                          dsimp only at hcore
                                          cases hnow : (!isNow) with
                                          | true =>
                                            rw [hnow, ite_eq_left rfl] at hcore
                                            cases hl : (l1 == l2) with
                                            | true =>
                                              rw [hl, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hl, ite_eq_right Bool.false_ne_true] at hcore
                                              exact hmkDoneNE "" (Option.some.inj hcore)
                                          | false =>
                                            rw [hnow, ite_eq_right Bool.false_ne_true] at hcore
                                            cases hl : (l1 == l2) with
                                            | true =>
                                              rw [hl, ite_eq_left rfl] at hcore
                                              exact hmkDoneEq (Option.some.inj hcore)
                                            | false =>
                                              rw [hl, ite_eq_right Bool.false_ne_true] at hcore
                                              cases hc1 : σ[l1]? with
                                              | none => rw [hc1] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                              | some cell1 =>
                                                rw [hc1] at hcore
                                                cases cell1 with
                                                | refCell _ _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                | arrCell _ es1 =>
                                                  cases hc2 : σ[l2]? with
                                                  | none => rw [hc2] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                  | some cell2 =>
                                                    rw [hc2] at hcore
                                                    cases cell2 with
                                                    | refCell _ _ => exact hmkDoneNE "" (Option.some.inj hcore)
                                                    | arrCell _ es2 =>
                                                      dsimp only at hcore
                                                      split at hcore
                                                      · exact hmkDoneNE "" (Option.some.inj hcore)
                                                      · cases val_typing_inv rfl htu1 with
                                                        | cvi_arrVal hST1 _ _ _ _ =>
                                                          cases val_typing_inv rfl htu2 with
                                                          | cvi_arrVal hST2 _ _ _ _ =>
                                                            obtain ⟨_, hσ1, hwtc1⟩ := hwt.2 l1 _ hST1
                                                            obtain ⟨_, hσ2, hwtc2⟩ := hwt.2 l2 _ hST2
                                                            rw [hc1] at hσ1; cases hσ1
                                                            rw [hc2] at hσ2; cases hσ2
                                                            cases hwtc1 with
                                                            | wt_arr _ _ _ hvs1 hts1 =>
                                                              cases hwtc2 with
                                                              | wt_arr _ _ _ hvs2 hts2 =>
                                                                refine hmkChildren _ (es1.zip es2) ?_ (Option.some.inj hcore)
                                                                exact zip_validChildPairs
                                                                  (hasTypeArgs_validChildElems (forall_to_isValList hvs1) hts1)
                                                                  (hasTypeArgs_validChildElems (forall_to_isValList hvs2) hts2)
                                        case tuple.tuple id1? es1 id2? es2 =>
                                          cases id1? <;> cases id2? <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case some.some id1 id2 =>
                                              dsimp only at hcore
                                              split at hcore
                                              · exact hmkDoneEq (Option.some.inj hcore)
                                              · split at hcore
                                                · exact hmkDoneNE "" (Option.some.inj hcore)
                                                · have hvu1 : isVal (.tuple (some id1) es1) = true := by
                                                    simpa [isPolySafe] using hvp1
                                                  have hvu2 : isVal (.tuple (some id2) es2) = true := by
                                                    simpa [isPolySafe] using hvp2
                                                  cases val_typing_inv hvu1 htu1 with
                                                  | cvi_tuple hvl1 hts1 _ =>
                                                    cases val_typing_inv hvu2 htu2 with
                                                    | cvi_tuple hvl2 hts2 _ =>
                                                      exact hmkChildren _ (es1.zip es2)
                                                        (zip_validChildPairs
                                                          (hasTypeArgs_validChildElems hvl1 hts1)
                                                          (hasTypeArgs_validChildElems hvl2 hts2))
                                                        (Option.some.inj hcore)
                                        case record.record id1? fs1 id2? fs2 =>
                                          cases id1? <;> cases id2? <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case some.some id1 id2 =>
                                              dsimp only at hcore
                                              split at hcore
                                              · exact hmkDoneEq (Option.some.inj hcore)
                                              · split at hcore
                                                · exact hmkDoneNE "" (Option.some.inj hcore)
                                                · cases hal : alignRecordChildPairs fs2 fs1 with
                                                  | none => rw [hal] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                  | some pairs =>
                                                    rw [hal] at hcore
                                                    have hvu1 : isVal (.record (some id1) fs1) = true := by
                                                      simpa [isPolySafe] using hvp1
                                                    have hvu2 : isVal (.record (some id2) fs2) = true := by
                                                      simpa [isPolySafe] using hvp2
                                                    cases val_typing_inv hvu1 htu1 with
                                                    | cvi_record hvf1 hc1 _ _ =>
                                                      cases val_typing_inv hvu2 htu2 with
                                                      | cvi_record hvf2 hc2 _ _ =>
                                                        exact hmkChildren _ pairs
                                                          (alignRecordChildPairs_valid
                                                            (recordFields_validChildElems hvf2 hc2.2.2.2.2)
                                                            (recordFields_validChildElems hvf1 hc1.2.2.2.2) hal)
                                                          (Option.some.inj hcore)
                                        case rowLit.rowLit id1? fs1 id2? fs2 =>
                                          cases id1? <;> cases id2? <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case some.some id1 id2 =>
                                              dsimp only at hcore
                                              split at hcore
                                              · exact hmkDoneEq (Option.some.inj hcore)
                                              · split at hcore
                                                · exact hmkDoneNE "" (Option.some.inj hcore)
                                                · have hvu1 : isVal (.rowLit (some id1) fs1) = true := by
                                                    simpa [isPolySafe] using hvp1
                                                  have hvu2 : isVal (.rowLit (some id2) fs2) = true := by
                                                    simpa [isPolySafe] using hvp2
                                                  cases val_typing_inv hvu1 htu1 with
                                                  | cvi_rowLit hvf1 _ _ hfs1 _ =>
                                                    cases val_typing_inv hvu2 htu2 with
                                                    | cvi_rowLit hvf2 _ _ hfs2 _ =>
                                                      exact hmkChildren _ ((fs1.map Prod.snd).zip (fs2.map Prod.snd))
                                                        (zip_validChildPairs
                                                          (hasTypeFields_validChildElems hvf1 hfs1)
                                                          (hasTypeFields_validChildElems hvf2 hfs2))
                                                        (Option.some.inj hcore)
                                        case tableLit.tableLit id1? cols1 ct1 rows1 id2? cols2 ct2 rows2 =>
                                          cases id1? <;> cases id2? <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case some.some id1 id2 =>
                                              dsimp only at hcore
                                              split at hcore
                                              · exact hmkDoneEq (Option.some.inj hcore)
                                              · split at hcore
                                                · exact hmkDoneNE "" (Option.some.inj hcore)
                                                · cases hfl : flattenTableChildPairs rows1 rows2 with
                                                  | none => rw [hfl] at hcore; exact hmkDoneNE "" (Option.some.inj hcore)
                                                  | some pairs =>
                                                    rw [hfl] at hcore
                                                    have hvu1 : isVal (.tableLit (some id1) cols1 ct1 rows1) = true := by
                                                      simpa [isPolySafe] using hvp1
                                                    have hvu2 : isVal (.tableLit (some id2) cols2 ct2 rows2) = true := by
                                                      simpa [isPolySafe] using hvp2
                                                    cases val_typing_inv hvu1 htu1 with
                                                    | cvi_tableLit hvr1 _ _ _ _ _ hrs1 _ =>
                                                      cases val_typing_inv hvu2 htu2 with
                                                      | cvi_tableLit hvr2 _ _ _ _ _ hrs2 _ =>
                                                        exact hmkChildren _ pairs
                                                          (flattenTableChildPairs_valid
                                                            (hasTypeRows_validChildElems hvr1 hrs1)
                                                            (hasTypeRows_validChildElems hvr2 hrs2) hfl)
                                                          (Option.some.inj hcore)
                                        case adtCtor.adtCtor a1 c1 tyArgs1 id1? args1 a2 c2 tyArgs2 id2? args2 =>
                                          cases id1? <;> cases id2? <;>
                                            try (exact hmkDoneNE "" (Option.some.inj hcore))
                                          case some.some id1 id2 =>
                                              have hvu1 : isVal (.adtCtor a1 c1 tyArgs1 (some id1) args1) = true := by
                                                cases args1 <;> simp [isVal, isValList, isPolySafe] at hvp1 ⊢ <;> exact hvp1
                                              have hvu2 : isVal (.adtCtor a2 c2 tyArgs2 (some id2) args2) = true := by
                                                cases args2 <;> simp [isVal, isValList, isPolySafe] at hvp2 ⊢ <;> exact hvp2
                                              dsimp only at hcore
                                              by_cases hneA : (a1 != a2) = true
                                              · simp only [hneA, ↓reduceIte] at hcore
                                                exact hmkDoneNE "" (Option.some.inj hcore)
                                              · have heqA : a1 = a2 := by
                                                  simp [bne_iff_ne] at hneA; exact hneA
                                                subst a2
                                                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcore
                                                split at hcore
                                                · exact hmkDoneEq (Option.some.inj hcore)
                                                · cases val_typing_inv hvu1 htu1 with
                                                  | @cvi_adtCtor _ _ _ _ _ adt1 _ _ hvl1 hadt1 hvar1 hlen1 hsep1 hf1 hnm1 hargs1 _ =>
                                                    cases val_typing_inv hvu2 htu2 with
                                                    | cvi_adtCtor hvl2 hadt2 hvar2 hlen2 hsep2 hf2 hnm2 hargs2 _ =>
                                                      rw [hadt1] at hadt2; cases hadt2
                                                      rw [hadt1] at hcore
                                                      dsimp only at hcore
                                                      have hchildFallback :
                                                          (if (c1 != c2 || args1.length != args2.length) = true then
                                                             some (Except.ok (σ, alloc + 2,
                                                               Expr.adtCtor sId 0 [] (some (alloc + 1))
                                                                 [Expr.adtCtor rId 1 [] (some alloc) [.lit (.str ""), v1, v2]]) :
                                                               Except DynErr (Store × Nat × Expr))
                                                           else
                                                             some (let (postUnk, lefts, rights) := sanitizeChildPairs (args1.zip args2)
                                                               (Except.ok (σ ++ [StoreCell.arrCell .top lefts, StoreCell.arrCell .top rights], alloc + 1,
                                                                 Expr.adtCtor sId 1 [] (some alloc)
                                                                   [ .lit (.bool false)
                                                                   , .lit (.str postUnk)
                                                                   , .arrVal σ.length
                                                                   , .arrVal (σ.length + 1) ]) :
                                                                 Except DynErr (Store × Nat × Expr)))) =
                                                            some (Except.ok (σ', alloc', v') : Except DynErr (Store × Nat × Expr)) →
                                                          ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧
                                                            HasType Δ D ST' 0 [] [] [] v' (.data sId []) := by
                                                        intro hfb
                                                        split at hfb
                                                        · exact hmkDoneNE "" (Option.some.inj hfb)
                                                        · exact hmkChildren false (args1.zip args2)
                                                            (zip_validChildPairs
                                                              (hasTypeArgs_validChildElems hvl1 hargs1)
                                                              (hasTypeArgs_validChildElems hvl2 hargs2))
                                                            (Option.some.inj hfb)
                                                      cases hhk : adt1.equalsHook with
                                                      | none =>
                                                        rw [hhk] at hcore
                                                        dsimp only at hcore
                                                        exact hchildFallback hcore
                                                      | some hk =>
                                                        rw [hhk] at hcore
                                                        dsimp only at hcore
                                                        by_cases hcond :
                                                            (hk.eqResAdtId == rId && hk.eqModeAdtId == mId &&
                                                             tyArgs1.length == adt1.variances.length &&
                                                             tyArgs2.length == adt1.variances.length &&
                                                             (D[hk.defIdx]?).isSome) = true
                                                        · rw [hcond] at hcore
                                                          simp only [↓reduceIte, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hcore
                                                          rcases hcore with ⟨rfl, rfl, rfl⟩
                                                          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hcond
                                                          rcases hcond with ⟨⟨⟨⟨hrEq, hmEq⟩, _⟩, _⟩, d, hd⟩
                                                          subst hrEq; subst hmEq
                                                          have hdProps := hwfDefs d (List.mem_of_getElem? hd)
                                                          have htyD := hwfHooks a1 adt1 hk d hadt1 hhk hd
                                                          have hgvar : HasType Δ D ST 0 [] [] [] (.gvar hk.defIdx)
                                                              (expectedEqualsHookTy a1 adt1 hk.eqResAdtId hk.eqModeAdtId) := by
                                                            rw [← htyD]
                                                            exact .t_gvar hd hdProps.2.1 (wfTy_to_sepTy hdProps.2.2.1)
                                                          have hfnInst := applyTyArgs_expectedEqualsHookTy
                                                            hlen1 hlen2 hsep1 hsep2 hf1 hf2 hnm1 hnm2 hgvar
                                                          let eqCbTy : Ty := .arrow [.top, .top] (.data hk.eqResAdtId [])
                                                          let eqModeTy : Ty := .data hk.eqModeAdtId []
                                                          have hrv2 : RenValid [] [eqCbTy, eqModeTy] (fun i => i + 2) :=
                                                            fun _ _ hi => by simp at hi
                                                          have hfnInstSh : HasType Δ D ST 0 [] [] [eqCbTy, eqModeTy]
                                                              (applyTyArgs (.gvar hk.defIdx) (tyArgs1 ++ tyArgs2))
                                                              (.arrow
                                                                [ .data a1 (adt1.variances.zip tyArgs1)
                                                                , .data a1 (adt1.variances.zip tyArgs2)
                                                                , eqCbTy
                                                                , eqModeTy ]
                                                                (.data hk.eqResAdtId [])) := by
                                                            have hren := typing_rename hfnInst hrv2
                                                            rw [rename_applyTyArgs_gvar Δ (fun i => i + 2) (tyArgs1 ++ tyArgs2) rfl] at hren
                                                            exact hren
                                                          have hu1_exact := HasType.t_adtCtor (alloc := some id1)
                                                            hadt1 hvar1 hlen1 hsep1 hf1 hnm1 hargs1
                                                          have hu2_exact := HasType.t_adtCtor (alloc := some id2)
                                                            hadt1 hvar2 hlen2 hsep2 hf2 hnm2 hargs2
                                                          have hu1Sh := typing_rename hu1_exact hrv2
                                                          have hu2Sh := typing_rename hu2_exact hrv2
                                                          have hlam : HasType Δ D ST 0 [] [] []
                                                              (.lam [eqCbTy, eqModeTy]
                                                                (.app (applyTyArgs (.gvar hk.defIdx) (tyArgs1 ++ tyArgs2))
                                                                  [ rename Δ (fun i => i + 2) (.adtCtor a1 c1 tyArgs1 (some id1) args1)
                                                                  , rename Δ (fun i => i + 2) (.adtCtor a1 c2 tyArgs2 (some id2) args2)
                                                                  , .bvar 0, .bvar 1 ]))
                                                              (.arrow [eqCbTy, eqModeTy] (.data hk.eqResAdtId [])) :=
                                                            .t_lam rfl rfl
                                                              (.t_app hfnInstSh
                                                                (.cons hu1Sh (.cons hu2Sh
                                                                  (.cons (.t_bvar rfl) (.cons (.t_bvar rfl) .nil)))))
                                                          refine ⟨ST, storeTyExt_refl ST, hwt, ?_⟩
                                                          have hzipNil : Ty.data sId [] = Ty.data sId (sAdt.variances.zip []) := by
                                                            simp [hsVar]
                                                          rw [hzipNil]
                                                          refine HasType.t_adtCtor hgetS hsv2_get (by simp [hsVar]) rfl rfl rfl ?_
                                                          rw [hsv2_f]
                                                          exact .cons hlam .nil
                                                        · rw [Bool.eq_false_iff.mpr hcond] at hcore
                                                          simp only [Bool.false_eq_true, ↓reduceIte] at hcore
                                                          exact hchildFallback hcore

set_option maxHeartbeats 2000000 in
theorem preservation_step_at {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D]
    {σ σ' : Store} {alloc alloc' : Nat} {e e' : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfHooks : WfHooksAt Δ D) (hwfDefs : WfDefsAt Δ D ST)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' (.step e')) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧ HasType Δ D ST' 0 [] [] [] e' T := by
  suffices hmain : ∀ {tvars ΓK ΓR Γ e0 U},
      HasType Δ D ST tvars ΓK ΓR Γ e0 U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 e1}, Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧ HasType Δ D ST' 0 [] [] [] e1 U from
    hmain ht rfl rfl rfl rfl hs
  intro tvars ΓK ΓR Γ e0 U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e0 U _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 e1}, Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧ HasType Δ D ST' 0 [] [] [] e1 U)
    (fun tvars ΓK ΓR Γ es ts _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 vs e0 e1 rest}, es = vs ++ e0 :: rest →
        Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧ HasTypeArgs Δ D ST' 0 [] [] [] (vs ++ e1 :: rest) ts)
    (fun tvars ΓK ΓR Γ fs fts _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 vfs k e0 e1 rest}, fs = vfs ++ (k, e0) :: rest →
        Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧ HasTypeFields Δ D ST' 0 [] [] [] (vfs ++ (k, e1) :: rest) fts)
    (fun tvars ΓK ΓR Γ rows colTys _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 vrows vs e0 e1 restCells restRows},
        rows = vrows ++ (vs ++ e0 :: restCells) :: restRows →
        Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧
          HasTypeRows Δ D ST' 0 [] [] [] (vrows ++ (vs ++ e1 :: restCells) :: restRows) colTys)
    (fun tvars ΓK ΓR Γ es ks _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ {σ2 a1 a2 vs e0 e1 rest}, es = vs ++ e0 :: rest →
        Step Δ D σ a1 e0 σ2 a2 (.step e1) →
        ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ2 ∧ HasTypeSelectCols Δ D ST' 0 [] [] [] (vs ++ e1 :: rest) ks)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_bvar => intros; rename_i hs0; cases hs0
  case t_gvar =>
    intro _ _ _ _ _ d hd _ _ _ _ _ _ _ _ _ _ hs0
    cases hs0 with
    | s_gvar hd' =>
      rw [hd] at hd'; cases hd'
      exact ⟨ST, storeTyExt_refl ST, hwt, (hwfDefs d (List.mem_of_getElem? hd)).2.2.2⟩
  case t_lit_num => intros; rename_i hs0; cases hs0
  case t_lit_str => intros; rename_i hs0; cases hs0
  case t_lit_bool => intros; rename_i hs0; cases hs0
  case t_lit_nothing => intros; rename_i hs0; cases hs0
  case t_lam => intros; rename_i hs0; cases hs0
  case t_recLam => intros; rename_i hs0; cases hs0
  case t_letrec =>
    intro _ _ _ _ sig bodies body _ hlen hsepSig hfSig hbodies hbody _ _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_letrec =>
      exact ⟨ST, storeTyExt_refl ST, hwt, typing_substList hwfAdts rfl (mkRecLams_typed hlen hsepSig hfSig hbodies) hbody⟩
  case t_methVal => intros; rename_i hs0; cases hs0
  case t_tyLam => intros; rename_i hs0; cases hs0
  case t_tyApp =>
    intro _ _ _ _ e bodyTy argTy he hsepA hfA hnmA ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hfForall : freeFrom 0 0 0 (.forall_ bodyTy) = true := hasType_freeFrom he rfl
    have hfSubOut : freeFrom 0 0 0 (substTy0 argTy bodyTy) = true :=
      freeFrom_substTy0 hfA (by simpa [freeFrom] using hfForall)
    cases hs0 with
    | s_tyApp_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_tyApp he' hsepA hfA hnmA⟩
    | s_tyApp_tyLam =>
      cases val_typing_inv rfl he with
      | cvi_tyLam _ hbody hsub =>
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
          (typing_substTy0 hwfAdts hbody hsepA hfA hnmA)
          hfSubOut
          (sepSub_substTy0 hsepA hnmA (sepSub_forall_inv hsub))⟩
    | s_tyApp_recLam _ _ =>
      cases val_typing_inv rfl he with
      | cvi_recLam hlen hsig hsepSig hfSig hsepRes hfRes happ hbodies hsub =>
        rcases applyPolyArgsRel_wrapPolyBinders_shape happ with
          ⟨_, _, _, rfl⟩ | ⟨_, ⟨b0, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · have happ' := applyPolyArgsRel_append_ty hsepA hfA hnmA happ
          have hsepNext : SepTy [] [] (substTy0 argTy b0) = true :=
            sepTy_substTy0 rfl hsepA hnmA (by simpa [SepTy] using hsepRes)
          have hfNext : freeFrom 0 0 0 (substTy0 argTy b0) = true :=
            freeFrom_substTy0 hfA (by simpa [freeFrom] using hfRes)
          exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
            (.t_recLam hlen hsig hsepSig hfSig hsepNext hfNext happ' (by simpa using hbodies))
            hfSubOut
            (sepSub_substTy0 hsepA hnmA (sepSub_forall_inv hsub))⟩
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · cases sub_to_subHead (sepSub_to_sub hsub)
  case t_keyLam => intros; rename_i hs0; cases hs0
  case t_keyApp =>
    intro _ _ _ _ e avoid bodyTy k he hwk hap ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hfFK : freeFrom 0 0 0 (.forallKey avoid bodyTy) = true := hasType_freeFrom he rfl
    have hfK : freeColKey 0 k = true := by rwa [← wfColKey_eq_freeColKey]
    have hfSubOut : freeFrom 0 0 0 (substKey0 k bodyTy) = true :=
      freeFrom_substKey0 hfK (by simp [freeFrom] at hfFK; exact hfFK.2)
    cases hs0 with
    | s_keyApp_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_keyApp he' hwk hap⟩
    | s_keyApp_keyLam =>
      cases val_typing_inv rfl he with
      | cvi_keyLam _ _ hbody hsub =>
        obtain ⟨rfl, hsubB⟩ := sepSub_forallKey_inv hsub
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
          (typing_substKey0 hwfAdts hbody hwk hap)
          hfSubOut
          (sepSub_substKey0 hap hsubB)⟩
    | s_keyApp_recLam _ _ =>
      cases val_typing_inv rfl he with
      | cvi_recLam hlen hsig hsepSig hfSig hsepRes hfRes happ hbodies hsub =>
        rcases applyPolyArgsRel_wrapPolyBinders_shape happ with
          ⟨_, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨av0, b0, rfl⟩ | ⟨_, _, rfl⟩⟩
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · obtain ⟨rfl, hsubB⟩ := sepSub_forallKey_inv hsub
          have happ' := applyPolyArgsRel_append_key hwk hap happ
          have hsepNext : SepTy [] [] (substKey0 k b0) = true :=
            sepTy_substAll (allSubstValid_substKey0 rfl hap) (by simp [SepTy] at hsepRes; exact hsepRes)
          have hfNext : freeFrom 0 0 0 (substKey0 k b0) = true :=
            freeFrom_substKey0 hfK (by simp [freeFrom] at hfRes; exact hfRes.2)
          exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
            (.t_recLam hlen hsig hsepSig hfSig hsepNext hfNext happ' (by simpa using hbodies))
            hfSubOut
            (sepSub_substKey0 hap hsubB)⟩
        · cases sub_to_subHead (sepSub_to_sub hsub)
  case t_rowLam => intros; rename_i hs0; cases hs0
  case t_rowApp =>
    intro _ _ _ _ e avoid bodyTy sch he hsepSch hfSch hord hap ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hfFR : freeFrom 0 0 0 (.forallRow avoid bodyTy) = true := hasType_freeFrom he rfl
    have hfSubOut : freeFrom 0 0 0 (substRow0 sch bodyTy) = true :=
      freeFrom_substRow0 hfSch (by simp [freeFrom] at hfFR; exact hfFR.2)
    cases hs0 with
    | s_rowApp_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_rowApp he' hsepSch hfSch hord hap⟩
    | s_rowApp_rowLam =>
      cases val_typing_inv rfl he with
      | cvi_rowLam _ _ hbody hsub =>
        obtain ⟨rfl, hsubB⟩ := sepSub_forallRow_inv hsub
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
          (typing_substRow0 hwfAdts hbody hsepSch hfSch hap)
          hfSubOut
          (sepSub_substRow0 hsepSch hap hsubB)⟩
    | s_rowApp_recLam _ _ =>
      cases val_typing_inv rfl he with
      | cvi_recLam hlen hsig hsepSig hfSig hsepRes hfRes happ hbodies hsub =>
        rcases applyPolyArgsRel_wrapPolyBinders_shape happ with
          ⟨_, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨av0, b0, rfl⟩⟩
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · cases sub_to_subHead (sepSub_to_sub hsub)
        · obtain ⟨rfl, hsubB⟩ := sepSub_forallRow_inv hsub
          have happ' := applyPolyArgsRel_append_row hsepSch hfSch hord hap happ
          have hsepNext : SepTy [] [] (substRow0 sch b0) = true :=
            sepTy_substAll (allSubstValid_substRow0 rfl hsepSch hap) (by simp [SepTy] at hsepRes; exact hsepRes)
          have hfNext : freeFrom 0 0 0 (substRow0 sch b0) = true :=
            freeFrom_substRow0 hfSch (by simp [freeFrom] at hfRes; exact hfRes.2)
          exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
            (.t_recLam hlen hsig hsepSig hfSig hsepNext hfNext happ' (by simpa using hbodies))
            hfSubOut
            (sepSub_substRow0 hsepSch hap hsubB)⟩
  case t_fold =>
    intro _ _ _ _ _ _ hsepM hfM _ ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_fold_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_fold hsepM hfM he'⟩
  case t_unfold =>
    intro _ _ _ _ body e he ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_unfold_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_unfold he'⟩
    | s_unfold_val hv =>
      cases val_typing_inv (by simp [isVal, hv]) he with
      | cvi_fold _ _ _ hv_ty hsub =>
        have heq := sepSub_mu_inv hsub
        subst heq
        exact ⟨ST, storeTyExt_refl ST, hwt, hv_ty⟩
  case t_tuple =>
    intro _ _ _ _ _ _ _ hargs ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tuple_elem_step _ hse =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_tuple hargs'⟩
    | s_tuple_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_tuple hargs⟩
  case t_tupleGet =>
    intro _ _ _ _ e idx ts t he hget ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tupleGet_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_tupleGet he' hget⟩
    | s_tupleGet_val hvs hvget =>
      have hfTs : freeFromList 0 0 0 ts = true := hasType_freeFrom he rfl
      cases val_typing_inv (by simp [isVal, forall_to_isValList hvs]) he with
      | cvi_tuple _ hargs0 hsub =>
        obtain ⟨hcov, _⟩ := sepSub_tuple_inv hsub
        exact ⟨ST, storeTyExt_refl ST, hwt, hasTypeArgs_get? (hasTypeArgs_cov hfTs hcov hargs0) hvget hget⟩
  case t_record =>
    intro _ _ _ _ _ fs _ hdist hfs ihFs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_record_field_step _ hse =>
      obtain ⟨ST', hExt, hwt', hfs'⟩ := ihFs rfl rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_record (by simpa [List.map_append] using hdist) hfs'⟩
    | s_record_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_record hdist hfs⟩
  case t_record_val =>
    intro _ _ _ _ _ _ _ _ hvf; intros; rename_i hs0
    have hns := val_no_step hs0
    simp [isVal, hvf] at hns
  case t_getField =>
    intro _ _ _ _ e k fts t he hlk hnm ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_getField_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_getField he' hlk hnm⟩
    | s_getField_meth hvs hlkv =>
      exact False.elim (getField_noMeth_not_methVal hvs he hlk hnm hlkv)
    | s_getField_val hvs hlkv _ =>
      exact ⟨ST, storeTyExt_refl ST, hwt, getField_val_typed hvs he hlk hlkv⟩
  case t_getFieldDirect =>
    intro _ _ _ _ e k fts t he hlk hnm ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_getFieldDirect_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_getFieldDirect he' hlk hnm⟩
    | s_getFieldDirect_val hvs hlkv _ =>
      exact ⟨ST, storeTyExt_refl ST, hwt, getField_val_typed hvs he hlk hlkv⟩
  case t_getField_meth =>
    intro _ _ _ _ e k fts selfTy fnTy he hlk hvself ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_getField_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_getField_meth he' hlk hvself⟩
    | s_getField_meth hvs hlkv =>
      exact ⟨ST, storeTyExt_refl ST, hwt, getField_methRule_typed hwfAdts hvs he hlk hvself hlkv⟩
    | s_getField_val hvs hlkv hnmv =>
      exact False.elim (getField_methRule_not_nonMethVal hvs he hlk hlkv hnmv)
  case t_getField_open =>
    intro _ _ _ _ e k s t hsepS he hlk hnm ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_getField_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_getField_open hsepS he' hlk hnm⟩
    | s_getField_meth hvs hlkv =>
      exact ⟨ST, storeTyExt_refl ST, hwt, getField_open_meth_typed hwfAdts hvs he hlk hnm hlkv⟩
    | s_getField_val hvs hlkv hnmv =>
      exact ⟨ST, storeTyExt_refl ST, hwt, getField_open_val_typed hvs he hlk hlkv hnmv⟩
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ hdistU hbase hupds ihBase ihUpds htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_recExtend_base_step hsb =>
      obtain ⟨ST', hExt, hwt', hbase'⟩ := ihBase rfl rfl rfl rfl hsb
      exact ⟨ST', hExt, hwt', .t_recExtend_rec hdistU hbase' (hasTypeFields_storeExt hExt hupds)⟩
    | s_recExtend_upd_step _ _ hsu =>
      obtain ⟨ST', hExt, hwt', hupds'⟩ := ihUpds rfl rfl rfl rfl rfl hsu
      exact ⟨ST', hExt, hwt', .t_recExtend_rec (by simpa [List.map_append] using hdistU) (hasType_storeExt hExt hbase) hupds'⟩
    | s_recExtend_val hvs huvs =>
      exact ⟨ST, storeTyExt_refl ST, hwt, mergeRecExtend_rec_typed hvs huvs hdistU hbase hupds⟩
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ hdist hsepS hovr hbase hupds ihBase ihUpds htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_recExtend_base_step hsb =>
      obtain ⟨ST', hExt, hwt', hbase'⟩ := ihBase rfl rfl rfl rfl hsb
      exact ⟨ST', hExt, hwt', .t_recExtend_open hdist hsepS hovr hbase' (hasTypeFields_storeExt hExt hupds)⟩
    | s_recExtend_upd_step _ _ hsu =>
      obtain ⟨ST', hExt, hwt', hupds'⟩ := ihUpds rfl rfl rfl rfl rfl hsu
      exact ⟨ST', hExt, hwt', .t_recExtend_open (by simpa [List.map_append] using hdist) hsepS hovr (hasType_storeExt hExt hbase) hupds'⟩
    | s_recExtend_val hvs huvs =>
      exact ⟨ST, storeTyExt_refl ST, hwt, mergeRecExtend_open_typed hvs huvs hdist hsepS hovr hbase hupds⟩
  case t_instFields =>
    intro _ _ _ _ e insts fts outFts hdistF hdistI hchk happ he ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_instFields_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_instFields hdistF hdistI hchk happ he'⟩
    | s_instFields_val hvs =>
      exact ⟨ST, storeTyExt_refl ST, hwt, instFields_val_typed hvs hdistF happ he⟩
  case t_rowLit =>
    intro _ _ _ _ _ fs _ hdist hnm hfs ihFs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowLit_field_step _ hse =>
      obtain ⟨ST', hExt, hwt', hfs'⟩ := ihFs rfl rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_rowLit (by simpa [List.map_append] using hdist) hnm hfs'⟩
    | s_rowLit_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_rowLit hdist hnm hfs⟩
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ hnm hcol hval ihCol ihVal htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowLit1_col_step hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowLit1_static hnm hcol' (hasType_storeExt hExt hval)⟩
    | s_rowLit1_val_step _ hsv =>
      obtain ⟨ST', hExt, hwt', hval'⟩ := ihVal rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_rowLit1_static hnm (hasType_storeExt hExt hcol) hval'⟩
    | s_rowLit1_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, rowLit1_alloc_static_typed hnm hcol hval⟩
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ hnm hcol hval ihCol ihVal htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowLit1_col_step hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowLit1_slush hnm hcol' (hasType_storeExt hExt hval)⟩
    | s_rowLit1_val_step _ hsv =>
      obtain ⟨ST', hExt, hwt', hval'⟩ := ihVal rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_rowLit1_slush hnm (hasType_storeExt hExt hcol) hval'⟩
    | s_rowLit1_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, rowLit1_alloc_slush_typed hnm hval⟩
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ hsepS hlk hrow hcol ihRow ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowGet_static hsepS hlk hrow' (hasType_storeExt hExt hcol)⟩
    | s_rowGet_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowGet_static hsepS hlk (hasType_storeExt hExt hrow) hcol'⟩
    | s_rowGet_val hvs hlkv => exact ⟨ST, storeTyExt_refl ST, hwt, rowGet_static_typed hvs hlkv hsepS hlk hrow hcol⟩
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ hrow hcol ihRow ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowGet_slush hrow' (hasType_storeExt hExt hcol)⟩
    | s_rowGet_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowGet_slush (hasType_storeExt hExt hrow) hcol'⟩
    | s_rowGet_val hvs hlkv => exact ⟨ST, storeTyExt_refl ST, hwt, rowGet_slush_typed hvs hlkv hrow⟩
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ hap hrow hcol ihRow ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowGet_row_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowGet_slush_apart hap hrow' (hasType_storeExt hExt hcol)⟩
    | s_rowGet_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowGet_slush_apart hap (hasType_storeExt hExt hrow) hcol'⟩
    | s_rowGet_val hvs hlkv => exact ⟨ST, storeTyExt_refl ST, hwt, rowGet_slush_apart_typed hvs hlkv hap hrow hcol⟩
  case t_rowHas =>
    intro _ _ _ _ _ _ _ hrow hcol ihRow ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowHas_row_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowHas hrow' (hasType_storeExt hExt hcol)⟩
    | s_rowHas_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rowHas (hasType_storeExt hExt hrow) hcol'⟩
    | s_rowHas_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_bool⟩
  case t_rowColCount =>
    intro _ _ _ _ _ _ _ ihRow htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowColCount_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowColCount hrow'⟩
    | s_rowColCount_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_num⟩
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ hrow hidx ihRow ihIdx htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rowColNameN_row_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_rowColNameN hrow' (hasType_storeExt hExt hidx)⟩
    | s_rowColNameN_idx_step _ hsi =>
      obtain ⟨ST', hExt, hwt', hidx'⟩ := ihIdx rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_rowColNameN (hasType_storeExt hExt hrow) hidx'⟩
    | s_rowColNameN_ok _ _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption .t_lit_str rfl .sep_sing_str⟩
  case t_tableLit =>
    intro _ _ _ _ _ _ _ _ _ hdist hlen hsepC hfC hnmC hrows ihRows htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableLit_cell_step _ _ hse =>
      obtain ⟨ST', hExt, hwt', hrows'⟩ := ihRows rfl rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_tableLit hdist hlen hsepC hfC hnmC hrows'⟩
    | s_tableLit_alloc _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_tableLit hdist hlen hsepC hfC hnmC hrows⟩
  case t_tableEmpty1_static =>
    intro _ _ _ _ _ _ _ hsepV hfV hnmV hcol ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableEmpty1_step hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableEmpty1_static hsepV hfV hnmV hcol'⟩
    | s_tableEmpty1_val => exact ⟨ST, storeTyExt_refl ST, hwt, tableEmpty1_static_typed hsepV hfV hnmV hcol⟩
  case t_tableEmpty1_slush =>
    intro _ _ _ _ _ _ hsepV hfV hnmV _ ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableEmpty1_step hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableEmpty1_slush hsepV hfV hnmV hcol'⟩
    | s_tableEmpty1_val => exact ⟨ST, storeTyExt_refl ST, hwt, tableEmpty1_slush_typed hsepV hfV hnmV⟩
  case t_tableEmptyFromRow =>
    intro _ _ _ _ _ _ hrow ihRow htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableEmptyFromRow_step hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableEmptyFromRow hrow'⟩
    | s_tableEmptyFromRow_val hvs => exact ⟨ST, storeTyExt_refl ST, hwt, tableEmptyFromRow_typed hvs hrow⟩
  case t_tableLen =>
    intro _ _ _ _ _ _ _ ihTbl htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableLen_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableLen htbl'⟩
    | s_tableLen_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_num⟩
  case t_tableColCount =>
    intro _ _ _ _ _ _ _ ihTbl htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableColCount_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableColCount htbl'⟩
    | s_tableColCount_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_num⟩
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ htbl hidx ihTbl ihIdx htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableColNameN_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableColNameN htbl' (hasType_storeExt hExt hidx)⟩
    | s_tableColNameN_idx_step _ hsi =>
      obtain ⟨ST', hExt, hwt', hidx'⟩ := ihIdx rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_tableColNameN (hasType_storeExt hExt htbl) hidx'⟩
    | s_tableColNameN_ok _ _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption .t_lit_str rfl .sep_sing_str⟩
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ htbl hidx ihTbl ihIdx htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRowN_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableRowN htbl' (hasType_storeExt hExt hidx)⟩
    | s_tableRowN_idx_step _ hsi =>
      obtain ⟨ST', hExt, hwt', hidx'⟩ := ihIdx rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_tableRowN (hasType_storeExt hExt htbl) hidx'⟩
    | s_tableRowN_ok hrowsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableRowN_typed hrowsV hev htbl⟩
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS hlk htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableCell_static hsepS hlk htbl' (hasType_storeExt hExt hridx) (hasType_storeExt hExt hcol)⟩
    | s_tableCell_ridx_step _ hsr =>
      obtain ⟨ST', hExt, hwt', hridx'⟩ := ihRIdx rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableCell_static hsepS hlk (hasType_storeExt hExt htbl) hridx' (hasType_storeExt hExt hcol)⟩
    | s_tableCell_col_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableCell_static hsepS hlk (hasType_storeExt hExt htbl) (hasType_storeExt hExt hridx) hcol'⟩
    | s_tableCell_ok hrowsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableCell_static_typed hrowsV hev hlk htbl hcol⟩
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableCell_slush htbl' (hasType_storeExt hExt hridx) (hasType_storeExt hExt hcol)⟩
    | s_tableCell_ridx_step _ hsr =>
      obtain ⟨ST', hExt, hwt', hridx'⟩ := ihRIdx rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableCell_slush (hasType_storeExt hExt htbl) hridx' (hasType_storeExt hExt hcol)⟩
    | s_tableCell_col_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableCell_slush (hasType_storeExt hExt htbl) (hasType_storeExt hExt hridx) hcol'⟩
    | s_tableCell_ok hrowsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableCell_slush_typed hrowsV hev htbl⟩
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ hap htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCell_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableCell_slush_apart hap htbl' (hasType_storeExt hExt hridx) (hasType_storeExt hExt hcol)⟩
    | s_tableCell_ridx_step _ hsr =>
      obtain ⟨ST', hExt, hwt', hridx'⟩ := ihRIdx rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableCell_slush_apart hap (hasType_storeExt hExt htbl) hridx' (hasType_storeExt hExt hcol)⟩
    | s_tableCell_col_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableCell_slush_apart hap (hasType_storeExt hExt htbl) (hasType_storeExt hExt hridx) hcol'⟩
    | s_tableCell_ok hrowsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableCell_slush_apart_typed hrowsV hev hap htbl hcol⟩
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ htbl hridx hcidx ihTbl ihRIdx ihCIdx htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableCellIndex_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableCellIndex htbl' (hasType_storeExt hExt hridx) (hasType_storeExt hExt hcidx)⟩
    | s_tableCellIndex_ridx_step _ hsr =>
      obtain ⟨ST', hExt, hwt', hridx'⟩ := ihRIdx rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableCellIndex (hasType_storeExt hExt htbl) hridx' (hasType_storeExt hExt hcidx)⟩
    | s_tableCellIndex_cidx_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcidx'⟩ := ihCIdx rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableCellIndex (hasType_storeExt hExt htbl) (hasType_storeExt hExt hridx) hcidx'⟩
    | s_tableCellIndex_ok hrowsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableCellIndex_typed hrowsV hev htbl⟩
  case t_tableRow =>
    intro _ _ _ _ _ _ _ htbl hargs ihTbl ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRow_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableRow htbl' (hasTypeArgs_storeExt hExt hargs)⟩
    | s_tableRow_arg_step _ _ hsa =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_tableRow (hasType_storeExt hExt htbl) hargs'⟩
    | s_tableRow_ok hrowsV _ hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableRow_typed hrowsV hev htbl hargs⟩
  case t_tableEmpty =>
    intro _ _ _ _ _ _ htbl ihTbl htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableEmpty_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableEmpty htbl'⟩
    | s_tableEmpty_val hrowsV => exact ⟨ST, storeTyExt_refl ST, hwt, tableEmpty_typed hrowsV htbl⟩
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ htbl hrow ihTbl ihRow htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableAddRow_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableAddRow htbl' (hasType_storeExt hExt hrow)⟩
    | s_tableAddRow_row_step _ hsr =>
      obtain ⟨ST', hExt, hwt', hrow'⟩ := ihRow rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_tableAddRow (hasType_storeExt hExt htbl) hrow'⟩
    | s_tableAddRow_ok hrowsV hvfsV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableAddRow_typed hrowsV hvfsV hev htbl hrow⟩
  case t_tableStack =>
    intro _ _ _ _ _ _ _ ht1 ht2 ih1 ih2 htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableStack_t1_step hs1 =>
      obtain ⟨ST', hExt, hwt', ht1'⟩ := ih1 rfl rfl rfl rfl hs1
      exact ⟨ST', hExt, hwt', .t_tableStack ht1' (hasType_storeExt hExt ht2)⟩
    | s_tableStack_t2_step _ hs2 =>
      obtain ⟨ST', hExt, hwt', ht2'⟩ := ih2 rfl rfl rfl rfl hs2
      exact ⟨ST', hExt, hwt', .t_tableStack (hasType_storeExt hExt ht1) ht2'⟩
    | s_tableStack_ok hr1V hr2V hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableStack_typed hr1V hr2V hev ht1 ht2⟩
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ hsep1 hsep2 hap ht1 ht2 ih1 ih2 htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableHConcat_t1_step hs1 =>
      obtain ⟨ST', hExt, hwt', ht1'⟩ := ih1 rfl rfl rfl rfl hs1
      exact ⟨ST', hExt, hwt', .t_tableHConcat_static hsep1 hsep2 hap ht1' (hasType_storeExt hExt ht2)⟩
    | s_tableHConcat_t2_step _ hs2 =>
      obtain ⟨ST', hExt, hwt', ht2'⟩ := ih2 rfl rfl rfl rfl hs2
      exact ⟨ST', hExt, hwt', .t_tableHConcat_static hsep1 hsep2 hap (hasType_storeExt hExt ht1) ht2'⟩
    | s_tableHConcat_ok hr1V hr2V hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableHConcat_static_typed hr1V hr2V hev hsep1 hsep2 hap ht1 ht2⟩
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ hsep1 ht1 ht2 ih1 ih2 htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableHConcat_t1_step hs1 =>
      obtain ⟨ST', hExt, hwt', ht1'⟩ := ih1 rfl rfl rfl rfl hs1
      exact ⟨ST', hExt, hwt', .t_tableHConcat_slush hsep1 ht1' (hasType_storeExt hExt ht2)⟩
    | s_tableHConcat_t2_step _ hs2 =>
      obtain ⟨ST', hExt, hwt', ht2'⟩ := ih2 rfl rfl rfl rfl hs2
      exact ⟨ST', hExt, hwt', .t_tableHConcat_slush hsep1 (hasType_storeExt hExt ht1) ht2'⟩
    | s_tableHConcat_ok hr1V hr2V hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableHConcat_slush_typed hr1V hr2V hev hsep1 ht1 ht2⟩
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsepS his hnmV htbl hcol hvals ihTbl ihCol ihVals htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableReplaceCol_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_static hsepS his hnmV htbl' (hasType_storeExt hExt hcol) (hasType_storeExt hExt hvals)⟩
    | s_tableReplaceCol_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_static hsepS his hnmV (hasType_storeExt hExt htbl) hcol' (hasType_storeExt hExt hvals)⟩
    | s_tableReplaceCol_vals_step _ _ hsv =>
      obtain ⟨ST', hExt, hwt', hvals'⟩ := ihVals rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_static hsepS his hnmV (hasType_storeExt hExt htbl) (hasType_storeExt hExt hcol) hvals'⟩
    | s_tableReplaceCol_ok hrV hvrV hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableReplaceCol_static_typed hrV hvrV hev hsepS his hnmV htbl hcol hvals⟩
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU htbl hcol hvals ihTbl ihCol ihVals htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableReplaceCol_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_slush hsepU hnmU htbl' (hasType_storeExt hExt hcol) (hasType_storeExt hExt hvals)⟩
    | s_tableReplaceCol_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_slush hsepU hnmU (hasType_storeExt hExt htbl) hcol' (hasType_storeExt hExt hvals)⟩
    | s_tableReplaceCol_vals_step _ _ hsv =>
      obtain ⟨ST', hExt, hwt', hvals'⟩ := ihVals rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_tableReplaceCol_slush hsepU hnmU (hasType_storeExt hExt htbl) (hasType_storeExt hExt hcol) hvals'⟩
    | s_tableReplaceCol_ok hrV hvrV hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableReplaceCol_slush_typed hrV hvrV hev hsepU hnmU htbl hvals⟩
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ hsepS his htbl hcol ihTbl ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableDrop_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableDrop_static hsepS his htbl' (hasType_storeExt hExt hcol)⟩
    | s_tableDrop_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableDrop_static hsepS his (hasType_storeExt hExt htbl) hcol'⟩
    | s_tableDrop_ok hrV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableDrop_static_typed hrV hev hsepS his htbl hcol⟩
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ hsepU hnmU htbl hcol ihTbl ihCol htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableDrop_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableDrop_slush hsepU hnmU htbl' (hasType_storeExt hExt hcol)⟩
    | s_tableDrop_col_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcol'⟩ := ihCol rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableDrop_slush hsepU hnmU (hasType_storeExt hExt htbl) hcol'⟩
    | s_tableDrop_ok hrV hev => exact ⟨ST, storeTyExt_refl ST, hwt, tableDrop_slush_typed hrV hev hsepU hnmU htbl⟩
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ hsepS his hap htbl hold hnew ihTbl ihOld ihNew htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRename_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableRename_static hsepS his hap htbl' (hasType_storeExt hExt hold) (hasType_storeExt hExt hnew)⟩
    | s_tableRename_old_step _ hso =>
      obtain ⟨ST', hExt, hwt', hold'⟩ := ihOld rfl rfl rfl rfl hso
      exact ⟨ST', hExt, hwt', .t_tableRename_static hsepS his hap (hasType_storeExt hExt htbl) hold' (hasType_storeExt hExt hnew)⟩
    | s_tableRename_new_step _ _ hsn =>
      obtain ⟨ST', hExt, hwt', hnew'⟩ := ihNew rfl rfl rfl rfl hsn
      exact ⟨ST', hExt, hwt', .t_tableRename_static hsepS his hap (hasType_storeExt hExt htbl) (hasType_storeExt hExt hold) hnew'⟩
    | s_tableRename_ok hrV hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableRename_static_typed hrV hev hsepS his hap htbl hold hnew⟩
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ hsepU hnmU htbl hold hnew ihTbl ihOld ihNew htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableRename_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableRename_slush hsepU hnmU htbl' (hasType_storeExt hExt hold) (hasType_storeExt hExt hnew)⟩
    | s_tableRename_old_step _ hso =>
      obtain ⟨ST', hExt, hwt', hold'⟩ := ihOld rfl rfl rfl rfl hso
      exact ⟨ST', hExt, hwt', .t_tableRename_slush hsepU hnmU (hasType_storeExt hExt htbl) hold' (hasType_storeExt hExt hnew)⟩
    | s_tableRename_new_step _ _ hsn =>
      obtain ⟨ST', hExt, hwt', hnew'⟩ := ihNew rfl rfl rfl rfl hsn
      exact ⟨ST', hExt, hwt', .t_tableRename_slush hsepU hnmU (hasType_storeExt hExt htbl) (hasType_storeExt hExt hold) hnew'⟩
    | s_tableRename_ok hrV hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableRename_slush_typed hrV hev hsepU hnmU htbl⟩
  case t_tableSelect_static =>
    intro _ _ _ _ _ _ _ _ _ hsepS hne hpw hsel htbl hcols ihTbl ihCols htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableSelect_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableSelect_static hsepS hne hpw hsel htbl' (hasTypeSelectCols_storeExt hExt hcols)⟩
    | s_tableSelect_col_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcols'⟩ := ihCols rfl rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableSelect_static hsepS (by simp) hpw hsel (hasType_storeExt hExt htbl) hcols'⟩
    | s_tableSelect_ok hrV _ hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableSelect_static_typed hrV hev hsepS hne hpw hsel htbl hcols⟩
  case t_tableSelect_slush =>
    intro _ _ _ _ _ _ _ hne hsepU hnmU htbl hcols ihTbl ihCols htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tableSelect_tbl_step hst =>
      obtain ⟨ST', hExt, hwt', htbl'⟩ := ihTbl rfl rfl rfl rfl hst
      exact ⟨ST', hExt, hwt', .t_tableSelect_slush hne hsepU hnmU htbl' (hasTypeArgs_storeExt hExt hcols)⟩
    | s_tableSelect_col_step _ _ hsc =>
      obtain ⟨ST', hExt, hwt', hcols'⟩ := ihCols rfl rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_tableSelect_slush (by simp) hsepU hnmU (hasType_storeExt hExt htbl) (by simpa using hcols')⟩
    | s_tableSelect_ok hrV _ hev =>
      exact ⟨ST, storeTyExt_refl ST, hwt, tableSelect_slush_typed hrV hev hsepU hnmU htbl⟩
  case t_refVal => intros; rename_i hs0; cases hs0
  case t_allocRef =>
    intro _ _ _ _ ty init hsepT hfT hnmT hinit ihInit htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_allocRef_step hsi =>
      obtain ⟨ST', hExt, hwt', hinit'⟩ := ihInit rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_allocRef hsepT hfT hnmT hinit'⟩
    | s_allocRef_val hvVal =>
      let ST' := ST ++ [.refTy ty]
      have hExt : StoreTyExt ST ST' := storeTyExt_append ST [.refTy ty]
      have hloc : ST'[σ.length]? = some (.refTy ty) := by
        rw [← hwt.1]; exact getElem?_append_singleton_self ST (.refTy ty)
      have hc0 : WellTypedCell Δ D ST' (.refTy ty) (.refCell ty (some init)) :=
        .wt_ref_some hsepT hfT hnmT hvVal (hasType_storeExt hExt hinit)
      exact ⟨ST', hExt, wellTypedStore_append hwt hc0, .t_refVal hloc hsepT hfT hnmT⟩
  case t_allocUninit =>
    intro _ _ _ _ ty hsepT hfT hnmT htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_allocUninit =>
      let ST' := ST ++ [.refTy ty]
      have hExt : StoreTyExt ST ST' := storeTyExt_append ST [.refTy ty]
      have hloc : ST'[σ.length]? = some (.refTy ty) := by
        rw [← hwt.1]; exact getElem?_append_singleton_self ST (.refTy ty)
      have hc0 : WellTypedCell Δ D ST' (.refTy ty) (.refCell ty none) := .wt_ref_none hsepT hfT hnmT
      exact ⟨ST', hExt, wellTypedStore_append hwt hc0, .t_refVal hloc hsepT hfT hnmT⟩
  case t_deref =>
    intro _ _ _ _ e ty he ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_deref_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_deref he'⟩
    | s_deref_some hcell =>
      have hfTy : freeFrom 0 0 0 ty = true := by simpa [freeFrom] using hasType_freeFrom he rfl
      obtain ⟨_, t0, heq, hSTloc, hsub1, _⟩ := canonical_ref rfl he
      cases heq
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 _ (.refTy t0) hSTloc
      rw [hcell] at hσloc; cases hσloc
      cases hwtc with
      | wt_ref_some _ _ _ _ hvTy =>
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption hvTy hfTy hsub1⟩
  case t_setRef =>
    intro _ _ _ _ r v ty hr hv ihr ihv htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_setRef_ref_step hsr =>
      obtain ⟨ST', hExt, hwt', hr'⟩ := ihr rfl rfl rfl rfl hsr
      exact ⟨ST', hExt, hwt', .t_setRef hr' (hasType_storeExt hExt hv)⟩
    | s_setRef_val_step _ hsv =>
      obtain ⟨ST', hExt, hwt', hv'⟩ := ihv rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_setRef (hasType_storeExt hExt hr) hv'⟩
    | s_setRef_ok hcell hvVal =>
      obtain ⟨_, t0, heq, hSTloc, _, hsub2⟩ := canonical_ref rfl hr
      cases heq
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 _ (.refTy t0) hSTloc
      rw [hcell] at hσloc; cases hσloc
      cases hwtc with
      | wt_ref_none hsep0 hf0 hnm0 =>
        exact ⟨ST, storeTyExt_refl ST,
          wellTypedStore_set hwt hSTloc (.wt_ref_some hsep0 hf0 hnm0 hvVal (.t_subsumption hv hf0 hsub2)),
          .t_lit_nothing⟩
      | wt_ref_some hsep0 hf0 hnm0 _ _ =>
        exact ⟨ST, storeTyExt_refl ST,
          wellTypedStore_set hwt hSTloc (.wt_ref_some hsep0 hf0 hnm0 hvVal (.t_subsumption hv hf0 hsub2)),
          .t_lit_nothing⟩
  case t_arrVal => intros; rename_i hs0; cases hs0
  case t_rawArrayLit =>
    intro _ _ _ _ elemTy elems hsepT hfT hnmT hargs ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayLit_elem_step _ hse =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_rawArrayLit hsepT hfT hnmT (by simpa using hargs')⟩
    | s_rawArrayLit_alloc hvsVal =>
      let ST' := ST ++ [.arrTy elemTy]
      have hExt : StoreTyExt ST ST' := storeTyExt_append ST [.arrTy elemTy]
      have hloc : ST'[σ.length]? = some (.arrTy elemTy) := by
        rw [← hwt.1]; exact getElem?_append_singleton_self ST (.arrTy elemTy)
      have hc0 : WellTypedCell Δ D ST' (.arrTy elemTy) (.arrCell elemTy elems) :=
        .wt_arr hsepT hfT hnmT hvsVal (hasTypeArgs_storeExt hExt hargs)
      exact ⟨ST', hExt, wellTypedStore_append hwt hc0, .t_arrVal hloc hsepT hfT hnmT⟩
  case t_rawArrayOf =>
    intro _ _ _ _ elemTy init count hsepT hfT hnmT hinit hcount ihI ihC htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayOf_init_step hsi =>
      obtain ⟨ST', hExt, hwt', hinit'⟩ := ihI rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_rawArrayOf hsepT hfT hnmT hinit' (hasType_storeExt hExt hcount)⟩
    | s_rawArrayOf_cnt_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcount'⟩ := ihC rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_rawArrayOf hsepT hfT hnmT (hasType_storeExt hExt hinit) hcount'⟩
    | s_rawArrayOf_ok hvVal _ =>
      let ST' := ST ++ [.arrTy elemTy]
      have hExt : StoreTyExt ST ST' := storeTyExt_append ST [.arrTy elemTy]
      have hloc : ST'[σ.length]? = some (.arrTy elemTy) := by
        rw [← hwt.1]; exact getElem?_append_singleton_self ST (.arrTy elemTy)
      exact ⟨ST', hExt,
        wellTypedStore_append hwt
          (.wt_arr hsepT hfT hnmT (fun _ hx => isVal_replicate hvVal hx)
            (hasTypeArgs_replicate (hasType_storeExt hExt hinit) _)),
        .t_arrVal hloc hsepT hfT hnmT⟩
  case t_rawArrayGet =>
    intro _ _ _ _ arr idx elemTy harr hidx iha ihi htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayGet_arr_step hsa =>
      obtain ⟨ST', hExt, hwt', harr'⟩ := iha rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_rawArrayGet harr' (hasType_storeExt hExt hidx)⟩
    | s_rawArrayGet_idx_step _ hsi =>
      obtain ⟨ST', hExt, hwt', hidx'⟩ := ihi rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_rawArrayGet (hasType_storeExt hExt harr) hidx'⟩
    | s_rawArrayGet_ok hcell hev =>
      have hfElem : freeFrom 0 0 0 elemTy = true := by simpa [freeFrom] using hasType_freeFrom harr rfl
      obtain ⟨_, t0, heq, hSTloc, hsub1, _⟩ := canonical_rawArray rfl harr
      cases heq
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 _ (.arrTy t0) hSTloc
      rw [hcell] at hσloc; cases hσloc
      cases hwtc with
      | wt_arr _ _ _ _ hvsTy =>
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption (evalRawArrayGet_typed hvsTy hev) hfElem hsub1⟩
  case t_rawArraySet =>
    intro _ _ _ _ arr idx val elemTy harr hidx hval iha ihi ihv htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArraySet_arr_step hsa =>
      obtain ⟨ST', hExt, hwt', harr'⟩ := iha rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_rawArraySet harr' (hasType_storeExt hExt hidx) (hasType_storeExt hExt hval)⟩
    | s_rawArraySet_idx_step _ hsi =>
      obtain ⟨ST', hExt, hwt', hidx'⟩ := ihi rfl rfl rfl rfl hsi
      exact ⟨ST', hExt, hwt', .t_rawArraySet (hasType_storeExt hExt harr) hidx' (hasType_storeExt hExt hval)⟩
    | s_rawArraySet_val_step _ _ hsv =>
      obtain ⟨ST', hExt, hwt', hval'⟩ := ihv rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_rawArraySet (hasType_storeExt hExt harr) (hasType_storeExt hExt hidx) hval'⟩
    | s_rawArraySet_ok hcell hvVal _ =>
      obtain ⟨_, t0, heq, hSTloc, _, hsub2⟩ := canonical_rawArray rfl harr
      cases heq
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 _ (.arrTy t0) hSTloc
      rw [hcell] at hσloc; cases hσloc
      cases hwtc with
      | wt_arr hsep0 hf0 hnm0 hvsVal hvsTy =>
        exact ⟨ST, storeTyExt_refl ST,
          wellTypedStore_set hwt hSTloc
            (.wt_arr hsep0 hf0 hnm0 (isVal_list_set hvVal _ hvsVal) (hasTypeArgs_list_set (.t_subsumption hval hf0 hsub2) _ hvsTy)),
          harr⟩
  case t_rawArrayLen =>
    intro _ _ _ _ _ _ _ iha htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_rawArrayLen_step hsa =>
      obtain ⟨ST', hExt, hwt', harr'⟩ := iha rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_rawArrayLen harr'⟩
    | s_rawArrayLen_ok _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_num⟩
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ _ _ _ _ hadt hvar hlen hsepA hfA hnmA hargs ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_adtCtor_arg_step _ hsa =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_adtCtor hadt hvar hlen hsepA hfA hnmA hargs'⟩
    | s_adtCtor_alloc _ =>
      exact ⟨ST, storeTyExt_refl ST, hwt, .t_adtCtor hadt hvar hlen hsepA hfA hnmA hargs⟩
  case t_cases_exhaustive =>
    intro _ _ _ _ adtId tyArgs retTy scrut branches adt hadt hlen hsepA hfA hnmA hsepR hfR hscrut hbrs hcov ihScrut _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_cases_step hss =>
      obtain ⟨ST', hExt, hwt', hscrut'⟩ := ihScrut rfl rfl rfl rfl hss
      exact ⟨ST', hExt, hwt', .t_cases_exhaustive hadt hlen hsepA hfA hnmA hsepR hfR hscrut' (hasTypeBranches_storeExt hExt hbrs) hcov⟩
    | s_cases_match hvs hfind =>
      cases val_typing_inv (by simp [isVal, forall_to_isValList hvs]) hscrut with
      | cvi_adtCtor _ hadt0 hvar0 hlen0 hsepA0 _ hnmA0 hargs0 hsub =>
        obtain ⟨rfl, hdas⟩ := sepSub_data_inv hsub
        rw [hadt] at hadt0; cases hadt0
        obtain ⟨vdecl1, hvar1, hbody⟩ := hasTypeBranches_find hbrs hfind
        rw [hvar0] at hvar1; cases hvar1
        obtain ⟨hfInst, hcovInst⟩ := instantiateVariantFields_cov hwfAdts (List.mem_of_getElem? hadt)
          (List.mem_of_getElem? hvar0) hlen0 hlen hsepA0 hsepA hnmA0 hnmA hfA hdas
        exact ⟨ST, storeTyExt_refl ST, hwt,
          typing_substList hwfAdts rfl (hasTypeArgs_cov hfInst hcovInst hargs0) (by simpa using hbody)⟩
  case t_cases_else =>
    intro _ _ _ _ adtId tyArgs retTy scrut branches elseE adt hadt hlen hsepA hfA hnmA hsepR hfR hscrut hbrs helse ihScrut _ _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_cases_step hss =>
      obtain ⟨ST', hExt, hwt', hscrut'⟩ := ihScrut rfl rfl rfl rfl hss
      exact ⟨ST', hExt, hwt', .t_cases_else hadt hlen hsepA hfA hnmA hsepR hfR hscrut'
        (hasTypeBranches_storeExt hExt hbrs) (hasType_storeExt hExt helse)⟩
    | s_cases_match hvs hfind =>
      cases val_typing_inv (by simp [isVal, forall_to_isValList hvs]) hscrut with
      | cvi_adtCtor _ hadt0 hvar0 hlen0 hsepA0 _ hnmA0 hargs0 hsub =>
        obtain ⟨rfl, hdas⟩ := sepSub_data_inv hsub
        rw [hadt] at hadt0; cases hadt0
        obtain ⟨vdecl1, hvar1, hbody⟩ := hasTypeBranches_find hbrs hfind
        rw [hvar0] at hvar1; cases hvar1
        obtain ⟨hfInst, hcovInst⟩ := instantiateVariantFields_cov hwfAdts (List.mem_of_getElem? hadt)
          (List.mem_of_getElem? hvar0) hlen0 hlen hsepA0 hsepA hnmA0 hnmA hfA hdas
        exact ⟨ST, storeTyExt_refl ST, hwt,
          typing_substList hwfAdts rfl (hasTypeArgs_cov hfInst hcovInst hargs0) (by simpa using hbody)⟩
    | s_cases_else _ _ => exact ⟨ST, storeTyExt_refl ST, hwt, helse⟩
  case t_isAdt =>
    intro _ _ _ _ _ _ hlt _ ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_isAdt_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_isAdt hlt he'⟩
    | s_isAdt_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_bool⟩
  case t_isVariant =>
    intro _ _ _ _ _ _ _ _ hadt hlt _ ihe htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_isVariant_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_isVariant hadt hlt he'⟩
    | s_isVariant_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_lit_bool⟩
  case t_asTag =>
    intro _ _ _ _ tag s elseE hvalid hs helse ihs _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_asTag_step hss =>
      obtain ⟨ST', hExt, hwt', hs'⟩ := ihs rfl rfl rfl rfl hss
      exact ⟨ST', hExt, hwt', .t_asTag hvalid hs' (hasType_storeExt hExt helse)⟩
    | s_asTag_hit hv hex =>
      exact ⟨ST, storeTyExt_refl ST, hwt, extractGroundVal_typing hvalid hv hs hex⟩
    | s_asTag_miss _ _ =>
      exact ⟨ST, storeTyExt_refl ST, hwt, helse⟩
  case t_app =>
    intro _ _ _ _ fn args paramTys retTy hfn hargs ihFn ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    have hfRet : freeFrom 0 0 0 retTy = true := by
      have hf := hasType_freeFrom hfn rfl
      simp [freeFrom] at hf
      exact hf.2
    cases hs0 with
    | s_app_fn_step hfs =>
      obtain ⟨ST', hExt, hwt', hfn'⟩ := ihFn rfl rfl rfl rfl hfs
      exact ⟨ST', hExt, hwt', .t_app hfn' (hasTypeArgs_storeExt hExt hargs)⟩
    | s_app_arg_step _ _ hsa =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_app (hasType_storeExt hExt hfn) hargs'⟩
    | s_app_lam _ _ =>
      cases val_typing_inv rfl hfn with
      | cvi_lam _ hfP hbody hsub =>
        obtain ⟨hcontra, hret, _⟩ := sepSub_arrow_inv hsub
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
          (typing_substList hwfAdts rfl (hasTypeArgs_contra hfP hcontra hargs) (by simpa using hbody))
          hfRet hret⟩
    | s_app_recLam _ _ hsig' hbody_get hpLen _ =>
      cases val_typing_inv rfl hfn with
      | cvi_recLam hlen0 hsig0 hsepSig hfSig _ hfRes happ hbodies hsub =>
        rw [hsig0] at hsig'; cases hsig'
        obtain ⟨fbody0, hbody0, hpb, hfbody_ty⟩ := hasTypeBodies_get_body hlen0 hsig0 hbodies
        rw [hbody0] at hbody_get; cases hbody_get
        have hfWrap := freeFrom_of_getElem hfSig (sigRecTys_getElem? hsig0)
        obtain ⟨ps', rt', rfl, hpolyBody⟩ :=
          applyPolyArgsExpr_typed hwfAdts hfSig hpLen hpb hfWrap happ (by simpa using hfbody_ty)
        obtain ⟨hcontra, hret, _⟩ := sepSub_arrow_inv hsub
        have hfPs' : freeFromList 0 0 0 ps' = true := by simp [freeFrom] at hfRes; exact hfRes.1
        have hvsTyped := hasTypeArgs_contra hfPs' hcontra hargs
        have hrecTyped := mkRecLams_typed (Γ := []) hlen0 hsepSig hfSig (by simpa using hbodies)
        exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption
          (typing_substList hwfAdts rfl (hasTypeArgs_append hvsTyped hrecTyped) (by simpa using hpolyBody))
          hfRet hret⟩
  case t_primApp =>
    intro _ _ _ _ p args paramTys retTy hns hδ hargs ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_prim_arg_step _ hsa =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_primApp hns hδ hargs'⟩
    | s_prim_ok hvs hok =>
      obtain ⟨res, hres, hvalid⟩ := δ_sound (σ := σ) p hδ hvs hargs
      rw [hok] at hres; cases hres
      exact ⟨ST, storeTyExt_refl ST, hwt, (hvalid _ rfl).2⟩
  case t_structEq2 =>
    intro _ _ _ _ p isNow e1 e2 t1 t2 heq2 hnoh hnm1 hnm2 he1 he2 ih1 ih2 htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    rcases step_primApp_step_inv hs0 with ⟨vs, _, _, _, hes, rfl, hsa⟩ | ⟨hσEq, _, hvs, hok⟩
    · rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp at hes; obtain ⟨rfl, rfl⟩ := hes
        obtain ⟨ST', hExt, hwt', he1'⟩ := ih1 rfl rfl rfl rfl hsa
        exact ⟨ST', hExt, hwt', .t_structEq2 heq2 hnoh hnm1 hnm2 he1' (hasType_storeExt hExt he2)⟩
      · simp at hes; obtain ⟨rfl, rfl, rfl⟩ := hes
        obtain ⟨ST', hExt, hwt', he2'⟩ := ih2 rfl rfl rfl rfl hsa
        exact ⟨ST', hExt, hwt', .t_structEq2 heq2 hnoh hnm1 hnm2 (hasType_storeExt hExt he1) he2'⟩
      · simp at hes
    · rw [hσEq]
      have he1_top : HasType Δ D ST 0 [] [] [] e1 .top :=
        .t_subsumption he1 rfl (.sep_top (hasType_sepTy he1 rfl rfl) hnm1)
      have he2_top : HasType Δ D ST 0 [] [] [] e2 .top :=
        .t_subsumption he2 rfl (.sep_top (hasType_sepTy he2 rfl rfl) hnm2)
      obtain ⟨res, hres, hvalid⟩ := δ_sound (σ := σ) p (isStructEq2Prim_δ_ty heq2) hvs (.cons he1_top (.cons he2_top .nil))
      rw [hok] at hres; cases hres
      exact ⟨ST, storeTyExt_refl ST, hwt, (hvalid _ rfl).2⟩
  case t_structWithin3 =>
    intro _ _ _ _ p isNow tol e1 e2 t1 t2 heq3 hnoh hnm1 hnm2 htol he1 he2 ihTol ih1 ih2 htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    rcases step_primApp_step_inv hs0 with ⟨vs, _, _, _, hes, rfl, hsa⟩ | ⟨hσEq, _, hvs, hok⟩
    · rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      · simp at hes; obtain ⟨rfl, rfl⟩ := hes
        obtain ⟨ST', hExt, hwt', htol'⟩ := ihTol rfl rfl rfl rfl hsa
        exact ⟨ST', hExt, hwt', .t_structWithin3 heq3 hnoh hnm1 hnm2 htol'
          (hasType_storeExt hExt he1) (hasType_storeExt hExt he2)⟩
      · simp at hes; obtain ⟨rfl, rfl, rfl⟩ := hes
        obtain ⟨ST', hExt, hwt', he1'⟩ := ih1 rfl rfl rfl rfl hsa
        exact ⟨ST', hExt, hwt', .t_structWithin3 heq3 hnoh hnm1 hnm2
          (hasType_storeExt hExt htol) he1' (hasType_storeExt hExt he2)⟩
      · simp at hes; obtain ⟨rfl, rfl, rfl, rfl⟩ := hes
        obtain ⟨ST', hExt, hwt', he2'⟩ := ih2 rfl rfl rfl rfl hsa
        exact ⟨ST', hExt, hwt', .t_structWithin3 heq3 hnoh hnm1 hnm2
          (hasType_storeExt hExt htol) (hasType_storeExt hExt he1) he2'⟩
      · simp at hes
    · rw [hσEq]
      have he1_top : HasType Δ D ST 0 [] [] [] e1 .top :=
        .t_subsumption he1 rfl (.sep_top (hasType_sepTy he1 rfl rfl) hnm1)
      have he2_top : HasType Δ D ST 0 [] [] [] e2 .top :=
        .t_subsumption he2 rfl (.sep_top (hasType_sepTy he2 rfl rfl) hnm2)
      obtain ⟨res, hres, hvalid⟩ := δ_sound (σ := σ) p (isStructWithin3Prim_δ_ty heq3) hvs
        (.cons htol (.cons he1_top (.cons he2_top .nil)))
      rw [hok] at hres; cases hres
      exact ⟨ST, storeTyExt_refl ST, hwt, (hvalid _ rfl).2⟩
  case t_eqStep =>
    intro _ _ _ _ sId rId mId args hstepAdt hargs ihArgs htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_eqStep_arg_step _ hsa =>
      obtain ⟨ST', hExt, hwt', hargs'⟩ := ihArgs rfl rfl rfl rfl rfl hsa
      exact ⟨ST', hExt, hwt', .t_eqStep hstepAdt hargs'⟩
    | s_eqStep_ok hvs hev =>
      exact evalEqStep_ok_typed hwfAdts hwfDefs hwfHooks hwt hstepAdt hvs hargs hev
  case t_let =>
    intro _ _ _ _ _ _ _ _ hsepT hfT hval hbody ihVal _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_let_step hsv =>
      obtain ⟨ST', hExt, hwt', hval'⟩ := ihVal rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_let hsepT hfT hval' (hasType_storeExt hExt hbody)⟩
    | s_let_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, typing_substList hwfAdts rfl (.cons hval .nil) hbody⟩
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ htBr heBr ihCond _ _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_if_step hsc =>
      obtain ⟨ST', hExt, hwt', hc'⟩ := ihCond rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_if hc' (hasType_storeExt hExt htBr) (hasType_storeExt hExt heBr)⟩
    | s_if_true => exact ⟨ST, storeTyExt_refl ST, hwt, htBr⟩
    | s_if_false => exact ⟨ST, storeTyExt_refl ST, hwt, heBr⟩
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ he2 ih1 _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_seq_step hs1 =>
      obtain ⟨ST', hExt, hwt', he1'⟩ := ih1 rfl rfl rfl rfl hs1
      exact ⟨ST', hExt, hwt', .t_seq he1' (hasType_storeExt hExt he2)⟩
    | s_seq_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, he2⟩
  case t_sub =>
    intro _ _ _ _ _ _ _ he hfT hsub ih htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_sub_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ih rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_sub he' hfT hsub⟩
    | s_sub_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, .t_subsumption he hfT hsub⟩
  case t_tryCatch =>
    intro _ _ _ _ body handler T hbody hhdl ihB _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_tryCatch_val _ => exact ⟨ST, storeTyExt_refl ST, hwt, hbody⟩
    | s_tryCatch_step hsb =>
      obtain ⟨ST', hExt, hwt', hbody'⟩ := ihB rfl rfl rfl rfl hsb
      exact ⟨ST', hExt, hwt', .t_tryCatch hbody' (hasType_storeExt hExt hhdl)⟩
    | s_tryCatch_catch _ hsb =>
      obtain ⟨ST', hExt, hwt', hpay⟩ := preservation_err hwt hbody hsb
      exact ⟨ST', hExt, hwt', .t_app (hasType_storeExt hExt hhdl)
        (.cons (.t_subsumption .t_lit_str rfl .sep_sing_str)
          (.cons (catchPayload_typed _ _ hpay) .nil))⟩
  case t_raise =>
    intro _ _ _ _ _ _ ih htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_raise_step hse =>
      obtain ⟨ST', hExt, hwt', he'⟩ := ih rfl rfl rfl rfl hse
      exact ⟨ST', hExt, hwt', .t_raise he'⟩
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ hsepT hfT hval hcond hri ihVal _ htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_refineCast_step hsv =>
      obtain ⟨ST', hExt, hwt', hval'⟩ := ihVal rfl rfl rfl rfl hsv
      exact ⟨ST', hExt, hwt', .t_refineCast hsepT hfT hval' (hasType_storeExt hExt hcond) hri⟩
    | s_refineCast_val hv =>
      exact ⟨ST, storeTyExt_refl ST, hwt,
        .t_refineCheck hv hsepT hfT hval (typing_substList hwfAdts rfl (.cons hval .nil) hcond)
          (ValidStepRefineInv.cast_to_check hv hval hcond hri)⟩
  case t_refineCheck =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hsepT hfT hval hcond hri _ ihCond htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases hs0 with
    | s_refineCheck_step _ hsc =>
      obtain ⟨ST', hExt, hwt', hcond'⟩ := ihCond rfl rfl rfl rfl hsc
      exact ⟨ST', hExt, hwt', .t_refineCheck hv hsepT hfT (hasType_storeExt hExt hval) hcond'
        (ValidStepRefineInv.check_step hv hcond hri hsc hcond')⟩
    | s_refineCheck_true _ =>
      exact ⟨ST, storeTyExt_refl ST, hwt, .t_refine_val hv hsepT hfT hval
        (ValidStepRefineInv.check_true (D := D) hv hri)⟩
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ _ _ _ htv hgk hgr hg _ _ _ _ hs0
    rw [step_not_val hs0] at hv; cases hv
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ hfT hsub ih htv hgk hgr hg _ _ _ _ hs0
    subst htv; subst hgk; subst hgr; subst hg
    obtain ⟨ST', hExt, hwt', he'⟩ := ih rfl rfl rfl rfl hs0
    exact ⟨ST', hExt, hwt', .t_subsumption he' hfT hsub⟩
  case nil =>
    intros; rename_i vs _ _ _ heq _
    cases vs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ he hes ihe ihes htv hgk hgr hg _ _ _ vs _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vs with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hs0
      exact ⟨ST', hExt, hwt', .cons he' (hasTypeArgs_storeExt hExt hes)⟩
    | cons _ vs' =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      obtain ⟨ST', hExt, hwt', hes'⟩ := ihes rfl rfl rfl rfl heq' hs0
      exact ⟨ST', hExt, hwt', .cons (hasType_storeExt hExt he) hes'⟩
  case nil =>
    intros; rename_i vfs _ _ _ _ heq _
    cases vfs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ _ he hfs ihe ihfs htv hgk hgr hg _ _ _ vfs _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vfs with
    | nil =>
      simp at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hs0
      exact ⟨ST', hExt, hwt', .cons he' (hasTypeFields_storeExt hExt hfs)⟩
    | cons _ vfs' =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      obtain ⟨ST', hExt, hwt', hfs'⟩ := ihfs rfl rfl rfl rfl heq' hs0
      exact ⟨ST', hExt, hwt', .cons (hasType_storeExt hExt he) hfs'⟩
  case nil =>
    intros; rename_i vrows _ _ _ _ _ heq _
    cases vrows <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ hr hrs ihr ihrs htv hgk hgr hg _ _ _ vrows _ _ _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vrows with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨ST', hExt, hwt', hr'⟩ := ihr rfl rfl rfl rfl rfl hs0
      exact ⟨ST', hExt, hwt', .cons hr' (hasTypeRows_storeExt hExt hrs)⟩
    | cons _ vrows' =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      obtain ⟨ST', hExt, hwt', hrs'⟩ := ihrs rfl rfl rfl rfl heq' hs0
      exact ⟨ST', hExt, hwt', .cons (hasTypeArgs_storeExt hExt hr) hrs'⟩
  case nil =>
    intros; rename_i vs _ _ _ heq _
    cases vs <;> cases heq
  case cons =>
    intro _ _ _ _ _ _ _ _ he hes ihe ihes htv hgk hgr hg _ _ _ vs _ _ _ heq hs0
    subst htv; subst hgk; subst hgr; subst hg
    cases vs with
    | nil =>
      simp at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨ST', hExt, hwt', he'⟩ := ihe rfl rfl rfl rfl hs0
      exact ⟨ST', hExt, hwt', .cons he' (hasTypeSelectCols_storeExt hExt hes)⟩
    | cons _ vs' =>
      simp at heq; obtain ⟨rfl, heq'⟩ := heq
      obtain ⟨ST', hExt, hwt', hes'⟩ := ihes rfl rfl rfl rfl heq' hs0
      exact ⟨ST', hExt, hwt', .cons (hasType_storeExt hExt he) hes'⟩
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  exact h

theorem preservation_step {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D]
    {σ σ' : Store} {alloc alloc' : Nat} {e e' : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfHooks : WfHooksAt Δ D) (hwfDefs : WfDefs Δ D)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' (.step e')) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧ HasType Δ D ST' 0 [] [] [] e' T :=
  preservation_step_at hwfAdts hwfHooks (wfDefsAt_storeExt (storeTyExt_empty ST) hwfDefs) hwt ht hs

theorem preservation_at {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D]
    {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {out : StepOutcome} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfHooks : WfHooksAt Δ D) (hwfDefs : WfDefsAt Δ D ST)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' out) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧
      match out with
      | .step e' => HasType Δ D ST' 0 [] [] [] e' T
      | .err _ optV =>
        match optV with
        | none => True
        | some v => isVal v = true ∧ HasType Δ D ST' 0 [] [] [] v .top := by
  cases out with
  | step e' => exact preservation_step_at hwfAdts hwfHooks hwfDefs hwt ht hs
  | err _ optV =>
    obtain ⟨ST', hExt, hwt', hpay⟩ := preservation_err hwt ht hs
    exact ⟨ST', hExt, hwt', by cases optV <;> exact hpay⟩

theorem preservation {Δ : Adts} {D : Defs} {ST : StoreTy} [ValidStepRefineInv Δ D]
    {σ σ' : Store} {alloc alloc' : Nat}
    {e : Expr} {out : StepOutcome} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfHooks : WfHooksAt Δ D) (hwfDefs : WfDefs Δ D)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T)
    (hs : Step Δ D σ alloc e σ' alloc' out) :
    ∃ ST', StoreTyExt ST ST' ∧ WellTypedStore Δ D ST' σ' ∧
      match out with
      | .step e' => HasType Δ D ST' 0 [] [] [] e' T
      | .err _ optV =>
        match optV with
        | none => True
        | some v => isVal v = true ∧ HasType Δ D ST' 0 [] [] [] v .top :=
  preservation_at hwfAdts hwfHooks (wfDefsAt_storeExt (storeTyExt_empty ST) hwfDefs) hwt ht hs

set_option maxHeartbeats 800000 in
theorem progress_at {Δ : Adts} {D : Defs} {ST : StoreTy} {σ : Store} (alloc : Nat) {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfDefs : WfDefsAt Δ D ST)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T) :
    isVal e = true ∨ ∃ σ' alloc' out, Step Δ D σ alloc e σ' alloc' out := by
  have _ := hwfAdts
  have _ := hwfDefs
  suffices hmain : ∀ {tvars ΓK ΓR Γ e0 U},
      HasType Δ D ST tvars ΓK ΓR Γ e0 U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      isVal e0 = true ∨ ∃ σ' alloc' out, Step Δ D σ alloc e0 σ' alloc' out from
    hmain ht rfl rfl rfl rfl
  intro tvars ΓK ΓR Γ e0 U h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e0 _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      isVal e0 = true ∨ ∃ σ' alloc' out, Step Δ D σ alloc e0 σ' alloc' out)
    (fun tvars ΓK ΓR Γ args _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      (∀ v ∈ args, isVal v = true) ∨
      ∃ σ' alloc' vs e1 rest out, args = vs ++ e1 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D σ alloc e1 σ' alloc' out)
    (fun tvars ΓK ΓR Γ fs _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      (∀ p ∈ fs, isVal p.2 = true) ∨
      ∃ σ' alloc' vfs k e1 rest out, fs = vfs ++ (k, e1) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D σ alloc e1 σ' alloc' out)
    (fun tvars ΓK ΓR Γ rows _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) ∨
      ∃ σ' alloc' vrows vs e1 restCells restRows out,
        rows = vrows ++ (vs ++ e1 :: restCells) :: restRows ∧
        (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) ∧
        (∀ v ∈ vs, isVal v = true) ∧
        Step Δ D σ alloc e1 σ' alloc' out)
    (fun tvars ΓK ΓR Γ es _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      (∀ v ∈ es, isVal v = true) ∨
      ∃ σ' alloc' vs e1 rest out, es = vs ++ e1 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D σ alloc e1 σ' alloc' out)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  apply hrec
  case t_bvar =>
    intro _ _ _ _ _ _ hi _ _ _ hg; subst hg; simp at hi
  case t_gvar =>
    intro _ _ _ _ _ d hd _ _ _ _ _ _; exact Or.inr ⟨σ, alloc, .step d.body, .s_gvar hd⟩
  case t_lit_num => intros; exact Or.inl rfl
  case t_lit_str => intros; exact Or.inl rfl
  case t_lit_bool => intros; exact Or.inl rfl
  case t_lit_nothing => intros; exact Or.inl rfl
  case t_lam => intros; exact Or.inl rfl
  case t_recLam => intros; exact Or.inl rfl
  case t_letrec =>
    intro _ _ _ _ sig bodies body _ _ _ _ _ _ _ _ _ _ _ _
    exact Or.inr ⟨σ, alloc, .step (substList Δ (mkRecLams sig bodies) body), .s_letrec⟩
  case t_methVal => intros; exact Or.inl rfl
  case t_tyLam => intros; exact Or.inl rfl
  case t_tyApp =>
    intro _ _ _ _ e _ argTy he _ _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases canonical_forall hve he with ⟨body, rfl⟩ | ⟨sig, bodies, idx, pArgs, pbs, ps, rt, rfl, hsig, hlt⟩
      · exact Or.inr ⟨σ, alloc, .step (substTyExpr0 argTy body), .s_tyApp_tyLam⟩
      · exact Or.inr ⟨σ, alloc, .step (.recLam sig bodies idx (pArgs ++ [.ty argTy])), .s_tyApp_recLam hsig hlt⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.tyApp e' argTy), .s_tyApp_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tyApp_err hsE⟩
  case t_keyLam => intros; exact Or.inl rfl
  case t_keyApp =>
    intro _ _ _ _ e _ _ k he _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases canonical_forallKey hve he with ⟨av, body, rfl⟩ | ⟨sig, bodies, idx, pArgs, pbs, ps, rt, rfl, hsig, hlt⟩
      · exact Or.inr ⟨σ, alloc, .step (substKeyExpr0 k body), .s_keyApp_keyLam⟩
      · exact Or.inr ⟨σ, alloc, .step (.recLam sig bodies idx (pArgs ++ [.key k])), .s_keyApp_recLam hsig hlt⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.keyApp e' k), .s_keyApp_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_keyApp_err hsE⟩
  case t_rowLam => intros; exact Or.inl rfl
  case t_rowApp =>
    intro _ _ _ _ e _ _ sch he _ _ _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases canonical_forallRow hve he with ⟨av, body, rfl⟩ | ⟨sig, bodies, idx, pArgs, pbs, ps, rt, rfl, hsig, hlt⟩
      · exact Or.inr ⟨σ, alloc, .step (substRowExpr0 sch body), .s_rowApp_rowLam⟩
      · exact Or.inr ⟨σ, alloc, .step (.recLam sig bodies idx (pArgs ++ [.row sch])), .s_rowApp_recLam hsig hlt⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.rowApp e' sch), .s_rowApp_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowApp_err hsE⟩
  case t_fold =>
    intro _ _ _ _ body e _ _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · exact Or.inl (by simp [isVal, hve])
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.fold (.mu body) e'), .s_fold_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_fold_err hsE⟩
  case t_unfold =>
    intro _ _ _ _ _ e he ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨muTy, inner, rfl, hvIn⟩ := canonical_mu hve he
      exact Or.inr ⟨σ, alloc, .step inner, .s_unfold_val hvIn⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.unfold e'), .s_unfold_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_unfold_err hsE⟩
  case t_tuple =>
    intro _ _ _ _ optId es _ _ ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihArgs rfl rfl rfl rfl with hvEs | ⟨σ', alloc', vs, e1, rest, outE, rfl, hvs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨σ, alloc + 1, .step (.tuple (some alloc) es), .s_tuple_alloc hvEs⟩
      | some _ => exact Or.inl (by simp [isVal, forall_to_isValList hvEs])
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.tuple optId (vs ++ e' :: rest)), .s_tuple_elem_step hvs hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tuple_elem_err hvs hsE⟩
  case t_tupleGet =>
    intro _ _ _ _ e idx ts t he hget ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vs, rfl, hvs, hlen⟩ := canonical_tuple hve he
      have hltTs : idx < ts.length := by
        cases hlt : decide (idx < ts.length) with
        | true => exact of_decide_eq_true hlt
        | false =>
          have hge := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [List.getElem?_eq_none hge] at hget; cases hget
      have hltVs : idx < vs.length := hlen ▸ hltTs
      exact Or.inr ⟨σ, alloc, .step vs[idx], .s_tupleGet_val hvs (List.getElem?_eq_getElem hltVs)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.tupleGet e' idx), .s_tupleGet_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tupleGet_err hsE⟩
  case t_record =>
    intro _ _ _ _ optId fs _ _ _ ihFs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihFs rfl rfl rfl rfl with hvFs | ⟨σ', alloc', vfs, fk, e1, rest, outE, rfl, hvfs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨σ, alloc + 1, .step (.record (some alloc) fs), .s_record_alloc hvFs⟩
      | some _ => exact Or.inl (by simp [isVal, forall_to_isValFields hvFs])
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.record optId (vfs ++ (fk, e') :: rest)), .s_record_field_step hvfs hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_record_field_err hvfs hsE⟩
  case t_record_val =>
    intro _ _ _ _ _ _ _ _ hvf
    intros
    exact Or.inl hvf
  case t_getField =>
    intro _ _ _ _ e k _ _ he hlk _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hve he
      have hvfs := isValFields_to_forall_val hvf
      obtain ⟨fv, hlkv⟩ := getField_lookup_exists hvfs he hlk
      by_cases hmv : ∃ s b, fv = .methVal s b
      · obtain ⟨s, b, rfl⟩ := hmv
        exact Or.inr ⟨σ, alloc, .step (bindMethodSelf Δ (.record (some id) vfs) s b), .s_getField_meth hvfs hlkv⟩
      · exact Or.inr ⟨σ, alloc, .step fv, .s_getField_val hvfs hlkv (fun s b hm => hmv ⟨s, b, hm⟩)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.getField e' k), .s_getField_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_getField_err hsE⟩
  case t_getFieldDirect =>
    intro _ _ _ _ e k _ _ he hlk hnm ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hve he
      have hvfs := isValFields_to_forall_val hvf
      obtain ⟨fv, hlkv⟩ := getField_lookup_exists hvfs he hlk
      have hnmv : ∀ s b, fv ≠ .methVal s b := by
        intro s b hm; subst hm
        exact getFieldDirect_not_meth hvfs he hlk hnm hlkv
      exact Or.inr ⟨σ, alloc, .step fv, .s_getFieldDirect_val hvfs hlkv hnmv⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.getFieldDirect e' k), .s_getFieldDirect_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_getFieldDirect_err hsE⟩
  case t_getField_meth =>
    intro _ _ _ _ e k _ _ _ he hlk _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hve he
      have hvfs := isValFields_to_forall_val hvf
      obtain ⟨fv, hlkv⟩ := getField_lookup_exists hvfs he hlk
      by_cases hmv : ∃ s b, fv = .methVal s b
      · obtain ⟨s, b, rfl⟩ := hmv
        exact Or.inr ⟨σ, alloc, .step (bindMethodSelf Δ (.record (some id) vfs) s b), .s_getField_meth hvfs hlkv⟩
      · exact Or.inr ⟨σ, alloc, .step fv, .s_getField_val hvfs hlkv (fun s b hm => hmv ⟨s, b, hm⟩)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.getField e' k), .s_getField_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_getField_err hsE⟩
  case t_getField_open =>
    intro _ _ _ _ e k _ _ _ he hlk _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_openRec hve he
      have hvfs := isValFields_to_forall_val hvf
      obtain ⟨fv, hlkv⟩ := getField_open_lookup_exists hvfs he hlk
      by_cases hmv : ∃ s b, fv = .methVal s b
      · obtain ⟨s, b, rfl⟩ := hmv
        exact Or.inr ⟨σ, alloc, .step (bindMethodSelf Δ (.record (some id) vfs) s b), .s_getField_meth hvfs hlkv⟩
      · exact Or.inr ⟨σ, alloc, .step fv, .s_getField_val hvfs hlkv (fun s b hm => hmv ⟨s, b, hm⟩)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.getField e' k), .s_getField_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_getField_err hsE⟩
  case t_recExtend_rec =>
    intro _ _ _ _ base updates _ _ _ hbase _ ihBase ihUpds htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihBase rfl rfl rfl rfl with hvB | ⟨σ', alloc', outB, hsB⟩
    · rcases ihUpds rfl rfl rfl rfl with hvU | ⟨σ', alloc', uvs, uk, _, rest, outU, rfl, huvs, hsU⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hvB hbase
        exact Or.inr ⟨σ, alloc + 1, .step (.record (some alloc) (mergeRecExtend vfs updates)),
          .s_recExtend_val (isValFields_to_forall_val hvf) hvU⟩
      · cases outU with
        | step e' => exact Or.inr ⟨σ', alloc', .step (.recExtend base (uvs ++ (uk, e') :: rest)), .s_recExtend_upd_step hvB huvs hsU⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_recExtend_upd_err hvB huvs hsU⟩
    · cases outB with
      | step b' => exact Or.inr ⟨σ', alloc', .step (.recExtend b' updates), .s_recExtend_base_step hsB⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_recExtend_base_err hsB⟩
  case t_recExtend_open =>
    intro _ _ _ _ base updates _ _ _ _ _ hbase _ ihBase ihUpds htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihBase rfl rfl rfl rfl with hvB | ⟨σ', alloc', outB, hsB⟩
    · rcases ihUpds rfl rfl rfl rfl with hvU | ⟨σ', alloc', uvs, uk, _, rest, outU, rfl, huvs, hsU⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_openRec hvB hbase
        exact Or.inr ⟨σ, alloc + 1, .step (.record (some alloc) (mergeRecExtend vfs updates)),
          .s_recExtend_val (isValFields_to_forall_val hvf) hvU⟩
      · cases outU with
        | step e' => exact Or.inr ⟨σ', alloc', .step (.recExtend base (uvs ++ (uk, e') :: rest)), .s_recExtend_upd_step hvB huvs hsU⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_recExtend_upd_err hvB huvs hsU⟩
    · cases outB with
      | step b' => exact Or.inr ⟨σ', alloc', .step (.recExtend b' updates), .s_recExtend_base_step hsB⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_recExtend_base_err hsB⟩
  case t_instFields =>
    intro _ _ _ _ e insts _ _ _ _ _ _ he ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_record hve he
      exact Or.inr ⟨σ, alloc, .step (.record (some id) (applyInstFields Δ insts vfs)),
        .s_instFields_val (isValFields_to_forall_val hvf)⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.instFields e' insts), .s_instFields_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_instFields_err hsE⟩
  case t_rowLit =>
    intro _ _ _ _ optId fs _ _ _ _ ihFs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihFs rfl rfl rfl rfl with hvFs | ⟨σ', alloc', vfs, fk, e1, rest, outE, rfl, hvfs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨σ, alloc + 1, .step (.rowLit (some alloc) fs), .s_rowLit_alloc hvFs⟩
      | some _ => exact Or.inl (by simp [isVal, forall_to_isValFields hvFs])
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.rowLit optId (vfs ++ (fk, e') :: rest)), .s_rowLit_field_step hvfs hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowLit_field_err hvfs hsE⟩
  case t_rowLit1_static =>
    intro _ _ _ _ col val _ _ _ hcol _ ihCol ihVal htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · rcases ihVal rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
      · obtain ⟨s, _, rfl⟩ := canonical_singStr hvC hcol
        exact Or.inr ⟨σ, alloc + 1, .step (.rowLit (some alloc) [(s, val)]), .s_rowLit1_alloc hvV⟩
      · cases outV with
        | step v' => exact Or.inr ⟨σ', alloc', .step (.rowLit1 col v'), .s_rowLit1_val_step hvC hsV⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowLit1_val_err hvC hsV⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.rowLit1 c' val), .s_rowLit1_col_step hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowLit1_col_err hsC⟩
  case t_rowLit1_slush =>
    intro _ _ _ _ col val _ _ hcol _ ihCol ihVal htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · rcases ihVal rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
      · obtain ⟨s, rfl⟩ := canonical_str hvC hcol
        exact Or.inr ⟨σ, alloc + 1, .step (.rowLit (some alloc) [(s, val)]), .s_rowLit1_alloc hvV⟩
      · cases outV with
        | step v' => exact Or.inr ⟨σ', alloc', .step (.rowLit1 col v'), .s_rowLit1_val_step hvC hsV⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowLit1_val_err hvC hsV⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.rowLit1 c' val), .s_rowLit1_col_step hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowLit1_col_err hsC⟩
  case t_rowGet_static =>
    intro _ _ _ _ row col _ _ _ _ _ hrow hcol ihRow ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
        have hvfs := isValFields_to_forall_val hvf
        cases hlkv : lookupFieldExpr vfs k with
        | some fv => exact Or.inr ⟨σ, alloc, .step fv, .s_rowGet_val hvfs hlkv⟩
        | none => exact Or.inr ⟨σ, alloc, .err .columnNotFound none, .s_rowGet_missing hvfs hlkv⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.rowGet row c'), .s_rowGet_col_step hvR hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_col_err hvR hsC⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowGet r' col), .s_rowGet_row_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_row_err hsR⟩
  case t_rowGet_slush =>
    intro _ _ _ _ row col _ hrow hcol ihRow ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        obtain ⟨k, rfl⟩ := canonical_str hvC hcol
        have hvfs := isValFields_to_forall_val hvf
        cases hlkv : lookupFieldExpr vfs k with
        | some fv => exact Or.inr ⟨σ, alloc, .step fv, .s_rowGet_val hvfs hlkv⟩
        | none => exact Or.inr ⟨σ, alloc, .err .columnNotFound none, .s_rowGet_missing hvfs hlkv⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.rowGet row c'), .s_rowGet_col_step hvR hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_col_err hvR hsC⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowGet r' col), .s_rowGet_row_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_row_err hsR⟩
  case t_rowGet_slush_apart =>
    intro _ _ _ _ row col _ _ _ _ _ hrow hcol ihRow ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
        have hvfs := isValFields_to_forall_val hvf
        cases hlkv : lookupFieldExpr vfs k with
        | some fv => exact Or.inr ⟨σ, alloc, .step fv, .s_rowGet_val hvfs hlkv⟩
        | none => exact Or.inr ⟨σ, alloc, .err .columnNotFound none, .s_rowGet_missing hvfs hlkv⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.rowGet row c'), .s_rowGet_col_step hvR hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_col_err hvR hsC⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowGet r' col), .s_rowGet_row_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowGet_row_err hsR⟩
  case t_rowHas =>
    intro _ _ _ _ row col _ hrow hcol ihRow ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        obtain ⟨k, rfl⟩ := canonical_str hvC hcol
        exact Or.inr ⟨σ, alloc, .step (.lit (.bool (lookupFieldExpr vfs k).isSome)),
          .s_rowHas_val (isValFields_to_forall_val hvf)⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.rowHas row c'), .s_rowHas_col_step hvR hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowHas_col_err hvR hsC⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowHas r' col), .s_rowHas_row_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowHas_row_err hsR⟩
  case t_rowColCount =>
    intro _ _ _ _ row _ hrow ihRow htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
      exact Or.inr ⟨σ, alloc, .step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))),
        .s_rowColCount_val (isValFields_to_forall_val hvf)⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowColCount r'), .s_rowColCount_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowColCount_err hsR⟩
  case t_rowColNameN =>
    intro _ _ _ _ row idx _ hrow hidx ihRow ihIdx htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihIdx rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
      · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        obtain ⟨nv, rfl⟩ := canonical_num hvI hidx
        have hvfs := isValFields_to_forall_val hvf
        cases hev : evalRowColNameN vfs nv with
        | ok c => exact Or.inr ⟨σ, alloc, .step (.lit (.str c)), .s_rowColNameN_ok hvfs hev⟩
        | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_rowColNameN_err hvfs hev⟩
      · cases outI with
        | step i' => exact Or.inr ⟨σ', alloc', .step (.rowColNameN row i'), .s_rowColNameN_idx_step hvR hsI⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowColNameN_idx_err hvR hsI⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.rowColNameN r' idx), .s_rowColNameN_row_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rowColNameN_row_err hsR⟩
  case t_tableLit =>
    intro _ _ _ _ optId cols hintTys rows _ _ _ _ _ _ _ ihRows htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRows rfl rfl rfl rfl with hvRows | ⟨σ', alloc', vrows, vs, e1, restCells, restRows, outE, rfl, hvr, hvs, hsE⟩
    · cases optId with
      | none => exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols hintTys rows), .s_tableLit_alloc hvRows⟩
      | some _ => exact Or.inl (by simp [isVal, forall_to_isValRows hvRows])
    · cases outE with
      | step e' =>
        exact Or.inr ⟨σ', alloc', .step (.tableLit optId cols hintTys (vrows ++ (vs ++ e' :: restCells) :: restRows)),
          .s_tableLit_cell_step hvr hvs hsE⟩
      | err err optV =>
        exact Or.inr ⟨σ', alloc', .err err optV, .s_tableLit_cell_err hvr hvs hsE⟩
  case t_tableEmpty1_static =>
    intro _ _ _ _ col _ valTy _ _ _ hcol ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · obtain ⟨s, _, rfl⟩ := canonical_singStr hvC hcol
      exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) [s] [valTy] []), .s_tableEmpty1_val⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.tableEmpty1 c' valTy), .s_tableEmpty1_step hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableEmpty1_err hsC⟩
  case t_tableEmpty1_slush =>
    intro _ _ _ _ col valTy _ _ _ hcol ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · obtain ⟨s, rfl⟩ := canonical_str hvC hcol
      exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) [s] [valTy] []), .s_tableEmpty1_val⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.tableEmpty1 c' valTy), .s_tableEmpty1_step hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableEmpty1_err hsC⟩
  case t_tableEmptyFromRow =>
    intro _ _ _ _ row _ hrow ihRow htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · obtain ⟨id, vfs, rfl, hvf⟩ := canonical_row hvR hrow
      exact Or.inr ⟨σ, alloc + 1,
        .step (.tableLit (some alloc) (vfs.map Prod.fst) (List.replicate vfs.length .bot) []),
        .s_tableEmptyFromRow_val (isValFields_to_forall_val hvf)⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.tableEmptyFromRow r'), .s_tableEmptyFromRow_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableEmptyFromRow_err hsR⟩
  case t_tableLen =>
    intro _ _ _ _ tbl _ htbl ihTbl htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
      exact Or.inr ⟨σ, alloc, .step (.lit (.num (mkExact (Int.ofNat rows.length) 1))),
        .s_tableLen_val (isValRows_to_forall_val hvr)⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableLen t'), .s_tableLen_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableLen_err hsT⟩
  case t_tableColCount =>
    intro _ _ _ _ tbl _ htbl ihTbl htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
      exact Or.inr ⟨σ, alloc, .step (.lit (.num (mkExact (Int.ofNat cols.length) 1))),
        .s_tableColCount_val (isValRows_to_forall_val hvr)⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableColCount t'), .s_tableColCount_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableColCount_err hsT⟩
  case t_tableColNameN =>
    intro _ _ _ _ tbl idx _ htbl hidx ihTbl ihIdx htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihIdx rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        obtain ⟨nv, rfl⟩ := canonical_num hvI hidx
        have hrowsV := isValRows_to_forall_val hvr
        cases hev : evalTableColNameN cols nv with
        | ok c => exact Or.inr ⟨σ, alloc, .step (.lit (.str c)), .s_tableColNameN_ok hrowsV hev⟩
        | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableColNameN_err hrowsV hev⟩
      · cases outI with
        | step i' => exact Or.inr ⟨σ', alloc', .step (.tableColNameN tbl i'), .s_tableColNameN_idx_step hvT hsI⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableColNameN_idx_err hvT hsI⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableColNameN t' idx), .s_tableColNameN_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableColNameN_tbl_err hsT⟩
  case t_tableRowN =>
    intro _ _ _ _ tbl idx _ htbl hidx ihTbl ihIdx htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihIdx rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        obtain ⟨nv, rfl⟩ := canonical_num hvI hidx
        have hrowsV := isValRows_to_forall_val hvr
        cases hev : evalTableRowN cols rows nv with
        | ok outFs => exact Or.inr ⟨σ, alloc + 1, .step (.rowLit (some alloc) outFs), .s_tableRowN_ok hrowsV hev⟩
        | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableRowN_err hrowsV hev⟩
      · cases outI with
        | step i' => exact Or.inr ⟨σ', alloc', .step (.tableRowN tbl i'), .s_tableRowN_idx_step hvT hsI⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRowN_idx_err hvT hsI⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableRowN t' idx), .s_tableRowN_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRowN_tbl_err hsT⟩
  case t_tableCell_static =>
    intro _ _ _ _ tbl rowIdx col _ _ _ _ _ htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihRIdx rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
      · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨nv, rfl⟩ := canonical_num hvR hridx
          obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
          have hrowsV := isValRows_to_forall_val hvr
          cases hev : evalTableCell cols rows nv k with
          | ok cell => exact Or.inr ⟨σ, alloc, .step cell, .s_tableCell_ok hrowsV hev⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableCell_err hrowsV hev⟩
        · cases outC with
          | step c' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl rowIdx c'), .s_tableCell_col_step hvT hvR hsC⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_col_err hvT hvR hsC⟩
      · cases outR with
        | step r' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl r' col), .s_tableCell_ridx_step hvT hsR⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_ridx_err hvT hsR⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableCell t' rowIdx col), .s_tableCell_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_tbl_err hsT⟩
  case t_tableCell_slush =>
    intro _ _ _ _ tbl rowIdx col _ htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihRIdx rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
      · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨nv, rfl⟩ := canonical_num hvR hridx
          obtain ⟨k, rfl⟩ := canonical_str hvC hcol
          have hrowsV := isValRows_to_forall_val hvr
          cases hev : evalTableCell cols rows nv k with
          | ok cell => exact Or.inr ⟨σ, alloc, .step cell, .s_tableCell_ok hrowsV hev⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableCell_err hrowsV hev⟩
        · cases outC with
          | step c' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl rowIdx c'), .s_tableCell_col_step hvT hvR hsC⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_col_err hvT hvR hsC⟩
      · cases outR with
        | step r' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl r' col), .s_tableCell_ridx_step hvT hsR⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_ridx_err hvT hsR⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableCell t' rowIdx col), .s_tableCell_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_tbl_err hsT⟩
  case t_tableCell_slush_apart =>
    intro _ _ _ _ tbl rowIdx col _ _ _ _ _ htbl hridx hcol ihTbl ihRIdx ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihRIdx rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
      · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨nv, rfl⟩ := canonical_num hvR hridx
          obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
          have hrowsV := isValRows_to_forall_val hvr
          cases hev : evalTableCell cols rows nv k with
          | ok cell => exact Or.inr ⟨σ, alloc, .step cell, .s_tableCell_ok hrowsV hev⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableCell_err hrowsV hev⟩
        · cases outC with
          | step c' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl rowIdx c'), .s_tableCell_col_step hvT hvR hsC⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_col_err hvT hvR hsC⟩
      · cases outR with
        | step r' => exact Or.inr ⟨σ', alloc', .step (.tableCell tbl r' col), .s_tableCell_ridx_step hvT hsR⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_ridx_err hvT hsR⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableCell t' rowIdx col), .s_tableCell_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCell_tbl_err hsT⟩
  case t_tableCellIndex =>
    intro _ _ _ _ tbl rowIdx colIdx _ htbl hridx hcidx ihTbl ihRIdx ihCIdx htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihRIdx rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
      · rcases ihCIdx rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨rnv, rfl⟩ := canonical_num hvR hridx
          obtain ⟨cnv, rfl⟩ := canonical_num hvC hcidx
          have hrowsV := isValRows_to_forall_val hvr
          cases hev : evalTableCellIndex cols rows rnv cnv with
          | ok cell => exact Or.inr ⟨σ, alloc, .step cell, .s_tableCellIndex_ok hrowsV hev⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableCellIndex_err hrowsV hev⟩
        · cases outC with
          | step c' => exact Or.inr ⟨σ', alloc', .step (.tableCellIndex tbl rowIdx c'), .s_tableCellIndex_cidx_step hvT hvR hsC⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCellIndex_cidx_err hvT hvR hsC⟩
      · cases outR with
        | step r' => exact Or.inr ⟨σ', alloc', .step (.tableCellIndex tbl r' colIdx), .s_tableCellIndex_ridx_step hvT hsR⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCellIndex_ridx_err hvT hsR⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableCellIndex t' rowIdx colIdx), .s_tableCellIndex_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableCellIndex_tbl_err hsT⟩
  case t_tableRow =>
    intro _ _ _ _ tbl args _ htbl _ ihTbl ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihArgs rfl rfl rfl rfl with hvA | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        have hrowsV := isValRows_to_forall_val hvr
        cases hev : evalTableRow cols args with
        | ok outFs => exact Or.inr ⟨σ, alloc + 1, .step (.rowLit (some alloc) outFs), .s_tableRow_ok hrowsV hvA hev⟩
        | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_tableRow_err hrowsV hvA hev⟩
      · cases outA with
        | step e' => exact Or.inr ⟨σ', alloc', .step (.tableRow tbl (vs ++ e' :: rest)), .s_tableRow_arg_step hvT hvs hsA⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRow_arg_err hvT hvs hsA⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableRow t' args), .s_tableRow_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRow_tbl_err hsT⟩
  case t_tableEmpty =>
    intro _ _ _ _ tbl _ htbl ihTbl htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
      exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols hintTys []),
        .s_tableEmpty_val (isValRows_to_forall_val hvr)⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableEmpty t'), .s_tableEmpty_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableEmpty_err hsT⟩
  case t_tableAddRow =>
    intro _ _ _ _ tbl row _ htbl hrow ihTbl ihRow htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihRow rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
      · obtain ⟨id1, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        obtain ⟨id2, vfs, rfl, hvf⟩ := canonical_row hvR hrow
        have hrowsV := isValRows_to_forall_val hvr
        have hvfsV := isValFields_to_forall_val hvf
        cases hev : evalTableAddRow cols rows vfs with
        | ok outRows =>
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols hintTys outRows),
            .s_tableAddRow_ok hrowsV hvfsV hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableAddRow_err hrowsV hvfsV hev⟩
      · cases outR with
        | step r' => exact Or.inr ⟨σ', alloc', .step (.tableAddRow tbl r'), .s_tableAddRow_row_step hvT hsR⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableAddRow_row_err hvT hsR⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableAddRow t' row), .s_tableAddRow_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableAddRow_tbl_err hsT⟩
  case t_tableStack =>
    intro _ _ _ _ t1 t2 _ ht1 ht2 ih1 ih2 htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
    · rcases ih2 rfl rfl rfl rfl with hv2 | ⟨σ', alloc', out2, hs2⟩
      · obtain ⟨id1, cols1, hint1, rows1, rfl, hvr1⟩ := canonical_table hv1 ht1
        obtain ⟨id2, cols2, hint2, rows2, rfl, hvr2⟩ := canonical_table hv2 ht2
        have hr1V := isValRows_to_forall_val hvr1
        have hr2V := isValRows_to_forall_val hvr2
        cases hev : evalTableStack cols1 rows1 cols2 rows2 with
        | ok outRows =>
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols1 hint1 outRows),
            .s_tableStack_ok hr1V hr2V hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableStack_err hr1V hr2V hev⟩
      · cases out2 with
        | step t2' => exact Or.inr ⟨σ', alloc', .step (.tableStack t1 t2'), .s_tableStack_t2_step hv1 hs2⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableStack_t2_err hv1 hs2⟩
    · cases out1 with
      | step t1' => exact Or.inr ⟨σ', alloc', .step (.tableStack t1' t2), .s_tableStack_t1_step hs1⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableStack_t1_err hs1⟩
  case t_tableHConcat_static =>
    intro _ _ _ _ t1 t2 _ _ _ _ _ _ ht1 ht2 ih1 ih2 htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
    · rcases ih2 rfl rfl rfl rfl with hv2 | ⟨σ', alloc', out2, hs2⟩
      · obtain ⟨id1, cols1, hint1, rows1, rfl, hvr1⟩ := canonical_table hv1 ht1
        obtain ⟨id2, cols2, hint2, rows2, rfl, hvr2⟩ := canonical_table hv2 ht2
        have hr1V := isValRows_to_forall_val hvr1
        have hr2V := isValRows_to_forall_val hvr2
        cases hev : evalTableHConcat cols1 rows1 cols2 rows2 with
        | ok outRows =>
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows),
            .s_tableHConcat_ok hr1V hr2V hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableHConcat_err hr1V hr2V hev⟩
      · cases out2 with
        | step t2' => exact Or.inr ⟨σ', alloc', .step (.tableHConcat t1 t2'), .s_tableHConcat_t2_step hv1 hs2⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableHConcat_t2_err hv1 hs2⟩
    · cases out1 with
      | step t1' => exact Or.inr ⟨σ', alloc', .step (.tableHConcat t1' t2), .s_tableHConcat_t1_step hs1⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableHConcat_t1_err hs1⟩
  case t_tableHConcat_slush =>
    intro _ _ _ _ t1 t2 _ _ _ ht1 ht2 ih1 ih2 htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
    · rcases ih2 rfl rfl rfl rfl with hv2 | ⟨σ', alloc', out2, hs2⟩
      · obtain ⟨id1, cols1, hint1, rows1, rfl, hvr1⟩ := canonical_table hv1 ht1
        obtain ⟨id2, cols2, hint2, rows2, rfl, hvr2⟩ := canonical_table hv2 ht2
        have hr1V := isValRows_to_forall_val hvr1
        have hr2V := isValRows_to_forall_val hvr2
        cases hev : evalTableHConcat cols1 rows1 cols2 rows2 with
        | ok outRows =>
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows),
            .s_tableHConcat_ok hr1V hr2V hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableHConcat_err hr1V hr2V hev⟩
      · cases out2 with
        | step t2' => exact Or.inr ⟨σ', alloc', .step (.tableHConcat t1 t2'), .s_tableHConcat_t2_step hv1 hs2⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableHConcat_t2_err hv1 hs2⟩
    · cases out1 with
      | step t1' => exact Or.inr ⟨σ', alloc', .step (.tableHConcat t1' t2), .s_tableHConcat_t1_step hs1⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableHConcat_t1_err hs1⟩
  case t_tableReplaceCol_static =>
    intro _ _ _ _ tbl col valsTbl _ _ _ _ _ _ _ _ htbl hcol hvals ihTbl ihCol ihVals htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · rcases ihVals rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
        · obtain ⟨id1, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
          obtain ⟨id2, vCols, vHints, vRows, rfl, hvvr⟩ := canonical_table hvV hvals
          have hrV := isValRows_to_forall_val hvr
          have hvrV := isValRows_to_forall_val hvvr
          cases hev : evalTableReplaceCol cols hintTys rows k vCols vHints vRows with
          | ok res =>
            rcases res with ⟨outHints, outRows⟩
            exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols outHints outRows),
              .s_tableReplaceCol_ok hrV hvrV hev⟩
          | error err =>
            exact Or.inr ⟨σ, alloc, .err err none, .s_tableReplaceCol_err hrV hvrV hev⟩
        · cases outV with
          | step v' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol tbl col v'), .s_tableReplaceCol_vals_step hvT hvC hsV⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_vals_err hvT hvC hsV⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol tbl c' valsTbl), .s_tableReplaceCol_col_step hvT hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_col_err hvT hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol t' col valsTbl), .s_tableReplaceCol_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_tbl_err hsT⟩
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ tbl col valsTbl _ _ _ htbl hcol hvals ihTbl ihCol ihVals htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · rcases ihVals rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
        · obtain ⟨id1, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨k, rfl⟩ := canonical_str hvC hcol
          obtain ⟨id2, vCols, vHints, vRows, rfl, hvvr⟩ := canonical_table hvV hvals
          have hrV := isValRows_to_forall_val hvr
          have hvrV := isValRows_to_forall_val hvvr
          cases hev : evalTableReplaceCol cols hintTys rows k vCols vHints vRows with
          | ok res =>
            rcases res with ⟨outHints, outRows⟩
            exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) cols outHints outRows),
              .s_tableReplaceCol_ok hrV hvrV hev⟩
          | error err =>
            exact Or.inr ⟨σ, alloc, .err err none, .s_tableReplaceCol_err hrV hvrV hev⟩
        · cases outV with
          | step v' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol tbl col v'), .s_tableReplaceCol_vals_step hvT hvC hsV⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_vals_err hvT hvC hsV⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol tbl c' valsTbl), .s_tableReplaceCol_col_step hvT hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_col_err hvT hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableReplaceCol t' col valsTbl), .s_tableReplaceCol_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableReplaceCol_tbl_err hsT⟩
  case t_tableDrop_static =>
    intro _ _ _ _ tbl col _ _ _ _ htbl hcol ihTbl ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        obtain ⟨k, _, rfl⟩ := canonical_singStr hvC hcol
        have hrV := isValRows_to_forall_val hvr
        cases hev : evalTableDrop cols hintTys rows k with
        | ok res =>
          rcases res with ⟨outCols, outHints, outRows⟩
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols outHints outRows), .s_tableDrop_ok hrV hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableDrop_err hrV hev⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableDrop tbl c'), .s_tableDrop_col_step hvT hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableDrop_col_err hvT hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableDrop t' col), .s_tableDrop_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableDrop_tbl_err hsT⟩
  case t_tableDrop_slush =>
    intro _ _ _ _ tbl col _ _ _ htbl hcol ihTbl ihCol htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCol rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        obtain ⟨k, rfl⟩ := canonical_str hvC hcol
        have hrV := isValRows_to_forall_val hvr
        cases hev : evalTableDrop cols hintTys rows k with
        | ok res =>
          rcases res with ⟨outCols, outHints, outRows⟩
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols outHints outRows), .s_tableDrop_ok hrV hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableDrop_err hrV hev⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableDrop tbl c'), .s_tableDrop_col_step hvT hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableDrop_col_err hvT hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableDrop t' col), .s_tableDrop_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableDrop_tbl_err hsT⟩
  case t_tableRename_static =>
    intro _ _ _ _ tbl oldCol newCol _ _ _ _ _ _ htbl hold hnew ihTbl ihOld ihNew htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihOld rfl rfl rfl rfl with hvO | ⟨σ', alloc', outO, hsO⟩
      · rcases ihNew rfl rfl rfl rfl with hvN | ⟨σ', alloc', outN, hsN⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨kOld, _, rfl⟩ := canonical_singStr hvO hold
          obtain ⟨kNew, _, rfl⟩ := canonical_singStr hvN hnew
          have hrV := isValRows_to_forall_val hvr
          cases hev : evalTableRename cols kOld kNew with
          | ok outCols =>
            exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols hintTys rows), .s_tableRename_ok hrV hev⟩
          | error err =>
            exact Or.inr ⟨σ, alloc, .err err none, .s_tableRename_err hrV hev⟩
        · cases outN with
          | step n' => exact Or.inr ⟨σ', alloc', .step (.tableRename tbl oldCol n'), .s_tableRename_new_step hvT hvO hsN⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_new_err hvT hvO hsN⟩
      · cases outO with
        | step o' => exact Or.inr ⟨σ', alloc', .step (.tableRename tbl o' newCol), .s_tableRename_old_step hvT hsO⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_old_err hvT hsO⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableRename t' oldCol newCol), .s_tableRename_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_tbl_err hsT⟩
  case t_tableRename_slush =>
    intro _ _ _ _ tbl oldCol newCol _ _ _ htbl hold hnew ihTbl ihOld ihNew htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihOld rfl rfl rfl rfl with hvO | ⟨σ', alloc', outO, hsO⟩
      · rcases ihNew rfl rfl rfl rfl with hvN | ⟨σ', alloc', outN, hsN⟩
        · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
          obtain ⟨kOld, rfl⟩ := canonical_str hvO hold
          obtain ⟨kNew, rfl⟩ := canonical_str hvN hnew
          have hrV := isValRows_to_forall_val hvr
          cases hev : evalTableRename cols kOld kNew with
          | ok outCols =>
            exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols hintTys rows), .s_tableRename_ok hrV hev⟩
          | error err =>
            exact Or.inr ⟨σ, alloc, .err err none, .s_tableRename_err hrV hev⟩
        · cases outN with
          | step n' => exact Or.inr ⟨σ', alloc', .step (.tableRename tbl oldCol n'), .s_tableRename_new_step hvT hvO hsN⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_new_err hvT hvO hsN⟩
      · cases outO with
        | step o' => exact Or.inr ⟨σ', alloc', .step (.tableRename tbl o' newCol), .s_tableRename_old_step hvT hsO⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_old_err hvT hsO⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableRename t' oldCol newCol), .s_tableRename_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableRename_tbl_err hsT⟩
  case t_tableSelect_static =>
    intro _ _ _ _ tbl colsExprs _ _ _ _ _ _ _ htbl _ ihTbl ihCols htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCols rfl rfl rfl rfl with hvC | ⟨σ', alloc', vs, e1, rest, outC, rfl, hvs, hsC⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        have hrV := isValRows_to_forall_val hvr
        cases hev : evalTableSelect cols hintTys rows colsExprs with
        | ok res =>
          rcases res with ⟨outCols, outHints, outRows⟩
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols outHints outRows),
            .s_tableSelect_ok hrV hvC hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableSelect_err hrV hvC hev⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableSelect tbl (vs ++ c' :: rest)), .s_tableSelect_col_step hvT hvs hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableSelect_col_err hvT hvs hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableSelect t' colsExprs), .s_tableSelect_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableSelect_tbl_err hsT⟩
  case t_tableSelect_slush =>
    intro _ _ _ _ tbl colsExprs _ _ _ _ htbl _ ihTbl ihCols htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTbl rfl rfl rfl rfl with hvT | ⟨σ', alloc', outT, hsT⟩
    · rcases ihCols rfl rfl rfl rfl with hvC | ⟨σ', alloc', vs, e1, rest, outC, rfl, hvs, hsC⟩
      · obtain ⟨id, cols, hintTys, rows, rfl, hvr⟩ := canonical_table hvT htbl
        have hrV := isValRows_to_forall_val hvr
        cases hev : evalTableSelect cols hintTys rows colsExprs with
        | ok res =>
          rcases res with ⟨outCols, outHints, outRows⟩
          exact Or.inr ⟨σ, alloc + 1, .step (.tableLit (some alloc) outCols outHints outRows),
            .s_tableSelect_ok hrV hvC hev⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_tableSelect_err hrV hvC hev⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.tableSelect tbl (vs ++ c' :: rest)), .s_tableSelect_col_step hvT hvs hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableSelect_col_err hvT hvs hsC⟩
    · cases outT with
      | step t' => exact Or.inr ⟨σ', alloc', .step (.tableSelect t' colsExprs), .s_tableSelect_tbl_step hsT⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_tableSelect_tbl_err hsT⟩
  case t_refVal => intros; exact Or.inl rfl
  case t_allocRef =>
    intro _ _ _ _ ty init _ _ _ _ ihInit htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihInit rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
    · exact Or.inr ⟨σ ++ [.refCell ty (some init)], alloc, .step (.refVal σ.length), .s_allocRef_val hvI⟩
    · cases outI with
      | step i' => exact Or.inr ⟨σ', alloc', .step (.allocRef ty i'), .s_allocRef_step hsI⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_allocRef_err hsI⟩
  case t_allocUninit =>
    intro _ _ _ _ ty _ _ _ _ _ _ _
    exact Or.inr ⟨σ ++ [.refCell ty none], alloc, .step (.refVal σ.length), .s_allocUninit⟩
  case t_deref =>
    intro _ _ _ _ e _ he ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · obtain ⟨loc, t0, rfl, hSTloc, _, _⟩ := canonical_ref hve he
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc (.refTy t0) hSTloc
      cases hwtc with
      | wt_ref_none _ _ _ => exact Or.inr ⟨σ, alloc, .err .uninitialized none, .s_deref_uninit hσloc⟩
      | @wt_ref_some _ v _ _ _ _ _ => exact Or.inr ⟨σ, alloc, .step v, .s_deref_some hσloc⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.deref e'), .s_deref_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_deref_err hsE⟩
  case t_setRef =>
    intro _ _ _ _ r v _ hr _ ihr ihv htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihr rfl rfl rfl rfl with hvR | ⟨σ', alloc', outR, hsR⟩
    · rcases ihv rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
      · obtain ⟨loc, t0, rfl, hSTloc, _, _⟩ := canonical_ref hvR hr
        obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc (.refTy t0) hSTloc
        cases hwtc with
        | wt_ref_none _ _ _ =>
          exact Or.inr ⟨σ.set loc (.refCell t0 (some v)), alloc, .step (.lit .nothing), .s_setRef_ok hσloc hvV⟩
        | wt_ref_some _ _ _ _ _ =>
          exact Or.inr ⟨σ.set loc (.refCell t0 (some v)), alloc, .step (.lit .nothing), .s_setRef_ok hσloc hvV⟩
      · cases outV with
        | step v' => exact Or.inr ⟨σ', alloc', .step (.setRef r v'), .s_setRef_val_step hvR hsV⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_setRef_val_err hvR hsV⟩
    · cases outR with
      | step r' => exact Or.inr ⟨σ', alloc', .step (.setRef r' v), .s_setRef_ref_step hsR⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_setRef_ref_err hsR⟩
  case t_arrVal => intros; exact Or.inl rfl
  case t_rawArrayLit =>
    intro _ _ _ _ elemTy elems _ _ _ _ ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihArgs rfl rfl rfl rfl with hvEs | ⟨σ', alloc', vs, e1, rest, outE, rfl, hvs, hsE⟩
    · exact Or.inr ⟨σ ++ [.arrCell elemTy elems], alloc, .step (.arrVal σ.length), .s_rawArrayLit_alloc hvEs⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.rawArrayLit elemTy (vs ++ e' :: rest)), .s_rawArrayLit_elem_step hvs hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayLit_elem_err hvs hsE⟩
  case t_rawArrayOf =>
    intro _ _ _ _ elemTy init count _ _ _ _ hcount ihI ihC htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihI rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
    · rcases ihC rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
      · obtain ⟨nv, rfl⟩ := canonical_num hvC hcount
        cases hcnt : checkExactNonNegCount nv with
        | ok cnt =>
          exact Or.inr ⟨σ ++ [.arrCell elemTy (List.replicate cnt init)], alloc, .step (.arrVal σ.length), .s_rawArrayOf_ok hvI hcnt⟩
        | error err =>
          exact Or.inr ⟨σ, alloc, .err err none, .s_rawArrayOf_err hvI hcnt⟩
      · cases outC with
        | step c' => exact Or.inr ⟨σ', alloc', .step (.rawArrayOf elemTy init c'), .s_rawArrayOf_cnt_step hvI hsC⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayOf_cnt_err hvI hsC⟩
    · cases outI with
      | step i' => exact Or.inr ⟨σ', alloc', .step (.rawArrayOf elemTy i' count), .s_rawArrayOf_init_step hsI⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayOf_init_err hsI⟩
  case t_rawArrayGet =>
    intro _ _ _ _ arr idx _ harr hidx iha ihi htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases iha rfl rfl rfl rfl with hvA | ⟨σ', alloc', outA, hsA⟩
    · rcases ihi rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
      · obtain ⟨loc, t0, rfl, hSTloc, _, _⟩ := canonical_rawArray hvA harr
        obtain ⟨nv, rfl⟩ := canonical_num hvI hidx
        obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc (.arrTy t0) hSTloc
        cases hwtc with
        | @wt_arr _ vs _ _ _ _ _ =>
          cases hev : evalRawArrayGet vs nv with
          | ok v => exact Or.inr ⟨σ, alloc, .step v, .s_rawArrayGet_ok hσloc hev⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_rawArrayGet_err hσloc hev⟩
      · cases outI with
        | step i' => exact Or.inr ⟨σ', alloc', .step (.rawArrayGet arr i'), .s_rawArrayGet_idx_step hvA hsI⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayGet_idx_err hvA hsI⟩
    · cases outA with
      | step a' => exact Or.inr ⟨σ', alloc', .step (.rawArrayGet a' idx), .s_rawArrayGet_arr_step hsA⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayGet_arr_err hsA⟩
  case t_rawArraySet =>
    intro _ _ _ _ arr idx val _ harr hidx _ iha ihi ihv htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases iha rfl rfl rfl rfl with hvA | ⟨σ', alloc', outA, hsA⟩
    · rcases ihi rfl rfl rfl rfl with hvI | ⟨σ', alloc', outI, hsI⟩
      · rcases ihv rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
        · obtain ⟨loc, t0, rfl, hSTloc, _, _⟩ := canonical_rawArray hvA harr
          obtain ⟨nv, rfl⟩ := canonical_num hvI hidx
          obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc (.arrTy t0) hSTloc
          cases hwtc with
          | @wt_arr _ vs _ _ _ _ _ =>
            cases hchk : checkExactIndex nv vs.length with
            | ok i =>
              exact Or.inr ⟨σ.set loc (.arrCell t0 (vs.set i val)), alloc, .step (.arrVal loc),
                .s_rawArraySet_ok hσloc hvV hchk⟩
            | error err =>
              exact Or.inr ⟨σ, alloc, .err err none, .s_rawArraySet_err hσloc hvV hchk⟩
        · cases outV with
          | step v' => exact Or.inr ⟨σ', alloc', .step (.rawArraySet arr idx v'), .s_rawArraySet_val_step hvA hvI hsV⟩
          | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArraySet_val_err hvA hvI hsV⟩
      · cases outI with
        | step i' => exact Or.inr ⟨σ', alloc', .step (.rawArraySet arr i' val), .s_rawArraySet_idx_step hvA hsI⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArraySet_idx_err hvA hsI⟩
    · cases outA with
      | step a' => exact Or.inr ⟨σ', alloc', .step (.rawArraySet a' idx val), .s_rawArraySet_arr_step hsA⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArraySet_arr_err hsA⟩
  case t_rawArrayLen =>
    intro _ _ _ _ arr _ harr iha htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases iha rfl rfl rfl rfl with hvA | ⟨σ', alloc', outA, hsA⟩
    · obtain ⟨loc, t0, rfl, hSTloc, _, _⟩ := canonical_rawArray hvA harr
      obtain ⟨cell, hσloc, hwtc⟩ := hwt.2 loc (.arrTy t0) hSTloc
      cases hwtc with
      | @wt_arr _ vs _ _ _ _ _ =>
        exact Or.inr ⟨σ, alloc, .step (.lit (.num (mkExact (Int.ofNat vs.length) 1))), .s_rawArrayLen_ok hσloc⟩
    · cases outA with
      | step a' => exact Or.inr ⟨σ', alloc', .step (.rawArrayLen a'), .s_rawArrayLen_step hsA⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_rawArrayLen_err hsA⟩
  case t_adtCtor =>
    intro _ _ _ _ adtId varIdx tyArgs optId args _ _ _ _ _ _ _ _ _ ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihArgs rfl rfl rfl rfl with hvA | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
    · cases optId with
      | none => exact Or.inr ⟨σ, alloc + 1, .step (.adtCtor adtId varIdx tyArgs (some alloc) args), .s_adtCtor_alloc hvA⟩
      | some _ => exact Or.inl (by simp [isVal, forall_to_isValList hvA])
    · cases outA with
      | step a' =>
        exact Or.inr ⟨σ', alloc', .step (.adtCtor adtId varIdx tyArgs optId (vs ++ a' :: rest)),
          .s_adtCtor_arg_step hvs hsA⟩
      | err err optV =>
        exact Or.inr ⟨σ', alloc', .err err optV, .s_adtCtor_arg_err hvs hsA⟩
  case t_cases_exhaustive =>
    intro _ _ _ _ adtId tyArgs retTy scrut branches adt hadt _ _ _ _ _ _ hscrut _ hcov ihScrut _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihScrut rfl rfl rfl rfl with hvS | ⟨σ', alloc', outS, hsS⟩
    · obtain ⟨varIdx, cTyArgs, id, vs, adt0, vdecl, rfl, hvl, hadt0, hvar0⟩ := canonical_data hvS hscrut
      rw [hadt] at hadt0; cases hadt0
      have hltVar : varIdx < adt.variants.length := by
        cases hlt : decide (varIdx < adt.variants.length) with
        | true => exact of_decide_eq_true hlt
        | false =>
          have hge := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [List.getElem?_eq_none hge] at hvar0; cases hvar0
      obtain ⟨body, hfind⟩ := branchesCoverAll_find_some hltVar hcov
      exact Or.inr ⟨σ, alloc, .step (substList Δ vs body), .s_cases_match (isValList_to_forall hvl) hfind⟩
    · cases outS with
      | step s' => exact Or.inr ⟨σ', alloc', .step (.cases_ adtId tyArgs retTy s' branches none), .s_cases_step hsS⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_cases_err hsS⟩
  case t_cases_else =>
    intro _ _ _ _ adtId tyArgs retTy scrut branches elseE _ _ _ _ _ _ _ _ hscrut _ _ ihScrut _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihScrut rfl rfl rfl rfl with hvS | ⟨σ', alloc', outS, hsS⟩
    · obtain ⟨varIdx, cTyArgs, id, vs, _, _, rfl, hvl, _, _⟩ := canonical_data hvS hscrut
      have hvs := isValList_to_forall hvl
      cases hfind : findCasesBranch branches varIdx with
      | some body => exact Or.inr ⟨σ, alloc, .step (substList Δ vs body), .s_cases_match hvs hfind⟩
      | none => exact Or.inr ⟨σ, alloc, .step elseE, .s_cases_else hvs hfind⟩
    · cases outS with
      | step s' => exact Or.inr ⟨σ', alloc', .step (.cases_ adtId tyArgs retTy s' branches (some elseE)), .s_cases_step hsS⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_cases_err hsS⟩
  case t_isAdt =>
    intro _ _ _ _ adtId e _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · exact Or.inr ⟨σ, alloc, .step (.lit (.bool (isAdtMatch adtId e))), .s_isAdt_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.isAdt adtId e'), .s_isAdt_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_isAdt_err hsE⟩
  case t_isVariant =>
    intro _ _ _ _ adtId varIdx e _ _ _ _ ihe htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · exact Or.inr ⟨σ, alloc, .step (.lit (.bool (isVariantMatch adtId varIdx e))), .s_isVariant_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.isVariant adtId varIdx e'), .s_isVariant_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_isVariant_err hsE⟩
  case t_asTag =>
    intro _ _ _ _ tag s elseE _ _ _ ihs _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihs rfl rfl rfl rfl with hvs | ⟨σ', alloc', outS, hsS⟩
    · cases hex : extractGroundVal tag s with
      | some w => exact Or.inr ⟨σ, alloc, .step w, .s_asTag_hit hvs hex⟩
      | none => exact Or.inr ⟨σ, alloc, .step elseE, .s_asTag_miss hvs hex⟩
    · cases outS with
      | step s' => exact Or.inr ⟨σ', alloc', .step (.asTag tag s' elseE), .s_asTag_step hsS⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_asTag_err hsS⟩
  case t_app =>
    intro _ _ _ _ fn args paramTys _ hfn hargs ihFn ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihFn rfl rfl rfl rfl with hvFn | ⟨σ', alloc', outFn, hsFn⟩
    · rcases ihArgs rfl rfl rfl rfl with hvArgs | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
      · have hlenArgs := hasTypeArgs_length hargs
        rcases canonical_arrow hvFn hfn with
          ⟨ps, body, rfl, hlenPs⟩ |
          ⟨sig, bodies, idx, pArgs, pbs, ps, rt, fbody, rfl, hlenSB, hsig, hbody, hpLen, hlenPs⟩
        · exact Or.inr ⟨σ, alloc, .step (substList Δ args body), .s_app_lam hvArgs (hlenArgs.trans hlenPs.symm)⟩
        · exact Or.inr ⟨σ, alloc, .step (substList Δ (args ++ mkRecLams sig bodies) (applyPolyArgsExpr pbs pArgs fbody)),
            .s_app_recLam hvArgs hlenSB hsig hbody hpLen (hlenArgs.trans hlenPs.symm)⟩
      · cases outA with
        | step a' => exact Or.inr ⟨σ', alloc', .step (.app fn (vs ++ a' :: rest)), .s_app_arg_step hvFn hvs hsA⟩
        | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_app_arg_err hvFn hvs hsA⟩
    · cases outFn with
      | step fn' => exact Or.inr ⟨σ', alloc', .step (.app fn' args), .s_app_fn_step hsFn⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_app_fn_err hsFn⟩
  case t_primApp =>
    intro _ _ _ _ p args _ _ _ hδ hargs ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihArgs rfl rfl rfl rfl with hvArgs | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
    · obtain ⟨res, hstep, _⟩ := δ_sound (σ := σ) p hδ hvArgs hargs
      cases res with
      | ok v' => exact Or.inr ⟨σ, alloc, .step v', .s_prim_ok hvArgs hstep⟩
      | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_prim_err hvArgs hstep⟩
    · cases outA with
      | step a' => exact Or.inr ⟨σ', alloc', .step (.primApp p (vs ++ a' :: rest)), .s_prim_arg_step hvs hsA⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_prim_arg_err hvs hsA⟩
  case t_structEq2 =>
    intro _ _ _ _ p _ e1 e2 _ _ heq2 _ hnm1 hnm2 he1 he2 ih1 ih2 htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
    · rcases ih2 rfl rfl rfl rfl with hv2 | ⟨σ', alloc', out2, hs2⟩
      · have hvs : ∀ v ∈ [e1, e2], isVal v = true := by
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have he1_top : HasType Δ D ST 0 [] [] [] e1 .top :=
          .t_subsumption he1 rfl (.sep_top (hasType_sepTy he1 rfl rfl) hnm1)
        have he2_top : HasType Δ D ST 0 [] [] [] e2 .top :=
          .t_subsumption he2 rfl (.sep_top (hasType_sepTy he2 rfl rfl) hnm2)
        obtain ⟨res, hstep, _⟩ := δ_sound (σ := σ) p (isStructEq2Prim_δ_ty heq2) hvs
          (.cons he1_top (.cons he2_top .nil))
        cases res with
        | ok v' => exact Or.inr ⟨σ, alloc, .step v', .s_prim_ok hvs hstep⟩
        | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_prim_err hvs hstep⟩
      · cases out2 with
        | step e2' =>
          exact Or.inr ⟨σ', alloc', .step (.primApp p [e1, e2']),
            .s_prim_arg_step (vs := [e1]) (by intro v hv; simp at hv; subst hv; exact hv1) hs2⟩
        | err err optV =>
          exact Or.inr ⟨σ', alloc', .err err optV,
            .s_prim_arg_err (vs := [e1]) (by intro v hv; simp at hv; subst hv; exact hv1) hs2⟩
    · cases out1 with
      | step e1' =>
        exact Or.inr ⟨σ', alloc', .step (.primApp p [e1', e2]),
          .s_prim_arg_step (vs := []) (by intro _ hv; cases hv) hs1⟩
      | err err optV =>
        exact Or.inr ⟨σ', alloc', .err err optV,
          .s_prim_arg_err (vs := []) (by intro _ hv; cases hv) hs1⟩
  case t_structWithin3 =>
    intro _ _ _ _ p _ tol e1 e2 _ _ heq3 _ hnm1 hnm2 htol he1 he2 ihTol ih1 ih2 htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihTol rfl rfl rfl rfl with hvTol | ⟨σ', alloc', out0, hs0⟩
    · rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
      · rcases ih2 rfl rfl rfl rfl with hv2 | ⟨σ', alloc', out2, hs2⟩
        · have hvs : ∀ v ∈ [tol, e1, e2], isVal v = true := by
            intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
          have he1_top : HasType Δ D ST 0 [] [] [] e1 .top :=
            .t_subsumption he1 rfl (.sep_top (hasType_sepTy he1 rfl rfl) hnm1)
          have he2_top : HasType Δ D ST 0 [] [] [] e2 .top :=
            .t_subsumption he2 rfl (.sep_top (hasType_sepTy he2 rfl rfl) hnm2)
          obtain ⟨res, hstep, _⟩ := δ_sound (σ := σ) p (isStructWithin3Prim_δ_ty heq3) hvs
            (.cons htol (.cons he1_top (.cons he2_top .nil)))
          cases res with
          | ok v' => exact Or.inr ⟨σ, alloc, .step v', .s_prim_ok hvs hstep⟩
          | error err => exact Or.inr ⟨σ, alloc, .err err none, .s_prim_err hvs hstep⟩
        · cases out2 with
          | step e2' =>
            exact Or.inr ⟨σ', alloc', .step (.primApp p [tol, e1, e2']),
              .s_prim_arg_step (vs := [tol, e1]) (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) hs2⟩
          | err err optV =>
            exact Or.inr ⟨σ', alloc', .err err optV,
              .s_prim_arg_err (vs := [tol, e1]) (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) hs2⟩
      · cases out1 with
        | step e1' =>
          exact Or.inr ⟨σ', alloc', .step (.primApp p [tol, e1', e2]),
            .s_prim_arg_step (vs := [tol]) (by intro v hv; simp at hv; subst hv; exact hvTol) hs1⟩
        | err err optV =>
          exact Or.inr ⟨σ', alloc', .err err optV,
            .s_prim_arg_err (vs := [tol]) (by intro v hv; simp at hv; subst hv; exact hvTol) hs1⟩
    · cases out0 with
      | step tol' =>
        exact Or.inr ⟨σ', alloc', .step (.primApp p [tol', e1, e2]),
          .s_prim_arg_step (vs := []) (by intro _ hv; cases hv) hs0⟩
      | err err optV =>
        exact Or.inr ⟨σ', alloc', .err err optV,
          .s_prim_arg_err (vs := []) (by intro _ hv; cases hv) hs0⟩
  case t_eqStep =>
    intro _ _ _ _ sId rId mId args _ hargs ihArgs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihArgs rfl rfl rfl rfl with hvArgs | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
    · obtain ⟨σ1, alloc1, res, hev⟩ := evalEqStep_total σ alloc sId rId mId hvArgs hargs
      cases res with
      | ok v' => exact Or.inr ⟨σ1, alloc1, .step v', .s_eqStep_ok hvArgs hev⟩
      | error err =>
        obtain ⟨hσ, ha⟩ := evalEqStep_err_state_eq hev
        rw [hσ, ha] at hev
        exact Or.inr ⟨σ, alloc, .err err none, .s_eqStep_err hvArgs hev⟩
    · cases outA with
      | step a' => exact Or.inr ⟨σ', alloc', .step (.eqStep sId rId mId (vs ++ a' :: rest)), .s_eqStep_arg_step hvs hsA⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_eqStep_arg_err hvs hsA⟩
  case t_let =>
    intro _ _ _ _ ty val body _ _ _ _ _ ihVal _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihVal rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
    · exact Or.inr ⟨σ, alloc, .step (substList Δ [val] body), .s_let_val hvV⟩
    · cases outV with
      | step v' => exact Or.inr ⟨σ', alloc', .step (.let_ ty v' body), .s_let_step hsV⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_let_err hsV⟩
  case t_if =>
    intro _ _ _ _ cond tBr eBr _ hcond _ _ ihCond _ _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihCond rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · obtain ⟨b, rfl⟩ := canonical_bool hvC hcond
      cases b with
      | true => exact Or.inr ⟨σ, alloc, .step tBr, .s_if_true⟩
      | false => exact Or.inr ⟨σ, alloc, .step eBr, .s_if_false⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.if_ c' tBr eBr), .s_if_step hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_if_err hsC⟩
  case t_seq =>
    intro _ _ _ _ _ e2 _ _ _ _ ih1 _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih1 rfl rfl rfl rfl with hv1 | ⟨σ', alloc', out1, hs1⟩
    · exact Or.inr ⟨σ, alloc, .step e2, .s_seq_val hv1⟩
    · cases out1 with
      | step e1' => exact Or.inr ⟨σ', alloc', .step (.seq e1' e2), .s_seq_step hs1⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_seq_err hs1⟩
  case t_sub =>
    intro _ _ _ _ e _ T _ _ _ ih htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · exact Or.inr ⟨σ, alloc, .step e, .s_sub_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.sub e' T), .s_sub_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_sub_err hsE⟩
  case t_tryCatch =>
    intro _ _ _ _ body handler _ _ _ ihB _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihB rfl rfl rfl rfl with hvB | ⟨σ', alloc', outB, hsB⟩
    · exact Or.inr ⟨σ, alloc, .step body, .s_tryCatch_val hvB⟩
    · cases outB with
      | step b' => exact Or.inr ⟨σ', alloc', .step (.tryCatch b' handler), .s_tryCatch_step hsB⟩
      | err err optV =>
        cases hunc : err.isUncatchable with
        | true =>
          exact Or.inr ⟨σ', alloc', .err err optV, .s_tryCatch_host hunc hsB⟩
        | false =>
          exact Or.inr ⟨σ', alloc', _, .s_tryCatch_catch (handler := handler) hunc hsB⟩
  case t_raise =>
    intro _ _ _ _ e _ ih htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ih rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · exact Or.inr ⟨σ, alloc, .err .userRaise (some e), .s_raise_val hve⟩
    · cases outE with
      | step e' => exact Or.inr ⟨σ', alloc', .step (.raise e'), .s_raise_step hsE⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_raise_err hsE⟩
  case t_refineCast =>
    intro _ _ _ _ rId args valArgs unfolded lbl val cond _ _ _ _ _ ihVal _ htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    let ty := Ty.refine rId args valArgs unfolded
    rcases ihVal rfl rfl rfl rfl with hvV | ⟨σ', alloc', outV, hsV⟩
    · exact Or.inr ⟨σ, alloc, .step (.refineCheck ty lbl val (substList Δ [val] cond)), .s_refineCast_val hvV⟩
    · cases outV with
      | step v' => exact Or.inr ⟨σ', alloc', .step (.refineCast ty lbl v' cond), .s_refineCast_step hsV⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_refineCast_err hsV⟩
  case t_refineCheck =>
    intro _ _ _ _ rId args valArgs unfolded lbl v cond hvV _ _ _ hcond _ _ ihCond htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    let ty := Ty.refine rId args valArgs unfolded
    rcases ihCond rfl rfl rfl rfl with hvC | ⟨σ', alloc', outC, hsC⟩
    · obtain ⟨b, rfl⟩ := canonical_bool hvC hcond
      cases b with
      | true => exact Or.inr ⟨σ, alloc, .step v, .s_refineCheck_true hvV⟩
      | false =>
        exact Or.inr ⟨σ, alloc, .err .predicateFailure (some (.lit (.str (predicateFailureMsg lbl)))),
          .s_refineCheck_false hvV⟩
    · cases outC with
      | step c' => exact Or.inr ⟨σ', alloc', .step (.refineCheck ty lbl v c'), .s_refineCheck_step hvV hsC⟩
      | err err optV => exact Or.inr ⟨σ', alloc', .err err optV, .s_refineCheck_err hvV hsC⟩
  case t_refine_val =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact Or.inl hv
  case t_subsumption =>
    intro _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg
    exact ih htv hgk hgr hg
  case nil =>
    intros; exact Or.inl (fun _ hm => by cases hm)
  case cons =>
    intro _ _ _ _ e es _ _ _ _ ihe ihes htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases ihes rfl rfl rfl rfl with hves | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
      · refine Or.inl (fun v hv => ?_)
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hves v h
      · refine Or.inr ⟨σ', alloc', e :: vs, e1, rest, outA, rfl, ?_, hsA⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hvs v h
    · exact Or.inr ⟨σ', alloc', [], e, es, outE, rfl, (fun _ hm => by cases hm), hsE⟩
  case nil =>
    intros; exact Or.inl (fun _ hm => by cases hm)
  case cons =>
    intro _ _ _ _ k e fs _ _ _ _ ihe ihfs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases ihfs rfl rfl rfl rfl with hvfs | ⟨σ', alloc', vfs, fk, e1, rest, outF, rfl, hvs, hsF⟩
      · refine Or.inl (fun p hp => ?_)
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hve
        | inr h => exact hvfs p h
      · refine Or.inr ⟨σ', alloc', (k, e) :: vfs, fk, e1, rest, outF, rfl, ?_, hsF⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hve
        | inr h => exact hvs p h
    · exact Or.inr ⟨σ', alloc', [], k, e, fs, outE, rfl, (fun _ hm => by cases hm), hsE⟩
  case nil =>
    intros; exact Or.inl (fun _ hm => by cases hm)
  case cons =>
    intro _ _ _ _ r rs _ _ _ ihr ihrs htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihr rfl rfl rfl rfl with hvr | ⟨σ', alloc', vs, e1, restCells, outCell, rfl, hvs, hsCell⟩
    · rcases ihrs rfl rfl rfl rfl with hvrs | ⟨σ', alloc', vrows, vs, e1, restCells, restRows, outCell, rfl, hvrs0, hvs, hsCell⟩
      · refine Or.inl (fun row hrow v hv => ?_)
        cases List.mem_cons.mp hrow with
        | inl h => subst h; exact hvr v hv
        | inr h => exact hvrs row h v hv
      · refine Or.inr ⟨σ', alloc', r :: vrows, vs, e1, restCells, restRows, outCell, rfl, ?_, hvs, hsCell⟩
        intro row hrow v hv
        cases List.mem_cons.mp hrow with
        | inl h => subst h; exact hvr v hv
        | inr h => exact hvrs0 row h v hv
    · exact Or.inr ⟨σ', alloc', [], vs, e1, restCells, rs, outCell, rfl, (fun _ hm => by cases hm), hvs, hsCell⟩
  case nil =>
    intros; exact Or.inl (fun _ hm => by cases hm)
  case cons =>
    intro _ _ _ _ e es _ _ _ _ ihe ihes htv hgk hgr hg
    subst htv; subst hgk; subst hgr; subst hg
    rcases ihe rfl rfl rfl rfl with hve | ⟨σ', alloc', outE, hsE⟩
    · rcases ihes rfl rfl rfl rfl with hves | ⟨σ', alloc', vs, e1, rest, outA, rfl, hvs, hsA⟩
      · refine Or.inl (fun v hv => ?_)
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hves v h
      · refine Or.inr ⟨σ', alloc', e :: vs, e1, rest, outA, rfl, ?_, hsA⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hvs v h
    · exact Or.inr ⟨σ', alloc', [], e, es, outE, rfl, (fun _ hm => by cases hm), hsE⟩
  case nil => intros; trivial
  case cons => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  exact h

theorem progress {Δ : Adts} {D : Defs} {ST : StoreTy} {σ : Store} (alloc : Nat) {e : Expr} {T : Ty}
    (hwfAdts : WfAdts Δ) (hwfDefs : WfDefs Δ D)
    (hwt : WellTypedStore Δ D ST σ)
    (ht : HasType Δ D ST 0 [] [] [] e T) :
    isVal e = true ∨ ∃ σ' alloc' out, Step Δ D σ alloc e σ' alloc' out :=
  progress_at alloc hwfAdts (wfDefsAt_storeExt (storeTyExt_empty ST) hwfDefs) hwt ht

end StaticPyret
