import StaticPyretVerify.CanonLift
import StaticPyretVerify.ConeSim
import StaticPyretVerify.PruneSound

namespace StaticPyretVerify

open StaticPyret

private theorem let_inv_val_aux {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e0 u : Expr}
    (h : PureRed Δ D a0 e0 a2 u) :
    ∀ {ty : Ty} {val cond : Expr},
      e0 = .let_ ty val cond →
      isVal u = true →
      ∃ a1 v, isVal v = true ∧ PureRed Δ D a0 val a1 v ∧ PureRed Δ D a1 (substList Δ [v] cond) a2 u := by
  induction h with
  | refl alloc e =>
    intro ty val cond he hu
    subst he
    cases hu
  | @head alloc alloc1 alloc2 e e1 e2 _ hstep hrest ih =>
    intro ty val cond he hu
    subst he
    by_cases hval : isVal val = true
    · have hs0 := hstep []
      simp [stepFn, hval] at hs0
      rcases hs0 with ⟨rfl, rfl⟩
      exact ⟨alloc, val, hval, .refl alloc val, hrest⟩
    · have hnv : isVal val = false := Bool.eq_false_iff.mpr hval
      have hs0 := hstep []
      simp [stepFn, hnv] at hs0
      cases hfn0 : stepFn Δ D [] alloc val with
      | none => simp [hfn0] at hs0
      | some res0 =>
        rcases res0 with ⟨σ0, aMid, out0⟩
        cases out0 with
        | err err0 optV0 => simp [hfn0] at hs0
        | step val' =>
          simp [hfn0] at hs0
          rcases hs0 with ⟨_, haEq, heEq⟩
          subst haEq
          subst heEq
          have hstepVal : ∀ σ : Store, stepFn Δ D σ alloc val = some (σ, aMid, .step val') := by
            intro σ
            have hs := hstep σ
            simp [stepFn, hnv] at hs
            cases hfn : stepFn Δ D σ alloc val with
            | none => simp [hfn] at hs
            | some res =>
              rcases res with ⟨σ', a', out⟩
              cases out with
              | err err1 optV1 => simp [hfn] at hs
              | step val'' =>
                simp [hfn] at hs
                rcases hs with ⟨hσ, ha, hvEq⟩
                subst hσ; subst ha; subst hvEq
                rfl
          obtain ⟨a1, v, hv, hValRest, hBody⟩ := ih rfl hu
          exact ⟨a1, v, hv, .head hnv hstepVal hValRest, hBody⟩

theorem PureRed.let_inv_val {Δ : Adts} {D : Defs} {a0 a2 : Nat} {ty : Ty} {val cond u : Expr}
    (h : PureRed Δ D a0 (.let_ ty val cond) a2 u) (hu : isVal u = true) :
    ∃ a1 v, isVal v = true ∧ PureRed Δ D a0 val a1 v ∧ PureRed Δ D a1 (substList Δ [v] cond) a2 u :=
  let_inv_val_aux h rfl hu

theorem substList_if_bvar0 (Δ : Adts) (v cond errExpr : Expr) :
    substList Δ [v] (.if_ cond (.bvar 0) errExpr) =
      .if_ (substList Δ [v] cond) v (substList Δ [v] errExpr) := rfl

theorem cast_elide_evalPureTrue_sound {Δ : Adts} {D : Defs}
    {ty : Ty} {val cond : Expr} (errExpr : Expr)
    (hvc : EvalPureTrue Δ D (.let_ ty val cond)) (a0 : Nat) :
    ∃ a1 a2 v,
      isVal v = true ∧
      PureRed Δ D a0 val a1 v ∧
      PureRed Δ D a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) a2 v := by
  obtain ⟨a2, hlet⟩ := hvc a0
  obtain ⟨a1, v, hv, hval, hcond⟩ := PureRed.let_inv_val hlet rfl
  refine ⟨a1, a2, v, hv, hval, ?_⟩
  refine PureRed.let_val hval hv ?_
  rw [substList_if_bvar0]
  exact PureRed.if_true hcond (.refl a2 v)

theorem cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {ty : Ty} {val cond : Expr} (errExpr : Expr)
    (hvc : EvalPureTrue Δ D (.let_ ty val cond)) (a0 : Nat) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store, evalSteps fuelElided Δ D σ a0 val = .val σ v) ∧
      (∀ σ : Store, evalSteps fuelCast Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) = .val σ v) := by
  obtain ⟨a1, a2, v, hv, hval, hcast⟩ := cast_elide_evalPureTrue_sound errExpr hvc a0
  obtain ⟨f1, hf1⟩ := PureRed.to_evalSteps hval hv
  obtain ⟨f2, hf2⟩ := PureRed.to_evalSteps hcast hv
  exact ⟨v, f1, f2, hv, hf1, hf2⟩

theorem StepFnStar.congr_let_val {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {ty : Ty} {v v' body : Expr}
    (h : StepFnStar Δ D σ a0 v σ' a1 v') :
    StepFnStar Δ D σ a0 (.let_ ty v body) σ' a1 (.let_ ty v' body) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hnv, hstep]

theorem StepFnStar.congr_if_cond {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {c c' t e : Expr}
    (h : StepFnStar Δ D σ a0 c σ' a1 c') :
    StepFnStar Δ D σ a0 (.if_ c t e) σ' a1 (.if_ c' t e) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hnv, hstep]

theorem StepFnStar.let_val_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {ty : Ty} {v body res : Expr}
    (hv : isVal v = true)
    (hrest : StepFnStar Δ D σ a1 (substList Δ [v] body) σ' a2 res) :
    StepFnStar Δ D σ a1 (.let_ ty v body) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.let_ ty v body) = some (σ, a1, .step (substList Δ [v] body)) := by
    simp [stepFn, hv]
  exact .head rfl hs hrest

theorem StepFnStar.if_true_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {t e res : Expr}
    (hrest : StepFnStar Δ D σ a1 t σ' a2 res) :
    StepFnStar Δ D σ a1 (.if_ (.lit (.bool true)) t e) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.if_ (.lit (.bool true)) t e) = some (σ, a1, .step t) := by
    simp [stepFn, isVal]
  exact .head rfl hs hrest

theorem impure_cast_elide_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} {val cond : Expr} (errExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ a2 : Nat,
      StepFnStar Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) σ' a2 v := by
  obtain ⟨a2, hcondPure⟩ := hvc v hPv a1
  refine ⟨a2, ?_⟩
  refine (StepFnStar.congr_let_val hval).trans ?_
  refine StepFnStar.let_val_step hv ?_
  rw [substList_if_bvar0]
  refine (StepFnStar.congr_if_cond (hcondPure.to_stepFnStar σ')).trans ?_
  exact StepFnStar.if_true_step (.refl σ' a2 v)

theorem impure_cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} {val cond : Expr} (errExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided Δ D σ a0 val = .val σ' v ∧
      evalSteps fuelCast Δ D σ a0 (.let_ ty val (.if_ cond (.bvar 0) errExpr)) = .val σ' v := by
  obtain ⟨a2, hcast⟩ := impure_cast_elide_sound errExpr hval hv hPv hvc
  obtain ⟨f1, hf1⟩ := hval.to_evalSteps hv
  obtain ⟨f2, hf2⟩ := hcast.to_evalSteps hv
  exact ⟨f1, f2, hf1, hf2⟩

structure WfVcEnvVal
    (allAdts : Adts) (canonDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone) (v : Expr) : Prop where
  is_val : isVal v = true
  store_free : rtStoreFree defPure v = true
  cone_refs : coneSimRefs allAdts.length canonDefs.length cone v = true
  val_closed : rename allAdts (fun j => j + 1) v = v
  ty_closed : ∀ dt dk dr, shiftAllExpr dt dk dr v = v

mutual
def noCodeRefs : Expr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => true
  | .gvar _ | .cases_ _ _ _ _ _ _ => false
  | .lam _ body | .methVal _ body | .tyLam body | .keyLam _ body | .rowLam _ body =>
    noCodeRefs body
  | .recLam _ bodies _ _ => noCodeRefsList bodies
  | .letrec _ bodies body => noCodeRefsList bodies && noCodeRefs body
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    noCodeRefs x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    noCodeRefsList es
  | .record _ fs | .rowLit _ fs => noCodeRefsFields fs
  | .recExtend base updates => noCodeRefs base && noCodeRefsFields updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b =>
    noCodeRefs a && noCodeRefs b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    noCodeRefs a && noCodeRefs b && noCodeRefs c
  | .tableLit _ _ _ rows => noCodeRefsRows rows
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    noCodeRefs tbl && noCodeRefsList args

def noCodeRefsList : List Expr → Bool
  | [] => true
  | x :: xs => noCodeRefs x && noCodeRefsList xs

def noCodeRefsFields : List (PString × Expr) → Bool
  | [] => true
  | (_, x) :: xs => noCodeRefs x && noCodeRefsFields xs

def noCodeRefsRows : List (List Expr) → Bool
  | [] => true
  | r :: rs => noCodeRefsList r && noCodeRefsRows rs
end

mutual
theorem noCodeRefs_implies_coneSimRefs (nA nD : Nat) (cone : ReachableCone) :
    ∀ (e : Expr), noCodeRefs e = true → coneSimRefs nA nD cone e = true
  | .bvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .gvar _, h | .cases_ _ _ _ _ _ _, h => by cases h
  | .lam _ b, h | .methVal _ b, h | .tyLam b, h | .keyLam _ b, h | .rowLam _ b, h =>
    noCodeRefs_implies_coneSimRefs nA nD cone b h
  | .recLam _ bodies _ _, h => noCodeRefsList_implies_coneSimRefsList nA nD cone bodies h
  | .letrec _ bodies body, h => by
    simp only [noCodeRefs, Bool.and_eq_true] at h
    simp [coneSimRefs, noCodeRefsList_implies_coneSimRefsList nA nD cone bodies h.1,
      noCodeRefs_implies_coneSimRefs nA nD cone body h.2]
  | .tyApp x _, h | .keyApp x _, h | .rowApp x _, h | .fold _ x, h | .unfold x, h
  | .tupleGet x _, h | .instFields x _, h | .getField x _, h | .getFieldDirect x _, h
  | .rowColCount x, h | .tableEmpty1 x _, h | .tableEmptyFromRow x, h
  | .tableLen x, h | .tableColCount x, h | .tableEmpty x, h
  | .allocRef _ x, h | .deref x, h | .rawArrayLen x, h
  | .isAdt _ x, h | .isVariant _ _ x, h | .sub x _, h | .raise x, h =>
    noCodeRefs_implies_coneSimRefs nA nD cone x h
  | .tuple _ es, h | .rawArrayLit _ es, h | .adtCtor _ _ _ _ es, h | .primApp _ es, h | .eqStep _ _ _ es, h =>
    noCodeRefsList_implies_coneSimRefsList nA nD cone es h
  | .record _ fs, h | .rowLit _ fs, h =>
    noCodeRefsFields_implies_coneSimRefsFields nA nD cone fs h
  | .recExtend base updates, h => by
    simp only [noCodeRefs, Bool.and_eq_true] at h
    simp [coneSimRefs, noCodeRefs_implies_coneSimRefs nA nD cone base h.1,
      noCodeRefsFields_implies_coneSimRefsFields nA nD cone updates h.2]
  | .rowLit1 a b, h | .rowGet a b, h | .rowHas a b, h | .rowColNameN a b, h
  | .tableColNameN a b, h | .tableRowN a b, h | .tableAddRow a b, h | .tableStack a b, h | .tableHConcat a b, h
  | .tableDrop a b, h | .setRef a b, h | .rawArrayOf _ a b, h | .rawArrayGet a b, h
  | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h | .tryCatch a b, h => by
    simp only [noCodeRefs, Bool.and_eq_true] at h
    simp [coneSimRefs, noCodeRefs_implies_coneSimRefs nA nD cone a h.1,
      noCodeRefs_implies_coneSimRefs nA nD cone b h.2]
  | .tableCell a b c, h | .tableCellIndex a b c, h | .tableReplaceCol a b c, h
  | .tableRename a b c, h | .rawArraySet a b c, h | .if_ a b c, h => by
    simp only [noCodeRefs, Bool.and_eq_true] at h
    simp [coneSimRefs, noCodeRefs_implies_coneSimRefs nA nD cone a h.1.1,
      noCodeRefs_implies_coneSimRefs nA nD cone b h.1.2,
      noCodeRefs_implies_coneSimRefs nA nD cone c h.2]
  | .tableLit _ _ _ rows, h => noCodeRefsRows_implies_coneSimRefsRows nA nD cone rows h
  | .tableRow tbl args, h | .tableSelect tbl args, h | .app tbl args, h => by
    simp only [noCodeRefs, Bool.and_eq_true] at h
    simp [coneSimRefs, noCodeRefs_implies_coneSimRefs nA nD cone tbl h.1,
      noCodeRefsList_implies_coneSimRefsList nA nD cone args h.2]

theorem noCodeRefsList_implies_coneSimRefsList (nA nD : Nat) (cone : ReachableCone) :
    ∀ (es : List Expr), noCodeRefsList es = true → coneSimRefsList nA nD cone es = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noCodeRefsList, Bool.and_eq_true] at h
    simp [coneSimRefsList, noCodeRefs_implies_coneSimRefs nA nD cone x h.1,
      noCodeRefsList_implies_coneSimRefsList nA nD cone xs h.2]

theorem noCodeRefsFields_implies_coneSimRefsFields (nA nD : Nat) (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)), noCodeRefsFields fs = true → coneSimRefsFields nA nD cone fs = true
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [noCodeRefsFields, Bool.and_eq_true] at h
    simp [coneSimRefsFields, noCodeRefs_implies_coneSimRefs nA nD cone x h.1,
      noCodeRefsFields_implies_coneSimRefsFields nA nD cone xs h.2]

theorem noCodeRefsRows_implies_coneSimRefsRows (nA nD : Nat) (cone : ReachableCone) :
    ∀ (rs : List (List Expr)), noCodeRefsRows rs = true → coneSimRefsRows nA nD cone rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [noCodeRefsRows, Bool.and_eq_true] at h
    simp [coneSimRefsRows, noCodeRefsList_implies_coneSimRefsList nA nD cone r h.1,
      noCodeRefsRows_implies_coneSimRefsRows nA nD cone rs h.2]
end

structure WfClosedPureVal (allAdts : Adts) (defPure : Nat → Bool) (v : Expr) : Prop where
  is_val : isVal v = true
  store_free : rtStoreFree defPure v = true
  no_code_refs : noCodeRefs v = true
  val_closed : rename allAdts (fun j => j + 1) v = v
  ty_closed : ∀ dt dk dr, shiftAllExpr dt dk dr v = v

theorem WfClosedPureVal.toWfVcEnvVal
    {allAdts : Adts} {defPure : Nat → Bool} {v : Expr}
    (h : WfClosedPureVal allAdts defPure v) (canonDefs : Defs) (cone : ReachableCone) :
    WfVcEnvVal allAdts canonDefs defPure cone v :=
  { is_val := h.is_val
    store_free := h.store_free
    cone_refs := noCodeRefs_implies_coneSimRefs allAdts.length canonDefs.length cone v h.no_code_refs
    val_closed := h.val_closed
    ty_closed := h.ty_closed }

theorem wfClosedPureVal_lit (allAdts : Adts) (defPure : Nat → Bool) (l : Lit) :
    WfClosedPureVal allAdts defPure (.lit l) :=
  { is_val := rfl
    store_free := rfl
    no_code_refs := rfl
    val_closed := rfl
    ty_closed := fun _ _ _ => rfl }

private theorem wfVcEnvVal_list_storeFree
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone} :
    ∀ {vs : List Expr},
      (∀ v ∈ vs, WfVcEnvVal allAdts canonDefs defPure cone v) →
      exprListStoreFreeParam true defPure vs = true
  | [], _ => rfl
  | v :: vs, h => by
    dsimp only [exprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨(h v List.mem_cons_self).store_free,
      wfVcEnvVal_list_storeFree (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

private theorem wfVcEnvVal_list_coneSimRefs
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone} :
    ∀ {vs : List Expr},
      (∀ v ∈ vs, WfVcEnvVal allAdts canonDefs defPure cone v) →
      coneSimRefsList allAdts.length canonDefs.length cone vs = true
  | [], _ => rfl
  | v :: vs, h => by
    dsimp only [coneSimRefsList]
    rw [Bool.and_eq_true]
    exact ⟨(h v List.mem_cons_self).cone_refs,
      wfVcEnvVal_list_coneSimRefs (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

private theorem wfVcEnvVal_cone_closed
    {allAdts : Adts} {canonDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts canonDefs cone)
    {vs : List Expr}
    (hWf : ∀ v ∈ vs, WfVcEnvVal allAdts canonDefs defPure cone v) :
    ∀ vc ∈ vs.map (remapConeExpr cone), rename (coneVcAdts cone) (fun j => j + 1) vc = vc := by
  intro vc hvc
  rcases List.mem_map.mp hvc with ⟨v, hvMem, rfl⟩
  have hw := hWf v hvMem
  rw [remapConeExpr_rename hCone (fun j => j + 1) v hw.cone_refs, hw.val_closed]

private theorem canonRelList_refl : ∀ (vs : List Expr), CanonRelList vs vs
  | [] => .nil
  | v :: vs => .cons (CanonRel.refl v) (canonRelList_refl vs)

private theorem ite_lift_prop {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases ‹Decidable c› with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

theorem buildGeneratedVcItem_eq
    (Δ : Adts) (allAdts : Array AdtDecl) (canonDefs : Array DefEntry) (defPure : Nat → Bool)
    (siteId tyVarCount : Nat) (rawEnv : List VcBinderEntry) (rawPathFacts : List VcPathFact)
    (baseTy : Ty) (canonVal canonCond : Expr) (rawPred : ValPredSpec) :
    let p := pruneDeadAnonBinders Δ (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure canonVal) canonVal canonCond rawPred
    let s := collectVcConeSeeds (exprStoreFreeGiven defPure canonVal) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
    ∃ vcHash leanModuleName leanVcSource,
      buildGeneratedVcItem Δ allAdts canonDefs defPure siteId tyVarCount rawEnv rawPathFacts baseTy canonVal canonCond rawPred =
      { siteId := siteId
        vcHash := vcHash
        leanModuleName := leanModuleName
        leanVcSource := leanVcSource
        isPredicateStoreFree := exprStoreFreeGiven defPure canonCond
        isValStoreFree := exprStoreFreeGiven defPure canonVal
        tyVarCount := tyVarCount
        baseTy := baseTy
        actualPred := p.2.2.2.2
        cone := collectReachableCone allAdts canonDefs s.1 s.2.1 s.2.2.1 s.2.2.2
        binders := p.1
        pathFacts := p.2.1
        valExpr := p.2.2.1
        condOnBvar0Expr := p.2.2.2.1 } := by
  intro p s
  let P (v : GeneratedVcItem) : Prop :=
    ∃ vcHash leanModuleName leanVcSource,
      v = { siteId := siteId
            vcHash := vcHash
            leanModuleName := leanModuleName
            leanVcSource := leanVcSource
            isPredicateStoreFree := exprStoreFreeGiven defPure canonCond
            isValStoreFree := exprStoreFreeGiven defPure canonVal
            tyVarCount := tyVarCount
            baseTy := baseTy
            actualPred := p.2.2.2.2
            cone := collectReachableCone allAdts canonDefs s.1 s.2.1 s.2.2.1 s.2.2.2
            binders := p.1
            pathFacts := p.2.1
            valExpr := p.2.2.1
            condOnBvar0Expr := p.2.2.2.1 }
  change P (buildGeneratedVcItem Δ allAdts canonDefs defPure siteId tyVarCount rawEnv rawPathFacts baseTy canonVal canonCond rawPred)
  unfold buildGeneratedVcItem Id.run
  refine ite_lift_prop ?_ ?_ <;>
    refine ite_lift_prop ?_ ?_ <;>
    refine ite_lift_prop ?_ ?_
  all_goals first
    | exact ⟨_, _, _, rfl⟩
    | (refine ite_lift_prop ?_ ?_ <;> exact ⟨_, _, _, rfl⟩)

theorem vcGen_denote_implies_evalPureTrue_canon
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {canonDefs : Defs} {canonDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty} {canonValExpr canonCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hCanonDefs : canonDefs = canonDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts canonDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
          rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts) :
    EvalPureTrue allAdts canonDefs (fullOpenExpr allAdts τs rawVs (.let_ baseTy canonValExpr canonCondExpr)) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
    rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  let p := pruneDeadAnonBinders allAdts (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
    (exprStoreFreeGiven defPure canonValExpr) canonValExpr canonCondExpr rawActualPred
  let s := collectVcConeSeeds (exprStoreFreeGiven defPure canonValExpr) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr canonDefsArr defPure
    siteId tyVarCount rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  have hCondPure0 : exprStoreFreeGiven defPure canonCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h; exact h
  have hValPure0 : exprStoreFreeGiven defPure canonValExpr = true := by
    have h := hValPure; rw [hVcEq] at h; exact h
  have hConeEq : vc.cone = collectReachableCone allAdtsArr canonDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hValExprEq : vc.valExpr = p.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hBaseTyEq : vc.baseTy = baseTy := by dsimp only [vc]; rw [hVcEq]
  have hTyVarEq : vc.tyVarCount = tyVarCount := by dsimp only [vc]; rw [hVcEq]
  obtain ⟨hFiltBinders, hFiltRhsSf, _⟩ :=
    filterEnvPureRhs_sound allAdts canonDefs defPure τs rawEnv rawVs hBinders
  obtain ⟨hFiltFacts, hFiltIfSf, hFiltCasesSf⟩ :=
    filterPurePathFacts_sound allAdts canonDefs defPure τs rawVs rawPathFacts hPathFacts
  have hVsFiltLen : rawVs.length = (filterEnvPureRhs defPure rawEnv).length := by
    rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, hSubMem, hPruneBinders, hPruneFacts,
      hPruneRhsSf, hPruneIfSf, hPruneCasesSf, hPruneValSf, hPruneCondSf, hPruneLetEq, _, _⟩ :=
    pruneDeadAnonBinders_sound allAdts canonDefs defPure τs
      (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure canonValExpr) baseTy canonValExpr canonCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  have hSubWf : ∀ v ∈ subVs, WfVcEnvVal allAdts canonDefs defPure vc.cone v :=
    fun v hv => hVsWf v (hSubMem v hv)
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr canonDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hCanonDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2, coneSimRefs allAdts.length canonDefs.length vc.cone e = true :=
    fun e he => coneExprRefsIn_implies_coneSimRefs allAdts.length canonDefs.length vc.cone e (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, hValSeed, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem (exprStoreFreeGiven defPure canonValExpr) baseTy
      p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hSubSf : exprListStoreFreeParam true defPure subVs = true := wfVcEnvVal_list_storeFree hSubWf
  have hSubRefs : coneSimRefsList allAdts.length canonDefs.length vc.cone subVs = true :=
    wfVcEnvVal_list_coneSimRefs hSubWf
  have hConeBinders := fullBinders_to_coneBinders hCone0 hDefsPure τs p.1 hSubSf hSubRefs
    (fun v hv => ⟨(hSubWf v hv).store_free, (hSubWf v hv).cone_refs⟩)
    (fun ent hm hnp rhs hrhs => ⟨hPruneRhsSf hFiltRhsSf ent hm hnp rhs hrhs,
      hSeedSim rhs (hRhsSeed ent hm hnp rhs hrhs)⟩)
    hPruneBinders
  have hConeFacts := fullPathFacts_to_conePathFacts hCone0 hDefsPure τs hSubSf hSubRefs
    (fun pol c hm => ⟨hPruneIfSf hFiltIfSf pol c hm, hSeedSim c (hIfSeed pol c hm)⟩)
    (fun sc aid vi ts fIdxs hm => ⟨hPruneCasesSf hFiltCasesSf sc aid vi ts fIdxs hm,
      hSeedSim sc (hCasesSeed sc aid vi ts fIdxs hm)⟩)
    hPruneFacts
  let τsCone := τs.map (remapConeTy vc.cone)
  let vsCone := subVs.map (remapConeExpr vc.cone)
  have hDenoteAt := GeneratedVcItem.Denote_implies_DenoteAt (vc := vc) (τs := τsCone) (vs := vsCone)
    hDenote
    (by dsimp only [τsCone]; rw [List.length_map, hTyVarEq]; exact hτsLen)
    (by dsimp only [vsCone]; rw [List.length_map, hBindersEq]; exact hSubLen)
  unfold GeneratedVcItem.DenoteAt at hDenoteAt
  dsimp only at hDenoteAt
  rw [hBindersEq] at hDenoteAt
  rw [hPathFactsEq] at hDenoteAt
  have hValPureVc : vc.isValStoreFree = true := hValPure
  rw [hValPureVc] at hDenoteAt
  simp only [↓reduceIte] at hDenoteAt
  have hGoalCone := hDenoteAt hConeBinders hConeFacts
  rw [hBaseTyEq, hValExprEq, hCondExprEq] at hGoalCone
  rw [vcPureGoalExpr_eq_vcOpenExpr (coneVcAdts vc.cone) vc.cone τsCone
    (wfVcEnvVal_cone_closed hCone0 hSubWf) baseTy p.2.2.1 p.2.2.2.1] at hGoalCone
  have hLetRef : coneSimRefs allAdts.length canonDefs.length vc.cone (.let_ baseTy p.2.2.1 p.2.2.2.1) = true := by
    dsimp only [coneSimRefs]
    rw [Bool.and_eq_true]
    exact ⟨hSeedSim p.2.2.1 (hValSeed hValPure0), hSeedSim p.2.2.2.1 hCondSeed⟩
  have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone0 τs hSubRefs hLetRef
  have hLetSf : rtStoreFree defPure (.let_ baseTy p.2.2.1 p.2.2.2.1) = true := by
    unfold rtStoreFree
    dsimp only [exprStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨hPruneValSf hValPure0 (exprStoreFreeGiven_implies_param true defPure hValPure0),
      hPruneCondSf (exprStoreFreeGiven_implies_param true defPure hCondPure0)⟩
  have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hSubSf hLetSf
  dsimp only [τsCone, vsCone] at hGoalCone
  rw [hOpenEq] at hGoalCone
  have hGoalFullPruned : EvalPureTrue allAdts canonDefs
      (fullOpenExpr allAdts τs subVs (.let_ baseTy p.2.2.1 p.2.2.2.1)) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hGoalCone
  rw [hPruneLetEq hValPure0] at hGoalFullPruned
  exact hGoalFullPruned

theorem vcGen_denote_implies_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {canonDefs origDefs : Defs} {canonDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {canonValExpr origValExpr canonCondExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hCanonDefs : canonDefs = canonDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hValRel : CanonRel canonValExpr origValExpr)
    (hCondRel : CanonRel canonCondExpr origCondExpr)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts canonDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
          rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts) :
    EvalPureTrue allAdts origDefs
      (.let_ (substTyList τs baseTy)
        (substList allAdts rawVs (substTyListExpr τs origValExpr))
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))) := by
  have hCanonEval := vcGen_denote_implies_evalPureTrue_canon
    hAdts hCanonDefs hDefsPure hPredPure hValPure hDenote hτsLen hVsLen hVsWf hBinders hPathFacts
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr canonDefsArr defPure
    siteId tyVarCount rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  have hCondPure0 : exprStoreFreeGiven defPure canonCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h; exact h
  have hValPure0 : exprStoreFreeGiven defPure canonValExpr = true := by
    have h := hValPure; rw [hVcEq] at h; exact h
  have hLetCanonSf : rtStoreFree defPure (.let_ baseTy canonValExpr canonCondExpr) = true := by
    unfold rtStoreFree
    dsimp only [exprStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨exprStoreFreeGiven_implies_param true defPure hValPure0,
      exprStoreFreeGiven_implies_param true defPure hCondPure0⟩
  have hOpenCanonSf : rtStoreFree defPure
      (fullOpenExpr allAdts τs rawVs (.let_ baseTy canonValExpr canonCondExpr)) = true :=
    fullOpenExpr_rtStoreFree allAdts τs (wfVcEnvVal_list_storeFree hVsWf) hLetCanonSf
  rw [fullOpenExpr_eq_substTyListExpr allAdts hτsClosed] at hCanonEval hOpenCanonSf
  have hRelOpen : CanonRel
      (substList allAdts rawVs (substTyListExpr τs (.let_ baseTy canonValExpr canonCondExpr)))
      (substList allAdts rawVs (substTyListExpr τs (.let_ baseTy origValExpr origCondExpr))) :=
    ((CanonRel.c_let baseTy hValRel hCondRel).substTyListExpr τs).substList allAdts (canonRelList_refl rawVs)
  exact canonRel_evalPureTrue_lift hDefsPure hDefsRel hOpenCanonSf hRelOpen hCanonEval

theorem vcGen_denote_cast_elide_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {canonDefs origDefs : Defs} {canonDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {canonValExpr origValExpr canonCondExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (origErrExpr : Expr)
    (a0 : Nat)
    (hAdts : allAdts = allAdtsArr.toList)
    (hCanonDefs : canonDefs = canonDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hValRel : CanonRel canonValExpr origValExpr)
    (hCondRel : CanonRel canonCondExpr origCondExpr)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts canonDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
          rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store,
        evalSteps fuelElided allAdts origDefs σ a0
          (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ v) ∧
      (∀ σ : Store,
        evalSteps fuelCast allAdts origDefs σ a0
          (substList allAdts rawVs
            (substTyListExpr τs (.let_ baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ v) := by
  have hEval := vcGen_denote_implies_evalPureTrue
    hAdts hCanonDefs hDefsPure hDefsRel hValRel hCondRel
    hPredPure hValPure hDenote hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
  exact cast_elide_evalSteps_sound
    (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origErrExpr))
    hEval a0

theorem vcGen_denote_implies_cond_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {canonDefs origDefs : Defs} {canonDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {canonValExpr canonCondExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr} {w : Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hCanonDefs : canonDefs = canonDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hCondRel : CanonRel canonCondExpr origCondExpr)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isValStoreFree = false)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts canonDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
          rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts)
    (hwWf : WfVcEnvVal allAdts canonDefs defPure
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone w)
    (hwPred : FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred w) :
    EvalPureTrue allAdts origDefs
      (substList allAdts [w]
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
    rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  let p := pruneDeadAnonBinders allAdts (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
    (exprStoreFreeGiven defPure canonValExpr) canonValExpr canonCondExpr rawActualPred
  let s := collectVcConeSeeds (exprStoreFreeGiven defPure canonValExpr) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr canonDefsArr defPure
    siteId tyVarCount rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  have hCondPure0 : exprStoreFreeGiven defPure canonCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h; exact h
  have hValFalse0 : exprStoreFreeGiven defPure canonValExpr = false := by
    have h := hValImpure; rw [hVcEq] at h; exact h
  have hConeEq : vc.cone = collectReachableCone allAdtsArr canonDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hActualPredEq : vc.actualPred = p.2.2.2.2 := by dsimp only [vc]; rw [hVcEq]
  have hTyVarEq : vc.tyVarCount = tyVarCount := by dsimp only [vc]; rw [hVcEq]
  obtain ⟨hFiltBinders, hFiltRhsSf, hFiltPredTransfer⟩ :=
    filterEnvPureRhs_sound allAdts canonDefs defPure τs rawEnv rawVs hBinders
  obtain ⟨hFiltFacts, hFiltIfSf, hFiltCasesSf⟩ :=
    filterPurePathFacts_sound allAdts canonDefs defPure τs rawVs rawPathFacts hPathFacts
  have hVsFiltLen : rawVs.length = (filterEnvPureRhs defPure rawEnv).length := by
    rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, hSubMem, hPruneBinders, hPruneFacts,
      hPruneRhsSf, hPruneIfSf, hPruneCasesSf, _, hPruneCondSf, _, hPrunePredTransfer, hPruneConsEq⟩ :=
    pruneDeadAnonBinders_sound allAdts canonDefs defPure τs
      (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure canonValExpr) baseTy canonValExpr canonCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  have hSubWf : ∀ v ∈ subVs, WfVcEnvVal allAdts canonDefs defPure vc.cone v :=
    fun v hv => hVsWf v (hSubMem v hv)
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr canonDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hCanonDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2, coneSimRefs allAdts.length canonDefs.length vc.cone e = true :=
    fun e he => coneExprRefsIn_implies_coneSimRefs allAdts.length canonDefs.length vc.cone e (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, _, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem (exprStoreFreeGiven defPure canonValExpr) baseTy
      p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hSubSf : exprListStoreFreeParam true defPure subVs = true := wfVcEnvVal_list_storeFree hSubWf
  have hSubRefs : coneSimRefsList allAdts.length canonDefs.length vc.cone subVs = true :=
    wfVcEnvVal_list_coneSimRefs hSubWf
  have hConeBinders := fullBinders_to_coneBinders hCone0 hDefsPure τs p.1 hSubSf hSubRefs
    (fun v hv => ⟨(hSubWf v hv).store_free, (hSubWf v hv).cone_refs⟩)
    (fun ent hm hnp rhs hrhs => ⟨hPruneRhsSf hFiltRhsSf ent hm hnp rhs hrhs,
      hSeedSim rhs (hRhsSeed ent hm hnp rhs hrhs)⟩)
    hPruneBinders
  have hConeFacts := fullPathFacts_to_conePathFacts hCone0 hDefsPure τs hSubSf hSubRefs
    (fun pol c hm => ⟨hPruneIfSf hFiltIfSf pol c hm, hSeedSim c (hIfSeed pol c hm)⟩)
    (fun sc aid vi ts fIdxs hm => ⟨hPruneCasesSf hFiltCasesSf sc aid vi ts fIdxs hm,
      hSeedSim sc (hCasesSeed sc aid vi ts fIdxs hm)⟩)
    hPruneFacts
  let τsCone := τs.map (remapConeTy vc.cone)
  let vsCone := subVs.map (remapConeExpr vc.cone)
  have hDenoteAt := GeneratedVcItem.Denote_implies_DenoteAt (vc := vc) (τs := τsCone) (vs := vsCone)
    hDenote
    (by dsimp only [τsCone]; rw [List.length_map, hTyVarEq]; exact hτsLen)
    (by dsimp only [vsCone]; rw [List.length_map, hBindersEq]; exact hSubLen)
  unfold GeneratedVcItem.DenoteAt at hDenoteAt
  dsimp only at hDenoteAt
  rw [hBindersEq] at hDenoteAt
  rw [hPathFactsEq] at hDenoteAt
  have hValFalseVc : vc.isValStoreFree = false := hValImpure
  rw [hValFalseVc] at hDenoteAt
  simp only [Bool.false_eq_true, ↓reduceIte] at hDenoteAt
  have hForallTarget := hDenoteAt hConeBinders hConeFacts
  rw [hActualPredEq, hCondExprEq] at hForallTarget
  have hPruneW : FullValPredHolds allAdts canonDefs τs p.1 subVs p.2.2.2.2 w :=
    hPrunePredTransfer hValFalse0 w (hFiltPredTransfer rawActualPred w hwPred)
  have hConeW := fullValPred_to_coneValPred hCone0 hDefsPure τs p.1 hSubSf hSubRefs
    p.2.2.2.2 hwWf.store_free hwWf.cone_refs hPruneW
  have hCondCone := hForallTarget (remapConeExpr vc.cone w) hConeW
  have hwSubRefs : coneSimRefsList allAdts.length canonDefs.length vc.cone (w :: subVs) = true := by
    dsimp only [coneSimRefsList]
    rw [Bool.and_eq_true]
    exact ⟨hwWf.cone_refs, hSubRefs⟩
  have hwSubSf : exprListStoreFreeParam true defPure (w :: subVs) = true := by
    dsimp only [exprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨hwWf.store_free, hSubSf⟩
  have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone0 τs hwSubRefs (hSeedSim p.2.2.2.1 hCondSeed)
  have hCondPureParam : rtStoreFree defPure canonCondExpr = true :=
    exprStoreFreeGiven_implies_param true defPure hCondPure0
  have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hwSubSf (hPruneCondSf hCondPureParam)
  have hConsMap : remapConeExpr vc.cone w :: vsCone = (w :: subVs).map (remapConeExpr vc.cone) := rfl
  rw [hConsMap] at hCondCone
  dsimp only [τsCone] at hCondCone
  rw [hOpenEq] at hCondCone
  have hCondFullPruned : EvalPureTrue allAdts canonDefs (fullOpenExpr allAdts τs (w :: subVs) p.2.2.2.1) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hCondCone
  rw [hPruneConsEq w] at hCondFullPruned
  have hwRawSf : exprListStoreFreeParam true defPure (w :: rawVs) = true := by
    dsimp only [exprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨hwWf.store_free, wfVcEnvVal_list_storeFree hVsWf⟩
  have hOpenCanonSf : rtStoreFree defPure (fullOpenExpr allAdts τs (w :: rawVs) canonCondExpr) = true :=
    fullOpenExpr_rtStoreFree allAdts τs hwRawSf hCondPureParam
  rw [fullOpenExpr_eq_substTyListExpr allAdts hτsClosed] at hCondFullPruned hOpenCanonSf
  have hRelCond : CanonRel
      (substList allAdts (w :: rawVs) (substTyListExpr τs canonCondExpr))
      (substList allAdts (w :: rawVs) (substTyListExpr τs origCondExpr)) :=
    (hCondRel.substTyListExpr τs).substList allAdts (canonRelList_refl (w :: rawVs))
  have hCondOrig := canonRel_evalPureTrue_lift hDefsPure hDefsRel hOpenCanonSf hRelCond hCondFullPruned
  rw [← substList_singleton_liftN_substEnv allAdts hwWf.ty_closed
    (fun u hu => (hVsWf u hu).ty_closed) (substTyListExpr τs origCondExpr)] at hCondOrig
  exact hCondOrig

theorem vcGen_denote_impure_cast_elide_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {canonDefs origDefs : Defs} {canonDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {canonValExpr origValExpr canonCondExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (origErrExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hCanonDefs : canonDefs = canonDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hCondRel : CanonRel canonCondExpr origCondExpr)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).isValStoreFree = false)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ u ∈ rawVs,
      WfVcEnvVal allAdts canonDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
          rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone u)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts)
    (hValEval : StepFnStar allAdts origDefs σ a0
      (substList allAdts rawVs (substTyListExpr τs origValExpr)) σ' a1 v)
    (hvWf : WfVcEnvVal allAdts canonDefs defPure
      (buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
        rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred).cone v)
    (hvPred : FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred v) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided allAdts origDefs σ a0
        (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ' v ∧
      evalSteps fuelCast allAdts origDefs σ a0
        (substList allAdts rawVs
          (substTyListExpr τs (.let_ baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ' v := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr canonDefsArr defPure siteId tyVarCount
    rawEnv rawPathFacts baseTy canonValExpr canonCondExpr rawActualPred
  let P : Expr → Prop := fun w =>
    WfVcEnvVal allAdts canonDefs defPure vc.cone w ∧
    FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred w
  exact impure_cast_elide_evalSteps_sound
    (P := P)
    (ty := substTyList τs baseTy)
    (val := substList allAdts rawVs (substTyListExpr τs origValExpr))
    (cond := subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))
    (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origErrExpr))
    hValEval
    hvWf.is_val
    ⟨hvWf, hvPred⟩
    (fun _ ⟨hwWf, hwPred⟩ => vcGen_denote_implies_cond_evalPureTrue
      hAdts hCanonDefs hDefsPure hDefsRel hCondRel hPredPure hValImpure hDenote
      hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts hwWf hwPred)

theorem vcGen_module_cast_elide_sound
    {allAdts : Adts} {origDefs : Defs}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {valCastPaths condCastPaths : List AstPath}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {canonDefs : Defs}
    {τs : List Ty} {rawVs : List Expr}
    (origErrExpr : Expr)
    (a0 : Nat)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
        (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
          siteId tyVarCount rawEnv rawPathFacts baseTy
          (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
          (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
          rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store,
        evalSteps fuelElided allAdts origDefs σ a0
          (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ v) ∧
      (∀ σ : Store,
        evalSteps fuelCast allAdts origDefs σ a0
          (substList allAdts rawVs
            (substTyListExpr τs (.let_ baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ v) :=
  vcGen_denote_cast_elide_sound origErrExpr a0
    (by simp)
    (by simp)
    (storeFreeDefPred_sound canonDefs)
    hDefsRel
    (canonicalizeSubExprWithCastPaths_canonRel valCastPaths origValExpr)
    (canonicalizeSubExprWithCastPaths_canonRel condCastPaths origCondExpr)
    hPredPure hValPure hDenote hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts

theorem vcGen_module_impure_cast_elide_sound
    {allAdts : Adts} {origDefs : Defs}
    {siteId tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {valCastPaths condCastPaths : List AstPath}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {canonDefs : Defs}
    {τs : List Ty} {rawVs : List Expr}
    (origErrExpr : Expr)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).isValStoreFree = false)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ u ∈ rawVs,
      WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
        (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
          siteId tyVarCount rawEnv rawPathFacts baseTy
          (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
          (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
          rawActualPred).cone u)
    (hBinders : FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts)
    (hValEval : StepFnStar allAdts origDefs σ a0
      (substList allAdts rawVs (substTyListExpr τs origValExpr)) σ' a1 v)
    (hvWf : WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
      (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId tyVarCount rawEnv rawPathFacts baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred).cone v)
    (hvPred : FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred v) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided allAdts origDefs σ a0
        (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ' v ∧
      evalSteps fuelCast allAdts origDefs σ a0
        (substList allAdts rawVs
          (substTyListExpr τs (.let_ baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ' v :=
  vcGen_denote_impure_cast_elide_sound origErrExpr
    (by simp)
    (by simp)
    (storeFreeDefPred_sound canonDefs)
    hDefsRel
    (canonicalizeSubExprWithCastPaths_canonRel condCastPaths origCondExpr)
    hPredPure hValImpure hDenote hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
    hValEval hvWf hvPred

def directChildren : Expr → List Expr
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => []
  | .lam _ body => [body]
  | .methVal _ fnBody => [fnBody]
  | .tyLam body => [body]
  | .let_ _ val body => [val, body]
  | .if_ c t eb => [c, t, eb]
  | .cases_ _ _ _ scrut branches elseBr =>
    scrut :: (branches.map Prod.snd ++ match elseBr with | some eb => [eb] | none => [])
  | .letrec _ bodies body => body :: bodies
  | .recLam _ bodies _ _ => bodies
  | .tyApp x _ | .keyLam _ x | .keyApp x _ | .rowLam _ x | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x => [x]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b => [a, b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .rawArraySet a b c =>
    [a, b, c]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es => es
  | .record _ fs | .rowLit _ fs => fs.map Prod.snd
  | .recExtend base updates => base :: updates.map Prod.snd
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => tbl :: args
  | .tableLit _ _ _ rows => rows.foldr (· ++ ·) []

inductive IsSubExprOf (target : Expr) : Expr → Prop where
  | refl : IsSubExprOf target target
  | step {child parent : Expr} :
      child ∈ directChildren parent →
      IsSubExprOf target child →
      IsSubExprOf target parent

def InLeafModule (u : ModuleUnit) (target : Expr) : Prop :=
  (∃ fds, TopDecl.funGroup fds ∈ u.decls ∧ ∃ fd ∈ fds, IsSubExprOf target fd.body) ∨
  (∃ ty init, TopDecl.valDecl ty init ∈ u.decls ∧ IsSubExprOf target init) ∨
  (∃ mainExpr mainTy, u.main = some (mainExpr, mainTy) ∧ IsSubExprOf target mainExpr)

private theorem asCastLetExpr?_eq_some {e : Expr} {t : Ty} {v c err : Expr}
    (h : asCastLetExpr? e = some (t, v, c, err)) :
    e = .let_ t v (.if_ c (.bvar 0) err) := by
  cases e <;> try cases h
  case let_ bt ve body =>
    cases body <;> try cases h
    case if_ ce tb eb =>
      cases tb <;> try cases h
      case bvar idx =>
        cases idx <;> cases h
        rfl

private theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (xs : List α) (init : β),
      P init →
      (∀ st x, x ∈ xs → P st → P (f st x)) →
      P (xs.foldl f init)
  | [], _, hinit, _ => hinit
  | x :: xs, init, hinit, hstep =>
    foldl_inv P f xs (f init x)
      (hstep init x (.head _) hinit)
      (fun st y hy hst => hstep st y (.tail _ hy) hst)

private theorem ite_inv {α : Type} (P : α → Prop) (c : Bool) {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases c
  · exact hb
  · exact ha

private theorem ite_vcs_eq
    (c : Bool) (v : List GeneratedVcItem)
    (u1 u2 : ModuleUnit) (s1 s2 : List Nat) (p1 p2 : List AstPath) :
    (if c then ({ vcs := v, elidedUnit := u1, elidedSiteIds := s1, elidedCastPaths := p1 } : VcGenOutput)
     else { vcs := v, elidedUnit := u2, elidedSiteIds := s2, elidedCastPaths := p2 }).vcs = v := by
  cases c <;> rfl

private theorem mem_of_mem_zip_right {α β : Type} :
    ∀ {as : List α} {bs : List β} {a : α} {b : β},
      (a, b) ∈ as.zip bs → b ∈ bs
  | [], _, _, _, h => by simp [List.zip_nil_left] at h
  | _ :: _, [], _, _, h => by simp [List.zip_nil_right] at h
  | _ :: _, _ :: _, _, _, h => by
    dsimp only [List.zip, List.zipWith] at h
    rcases List.mem_cons.mp h with heq | htl
    · cases heq; exact .head _
    · exact .tail _ (mem_of_mem_zip_right htl)

private theorem mem_of_mem_enumList {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : (i, x) ∈ enumList xs) : x ∈ xs :=
  mem_of_mem_zip_right h

private theorem mem_foldr_append {α : Type} :
    ∀ {xss : List (List α)} {xs : List α} {x : α},
      xs ∈ xss → x ∈ xs → x ∈ xss.foldr (· ++ ·) []
  | _ :: _, _, _, .head _, hx => List.mem_append_left _ hx
  | _ :: _, _, _, .tail _ hxs, hx => List.mem_append_right _ (mem_foldr_append hxs hx)

private def VcItemOriginIn
    (Δ : Adts) (allAdts : Array AdtDecl) (canonDefs : Array DefEntry) (defPure : Nat → Bool)
    (inRoot : Expr → Prop) (vc : GeneratedVcItem) : Prop :=
  ∃ (siteId tyDepth : Nat)
    (rawEnv : List VcBinderEntry)
    (rawPathFacts : List VcPathFact)
    (baseTy : Ty)
    (valCastPaths condCastPaths : List AstPath)
    (origValExpr origCondExpr origErrExpr : Expr)
    (rawActualPred : ValPredSpec),
    inRoot (.let_ baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)) ∧
    vc = buildGeneratedVcItem Δ allAdts canonDefs defPure
      siteId tyDepth rawEnv rawPathFacts baseTy
      (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
      (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
      rawActualPred

private def VcListOriginIn
    (Δ : Adts) (allAdts : Array AdtDecl) (canonDefs : Array DefEntry) (defPure : Nat → Bool)
    (inRoot : Expr → Prop) (items : List (GeneratedVcItem × AstPath)) : Prop :=
  ∀ item ∈ items, VcItemOriginIn Δ allAdts canonDefs defPure inRoot item.1

private theorem collectVcsInExprFuel_origin
    (Δ : Adts) (allAdts : Array AdtDecl) (canonDefs : Array DefEntry) (defPure : Nat → Bool)
    (inRoot : Expr → Prop) :
    ∀ (fuel : Nat)
      (subHints : List PathHint)
      (subCastPaths : List AstPath)
      (tyDepth : Nat)
      (env : List VcBinderEntry)
      (pathFacts : List VcPathFact)
      (e : Expr)
      (acc : List (GeneratedVcItem × AstPath))
      (curAbsPath : AstPath),
      (∀ t, IsSubExprOf t e → inRoot t) →
      VcListOriginIn Δ allAdts canonDefs defPure inRoot acc →
      VcListOriginIn Δ allAdts canonDefs defPure inRoot
        (collectVcsInExprFuel fuel Δ allAdts canonDefs defPure
          subHints subCastPaths tyDepth env pathFacts e acc curAbsPath)
  | 0, _, _, _, _, _, _, _, _, _, hacc => hacc
  | fuel + 1, subHints, subCastPaths, tyDepth, env, pathFacts, e, acc, curAbsPath, hin, hacc => by
    let P := VcListOriginIn Δ allAdts canonDefs defPure inRoot
    unfold collectVcsInExprFuel
    refine ite_inv P (!hasAnyCastHint subHints) hacc ?_
    dsimp only
    have hChild :
        ∀ (sh : List PathHint) (scp : List AstPath) (tD : Nat)
          (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr)
          (st : List (GeneratedVcItem × AstPath)) (cap : AstPath),
          ce ∈ directChildren e →
          P st →
          P (collectVcsInExprFuel fuel Δ allAdts canonDefs defPure sh scp tD ev pfs ce st cap) :=
      fun sh scp tD ev pfs ce st cap hce hst =>
        collectVcsInExprFuel_origin Δ allAdts canonDefs defPure inRoot fuel sh scp tD ev pfs ce st cap
          (fun t ht => hin t (.step hce ht)) hst
    have hGo0 :
        ∀ (ce : Expr),
          ce ∈ directChildren e →
          P (collectVcsInExprFuel fuel Δ allAdts canonDefs defPure
              (stepHints 0 subHints) (stepAstPaths 0 subCastPaths)
              tyDepth env pathFacts ce acc (curAbsPath ++ [0])) :=
      fun ce hce => hChild _ _ _ _ _ ce acc _ hce hacc
    by_cases hBoth : (∃ sp, findHereCastHint? subHints = some sp) ∧ (∃ quad, asCastLetExpr? e = some quad)
    · rcases hBoth with ⟨⟨⟨siteId, actualPred⟩, hCast⟩, ⟨⟨baseTy, valExpr, condExpr, errExpr⟩, hAs⟩⟩
      rw [hCast, hAs]
      have heEq := asCastLetExpr?_eq_some hAs
      have hValMem : valExpr ∈ directChildren e := by
        rw [heEq]; exact .head _
      refine hChild _ _ _ _ _ valExpr _ _ hValMem ?_
      intro item hitem
      rcases List.mem_cons.mp hitem with rfl | htl
      · exact ⟨siteId, tyDepth, env, pathFacts, baseTy,
          stepAstPaths 0 subCastPaths,
          stepAstPaths 0 (stepAstPaths 1 subCastPaths),
          valExpr, condExpr, errExpr, actualPred,
          by rw [← heEq]; exact hin e .refl, rfl⟩
      · exact hacc item htl
    · have hNone :
          findHereCastHint? subHints = none ∨
          ∃ sid ap, findHereCastHint? subHints = some (sid, ap) ∧ asCastLetExpr? e = none := by
        cases hc : findHereCastHint? subHints with
        | none => exact Or.inl rfl
        | some sp =>
          rcases sp with ⟨sid, ap⟩
          cases ha : asCastLetExpr? e with
          | none => exact Or.inr ⟨sid, ap, rfl, rfl⟩
          | some quad => exact False.elim (hBoth ⟨⟨(sid, ap), hc⟩, ⟨quad, ha⟩⟩)
      clear hBoth
      (rcases hNone with h1 | ⟨_, _, h1, h2⟩) <;> (rw [h1]; try rw [h2]) <;>
      · cases e
        case bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
          exact hacc
        case lam ps body =>
          exact ite_inv P _ hacc (hChild _ _ _ _ _ body acc _ (.head _) hacc)
        case methVal selfTy fnBody =>
          exact ite_inv P _ hacc (hChild _ _ _ _ _ fnBody acc _ (.head _) hacc)
        case tyLam body =>
          exact ite_inv P _ hacc (hChild _ _ _ _ _ body acc _ (.head _) hacc)
        case let_ ty val body =>
          exact ite_inv P _ (hGo0 val (.head _))
            (hChild _ _ _ _ _ body _ _ (.tail _ (.head _)) (hGo0 val (.head _)))
        case if_ c t eb =>
          exact hChild _ _ _ _ _ eb _ _ (.tail _ (.tail _ (.head _)))
            (hChild _ _ _ _ _ t _ _ (.tail _ (.head _)) (hGo0 c (.head _)))
        case cases_ adtId tyArgs retTy scrut branches elseBr =>
          cases elseBr with
          | none =>
            exact foldl_inv P _ (enumList branches) _ (hGo0 scrut (.head _)) (fun st p hp hst =>
              ite_inv P _ hst (hChild _ _ _ _ _ p.2.2 st _
                (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (mem_of_mem_enumList hp)))) hst))
          | some eb =>
            exact hChild _ _ _ _ _ eb _ _ (.tail _ (List.mem_append_right _ (.head _)))
              (foldl_inv P _ (enumList branches) _ (hGo0 scrut (.head _)) (fun st p hp hst =>
                ite_inv P _ hst (hChild _ _ _ _ _ p.2.2 st _
                  (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (mem_of_mem_enumList hp)))) hst)))
        case letrec sigs bodies body =>
          refine ite_inv P _ ?_ (hChild _ _ _ _ _ body _ _ (.head _) ?_) <;>
            exact foldl_inv P _ (enumList bodies) _ hacc (fun st p hp hst =>
              ite_inv P _ hst (hChild _ _ _ _ _ p.2 st _ (.tail _ (mem_of_mem_enumList hp)) hst))
        case recLam sigs bodies idx pArgs =>
          exact foldl_inv P _ (enumList bodies) _ hacc (fun st p hp hst =>
            ite_inv P _ hst (hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst))
        case record alloc fs =>
          exact foldl_inv P _ (enumList fs) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2.2 st _ (List.mem_map_of_mem (f := Prod.snd) (mem_of_mem_enumList hp)) hst)
        case rowLit alloc fs =>
          exact foldl_inv P _ (enumList fs) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2.2 st _ (List.mem_map_of_mem (f := Prod.snd) (mem_of_mem_enumList hp)) hst)
        case recExtend base updates =>
          exact foldl_inv P _ (enumList updates) _ (hGo0 base (.head _)) (fun st p hp hst =>
            hChild _ _ _ _ _ p.2.2 st _ (.tail _ (List.mem_map_of_mem (f := Prod.snd) (mem_of_mem_enumList hp))) hst)
        case tableRow tbl args =>
          exact foldl_inv P _ (enumList args) _ (hGo0 tbl (.head _)) (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (.tail _ (mem_of_mem_enumList hp)) hst)
        case tableSelect tbl args =>
          exact foldl_inv P _ (enumList args) _ (hGo0 tbl (.head _)) (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (.tail _ (mem_of_mem_enumList hp)) hst)
        case app tbl args =>
          exact foldl_inv P _ (enumList args) _ (hGo0 tbl (.head _)) (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (.tail _ (mem_of_mem_enumList hp)) hst)
        case tableLit alloc cols tys rows =>
          exact foldl_inv P _ (enumList rows) _ hacc (fun stR pR hpR hstR =>
            foldl_inv P _ (enumList pR.2) _ hstR (fun stC pC hpC hstC =>
              hChild _ _ _ _ _ pC.2 stC _
                (mem_foldr_append (mem_of_mem_enumList hpR) (mem_of_mem_enumList hpC)) hstC))
        case tuple alloc es =>
          exact foldl_inv P _ (enumList es) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst)
        case rawArrayLit ty es =>
          exact foldl_inv P _ (enumList es) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst)
        case adtCtor adtId varIdx tys alloc es =>
          exact foldl_inv P _ (enumList es) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst)
        case primApp prim es =>
          exact foldl_inv P _ (enumList es) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst)
        case eqStep sId rId mId es =>
          exact foldl_inv P _ (enumList es) _ hacc (fun st p hp hst =>
            hChild _ _ _ _ _ p.2 st _ (mem_of_mem_enumList hp) hst)
        case tyApp x _ | keyLam _ x | keyApp x _ | rowLam _ x | rowApp x _ | fold _ x | unfold x
          | tupleGet x _ | instFields x _ | getField x _ | getFieldDirect x _
          | rowColCount x | tableEmpty1 x _ | tableEmptyFromRow x | tableLen x | tableColCount x | tableEmpty x
          | allocRef _ x | deref x | rawArrayLen x | isAdt _ x | isVariant _ _ x | sub x _ | raise x =>
          exact hGo0 x (.head _)
        case rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
          | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
          | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
          | asTag _ a b | seq a b | tryCatch a b =>
          exact hChild _ _ _ _ _ b _ _ (.tail _ (.head _)) (hGo0 a (.head _))
        case tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c | rawArraySet a b c =>
          exact hChild _ _ _ _ _ c _ _ (.tail _ (.tail _ (.head _)))
            (hChild _ _ _ _ _ b _ _ (.tail _ (.head _)) (hGo0 a (.head _)))

private theorem collectVcsInTopDecl_origin
    (Δ : Adts) (allAdts : Array AdtDecl) (canonDefs : Array DefEntry) (defPure : Nat → Bool)
    (leafUnit : ModuleUnit)
    (hints : List PathHint) (castPaths : List AstPath)
    (acc : List (GeneratedVcItem × AstPath))
    (dIdx : Nat) (decl : TopDecl)
    (hDeclMem : decl ∈ leafUnit.decls)
    (hacc : VcListOriginIn Δ allAdts canonDefs defPure (InLeafModule leafUnit) acc) :
    VcListOriginIn Δ allAdts canonDefs defPure (InLeafModule leafUnit)
      (collectVcsInTopDecl Δ allAdts canonDefs defPure hints castPaths acc dIdx decl) := by
  let P := VcListOriginIn Δ allAdts canonDefs defPure (InLeafModule leafUnit)
  unfold collectVcsInTopDecl
  cases decl with
  | funGroup fds =>
    refine ite_inv P _ ?_ hacc
    exact foldl_inv P _ (enumList fds) _ hacc (fun st p hp hst =>
      ite_inv P _
        (collectVcsInExprFuel_origin Δ allAdts canonDefs defPure (InLeafModule leafUnit)
          _ _ _ _ _ _ p.2.body st _
          (fun t ht => Or.inl ⟨fds, hDeclMem, p.2, mem_of_mem_enumList hp, ht⟩) hst)
        hst)
  | valDecl ty init =>
    exact ite_inv P _
      (collectVcsInExprFuel_origin Δ allAdts canonDefs defPure (InLeafModule leafUnit)
        _ _ _ _ _ _ init acc _
        (fun t ht => Or.inr (Or.inl ⟨ty, init, hDeclMem, ht⟩)) hacc)
      hacc

private theorem runVcGenAndElide_raw_origin
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {hints : List PathHint}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit hints verifiedHashes).vcs) :
    let depAcc := depUnits.foldl (fun (a, d) u => appendModuleAdtsAndDefs u a d) ([], [])
    let castPaths := hints.filterMap (fun | .castSite p _ _ => some p | _ => none)
    let canonMod := appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths leafUnit) depAcc.1 depAcc.2
    VcItemOriginIn canonMod.1 canonMod.1.toArray canonMod.2.toArray (storeFreeDefPred canonMod.2)
      (InLeafModule leafUnit) vc := by
  unfold runVcGenAndElide at hMem
  dsimp only at hMem
  split at hMem
  · cases hMem
  · let depAcc := depUnits.foldl (fun (a, d) u => appendModuleAdtsAndDefs u a d) ([], [])
    let castPaths := hints.filterMap (fun | .castSite p _ _ => some p | _ => none)
    let canonMod := appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths leafUnit) depAcc.1 depAcc.2
    let P := VcListOriginIn canonMod.1 canonMod.1.toArray canonMod.2.toArray
      (storeFreeDefPred canonMod.2) (InLeafModule leafUnit)
    have hNil : P [] := fun _ h => by cases h
    have hDecls : P ((enumList leafUnit.decls).foldl
        (fun acc (dIdx, decl) =>
          collectVcsInTopDecl canonMod.1 canonMod.1.toArray canonMod.2.toArray
            (storeFreeDefPred canonMod.2) hints castPaths acc dIdx decl) []) :=
      foldl_inv P _ (enumList leafUnit.decls) _ hNil (fun st p hp hst =>
        collectVcsInTopDecl_origin canonMod.1 canonMod.1.toArray canonMod.2.toArray
          (storeFreeDefPred canonMod.2) leafUnit hints castPaths st p.1 p.2
          (mem_of_mem_enumList hp) hst)
    have hRev : P (match leafUnit.main with
        | some (mainExpr, _) =>
          let mHints := stepHints 2 hints
          let mCps := stepAstPaths 2 castPaths
          if hasAnyCastHint mHints then
            collectVcsInExpr canonMod.1 canonMod.1.toArray canonMod.2.toArray
              (storeFreeDefPred canonMod.2) mHints mCps 0 [] [] mainExpr
              ((enumList leafUnit.decls).foldl
                (fun acc (dIdx, decl) =>
                  collectVcsInTopDecl canonMod.1 canonMod.1.toArray canonMod.2.toArray
                    (storeFreeDefPred canonMod.2) hints castPaths acc dIdx decl) []) [2]
          else
            (enumList leafUnit.decls).foldl
              (fun acc (dIdx, decl) =>
                collectVcsInTopDecl canonMod.1 canonMod.1.toArray canonMod.2.toArray
                  (storeFreeDefPred canonMod.2) hints castPaths acc dIdx decl) []
        | none =>
          (enumList leafUnit.decls).foldl
            (fun acc (dIdx, decl) =>
              collectVcsInTopDecl canonMod.1 canonMod.1.toArray canonMod.2.toArray
                (storeFreeDefPred canonMod.2) hints castPaths acc dIdx decl) []) := by
      cases hMain : leafUnit.main with
      | none => exact hDecls
      | some mt =>
        rcases mt with ⟨mainExpr, mainTy⟩
        exact ite_inv P _
          (collectVcsInExprFuel_origin canonMod.1 canonMod.1.toArray canonMod.2.toArray
            (storeFreeDefPred canonMod.2) (InLeafModule leafUnit)
            _ _ _ _ _ _ mainExpr _ _
            (fun t ht => Or.inr (Or.inr ⟨mainExpr, mainTy, hMain, ht⟩)) hDecls)
          hDecls
    rw [ite_vcs_eq] at hMem
    rcases List.mem_map.mp hMem with ⟨item, hItemRev, rfl⟩
    exact hRev item (List.mem_reverse.mp hItemRev)

theorem runVcGenAndElide_vc_origin
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {hints : List PathHint}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit hints verifiedHashes).vcs) :
    let depAcc := depUnits.foldl (fun (a, d) u => appendModuleAdtsAndDefs u a d) ([], [])
    let depAdts := depAcc.1
    let depDefs := depAcc.2
    let allAdts := (appendModuleAdtsAndDefs leafUnit depAdts depDefs).1
    let castPaths := hints.filterMap (fun | .castSite p _ _ => some p | _ => none)
    let canonDefs := (appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths leafUnit) depAdts depDefs).2
    ∃ (siteId : Nat)
      (rawEnv : List VcBinderEntry)
      (rawPathFacts : List VcPathFact)
      (valCastPaths condCastPaths : List AstPath)
      (origValExpr origCondExpr origErrExpr : Expr)
      (rawActualPred : ValPredSpec),
      InLeafModule leafUnit (.let_ vc.baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)) ∧
      vc = buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
        siteId vc.tyVarCount rawEnv rawPathFacts vc.baseTy
        (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
        rawActualPred := by
  intro depAcc depAdts depDefs allAdts castPaths canonDefs
  obtain ⟨siteId, tyDepth, rawEnv, rawPathFacts, baseTy, valCastPaths, condCastPaths,
      origValExpr, origCondExpr, origErrExpr, rawActualPred, hInLeaf, hVcBuild⟩ :=
    runVcGenAndElide_raw_origin hMem
  have hAdtsEq :
      (appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths leafUnit) depAdts depDefs).1 = allAdts :=
    (canonicalizeModuleForVc_append_canonDefsRel castPaths leafUnit depAdts (CanonDefsRel.refl depDefs)).1
  rw [hAdtsEq] at hVcBuild
  obtain ⟨_, _, _, hEqFields⟩ := buildGeneratedVcItem_eq
    allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
    siteId tyDepth rawEnv rawPathFacts baseTy
    (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
    (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
    rawActualPred
  have hBaseTy : baseTy = vc.baseTy := by rw [hVcBuild, hEqFields]
  have hTyVar : tyDepth = vc.tyVarCount := by rw [hVcBuild, hEqFields]
  subst hBaseTy
  subst hTyVar
  exact ⟨siteId, rawEnv, rawPathFacts, valCastPaths, condCastPaths,
    origValExpr, origCondExpr, origErrExpr, rawActualPred, hInLeaf, hVcBuild⟩

theorem runVcGenAndElide_vc_sound
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {hints : List PathHint}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit hints verifiedHashes).vcs)
    (hPredPure : vc.isPredicateStoreFree = true)
    (hDenote : vc.Denote) :
    let depAcc := depUnits.foldl (fun (a, d) u => appendModuleAdtsAndDefs u a d) ([], [])
    let depAdts := depAcc.1
    let depDefs := depAcc.2
    let origMod := appendModuleAdtsAndDefs leafUnit depAdts depDefs
    let allAdts := origMod.1
    let origDefs := origMod.2
    let castPaths := hints.filterMap (fun | .castSite p _ _ => some p | _ => none)
    let canonDefs := (appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths leafUnit) depAdts depDefs).2
    ∃ (rawEnv : List VcBinderEntry)
      (rawPathFacts : List VcPathFact)
      (origValExpr origCondExpr origErrExpr : Expr)
      (rawActualPred : ValPredSpec),
      InLeafModule leafUnit (.let_ vc.baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)) ∧
      (vc.isValStoreFree = true →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = rawEnv.length →
          (∀ v ∈ rawVs, WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs) vc.cone v) →
          FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs →
          FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts →
          EvalPureTrue allAdts origDefs
            (.let_ (substTyList τs vc.baseTy)
              (substList allAdts rawVs (substTyListExpr τs origValExpr))
              (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))) ∧
          ∀ (a0 : Nat),
            ∃ (v : Expr) (fuelElided fuelCast : Nat),
              isVal v = true ∧
              (∀ σ : Store,
                evalSteps fuelElided allAdts origDefs σ a0
                  (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ v) ∧
              (∀ σ : Store,
                evalSteps fuelCast allAdts origDefs σ a0
                  (substList allAdts rawVs
                    (substTyListExpr τs
                      (.let_ vc.baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ v)) ∧
      (vc.isValStoreFree = false →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = rawEnv.length →
          (∀ u ∈ rawVs, WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs) vc.cone u) →
          FullBindersHold allAdts canonDefs τs rawEnv rawVs rawEnv rawVs →
          FullPathFactsHold allAdts canonDefs τs rawVs rawPathFacts →
          (∀ w : Expr,
            WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs) vc.cone w →
            FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred w →
            EvalPureTrue allAdts origDefs
              (substList allAdts [w]
                (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr)))) ∧
          ∀ (σ σ' : Store) (a0 a1 : Nat) (v : Expr),
            StepFnStar allAdts origDefs σ a0
              (substList allAdts rawVs (substTyListExpr τs origValExpr)) σ' a1 v →
            WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs) vc.cone v →
            FullValPredHolds allAdts canonDefs τs rawEnv rawVs rawActualPred v →
            ∃ fuelElided fuelCast : Nat,
              evalSteps fuelElided allAdts origDefs σ a0
                (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ' v ∧
              evalSteps fuelCast allAdts origDefs σ a0
                (substList allAdts rawVs
                  (substTyListExpr τs
                    (.let_ vc.baseTy origValExpr (.if_ origCondExpr (.bvar 0) origErrExpr)))) = .val σ' v) := by
  intro depAcc depAdts depDefs origMod allAdts origDefs castPaths canonDefs
  obtain ⟨siteId, rawEnv, rawPathFacts, valCastPaths, condCastPaths,
      origValExpr, origCondExpr, origErrExpr, rawActualPred, hInLeaf, hVcEq⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hDefsRel : CanonDefsRel canonDefs origDefs :=
    (canonicalizeModuleForVc_append_canonDefsRel castPaths leafUnit depAdts (CanonDefsRel.refl depDefs)).2
  have hPredPure' := hPredPure
  rw [hVcEq] at hPredPure'
  have hDenote' := hDenote
  rw [hVcEq] at hDenote'
  refine ⟨rawEnv, rawPathFacts, origValExpr, origCondExpr, origErrExpr, rawActualPred, hInLeaf, ?_, ?_⟩
  · intro hValPure τs rawVs hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
    have hValPure' := hValPure
    rw [hVcEq] at hValPure'
    have hVsWf' : ∀ v ∈ rawVs,
        WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
          (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
            siteId vc.tyVarCount rawEnv rawPathFacts vc.baseTy
            (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
            (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
            rawActualPred).cone v := by
      rw [← hVcEq]; exact hVsWf
    refine ⟨?_, fun a0 => ?_⟩
    · exact vcGen_denote_implies_evalPureTrue
        (@List.toList_toArray _ allAdts).symm
        (@List.toList_toArray _ canonDefs).symm
        (storeFreeDefPred_sound canonDefs)
        hDefsRel
        (canonicalizeSubExprWithCastPaths_canonRel valCastPaths origValExpr)
        (canonicalizeSubExprWithCastPaths_canonRel condCastPaths origCondExpr)
        hPredPure' hValPure' hDenote' hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts
    · exact vcGen_module_cast_elide_sound origErrExpr a0 hDefsRel
        hPredPure' hValPure' hDenote' hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts
  · intro hValImpure τs rawVs hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
    have hValImpure' := hValImpure
    rw [hVcEq] at hValImpure'
    have hVsWf' : ∀ u ∈ rawVs,
        WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
          (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
            siteId vc.tyVarCount rawEnv rawPathFacts vc.baseTy
            (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
            (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
            rawActualPred).cone u := by
      rw [← hVcEq]; exact hVsWf
    refine ⟨fun w hwWf hwPred => ?_, fun σ σ' a0 a1 v hValEval hvWf hvPred => ?_⟩
    · have hwWf' : WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
          (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
            siteId vc.tyVarCount rawEnv rawPathFacts vc.baseTy
            (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
            (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
            rawActualPred).cone w := by
        rw [← hVcEq]; exact hwWf
      exact vcGen_denote_implies_cond_evalPureTrue
        (@List.toList_toArray _ allAdts).symm
        (@List.toList_toArray _ canonDefs).symm
        (storeFreeDefPred_sound canonDefs)
        hDefsRel
        (canonicalizeSubExprWithCastPaths_canonRel condCastPaths origCondExpr)
        hPredPure' hValImpure' hDenote' hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts hwWf' hwPred
    · have hvWf' : WfVcEnvVal allAdts canonDefs (storeFreeDefPred canonDefs)
          (buildGeneratedVcItem allAdts allAdts.toArray canonDefs.toArray (storeFreeDefPred canonDefs)
            siteId vc.tyVarCount rawEnv rawPathFacts vc.baseTy
            (canonicalizeSubExprWithCastPaths valCastPaths origValExpr)
            (canonicalizeSubExprWithCastPaths condCastPaths origCondExpr)
            rawActualPred).cone v := by
        rw [← hVcEq]; exact hvWf
      exact vcGen_module_impure_cast_elide_sound origErrExpr hDefsRel
        hPredPure' hValImpure' hDenote' hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts
        hValEval hvWf' hvPred

end StaticPyretVerify
