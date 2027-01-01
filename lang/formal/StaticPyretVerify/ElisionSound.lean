import StaticPyretVerify.ConeSim
import StaticPyretVerify.PruneSound

namespace StaticPyretVerify

open StaticPyret

abbrev EvalPureTrue.to_evalReadOnlyTrue := @EvalPureTrue.toEvalReadOnlyTrue

private theorem let_inv_val_aux {Δ : Adts} {D : DynDefs} {a0 a2 : Nat} {e0 u : DynExpr}
    (h : PureRed Δ D a0 e0 a2 u) :
    ∀ {val cond : DynExpr},
      e0 = .let_ val cond →
      isDynVal u = true →
      ∃ a1 v, isDynVal v = true ∧ PureRed Δ D a0 val a1 v ∧
        PureRed Δ D a1 (dynSubstList Δ [v] cond) a2 u := by
  induction h with
  | refl alloc e =>
    intro val cond he hu
    subst he
    cases hu
  | @head alloc alloc1 alloc2 e e1 e2 _ hstep hrest ih =>
    intro val cond he hu
    subst he
    by_cases hval : isDynVal val = true
    · have hs0 := hstep []
      simp [dynStepFn, hval] at hs0
      rcases hs0 with ⟨rfl, rfl⟩
      exact ⟨alloc, val, hval, .refl alloc val, hrest⟩
    · have hnv : isDynVal val = false := Bool.eq_false_iff.mpr hval
      have hs0 := hstep []
      simp [dynStepFn, hnv] at hs0
      cases hfn0 : dynStepFn Δ D [] alloc val with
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
          have hstepVal : ∀ σ : DynStore, dynStepFn Δ D σ alloc val = some (σ, aMid, .step val') := by
            intro σ
            have hs := hstep σ
            simp [dynStepFn, hnv] at hs
            cases hfn : dynStepFn Δ D σ alloc val with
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

theorem PureRed.let_inv_val {Δ : Adts} {D : DynDefs} {a0 a2 : Nat} {val cond u : DynExpr}
    (h : PureRed Δ D a0 (.let_ val cond) a2 u) (hu : isDynVal u = true) :
    ∃ a1 v, isDynVal v = true ∧ PureRed Δ D a0 val a1 v ∧
      PureRed Δ D a1 (dynSubstList Δ [v] cond) a2 u :=
  let_inv_val_aux h rfl hu

theorem PureRed.congr_refineCast_val {Δ : Adts} {D : DynDefs}
    {a0 a1 : Nat} {lbl : PString} {v v' cond : DynExpr}
    (h : PureRed Δ D a0 v a1 v') :
    PureRed Δ D a0 (.refineCast lbl v cond) a1 (.refineCast lbl v' cond) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hnv, hstep σ]

theorem PureRed.congr_refineCheck_cond {Δ : Adts} {D : DynDefs}
    {a0 a1 : Nat} {lbl : PString} {v c c' : DynExpr}
    (hv : isDynVal v = true)
    (h : PureRed Δ D a0 c a1 c') :
    PureRed Δ D a0 (.refineCheck lbl v c) a1 (.refineCheck lbl v c') := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hv, hnv, hstep σ]

theorem PureRed.refineCast_true {Δ : Adts} {D : DynDefs}
    {a0 a1 a2 : Nat} {lbl : PString} {val v cond : DynExpr}
    (hval : PureRed Δ D a0 val a1 v)
    (hv : isDynVal v = true)
    (hcond : PureRed Δ D a1 (dynSubstList Δ [v] cond) a2 (.lit (.bool true))) :
    PureRed Δ D a0 (.refineCast lbl val cond) a2 v := by
  have hCheck : PureRed Δ D a1 (.refineCheck lbl v (dynSubstList Δ [v] cond)) a2 v :=
    (PureRed.congr_refineCheck_cond hv hcond).trans
      (PureRed.single rfl (fun σ => by simp [dynStepFn, hv, isDynVal]))
  refine (PureRed.congr_refineCast_val hval).trans ?_
  exact .head rfl (fun σ => by simp [dynStepFn, hv]) hCheck

theorem cast_elide_evalPureTrue_sound {Δ : Adts} {D : DynDefs}
    (lbl : PString) {val cond : DynExpr}
    (hvc : EvalPureTrue Δ D (.let_ val cond)) (a0 : Nat) :
    ∃ a1 a2 v,
      isDynVal v = true ∧
      PureRed Δ D a0 val a1 v ∧
      PureRed Δ D a0 (.refineCast lbl val cond) a2 v := by
  obtain ⟨a2, hlet⟩ := hvc a0
  obtain ⟨a1, v, hv, hval, hcond⟩ := PureRed.let_inv_val hlet rfl
  exact ⟨a1, a2, v, hv, hval, PureRed.refineCast_true hval hv hcond⟩

theorem cast_elide_evalDynSteps_sound {Δ : Adts} {D : DynDefs}
    (lbl : PString) {val cond : DynExpr}
    (hvc : EvalPureTrue Δ D (.let_ val cond)) (a0 : Nat) :
    ∃ (v : DynExpr) (fuelElided fuelCast : Nat),
      isDynVal v = true ∧
      (∀ σ : DynStore, evalDynSteps fuelElided Δ D σ a0 val = .val σ v) ∧
      (∀ σ : DynStore, evalDynSteps fuelCast Δ D σ a0 (.refineCast lbl val cond) = .val σ v) := by
  obtain ⟨a1, a2, v, hv, hval, hcast⟩ := cast_elide_evalPureTrue_sound lbl hvc a0
  obtain ⟨f1, hf1⟩ := PureRed.to_evalDynSteps hval hv
  obtain ⟨f2, hf2⟩ := PureRed.to_evalDynSteps hcast hv
  exact ⟨v, f1, f2, hv, hf1, hf2⟩

theorem DynStepFnStar.congr_refineCast_val {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a0 a1 : Nat} {lbl : PString} {v v' cond : DynExpr}
    (h : DynStepFnStar Δ D σ a0 v σ' a1 v') :
    DynStepFnStar Δ D σ a0 (.refineCast lbl v cond) σ' a1 (.refineCast lbl v' cond) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [dynStepFn, hnv, hstep]

theorem DynStepFnStar.congr_refineCheck_cond {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a0 a1 : Nat} {lbl : PString} {v c c' : DynExpr}
    (hv : isDynVal v = true)
    (h : DynStepFnStar Δ D σ a0 c σ' a1 c') :
    DynStepFnStar Δ D σ a0 (.refineCheck lbl v c) σ' a1 (.refineCheck lbl v c') := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [dynStepFn, hv, hnv, hstep]

theorem DynStepFnStar.refineCast_val_step {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a1 a2 : Nat} {lbl : PString} {v cond res : DynExpr}
    (hv : isDynVal v = true)
    (hrest : DynStepFnStar Δ D σ a1 (.refineCheck lbl v (dynSubstList Δ [v] cond)) σ' a2 res) :
    DynStepFnStar Δ D σ a1 (.refineCast lbl v cond) σ' a2 res := by
  have hs : dynStepFn Δ D σ a1 (.refineCast lbl v cond) =
      some (σ, a1, .step (.refineCheck lbl v (dynSubstList Δ [v] cond))) := by
    simp [dynStepFn, hv]
  exact .head rfl hs hrest

theorem DynStepFnStar.refineCheck_true_step {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a1 a2 : Nat} {lbl : PString} {v res : DynExpr}
    (hv : isDynVal v = true)
    (hrest : DynStepFnStar Δ D σ a1 v σ' a2 res) :
    DynStepFnStar Δ D σ a1 (.refineCheck lbl v (.lit (.bool true))) σ' a2 res := by
  have hs : dynStepFn Δ D σ a1 (.refineCheck lbl v (.lit (.bool true))) = some (σ, a1, .step v) := by
    simp [dynStepFn, hv, isDynVal]
  exact .head rfl hs hrest

theorem DynStepFnStar.refineCast_evalReadOnlyTrue {Δ : Adts} {D : DynDefs}
    (lbl : PString) {val cond : DynExpr}
    {σ σ' : DynStore} {a0 a1 : Nat} {v : DynExpr}
    (hval : DynStepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isDynVal v = true)
    (hro : EvalReadOnlyTrue Δ D σ' a1 (dynSubstList Δ [v] cond)) :
    ∃ σ'' a2,
      σ' <+: σ'' ∧
      DynStepFnStar Δ D σ a0 (.refineCast lbl val cond) σ'' a2 v := by
  obtain ⟨σ'', a2, hpre, hcond⟩ := hro
  refine ⟨σ'', a2, hpre, ?_⟩
  refine (DynStepFnStar.congr_refineCast_val hval).trans ?_
  refine DynStepFnStar.refineCast_val_step hv ?_
  refine (DynStepFnStar.congr_refineCheck_cond hv hcond).trans ?_
  exact DynStepFnStar.refineCheck_true_step hv (.refl σ'' a2 v)

theorem impure_cast_elide_sound {Δ : Adts} {D : DynDefs}
    {P : DynExpr → Prop} (lbl : PString) {val cond : DynExpr}
    {σ σ' : DynStore} {a0 a1 : Nat} {v : DynExpr}
    (hval : DynStepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isDynVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (dynSubstList Δ [w] cond)) :
    ∃ a2 : Nat,
      DynStepFnStar Δ D σ a0 (.refineCast lbl val cond) σ' a2 v := by
  obtain ⟨a2, hcondPure⟩ := hvc v hPv a1
  refine ⟨a2, ?_⟩
  refine (DynStepFnStar.congr_refineCast_val hval).trans ?_
  refine DynStepFnStar.refineCast_val_step hv ?_
  refine (DynStepFnStar.congr_refineCheck_cond hv (hcondPure.to_dynStepFnStar σ')).trans ?_
  exact DynStepFnStar.refineCheck_true_step hv (.refl σ' a2 v)

theorem impure_cast_elide_evalDynSteps_sound {Δ : Adts} {D : DynDefs}
    {P : DynExpr → Prop} (lbl : PString) {val cond : DynExpr}
    {σ σ' : DynStore} {a0 a1 : Nat} {v : DynExpr}
    (hval : DynStepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isDynVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (dynSubstList Δ [w] cond)) :
    ∃ fuelElided fuelCast : Nat,
      evalDynSteps fuelElided Δ D σ a0 val = .val σ' v ∧
      evalDynSteps fuelCast Δ D σ a0 (.refineCast lbl val cond) = .val σ' v := by
  obtain ⟨a2, hcast⟩ := impure_cast_elide_sound lbl hval hv hPv hvc
  obtain ⟨f1, hf1⟩ := hval.to_evalDynSteps hv
  obtain ⟨f2, hf2⟩ := hcast.to_evalDynSteps hv
  exact ⟨f1, f2, hf1, hf2⟩

private theorem ite_lift_prop {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases ‹Decidable c› with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

theorem optimizeVc_eq
    (Δ : Adts) (allAdts : Array AdtDecl) (allDefs : Array DefEntry) (defPure : Nat → Bool)
    (raw : RawVc) :
    let p := pruneDeadAnonBinders Δ (filterEnvPureRhs Δ defPure raw.rawEnv)
      (filterPurePathFacts Δ raw.rawEnv defPure raw.rawPathFacts)
      raw.isValStoreFree raw.valExpr raw.condOnBvar0Expr raw.rawActualPred
    let s := collectVcConeSeeds raw.isValStoreFree raw.baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
    ∃ vcHash leanModuleName leanVcSource,
      optimizeVc Δ allAdts allDefs defPure raw =
      { siteId := raw.siteId
        castPath := raw.castPath
        vcHash := vcHash
        leanModuleName := leanModuleName
        leanVcSource := leanVcSource
        isPredicateStoreFree := raw.isPredicateStoreFree
        isValStoreFree := raw.isValStoreFree
        tyVarCount := raw.tyVarCount
        baseTy := raw.baseTy
        actualPred := p.2.2.2.2
        cone := collectReachableCone allAdts allDefs s.1 s.2.1 s.2.2.1 s.2.2.2
        binders := p.1
        pathFacts := p.2.1
        valExpr := p.2.2.1
        condOnBvar0Expr := p.2.2.2.1 } := by
  intro p s
  let P (v : GeneratedVcItem) : Prop :=
    ∃ vcHash leanModuleName leanVcSource,
      v = { siteId := raw.siteId
            castPath := raw.castPath
            vcHash := vcHash
            leanModuleName := leanModuleName
            leanVcSource := leanVcSource
            isPredicateStoreFree := raw.isPredicateStoreFree
            isValStoreFree := raw.isValStoreFree
            tyVarCount := raw.tyVarCount
            baseTy := raw.baseTy
            actualPred := p.2.2.2.2
            cone := collectReachableCone allAdts allDefs s.1 s.2.1 s.2.2.1 s.2.2.2
            binders := p.1
            pathFacts := p.2.1
            valExpr := p.2.2.1
            condOnBvar0Expr := p.2.2.2.1 }
  change P (optimizeVc Δ allAdts allDefs defPure raw)
  unfold optimizeVc Id.run
  refine ite_lift_prop ?_ ?_ <;>
    refine ite_lift_prop ?_ ?_
  all_goals first
    | exact ⟨_, _, _, rfl⟩
    | (refine ite_lift_prop ?_ ?_ <;> exact ⟨_, _, _, rfl⟩)

theorem buildGeneratedVcItem_eq
    (Δ : Adts) (allAdts : Array AdtDecl) (allDefs : Array DefEntry) (defPure : Nat → Bool)
    (siteId : Nat) (castPath : AstPath) (tyVarCount : Nat)
    (rawEnv : List VcBinderEntry) (rawPathFacts : List VcPathFact)
    (baseTy : Ty) (valExpr condExpr : Expr) (rawPred : ValPredSpec) :
    let isValPure := isExprPureInVcEnv Δ rawEnv defPure 0 valExpr
    let isPredPure := isExprPureInVcEnv Δ rawEnv defPure 1 condExpr &&
      (isValPure || isPureValPredSpec rawPred)
    let p := pruneDeadAnonBinders Δ (filterEnvPureRhs Δ defPure rawEnv)
      (filterPurePathFacts Δ rawEnv defPure rawPathFacts)
      isValPure valExpr condExpr rawPred
    let s := collectVcConeSeeds isValPure baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
    ∃ vcHash leanModuleName leanVcSource,
      buildGeneratedVcItem Δ allAdts allDefs defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy valExpr condExpr rawPred =
      { siteId := siteId
        castPath := castPath
        vcHash := vcHash
        leanModuleName := leanModuleName
        leanVcSource := leanVcSource
        isPredicateStoreFree := isPredPure
        isValStoreFree := isValPure
        tyVarCount := tyVarCount
        baseTy := baseTy
        actualPred := p.2.2.2.2
        cone := collectReachableCone allAdts allDefs s.1 s.2.1 s.2.2.1 s.2.2.2
        binders := p.1
        pathFacts := p.2.1
        valExpr := p.2.2.1
        condOnBvar0Expr := p.2.2.2.1 } :=
  optimizeVc_eq Δ allAdts allDefs defPure _

theorem vcGen_denote_implies_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty} {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {rawVs : List DynExpr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DynDefsStoreFreeOn (eraseDefs allDefs) defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = true)
    (hCastSafeProp :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).CastSafeProp)
    (hVsLen : rawVs.length = rawEnv.length)
    (hFiltBinders : FullBindersHold allAdts (eraseDefs allDefs)
      (filterEnvPureRhs allAdts defPure rawEnv) rawVs
      (filterEnvPureRhs allAdts defPure rawEnv) rawVs)
    (hFiltFacts : FullPathFactsHold allAdts (eraseDefs allDefs) rawVs
      (filterPurePathFacts allAdts rawEnv defPure rawPathFacts)) :
    EvalPureTrue allAdts (eraseDefs allDefs)
      (dynSubstList allAdts rawVs (.let_ (eraseExpr origValExpr) (eraseExpr origCondExpr))) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
    rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  let isValPure0 := isExprPureInVcEnv allAdts rawEnv defPure 0 origValExpr
  let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
  let pureFacts0 := filterPurePathFacts allAdts rawEnv defPure rawPathFacts
  let p := pruneDeadAnonBinders allAdts filtEnv pureFacts0 isValPure0 origValExpr origCondExpr rawActualPred
  let s := collectVcConeSeeds isValPure0 baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr allDefsArr defPure
    siteId castPath tyVarCount rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  have hValPure0 : isValPure0 = true := by
    have h := hValPure; rw [hVcEq] at h; exact h
  have hCondPure0 : isExprPureInVcEnv allAdts rawEnv defPure 1 origCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hConeEq : vc.cone = collectReachableCone allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hValExprEq : vc.valExpr = p.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hFiltRhsPure := filterEnvPureRhs_pure allAdts defPure rawEnv
  obtain ⟨hFiltIfPure, hFiltCasesPure⟩ := filterPurePathFacts_pure allAdts defPure rawEnv rawPathFacts
  have hVsFiltLen : rawVs.length = filtEnv.length := by
    dsimp only [filtEnv]; rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, _, hPruneBinders, hPruneFacts,
      hPruneRhsPure, hPruneIfPure, hPruneCasesPure, hPruneValPure, hPruneCondPure,
      hPruneLetEq, _, _⟩ :=
    pruneDeadAnonBinders_sound allAdts (eraseDefs allDefs) defPure
      filtEnv pureFacts0 isValPure0 origValExpr origCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2,
      coneDynSimRefs allAdts.length allDefs.length vc.cone (eraseExpr e) = true :=
    fun e he => coneExprRefsIn_implies_coneDynSimRefs_eraseExpr allAdts.length allDefs.length vc.cone e
      (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, hValSeed, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem isValPure0 baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hConeBinders := fullBinders_to_coneBinders hCone0 hDefsPure p.1 hPruneBinders
    (fun ent hm hnp rhs hrhs =>
      ⟨hPruneRhsPure hFiltRhsPure ent hm hnp rhs hrhs, hSeedSim rhs (hRhsSeed ent hm hnp rhs hrhs)⟩)
  have hConeFacts := fullPathFacts_to_conePathFacts hCone0 hDefsPure p.1 hPruneBinders
    (fun pol c hm =>
      ⟨hPruneIfPure hFiltIfPure pol c hm, hSeedSim c (hIfSeed pol c hm)⟩)
    (fun sc aid vi ts fIdxs hm =>
      ⟨hPruneCasesPure hFiltCasesPure sc aid vi ts fIdxs hm, hSeedSim sc (hCasesSeed sc aid vi ts fIdxs hm)⟩)
    hPruneFacts
  let vsCone := subVs.map (remapConeDynExpr vc.cone)
  have hCastSafePropAt := GeneratedVcItem.CastSafeProp_implies_CastSafePropAt (vc := vc) (vs := vsCone)
    hCastSafeProp (by dsimp only [vsCone]; rw [List.length_map, hBindersEq]; exact hSubLen)
  unfold GeneratedVcItem.CastSafePropAt at hCastSafePropAt
  dsimp only at hCastSafePropAt
  rw [hBindersEq, hPathFactsEq, hValPure] at hCastSafePropAt
  simp only [↓reduceIte] at hCastSafePropAt
  have hGoalCone := hCastSafePropAt hConeBinders hConeFacts
  rw [hValExprEq, hCondExprEq] at hGoalCone
  have hValPureFilt : isExprPureInVcEnv allAdts filtEnv defPure 0 origValExpr = true := by
    dsimp only [filtEnv]; rw [isExprPureInVcEnv_filterEnvPureRhs]; exact hValPure0
  have hCondPureFilt : isExprPureInVcEnv allAdts filtEnv defPure 1 origCondExpr = true := by
    dsimp only [filtEnv]; rw [isExprPureInVcEnv_filterEnvPureRhs]; exact hCondPure0
  have hNewValPure := hPruneValPure hValPure0 hValPureFilt
  have hNewCondPure := hPruneCondPure hCondPureFilt
  have hNewValRef := hSeedSim p.2.2.1 (hValSeed hValPure0)
  have hNewCondRef := hSeedSim p.2.2.2.1 hCondSeed
  dsimp only [vsCone] at hGoalCone
  rw [vcPureGoalDynExpr_cone_eq_scrub_of_pure hCone0 hPruneBinders
      hNewValPure hNewCondPure hNewValRef hNewCondRef,
      ← remapConeDynExprList_eq_map] at hGoalCone
  have hLetRef : coneDynSimRefs allAdts.length allDefs.length vc.cone
      (.let_ (eraseExpr p.2.2.1) (eraseExpr p.2.2.2.1)) = true := by
    dsimp only [coneDynSimRefs]
    rw [Bool.and_eq_true]
    exact ⟨hNewValRef, hNewCondRef⟩
  have hScrubRefs := scrubVcEnvVals_coneDynSimRefs vc.cone hPruneBinders
  have ⟨hOpenEq, hOpenRef⟩ := remapConeDynExpr_dynSubstList_and_refs hCone0 hScrubRefs hLetRef
  unfold coneDynExpr at hGoalCone
  change EvalPureTrue (coneVcAdts vc.cone) (coneVcDynDefs vc.cone)
    (dynSubstList (coneVcAdts vc.cone) (remapConeDynExprList vc.cone (scrubVcEnvVals p.1 subVs))
      (remapConeDynExpr vc.cone (.let_ (eraseExpr p.2.2.1) (eraseExpr p.2.2.2.1)))) at hGoalCone
  rw [hOpenEq] at hGoalCone
  have hLetSf : rtDynStoreFree defPure (.let_ (eraseExpr p.2.2.1) (eraseExpr p.2.2.2.1)) = true := by
    unfold rtDynStoreFree
    dsimp only [dynExprStoreFreeParam]
    rw [Bool.and_eq_true]
    unfold isExprPureInVcEnv isDynExprPureInVcEnv at hNewValPure hNewCondPure
    simp only [Bool.and_eq_true] at hNewValPure hNewCondPure
    exact ⟨dynExprStoreFreeGiven_implies_param true defPure hNewValPure.1,
      dynExprStoreFreeGiven_implies_param true defPure hNewCondPure.1⟩
  have hScrubSf := scrubVcEnvVals_storeFree defPure hPruneBinders
  have hOpenSf : rtDynStoreFree defPure
      (dynSubstList allAdts (scrubVcEnvVals p.1 subVs)
        (.let_ (eraseExpr p.2.2.1) (eraseExpr p.2.2.2.1))) = true :=
    dynExprStoreFreeParam_dynSubstList true defPure allAdts hScrubSf hLetSf
  have hGoalFullScrub : EvalPureTrue allAdts (eraseDefs allDefs)
      (dynSubstList allAdts (scrubVcEnvVals p.1 subVs)
        (.let_ (eraseExpr p.2.2.1) (eraseExpr p.2.2.2.1))) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hGoalCone
  rw [← dynSubstList_let_eq_scrub_of_pure subVs hNewValPure hNewCondPure,
      hPruneLetEq hValPure0] at hGoalFullScrub
  exact hGoalFullScrub

theorem vcGen_denote_implies_cond_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty} {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {rawVs : List DynExpr} {w : DynExpr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DynDefsStoreFreeOn (eraseDefs allDefs) defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = false)
    (hCastSafeProp :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).CastSafeProp)
    (hVsLen : rawVs.length = rawEnv.length)
    (hFiltBinders : FullBindersHold allAdts (eraseDefs allDefs)
      (filterEnvPureRhs allAdts defPure rawEnv) rawVs
      (filterEnvPureRhs allAdts defPure rawEnv) rawVs)
    (hFiltFacts : FullPathFactsHold allAdts (eraseDefs allDefs) rawVs
      (filterPurePathFacts allAdts rawEnv defPure rawPathFacts))
    (hwPred : FullValPredHolds allAdts (eraseDefs allDefs) rawEnv rawVs rawActualPred w) :
    EvalPureTrue allAdts (eraseDefs allDefs)
      (dynSubstList allAdts (w :: rawVs) (eraseExpr origCondExpr)) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
    rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  let isValPure0 := isExprPureInVcEnv allAdts rawEnv defPure 0 origValExpr
  let filtEnv := filterEnvPureRhs allAdts defPure rawEnv
  let pureFacts0 := filterPurePathFacts allAdts rawEnv defPure rawPathFacts
  let p := pruneDeadAnonBinders allAdts filtEnv pureFacts0 isValPure0 origValExpr origCondExpr rawActualPred
  let s := collectVcConeSeeds isValPure0 baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr allDefsArr defPure
    siteId castPath tyVarCount rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  have hValFalse0 : isExprPureInVcEnv allAdts rawEnv defPure 0 origValExpr = false := by
    have h := hValImpure; rw [hVcEq] at h; exact h
  have hPredPureBoth := hPredPure
  rw [hVcEq] at hPredPureBoth
  dsimp only at hPredPureBoth
  simp only [Bool.and_eq_true, hValFalse0, Bool.false_or] at hPredPureBoth
  rcases hPredPureBoth with ⟨hCondPure0, hPureActualPred⟩
  obtain ⟨_, hwSfAll, hwNoRefs, _⟩ := FullValPredHolds_pure_wf rawActualPred hPureActualPred hwPred
  have hConeEq : vc.cone = collectReachableCone allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hActualPredEq : vc.actualPred = p.2.2.2.2 := by dsimp only [vc]; rw [hVcEq]
  have hFiltRhsPure := filterEnvPureRhs_pure allAdts defPure rawEnv
  obtain ⟨hFiltIfPure, hFiltCasesPure⟩ := filterPurePathFacts_pure allAdts defPure rawEnv rawPathFacts
  have hFiltPredTransfer : ∀ spec w,
      FullValPredHolds allAdts (eraseDefs allDefs) rawEnv rawVs spec w →
      FullValPredHolds allAdts (eraseDefs allDefs) filtEnv rawVs spec w :=
    fun spec w hw => (FullValPredHolds_filterEnvPureRhs allAdts (eraseDefs allDefs) defPure rawEnv rawVs spec w).mpr hw
  have hVsFiltLen : rawVs.length = filtEnv.length := by
    dsimp only [filtEnv]; rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, _, hPruneBinders, hPruneFacts,
      hPruneRhsPure, hPruneIfPure, hPruneCasesPure, _, hPruneCondPure,
      _, hPrunePredTransfer, hPruneConsEq⟩ :=
    pruneDeadAnonBinders_sound allAdts (eraseDefs allDefs) defPure
      filtEnv pureFacts0 isValPure0 origValExpr origCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2,
      coneDynSimRefs allAdts.length allDefs.length vc.cone (eraseExpr e) = true :=
    fun e he => coneExprRefsIn_implies_coneDynSimRefs_eraseExpr allAdts.length allDefs.length vc.cone e
      (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, _, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem isValPure0 baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hConeBinders := fullBinders_to_coneBinders hCone0 hDefsPure p.1 hPruneBinders
    (fun ent hm hnp rhs hrhs =>
      ⟨hPruneRhsPure hFiltRhsPure ent hm hnp rhs hrhs, hSeedSim rhs (hRhsSeed ent hm hnp rhs hrhs)⟩)
  have hConeFacts := fullPathFacts_to_conePathFacts hCone0 hDefsPure p.1 hPruneBinders
    (fun pol c hm =>
      ⟨hPruneIfPure hFiltIfPure pol c hm, hSeedSim c (hIfSeed pol c hm)⟩)
    (fun sc aid vi ts fIdxs hm =>
      ⟨hPruneCasesPure hFiltCasesPure sc aid vi ts fIdxs hm, hSeedSim sc (hCasesSeed sc aid vi ts fIdxs hm)⟩)
    hPruneFacts
  let vsCone := subVs.map (remapConeDynExpr vc.cone)
  have hCastSafePropAt := GeneratedVcItem.CastSafeProp_implies_CastSafePropAt (vc := vc) (vs := vsCone)
    hCastSafeProp (by dsimp only [vsCone]; rw [List.length_map, hBindersEq]; exact hSubLen)
  unfold GeneratedVcItem.CastSafePropAt at hCastSafePropAt
  dsimp only at hCastSafePropAt
  rw [hBindersEq, hPathFactsEq, hValImpure] at hCastSafePropAt
  simp only [Bool.false_eq_true, ↓reduceIte] at hCastSafePropAt
  have hForallTarget := hCastSafePropAt hConeBinders hConeFacts
  rw [hActualPredEq, hCondExprEq] at hForallTarget
  have hPruneW : FullValPredHolds allAdts (eraseDefs allDefs) p.1 subVs p.2.2.2.2 w :=
    hPrunePredTransfer hValFalse0 w (hFiltPredTransfer rawActualPred w hwPred)
  have hPureSlot : ∀ (idx : Nat) ent v, p.1[idx]? = some ent → subVs[idx]? = some v →
      isPureVcBinder ent = true →
      (∀ d : Nat → Bool, rtDynStoreFree d v = true) ∧ noDynCodeRefs v = true := by
    intro idx ent v hb hv hp
    obtain ⟨_, hsf, hnr, _⟩ := FullBindersHold_pure_slot hPruneBinders idx ent v hb hv hp
    exact ⟨hsf, hnr⟩
  have hConeW := fullValPred_to_coneValPred hCone0 hDefsPure p.1 hPureSlot p.2.2.2.2 hPruneW
  have hCondCone := hForallTarget (remapConeDynExpr vc.cone w) hConeW
  have hCondPureFilt : isExprPureInVcEnv allAdts filtEnv defPure 1 origCondExpr = true := by
    dsimp only [filtEnv]; rw [isExprPureInVcEnv_filterEnvPureRhs]; exact hCondPure0
  have hNewCondPure := hPruneCondPure hCondPureFilt
  have hNewCondRef := hSeedSim p.2.2.2.1 hCondSeed
  dsimp only [vsCone] at hCondCone
  unfold coneDynExpr at hCondCone
  rw [vcOpenDynExpr_cone_cons_eq_scrub_of_pure hCone0 (remapConeDynExpr vc.cone w) subVs
      hNewCondPure hNewCondRef] at hCondCone
  have hConsMap : remapConeDynExpr vc.cone w :: (scrubVcEnvVals p.1 subVs).map (remapConeDynExpr vc.cone) =
      remapConeDynExprList vc.cone (w :: scrubVcEnvVals p.1 subVs) := by
    rw [remapConeDynExprList_eq_map]; rfl
  rw [hConsMap] at hCondCone
  have hwRef : coneDynSimRefs allAdts.length allDefs.length vc.cone w = true :=
    noDynCodeRefs_implies_coneDynSimRefs _ _ vc.cone w hwNoRefs
  have hwScrubRefs : coneDynSimRefsList allAdts.length allDefs.length vc.cone
      (w :: scrubVcEnvVals p.1 subVs) = true := by
    dsimp only [coneDynSimRefsList]
    rw [Bool.and_eq_true]
    exact ⟨hwRef, scrubVcEnvVals_coneDynSimRefs vc.cone hPruneBinders⟩
  have hwScrubSf : dynExprListStoreFreeParam true defPure
      (w :: scrubVcEnvVals p.1 subVs) = true := by
    dsimp only [dynExprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨hwSfAll defPure, scrubVcEnvVals_storeFree defPure hPruneBinders⟩
  have ⟨hOpenEq, hOpenRef⟩ := remapConeDynExpr_dynSubstList_and_refs hCone0 hwScrubRefs hNewCondRef
  rw [hOpenEq] at hCondCone
  have hNewCondSf : rtDynStoreFree defPure (eraseExpr p.2.2.2.1) = true := by
    unfold isExprPureInVcEnv isDynExprPureInVcEnv at hNewCondPure
    simp only [Bool.and_eq_true] at hNewCondPure
    exact dynExprStoreFreeGiven_implies_param true defPure hNewCondPure.1
  have hOpenSf : rtDynStoreFree defPure
      (dynSubstList allAdts (w :: scrubVcEnvVals p.1 subVs) (eraseExpr p.2.2.2.1)) = true :=
    dynExprStoreFreeParam_dynSubstList true defPure allAdts hwScrubSf hNewCondSf
  have hCondFullScrub : EvalPureTrue allAdts (eraseDefs allDefs)
      (dynSubstList allAdts (w :: scrubVcEnvVals p.1 subVs) (eraseExpr p.2.2.2.1)) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hCondCone
  rw [← dynSubstList_cons_eq_scrub_of_pure w subVs hNewCondPure, hPruneConsEq w] at hCondFullScrub
  exact hCondFullScrub

def RawVc.FilteredCastSafeProp (allAdts : Adts) (allDefs : DynDefs) (defPure : Nat → Bool) (raw : RawVc) : Prop :=
  let filtEnv := filterEnvPureRhs allAdts defPure raw.rawEnv
  let pureFacts := filterPurePathFacts allAdts raw.rawEnv defPure raw.rawPathFacts
  ∀ (rawVs : List DynExpr),
    rawVs.length = raw.rawEnv.length →
    FullBindersHold allAdts allDefs filtEnv rawVs filtEnv rawVs →
    FullPathFactsHold allAdts allDefs rawVs pureFacts →
    if raw.isValStoreFree then
      EvalPureTrue allAdts allDefs
        (dynSubstList allAdts rawVs (.let_ (eraseExpr raw.valExpr) (eraseExpr raw.condOnBvar0Expr)))
    else
      ∀ (w : DynExpr),
        FullValPredHolds allAdts allDefs raw.rawEnv rawVs raw.rawActualPred w →
        EvalPureTrue allAdts allDefs
          (dynSubstList allAdts (w :: rawVs) (eraseExpr raw.condOnBvar0Expr))

def RawVc.CastSafeProp (allAdts : Adts) (allDefs : DynDefs) (raw : RawVc) : Prop :=
  ∀ (rawVs : List DynExpr),
    rawVs.length = raw.rawEnv.length →
    FullBindersHold allAdts allDefs raw.rawEnv rawVs raw.rawEnv rawVs →
    FullPathFactsHold allAdts allDefs rawVs raw.rawPathFacts →
    if raw.isValStoreFree then
      EvalPureTrue allAdts allDefs
        (dynSubstList allAdts rawVs (.let_ (eraseExpr raw.valExpr) (eraseExpr raw.condOnBvar0Expr)))
    else
      ∀ (w : DynExpr),
        FullValPredHolds allAdts allDefs raw.rawEnv rawVs raw.rawActualPred w →
        EvalPureTrue allAdts allDefs
          (dynSubstList allAdts (w :: rawVs) (eraseExpr raw.condOnBvar0Expr))

theorem optimizeVc_filtered_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {raw : RawVc}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DynDefsStoreFreeOn (eraseDefs allDefs) defPure)
    (hRawValEq : raw.isValStoreFree = isExprPureInVcEnv allAdts raw.rawEnv defPure 0 raw.valExpr)
    (hRawPredEq : raw.isPredicateStoreFree =
      (isExprPureInVcEnv allAdts raw.rawEnv defPure 1 raw.condOnBvar0Expr &&
        (raw.isValStoreFree || isPureValPredSpec raw.rawActualPred)))
    (hPredPure : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).isPredicateStoreFree = true)
    (hCastSafeProp : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).CastSafeProp) :
    RawVc.FilteredCastSafeProp allAdts (eraseDefs allDefs) defPure raw := by
  have hOptEq :
      optimizeVc allAdts allAdtsArr allDefsArr defPure raw =
      buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
        raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
        raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred := by
    unfold buildGeneratedVcItem
    cases raw
    dsimp only at hRawValEq hRawPredEq ⊢
    subst hRawValEq
    subst hRawPredEq
    rfl
  intro rawVs hVsLen hFiltBinders hFiltFacts
  have hPredPure' := hPredPure; rw [hOptEq] at hPredPure'
  have hCastSafeProp' := hCastSafeProp; rw [hOptEq] at hCastSafeProp'
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq allAdts allAdtsArr allDefsArr defPure raw
  have hValField : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).isValStoreFree = raw.isValStoreFree := by
    rw [hOptFields]
  cases hVal : raw.isValStoreFree
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hValImpure' :
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
          raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
          raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred).isValStoreFree = false := by
      rw [← hOptEq, hValField, hVal]
    intro w hwPred
    exact vcGen_denote_implies_cond_evalPureTrue
      hAdts hDefs hDefsPure hPredPure' hValImpure' hCastSafeProp'
      hVsLen hFiltBinders hFiltFacts hwPred
  · simp only [↓reduceIte]
    have hValPure' :
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
          raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
          raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred).isValStoreFree = true := by
      rw [← hOptEq, hValField, hVal]
    exact vcGen_denote_implies_evalPureTrue
      hAdts hDefs hDefsPure hPredPure' hValPure' hCastSafeProp'
      hVsLen hFiltBinders hFiltFacts

theorem optimizeVc_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {raw : RawVc}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DynDefsStoreFreeOn (eraseDefs allDefs) defPure)
    (hRawValEq : raw.isValStoreFree = isExprPureInVcEnv allAdts raw.rawEnv defPure 0 raw.valExpr)
    (hRawPredEq : raw.isPredicateStoreFree =
      (isExprPureInVcEnv allAdts raw.rawEnv defPure 1 raw.condOnBvar0Expr &&
        (raw.isValStoreFree || isPureValPredSpec raw.rawActualPred)))
    (hPredPure : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).isPredicateStoreFree = true)
    (hCastSafeProp : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).CastSafeProp) :
    RawVc.CastSafeProp allAdts (eraseDefs allDefs) raw := by
  have hFilt := optimizeVc_filtered_sound hAdts hDefs hDefsPure hRawValEq hRawPredEq hPredPure hCastSafeProp
  intro rawVs hVsLen hBinders hPathFacts
  obtain ⟨hFiltBinders, _, _⟩ := filterEnvPureRhs_sound allAdts (eraseDefs allDefs) defPure raw.rawEnv rawVs hBinders
  obtain ⟨hFiltFacts, _, _⟩ := filterPurePathFacts_sound allAdts (eraseDefs allDefs) defPure raw.rawEnv rawVs raw.rawPathFacts hPathFacts
  exact hFilt rawVs hVsLen hFiltBinders hFiltFacts

def directChildren : Expr → List Expr
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => []
  | .lam _ body => [body]
  | .methVal _ fnBody => [fnBody]
  | .tyLam body => [body]
  | .let_ _ val body | .checkedCast _ _ val body | .skippedCast _ _ val body => [val, body]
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

private theorem mem_foldr_append {α : Type} :
    ∀ {xss : List (List α)} {xs : List α} {x : α},
      xs ∈ xss → x ∈ xs → x ∈ xss.foldr (· ++ ·) []
  | _ :: _, _, _, .head _, hx => List.mem_append_left _ hx
  | _ :: _, _, _, .tail _ hxs, hx => List.mem_append_right _ (mem_foldr_append hxs hx)

private theorem getElem?_of_mem_zip {α β : Type} :
    ∀ {as : List α} {bs : List β} {a : α} {b : β},
      (a, b) ∈ as.zip bs → ∃ k : Nat, as[k]? = some a ∧ bs[k]? = some b
  | [], _, _, _, h => by simp [List.zip_nil_left] at h
  | _ :: _, [], _, _, h => by simp [List.zip_nil_right] at h
  | _ :: _, _ :: _, _, _, h => by
    dsimp only [List.zip, List.zipWith] at h
    rcases List.mem_cons.mp h with heq | htl
    · cases heq; exact ⟨0, rfl, rfl⟩
    · obtain ⟨k, hk1, hk2⟩ := getElem?_of_mem_zip htl
      exact ⟨k + 1, hk1, hk2⟩

private theorem getElem?_of_mem_enumList {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : (i, x) ∈ enumList xs) : xs[i]? = some x ∧ ∃ hLt : i < xs.length, xs[i] = x := by
  obtain ⟨k, hkRange, hkXs⟩ := getElem?_of_mem_zip h
  rw [List.getElem?_eq_some_iff] at hkRange
  rcases hkRange with ⟨hkLt, hkVal⟩
  rw [List.length_range] at hkLt
  rw [List.getElem_range] at hkVal
  subst hkVal
  have hkXs' := hkXs
  rw [List.getElem?_eq_some_iff] at hkXs'
  rcases hkXs' with ⟨hLt, hElem⟩
  exact ⟨hkXs, hLt, hElem⟩

theorem exprAtAstPath_isSubExprOf :
    ∀ (p : AstPath) (e target : Expr),
      exprAtAstPath p e = some target →
      IsSubExprOf target e
  | [], _, _, h => by
    simp only [exprAtAstPath, Option.some.injEq] at h
    subst h
    exact .refl
  | idx :: rest, e, target, h => by
    cases e with
    | tableLit _ _ _ rows =>
      cases rest with
      | nil => simp [exprAtAstPath] at h
      | cons c rest' =>
        unfold exprAtAstPath at h
        cases hr : rows[idx]? with
        | none => simp [hr] at h
        | some row =>
          cases hc : row[c]? with
          | none => simp [hr, hc] at h
          | some cell =>
            simp only [hr, Option.bind_some, hc] at h
            exact .step
              (mem_foldr_append (List.mem_of_getElem? hr) (List.mem_of_getElem? hc))
              (exprAtAstPath_isSubExprOf rest' cell target h)
    | bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
      simp [exprAtAstPath] at h
    | lam _ x | methVal _ x | tyLam x | keyLam _ x | rowLam _ x
    | tyApp x _ | keyApp x _ | rowApp x _ | fold _ x | unfold x
    | tupleGet x _ | instFields x _ | getField x _ | getFieldDirect x _
    | rowColCount x | tableEmpty1 x _ | tableEmptyFromRow x | tableLen x | tableColCount x | tableEmpty x
    | allocRef _ x | deref x | rawArrayLen x | isAdt _ x | isVariant _ _ x | sub x _ | raise x =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest x target h)
      · simp [h0] at h
    | rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
    | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
    | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
    | asTag _ a b | let_ _ a b | seq a b | tryCatch a b | checkedCast _ _ a b | skippedCast _ _ a b =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest a target h)
      · by_cases h1 : idx == 1
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1] at h
          exact .step (.tail _ (.head _)) (exprAtAstPath_isSubExprOf rest b target h)
        · simp [h0, h1] at h
    | tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c
    | rawArraySet a b c | if_ a b c =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest a target h)
      · by_cases h1 : idx == 1
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1] at h
          exact .step (.tail _ (.head _)) (exprAtAstPath_isSubExprOf rest b target h)
        · by_cases h2 : idx == 2
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, h2] at h
            exact .step (.tail _ (.tail _ (.head _))) (exprAtAstPath_isSubExprOf rest c target h)
          · simp [h0, h1, h2] at h
    | recLam _ bs _ _ =>
      unfold exprAtAstPath at h
      cases hb : bs[idx]? with
      | none => simp [hb] at h
      | some ce =>
        simp only [hb] at h
        exact .step (List.mem_of_getElem? hb) (exprAtAstPath_isSubExprOf rest ce target h)
    | letrec _ bs b =>
      unfold exprAtAstPath at h
      by_cases hlt : idx < bs.length
      · simp only [hlt, ↓reduceIte] at h
        cases hb : bs[idx]? with
        | none => simp [hb] at h
        | some ce =>
          simp only [hb] at h
          exact .step (.tail _ (List.mem_of_getElem? hb)) (exprAtAstPath_isSubExprOf rest ce target h)
      · by_cases heq : idx == bs.length
        · simp only [hlt, ↓reduceIte, heq] at h
          exact .step (.head _) (exprAtAstPath_isSubExprOf rest b target h)
        · simp [hlt, heq] at h
    | tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
      unfold exprAtAstPath at h
      cases he : es[idx]? with
      | none => simp [he] at h
      | some ce =>
        simp only [he] at h
        exact .step (List.mem_of_getElem? he) (exprAtAstPath_isSubExprOf rest ce target h)
    | record _ fs | rowLit _ fs =>
      unfold exprAtAstPath at h
      cases hf : fs[idx]? with
      | none => simp [hf] at h
      | some kv =>
        simp only [hf, Option.map_some] at h
        exact .step (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_getElem? hf))
          (exprAtAstPath_isSubExprOf rest kv.2 target h)
    | recExtend base updates =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest base target h)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        cases hu : updates[idx - 1]? with
        | none => simp [hu] at h
        | some kv =>
          simp only [hu, Option.map_some] at h
          exact .step (.tail _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_getElem? hu)))
            (exprAtAstPath_isSubExprOf rest kv.2 target h)
    | tableRow tbl args | tableSelect tbl args | app tbl args =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest tbl target h)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : args[idx - 1]? with
        | none => simp [ha] at h
        | some ce =>
          simp only [ha] at h
          exact .step (.tail _ (List.mem_of_getElem? ha)) (exprAtAstPath_isSubExprOf rest ce target h)
    | cases_ _ _ _ scrut brs elseBr =>
      unfold exprAtAstPath at h
      by_cases h0 : idx == 0
      · simp only [h0, ↓reduceIte] at h
        exact .step (.head _) (exprAtAstPath_isSubExprOf rest scrut target h)
      · by_cases hlt : idx - 1 < brs.length
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, hlt] at h
          cases hbr : brs[idx - 1]? with
          | none => simp [hbr] at h
          | some vb =>
            simp only [hbr, Option.map_some] at h
            exact .step
              (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_getElem? hbr))))
              (exprAtAstPath_isSubExprOf rest vb.2 target h)
        · by_cases helse : idx == brs.length + 1
          · simp only [h0, Bool.false_eq_true, ↓reduceIte, hlt, helse] at h
            cases elseBr with
            | none => simp at h
            | some eb =>
              exact .step (.tail _ (List.mem_append_right _ (.head _)))
                (exprAtAstPath_isSubExprOf rest eb target h)
          · simp [h0, hlt, helse] at h

theorem moduleExprAtAstPath_inLeafModule
    {p : AstPath} {u : ModuleUnit} {target : Expr}
    (h : moduleExprAtAstPath p u = some target) :
    InLeafModule u target := by
  unfold moduleExprAtAstPath at h
  match p with
  | 0 :: dIdx :: fIdx :: rest =>
    cases hd : u.decls[dIdx]? with
    | none => simp [hd] at h
    | some decl =>
      cases decl with
      | valDecl _ _ => simp [hd] at h
      | funGroup fds =>
        cases hf : fds[fIdx]? with
        | none => simp [hd, hf] at h
        | some fd =>
          simp only [hd, hf] at h
          exact Or.inl ⟨fds, List.mem_of_getElem? hd, fd, List.mem_of_getElem? hf,
            exprAtAstPath_isSubExprOf rest fd.body target h⟩
  | 1 :: dIdx :: rest =>
    cases hd : u.decls[dIdx]? with
    | none => simp [hd] at h
    | some decl =>
      cases decl with
      | funGroup _ => simp [hd] at h
      | valDecl ty init =>
        simp only [hd] at h
        exact Or.inr (Or.inl ⟨ty, init, List.mem_of_getElem? hd,
          exprAtAstPath_isSubExprOf rest init target h⟩)
  | 2 :: rest =>
    cases hm : u.main with
    | none => simp [hm] at h
    | some mt =>
      rcases mt with ⟨mainExpr, mainTy⟩
      simp only [hm] at h
      exact Or.inr (Or.inr ⟨mainExpr, mainTy, hm,
        exprAtAstPath_isSubExprOf rest mainExpr target h⟩)
  | [] | [0] | [0, _] | [1] | (_ + 3) :: _ =>
    simp at h

def RawVcOriginIn
    (Δ : Adts) (R : Refines) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop) (raw : RawVc) : Prop :=
  ∃ (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
    (predIdx : Nat) (origLbl : PString),
    (R[rId]?).bind (·.predDefIdx) = some predIdx ∧
    raw.isValStoreFree = isExprPureInVcEnv Δ raw.rawEnv defPure 0 raw.valExpr ∧
    raw.isPredicateStoreFree =
      (isExprPureInVcEnv Δ raw.rawEnv defPure 1 raw.condOnBvar0Expr &&
        (raw.isValStoreFree || isPureValPredSpec raw.rawActualPred)) ∧
    atRootPath raw.castPath
      (.checkedCast (.refine rId rArgs rValArgs raw.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr)

private def RawVcListOriginIn
    (Δ : Adts) (R : Refines) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop) (st : Nat × List RawVc) : Prop :=
  ∀ raw ∈ st.2, RawVcOriginIn Δ R defPure atRootPath raw

private theorem collectRawVcsInExprFuel_origin
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop) :
    ∀ (fuel : Nat)
      (tvars : Nat)
      (ΓK ΓR : List (List ColKey))
      (Γ : List Ty)
      (env : List VcBinderEntry)
      (pathFacts : List VcPathFact)
      (e : Expr)
      (st : Nat × List RawVc)
      (curAbsPath : AstPath),
      (∀ rel t, exprAtAstPath rel e = some t → atRootPath (curAbsPath ++ rel) t) →
      RawVcListOriginIn Δ R defPure atRootPath st →
      RawVcListOriginIn Δ R defPure atRootPath
        (collectRawVcsInExprFuel fuel Δ R D defPure tvars ΓK ΓR Γ env pathFacts e st curAbsPath)
  | 0, _, _, _, _, _, _, _, _, _, _, hst => hst
  | fuel + 1, tvars, ΓK, ΓR, Γ, env, pathFacts, e, st, curAbsPath, hat, hst => by
    let P := RawVcListOriginIn Δ R defPure atRootPath
    unfold collectRawVcsInExprFuel
    refine ite_inv P (!exprHasRefineCast e) hst ?_
    dsimp only
    have hChild :
        ∀ (idx : Nat) (tD : Nat) (gK gR : List (List ColKey)) (gV : List Ty)
          (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr)
          (cur : Nat × List RawVc),
          (∀ rel, exprAtAstPath (idx :: rel) e = exprAtAstPath rel ce) →
          P cur →
          P (collectRawVcsInExprFuel fuel Δ R D defPure tD gK gR gV ev pfs ce cur (curAbsPath ++ [idx])) :=
      fun idx tD gK gR gV ev pfs ce cur hStep hcur =>
        collectRawVcsInExprFuel_origin Δ R D defPure atRootPath fuel tD gK gR gV ev pfs ce cur (curAbsPath ++ [idx])
          (fun rel t ht => by
            rw [List.append_assoc]
            exact hat (idx :: rel) t (by rw [hStep]; exact ht))
          hcur
    cases e
    case skippedCast _ _ valExpr _ =>
      exact hChild 0 _ _ _ _ _ _ valExpr st (fun _ => rfl) hst
    case checkedCast castTy origLbl valExpr condExpr =>
      cases castTy with
      | refine rId rArgs rValArgs unfolded =>
        dsimp only
        cases hPred : (R[rId]?).bind (·.predDefIdx) with
        | some predIdx =>
          dsimp only
          refine hChild 0 _ _ _ _ _ _ valExpr _ (fun _ => rfl) ?_
          intro raw hraw
          rcases List.mem_cons.mp hraw with rfl | htl
          · refine ⟨rId, rArgs, rValArgs, predIdx, origLbl, hPred, rfl, rfl, ?_⟩
            have h0 := hat [] (.checkedCast (.refine rId rArgs rValArgs unfolded) origLbl valExpr condExpr) rfl
            rw [List.append_nil] at h0
            exact h0
          · exact hst raw htl
        | none =>
          dsimp only
          exact hChild 1 _ _ _ _ _ _ condExpr _ (fun _ => rfl)
            (hChild 0 _ _ _ _ _ _ valExpr st (fun _ => rfl) hst)
      | _ =>
        exact hChild 1 _ _ _ _ _ _ condExpr _ (fun _ => rfl)
          (hChild 0 _ _ _ _ _ _ valExpr st (fun _ => rfl) hst)
    case bvar _ | gvar _ | lit _ | refVal _ | arrVal _ | allocUninit _ =>
      exact hst
    case lam _ body =>
      exact hChild 0 _ _ _ _ _ _ body st (fun _ => rfl) hst
    case methVal _ fnBody =>
      exact hChild 0 _ _ _ _ _ _ fnBody st (fun _ => rfl) hst
    case tyLam body =>
      exact hChild 0 _ _ _ _ _ _ body st (fun _ => rfl) hst
    case keyLam _ body =>
      exact hChild 0 _ _ _ _ _ _ body st (fun _ => rfl) hst
    case rowLam _ body =>
      exact hChild 0 _ _ _ _ _ _ body st (fun _ => rfl) hst
    case let_ _ val body =>
      exact hChild 1 _ _ _ _ _ _ body _ (fun _ => rfl)
        (hChild 0 _ _ _ _ _ _ val st (fun _ => rfl) hst)
    case if_ c t eb =>
      exact hChild 2 _ _ _ _ _ _ eb _ (fun _ => rfl)
        (hChild 1 _ _ _ _ _ _ t _ (fun _ => rfl)
          (hChild 0 _ _ _ _ _ _ c st (fun _ => rfl) hst))
    case cases_ adtId tyArgs retTy scrut branches elseBr =>
      have hBrs : P ((enumList branches).foldl (fun stCur (bi, (varIdx, brBody)) =>
          let vdecl? := Δ[adtId]?.bind (fun d => d.variants[varIdx]?)
          let inst := match vdecl? with | some vd => instantiateVariantFields vd tyArgs | none => []
          let m := inst.length
          let hasMutField := match vdecl? with
            | some vd => vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
            | none => false
          let shiftedInst := inst.map (shiftValTy m)
          let Γ_br := shiftedInst ++ Γ.map (shiftValTy m)
          let env' := env.map (shiftBinderEntry Δ m)
          let pfsShift := pathFacts.map (shiftPathFact Δ m)
          let pfs' :=
            if hasMutField then pfsShift
            else pfsShift ++ [.casesMatch (vcShiftExpr Δ m scrut) adtId varIdx tyArgs (List.range m)]
          let fieldEntries : List VcBinderEntry :=
            shiftedInst.map (fun ft =>
              let ipr := hasMutField || isPolyOrRefCoreTy ft
              { isUserBinder := true
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R ft
                letRhs? := none })
          collectRawVcsInExprFuel fuel Δ R D defPure tvars ΓK ΓR Γ_br (fieldEntries ++ env') pfs'
            brBody stCur (curAbsPath ++ [bi + 1]))
          (collectRawVcsInExprFuel fuel Δ R D defPure tvars ΓK ΓR Γ env pathFacts scrut st (curAbsPath ++ [0]))) :=
        foldl_inv P _ (enumList branches) _ (hChild 0 _ _ _ _ _ _ scrut st (fun _ => rfl) hst)
          (fun cur p hp hcur => by
            rcases p with ⟨bi, varIdx, brBody⟩
            obtain ⟨_, hLt, hElem⟩ := getElem?_of_mem_enumList hp
            exact hChild (bi + 1) _ _ _ _ _ _ brBody cur
              (fun rel => by simp [exprAtAstPath, hLt, hElem]) hcur)
      cases elseBr with
      | none => exact hBrs
      | some eb =>
        exact hChild (branches.length + 1) _ _ _ _ _ _ eb _
          (fun rel => by simp [exprAtAstPath]) hBrs
    case letrec sigs bodies body =>
      refine hChild bodies.length _ _ _ _ _ _ body _
        (fun rel => by simp [exprAtAstPath]) ?_
      exact foldl_inv P _ (enumList bodies) _ hst (fun cur p hp hcur => by
        rcases p with ⟨bi, bExpr⟩
        obtain ⟨_, hLt, hElem⟩ := getElem?_of_mem_enumList hp
        exact hChild bi _ _ _ _ _ _ bExpr cur
          (fun rel => by simp [exprAtAstPath, hLt, hElem]) hcur)
    case recLam sigs bodies idx pArgs =>
      exact foldl_inv P _ (enumList bodies) _ hst (fun cur p hp hcur => by
        rcases p with ⟨bi, bExpr⟩
        obtain ⟨hGet, _⟩ := getElem?_of_mem_enumList hp
        exact hChild bi _ _ _ _ _ _ bExpr cur
          (fun rel => by simp [exprAtAstPath, hGet]) hcur)
    case record _ fs | rowLit _ fs =>
      exact foldl_inv P _ (enumList fs) _ hst (fun cur p hp hcur => by
        rcases p with ⟨i, k, x⟩
        obtain ⟨hGet, _⟩ := getElem?_of_mem_enumList hp
        exact hChild i _ _ _ _ _ _ x cur
          (fun rel => by simp [exprAtAstPath, hGet]) hcur)
    case recExtend base updates =>
      exact foldl_inv P _ (enumList updates) _ (hChild 0 _ _ _ _ _ _ base st (fun _ => rfl) hst)
        (fun cur p hp hcur => by
          rcases p with ⟨i, k, x⟩
          obtain ⟨hGet, _⟩ := getElem?_of_mem_enumList hp
          exact hChild (i + 1) _ _ _ _ _ _ x cur
            (fun rel => by simp [exprAtAstPath, hGet]) hcur)
    case tableRow tbl args | tableSelect tbl args | app tbl args =>
      exact foldl_inv P _ (enumList args) _ (hChild 0 _ _ _ _ _ _ tbl st (fun _ => rfl) hst)
        (fun cur p hp hcur => by
          rcases p with ⟨i, x⟩
          obtain ⟨hGet, _⟩ := getElem?_of_mem_enumList hp
          exact hChild (i + 1) _ _ _ _ _ _ x cur
            (fun rel => by simp [exprAtAstPath, hGet]) hcur)
    case tableLit _ _ _ rows =>
      exact foldl_inv P _ (enumList rows) _ hst (fun stR pR hpR hstR => by
        rcases pR with ⟨r, row⟩
        obtain ⟨hrGet, _⟩ := getElem?_of_mem_enumList hpR
        exact foldl_inv P _ (enumList row) _ hstR (fun stC pC hpC hstC => by
          rcases pC with ⟨c, cell⟩
          obtain ⟨hcGet, _⟩ := getElem?_of_mem_enumList hpC
          exact collectRawVcsInExprFuel_origin Δ R D defPure atRootPath fuel tvars ΓK ΓR Γ env pathFacts
            cell stC (curAbsPath ++ [r, c])
            (fun rel t ht => by
              rw [List.append_assoc]
              exact hat (r :: c :: rel) t (by simp [exprAtAstPath, hrGet, hcGet, ht]))
            hstC))
    case tuple _ es | rawArrayLit _ es | adtCtor _ _ _ _ es | primApp _ es | eqStep _ _ _ es =>
      exact foldl_inv P _ (enumList es) _ hst (fun cur p hp hcur => by
        rcases p with ⟨i, x⟩
        obtain ⟨hGet, _⟩ := getElem?_of_mem_enumList hp
        exact hChild i _ _ _ _ _ _ x cur
          (fun rel => by simp [exprAtAstPath, hGet]) hcur)
    case tyApp x _ | keyApp x _ | rowApp x _ | fold _ x | unfold x
      | tupleGet x _ | instFields x _ | getField x _ | getFieldDirect x _
      | rowColCount x | tableEmpty1 x _ | tableEmptyFromRow x | tableLen x | tableColCount x | tableEmpty x
      | allocRef _ x | deref x | rawArrayLen x | isAdt _ x | isVariant _ _ x | sub x _ | raise x =>
      exact hChild 0 _ _ _ _ _ _ x st (fun _ => rfl) hst
    case rowLit1 a b | rowGet a b | rowHas a b | rowColNameN a b
      | tableColNameN a b | tableRowN a b | tableAddRow a b | tableStack a b | tableHConcat a b
      | tableDrop a b | setRef a b | rawArrayOf _ a b | rawArrayGet a b
      | asTag _ a b | seq a b | tryCatch a b =>
      exact hChild 1 _ _ _ _ _ _ b _ (fun _ => rfl)
        (hChild 0 _ _ _ _ _ _ a st (fun _ => rfl) hst)
    case tableCell a b c | tableCellIndex a b c | tableReplaceCol a b c | tableRename a b c | rawArraySet a b c =>
      exact hChild 2 _ _ _ _ _ _ c _ (fun _ => rfl)
        (hChild 1 _ _ _ _ _ _ b _ (fun _ => rfl)
          (hChild 0 _ _ _ _ _ _ a st (fun _ => rfl) hst))

private theorem collectRawVcsInExpr_origin
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop)
    (e : Expr) (st : Nat × List RawVc) (curAbsPath : AstPath)
    (hat : ∀ rel t, exprAtAstPath rel e = some t → atRootPath (curAbsPath ++ rel) t)
    (hst : RawVcListOriginIn Δ R defPure atRootPath st) :
    RawVcListOriginIn Δ R defPure atRootPath (collectRawVcsInExpr Δ R D defPure e st curAbsPath) := by
  unfold collectRawVcsInExpr
  exact ite_inv _ (!exprHasRefineCast e) hst
    (collectRawVcsInExprFuel_origin Δ R D defPure atRootPath _ 0 [] [] [] [] [] e st curAbsPath hat hst)

private theorem collectRawVcsInTopDecl_origin
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool)
    (leafUnit : ModuleUnit)
    (st : Nat × List RawVc)
    (dIdx : Nat) (decl : TopDecl)
    (hDeclGet : leafUnit.decls[dIdx]? = some decl)
    (hst : RawVcListOriginIn Δ R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t) st) :
    RawVcListOriginIn Δ R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t)
      (collectRawVcsInTopDecl Δ R D defPure st dIdx decl) := by
  let P := RawVcListOriginIn Δ R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t)
  unfold collectRawVcsInTopDecl
  cases decl with
  | funGroup fds =>
    exact foldl_inv P _ (enumList fds) _ hst (fun cur p hp hcur => by
      rcases p with ⟨fIdx, fd⟩
      obtain ⟨hfGet, _⟩ := getElem?_of_mem_enumList hp
      exact collectRawVcsInExpr_origin Δ R D defPure _ fd.body cur [0, dIdx, fIdx]
        (fun rel t ht => by simp [moduleExprAtAstPath, hDeclGet, hfGet, ht]) hcur)
  | valDecl ty init =>
    exact collectRawVcsInExpr_origin Δ R D defPure _ init st [1, dIdx]
      (fun rel t ht => by simp [moduleExprAtAstPath, hDeclGet, ht]) hst

theorem collectRawVcsInModule_origin
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {raw : RawVc}
    (hMem : raw ∈ collectRawVcsInModule depUnits leafUnit) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    RawVcOriginIn allAdts allRefines (storeFreeDefPred allDefs)
      (fun p t => moduleExprAtAstPath p leafUnit = some t) raw := by
  unfold collectRawVcsInModule at hMem
  dsimp only at hMem
  let env := collectDagEnv depUnits leafUnit
  let P := RawVcListOriginIn env.1 env.2.1 (storeFreeDefPred env.2.2)
    (fun p t => moduleExprAtAstPath p leafUnit = some t)
  have hInit : P (0, []) := fun _ h => by cases h
  have hDecls : P ((enumList leafUnit.decls).foldl
      (fun st (dIdx, decl) => collectRawVcsInTopDecl env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) st dIdx decl)
      (0, [])) :=
    foldl_inv P _ (enumList leafUnit.decls) _ hInit (fun cur p hp hcur => by
      rcases p with ⟨dIdx, decl⟩
      obtain ⟨hdGet, _⟩ := getElem?_of_mem_enumList hp
      exact collectRawVcsInTopDecl_origin env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2)
        leafUnit cur dIdx decl hdGet hcur)
  have hAll : P (match leafUnit.main with
      | some (mainExpr, _) =>
        collectRawVcsInExpr env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) mainExpr
          ((enumList leafUnit.decls).foldl
            (fun st (dIdx, decl) => collectRawVcsInTopDecl env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) st dIdx decl)
            (0, [])) [2]
      | none =>
        (enumList leafUnit.decls).foldl
          (fun st (dIdx, decl) => collectRawVcsInTopDecl env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) st dIdx decl)
          (0, [])) := by
    cases hMain : leafUnit.main with
    | none => exact hDecls
    | some mt =>
      rcases mt with ⟨mainExpr, mainTy⟩
      exact collectRawVcsInExpr_origin env.1 env.2.1 env.2.2 (storeFreeDefPred env.2.2) _
        mainExpr _ [2]
        (fun rel t ht => by simp [moduleExprAtAstPath, hMain, ht]) hDecls
  exact hAll raw (List.mem_reverse.mp hMem)

theorem runVcGenAndElide_vc_origin
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    ∃ (raw : RawVc)
      (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
      (predIdx : Nat) (origLbl : PString),
      raw ∈ collectRawVcsInModule depUnits leafUnit ∧
      (allRefines[rId]?).bind (·.predDefIdx) = some predIdx ∧
      raw.isValStoreFree = isExprPureInVcEnv allAdts raw.rawEnv (storeFreeDefPred allDefs) 0 raw.valExpr ∧
      raw.isPredicateStoreFree =
        (isExprPureInVcEnv allAdts raw.rawEnv (storeFreeDefPred allDefs) 1 raw.condOnBvar0Expr &&
          (raw.isValStoreFree || isPureValPredSpec raw.rawActualPred)) ∧
      raw.baseTy = vc.baseTy ∧
      raw.tyVarCount = vc.tyVarCount ∧
      raw.castPath = vc.castPath ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      InLeafModule leafUnit
        (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      vc = optimizeVc allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw := by
  intro env allAdts allRefines allDefs
  unfold runVcGenAndElide at hMem
  dsimp only at hMem
  split at hMem
  · cases hMem
  · rw [ite_vcs_eq] at hMem
    rcases List.mem_map.mp hMem with ⟨raw, hRawMem, hVcOpt⟩
    have hVcEq := hVcOpt.symm
    obtain ⟨rId, rArgs, rValArgs, predIdx, origLbl, hPred, hValSf, hPredSf, hAtPath⟩ :=
      collectRawVcsInModule_origin hRawMem
    obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq
      allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw
    have hBaseTy : raw.baseTy = vc.baseTy := by rw [hVcEq, hOptFields]
    have hTyVar : raw.tyVarCount = vc.tyVarCount := by rw [hVcEq, hOptFields]
    have hCastPath : raw.castPath = vc.castPath := by rw [hVcEq, hOptFields]
    have hAtPathVc : moduleExprAtAstPath vc.castPath leafUnit =
        some (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) := by
      rw [← hCastPath, ← hBaseTy]; exact hAtPath
    exact ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hPred, hValSf, hPredSf,
      hBaseTy, hTyVar, hCastPath, hAtPathVc, moduleExprAtAstPath_inLeafModule hAtPathVc, hVcEq⟩

theorem runVcGenAndElide_vc_sound
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs)
    (hPredPure : vc.isPredicateStoreFree = true)
    (hCastSafeProp : vc.CastSafeProp) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    let dynDefs := eraseDefs allDefs
    ∃ (raw : RawVc)
      (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
      (predIdx : Nat) (origLbl : PString),
      (allRefines[rId]?).bind (·.predDefIdx) = some predIdx ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      InLeafModule leafUnit
        (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      RawVc.CastSafeProp allAdts dynDefs raw ∧
      (vc.isValStoreFree = true →
        ∀ (rawVs : List DynExpr),
          rawVs.length = raw.rawEnv.length →
          FullBindersHold allAdts dynDefs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts dynDefs rawVs raw.rawPathFacts →
          EvalPureTrue allAdts dynDefs
            (dynSubstList allAdts rawVs (.let_ (eraseExpr raw.valExpr) (eraseExpr raw.condOnBvar0Expr))) ∧
          ∀ (a0 : Nat),
            ∃ (v : DynExpr) (fuelElided fuelCast : Nat),
              isDynVal v = true ∧
              (∀ σ : DynStore,
                evalDynSteps fuelElided allAdts dynDefs σ a0
                  (dynSubstList allAdts rawVs (eraseExpr raw.valExpr)) = .val σ v) ∧
              (∀ σ : DynStore,
                evalDynSteps fuelCast allAdts dynDefs σ a0
                  (dynSubstList allAdts rawVs
                    (eraseExpr
                      (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                        raw.valExpr raw.condOnBvar0Expr))) = .val σ v)) ∧
      (vc.isValStoreFree = false →
        ∀ (rawVs : List DynExpr),
          rawVs.length = raw.rawEnv.length →
          FullBindersHold allAdts dynDefs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts dynDefs rawVs raw.rawPathFacts →
          (∀ w : DynExpr,
            FullValPredHolds allAdts dynDefs raw.rawEnv rawVs raw.rawActualPred w →
            EvalPureTrue allAdts dynDefs
              (dynSubstList allAdts (w :: rawVs) (eraseExpr raw.condOnBvar0Expr))) ∧
          ∀ (σ σ' : DynStore) (a0 a1 : Nat) (v : DynExpr),
            DynStepFnStar allAdts dynDefs σ a0
              (dynSubstList allAdts rawVs (eraseExpr raw.valExpr)) σ' a1 v →
            isDynVal v = true →
            FullValPredHolds allAdts dynDefs raw.rawEnv rawVs raw.rawActualPred v →
            ∃ fuelElided fuelCast : Nat,
              evalDynSteps fuelElided allAdts dynDefs σ a0
                (dynSubstList allAdts rawVs (eraseExpr raw.valExpr)) = .val σ' v ∧
              evalDynSteps fuelCast allAdts dynDefs σ a0
                (dynSubstList allAdts rawVs
                  (eraseExpr
                    (.checkedCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                      raw.valExpr raw.condOnBvar0Expr))) = .val σ' v) := by
  intro env allAdts allRefines allDefs dynDefs
  obtain ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, _, hPred, hValSf, hPredSf,
      _, _, _, hAtPath, hInLeaf, hVcEq⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hPredPure' := hPredPure; rw [hVcEq] at hPredPure'
  have hCastSafeProp' := hCastSafeProp; rw [hVcEq] at hCastSafeProp'
  have hRawCastSafeProp : RawVc.CastSafeProp allAdts dynDefs raw :=
    optimizeVc_sound
      (@List.toList_toArray _ allAdts).symm
      (@List.toList_toArray _ allDefs).symm
      (storeFreeDefPred_sound allDefs)
      hValSf hPredSf hPredPure' hCastSafeProp'
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq
    allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw
  have hValField : vc.isValStoreFree = raw.isValStoreFree := by
    rw [hVcEq, hOptFields]
  refine ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hPred, hAtPath, hInLeaf, hRawCastSafeProp, ?_, ?_⟩
  · intro hValPure rawVs hVsLen hBinders hPathFacts
    have hRawValTrue : raw.isValStoreFree = true := by rw [← hValField]; exact hValPure
    have hEval := hRawCastSafeProp rawVs hVsLen hBinders hPathFacts
    rw [hRawValTrue] at hEval
    simp only [↓reduceIte] at hEval
    exact ⟨hEval, fun a0 => cast_elide_evalDynSteps_sound origLbl hEval a0⟩
  · intro hValImpure rawVs hVsLen hBinders hPathFacts
    have hRawValFalse : raw.isValStoreFree = false := by rw [← hValField]; exact hValImpure
    have hForall := hRawCastSafeProp rawVs hVsLen hBinders hPathFacts
    rw [hRawValFalse] at hForall
    simp only [Bool.false_eq_true, ↓reduceIte] at hForall
    refine ⟨hForall, fun σ σ' a0 a1 v hValEval hvVal hvPred => ?_⟩
    exact impure_cast_elide_evalDynSteps_sound
      (P := FullValPredHolds allAdts dynDefs raw.rawEnv rawVs raw.rawActualPred)
      origLbl
      (val := dynSubstList allAdts rawVs (eraseExpr raw.valExpr))
      (cond := dynSubst allAdts (dynLiftN allAdts 1 (dynSubstEnv rawVs)) (eraseExpr raw.condOnBvar0Expr))
      hValEval
      hvVal
      hvPred
      (fun w hwPred => by
        rw [dynSubstList_singleton_dynLiftN_dynSubstEnv]
        exact hForall w hwPred)

end StaticPyretVerify
