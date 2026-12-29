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

theorem PureRed.congr_refineCast_val {Δ : Adts} {D : Defs}
    {a0 a1 : Nat} {ty : Ty} {lbl : PString} {v v' cond : Expr}
    (h : PureRed Δ D a0 v a1 v') :
    PureRed Δ D a0 (.refineCast ty lbl v cond) a1 (.refineCast ty lbl v' cond) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.congr_refineCheck_cond {Δ : Adts} {D : Defs}
    {a0 a1 : Nat} {ty : Ty} {lbl : PString} {v c c' : Expr}
    (hv : isVal v = true)
    (h : PureRed Δ D a0 c a1 c') :
    PureRed Δ D a0 (.refineCheck ty lbl v c) a1 (.refineCheck ty lbl v c') := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hv, hnv, hstep σ]

theorem PureRed.refineCast_true {Δ : Adts} {D : Defs}
    {a0 a1 a2 : Nat} {ty : Ty} {lbl : PString} {val v cond : Expr}
    (hval : PureRed Δ D a0 val a1 v)
    (hv : isVal v = true)
    (hcond : PureRed Δ D a1 (substList Δ [v] cond) a2 (.lit (.bool true))) :
    PureRed Δ D a0 (.refineCast ty lbl val cond) a2 v := by
  have hCheck : PureRed Δ D a1 (.refineCheck ty lbl v (substList Δ [v] cond)) a2 v :=
    (PureRed.congr_refineCheck_cond hv hcond).trans
      (PureRed.single rfl (fun σ => by simp [stepFn, hv, isVal]))
  refine (PureRed.congr_refineCast_val hval).trans ?_
  exact .head rfl (fun σ => by simp [stepFn, hv]) hCheck

theorem cast_elide_evalPureTrue_sound {Δ : Adts} {D : Defs}
    {letTy castTy : Ty} (lbl : PString) {val cond : Expr}
    (hvc : EvalPureTrue Δ D (.let_ letTy val cond)) (a0 : Nat) :
    ∃ a1 a2 v,
      isVal v = true ∧
      PureRed Δ D a0 val a1 v ∧
      PureRed Δ D a0 (.refineCast castTy lbl val cond) a2 v := by
  obtain ⟨a2, hlet⟩ := hvc a0
  obtain ⟨a1, v, hv, hval, hcond⟩ := PureRed.let_inv_val hlet rfl
  exact ⟨a1, a2, v, hv, hval, PureRed.refineCast_true hval hv hcond⟩

theorem cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {letTy castTy : Ty} (lbl : PString) {val cond : Expr}
    (hvc : EvalPureTrue Δ D (.let_ letTy val cond)) (a0 : Nat) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store, evalSteps fuelElided Δ D σ a0 val = .val σ v) ∧
      (∀ σ : Store, evalSteps fuelCast Δ D σ a0 (.refineCast castTy lbl val cond) = .val σ v) := by
  obtain ⟨a1, a2, v, hv, hval, hcast⟩ := cast_elide_evalPureTrue_sound lbl hvc a0
  obtain ⟨f1, hf1⟩ := PureRed.to_evalSteps hval hv
  obtain ⟨f2, hf2⟩ := PureRed.to_evalSteps hcast hv
  exact ⟨v, f1, f2, hv, hf1, hf2⟩

theorem StepFnStar.congr_refineCast_val {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {ty : Ty} {lbl : PString} {v v' cond : Expr}
    (h : StepFnStar Δ D σ a0 v σ' a1 v') :
    StepFnStar Δ D σ a0 (.refineCast ty lbl v cond) σ' a1 (.refineCast ty lbl v' cond) := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hnv, hstep]

theorem StepFnStar.congr_refineCheck_cond {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a0 a1 : Nat} {ty : Ty} {lbl : PString} {v c c' : Expr}
    (hv : isVal v = true)
    (h : StepFnStar Δ D σ a0 c σ' a1 c') :
    StepFnStar Δ D σ a0 (.refineCheck ty lbl v c) σ' a1 (.refineCheck ty lbl v c') := by
  induction h with
  | refl => exact .refl _ _ _
  | head hnv hstep _ ih =>
    refine .head rfl ?_ ih
    simp [stepFn, hv, hnv, hstep]

theorem StepFnStar.refineCast_val_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {ty : Ty} {lbl : PString} {v cond res : Expr}
    (hv : isVal v = true)
    (hrest : StepFnStar Δ D σ a1 (.refineCheck ty lbl v (substList Δ [v] cond)) σ' a2 res) :
    StepFnStar Δ D σ a1 (.refineCast ty lbl v cond) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.refineCast ty lbl v cond) =
      some (σ, a1, .step (.refineCheck ty lbl v (substList Δ [v] cond))) := by
    simp [stepFn, hv]
  exact .head rfl hs hrest

theorem StepFnStar.refineCheck_true_step {Δ : Adts} {D : Defs}
    {σ σ' : Store} {a1 a2 : Nat} {ty : Ty} {lbl : PString} {v res : Expr}
    (hv : isVal v = true)
    (hrest : StepFnStar Δ D σ a1 v σ' a2 res) :
    StepFnStar Δ D σ a1 (.refineCheck ty lbl v (.lit (.bool true))) σ' a2 res := by
  have hs : stepFn Δ D σ a1 (.refineCheck ty lbl v (.lit (.bool true))) = some (σ, a1, .step v) := by
    simp [stepFn, hv, isVal]
  exact .head rfl hs hrest

theorem impure_cast_elide_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} (lbl : PString) {val cond : Expr}
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ a2 : Nat,
      StepFnStar Δ D σ a0 (.refineCast ty lbl val cond) σ' a2 v := by
  obtain ⟨a2, hcondPure⟩ := hvc v hPv a1
  refine ⟨a2, ?_⟩
  refine (StepFnStar.congr_refineCast_val hval).trans ?_
  refine StepFnStar.refineCast_val_step hv ?_
  refine (StepFnStar.congr_refineCheck_cond hv (hcondPure.to_stepFnStar σ')).trans ?_
  exact StepFnStar.refineCheck_true_step hv (.refl σ' a2 v)

theorem impure_cast_elide_evalSteps_sound {Δ : Adts} {D : Defs}
    {P : Expr → Prop} {ty : Ty} (lbl : PString) {val cond : Expr}
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hval : StepFnStar Δ D σ a0 val σ' a1 v)
    (hv : isVal v = true)
    (hPv : P v)
    (hvc : ∀ w, P w → EvalPureTrue Δ D (substList Δ [w] cond)) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided Δ D σ a0 val = .val σ' v ∧
      evalSteps fuelCast Δ D σ a0 (.refineCast ty lbl val cond) = .val σ' v := by
  obtain ⟨a2, hcast⟩ := impure_cast_elide_sound lbl hval hv hPv hvc
  obtain ⟨f1, hf1⟩ := hval.to_evalSteps hv
  obtain ⟨f2, hf2⟩ := hcast.to_evalSteps hv
  exact ⟨f1, f2, hf1, hf2⟩

structure WfVcEnvVal
    (allAdts : Adts) (allDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone) (v : Expr) : Prop where
  is_val : isVal v = true
  store_free : rtStoreFree defPure v = true
  cone_refs : coneSimRefs allAdts.length allDefs.length cone v = true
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
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b
  | .refineCast _ _ a b | .refineCheck _ _ a b =>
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
  | .asTag _ a b, h | .let_ _ a b, h | .seq a b, h | .tryCatch a b, h
  | .refineCast _ _ a b, h | .refineCheck _ _ a b, h => by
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
    (h : WfClosedPureVal allAdts defPure v) (allDefs : Defs) (cone : ReachableCone) :
    WfVcEnvVal allAdts allDefs defPure cone v :=
  { is_val := h.is_val
    store_free := h.store_free
    cone_refs := noCodeRefs_implies_coneSimRefs allAdts.length allDefs.length cone v h.no_code_refs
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
    {allAdts : Adts} {allDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone} :
    ∀ {vs : List Expr},
      (∀ v ∈ vs, WfVcEnvVal allAdts allDefs defPure cone v) →
      exprListStoreFreeParam true defPure vs = true
  | [], _ => rfl
  | v :: vs, h => by
    dsimp only [exprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨(h v List.mem_cons_self).store_free,
      wfVcEnvVal_list_storeFree (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

private theorem wfVcEnvVal_list_coneSimRefs
    {allAdts : Adts} {allDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone} :
    ∀ {vs : List Expr},
      (∀ v ∈ vs, WfVcEnvVal allAdts allDefs defPure cone v) →
      coneSimRefsList allAdts.length allDefs.length cone vs = true
  | [], _ => rfl
  | v :: vs, h => by
    dsimp only [coneSimRefsList]
    rw [Bool.and_eq_true]
    exact ⟨(h v List.mem_cons_self).cone_refs,
      wfVcEnvVal_list_coneSimRefs (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

private theorem wfVcEnvVal_cone_closed
    {allAdts : Adts} {allDefs : Defs} {defPure : Nat → Bool} {cone : ReachableCone}
    (hCone : ValidClosedCone allAdts allDefs cone)
    {vs : List Expr}
    (hWf : ∀ v ∈ vs, WfVcEnvVal allAdts allDefs defPure cone v) :
    ∀ vc ∈ vs.map (remapConeExpr cone), rename (coneVcAdts cone) (fun j => j + 1) vc = vc := by
  intro vc hvc
  rcases List.mem_map.mp hvc with ⟨v, hvMem, rfl⟩
  have hw := hWf v hvMem
  rw [remapConeExpr_rename hCone (fun j => j + 1) v hw.cone_refs, hw.val_closed]

private theorem ite_lift_prop {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases ‹Decidable c› with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

theorem optimizeVc_eq
    (Δ : Adts) (allAdts : Array AdtDecl) (allDefs : Array DefEntry) (defPure : Nat → Bool)
    (raw : RawVc) :
    let p := pruneDeadAnonBinders Δ (filterEnvPureRhs defPure raw.rawEnv) (filterPurePathFacts defPure raw.rawPathFacts)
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
    let p := pruneDeadAnonBinders Δ (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure valExpr) valExpr condExpr rawPred
    let s := collectVcConeSeeds (exprStoreFreeGiven defPure valExpr) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
    ∃ vcHash leanModuleName leanVcSource,
      buildGeneratedVcItem Δ allAdts allDefs defPure siteId castPath tyVarCount rawEnv rawPathFacts baseTy valExpr condExpr rawPred =
      { siteId := siteId
        castPath := castPath
        vcHash := vcHash
        leanModuleName := leanModuleName
        leanVcSource := leanVcSource
        isPredicateStoreFree := exprStoreFreeGiven defPure condExpr
        isValStoreFree := exprStoreFreeGiven defPure valExpr
        tyVarCount := tyVarCount
        baseTy := baseTy
        actualPred := p.2.2.2.2
        cone := collectReachableCone allAdts allDefs s.1 s.2.1 s.2.2.1 s.2.2.2
        binders := p.1
        pathFacts := p.2.1
        valExpr := p.2.2.1
        condOnBvar0Expr := p.2.2.2.1 } :=
  optimizeVc_eq Δ allAdts allDefs defPure _

theorem vcGen_denote_implies_evalPureTrue_fullOpen
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty} {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
          rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts allDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts allDefs τs rawVs rawPathFacts) :
    EvalPureTrue allAdts allDefs (fullOpenExpr allAdts τs rawVs (.let_ baseTy origValExpr origCondExpr)) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
    rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  let p := pruneDeadAnonBinders allAdts (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
    (exprStoreFreeGiven defPure origValExpr) origValExpr origCondExpr rawActualPred
  let s := collectVcConeSeeds (exprStoreFreeGiven defPure origValExpr) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr allDefsArr defPure
    siteId castPath tyVarCount rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  have hCondPure0 : exprStoreFreeGiven defPure origCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h; exact h
  have hValPure0 : exprStoreFreeGiven defPure origValExpr = true := by
    have h := hValPure; rw [hVcEq] at h; exact h
  have hConeEq : vc.cone = collectReachableCone allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hValExprEq : vc.valExpr = p.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hBaseTyEq : vc.baseTy = baseTy := by dsimp only [vc]; rw [hVcEq]
  have hTyVarEq : vc.tyVarCount = tyVarCount := by dsimp only [vc]; rw [hVcEq]
  obtain ⟨hFiltBinders, hFiltRhsSf, _⟩ :=
    filterEnvPureRhs_sound allAdts allDefs defPure τs rawEnv rawVs hBinders
  obtain ⟨hFiltFacts, hFiltIfSf, hFiltCasesSf⟩ :=
    filterPurePathFacts_sound allAdts allDefs defPure τs rawVs rawPathFacts hPathFacts
  have hVsFiltLen : rawVs.length = (filterEnvPureRhs defPure rawEnv).length := by
    rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, hSubMem, hPruneBinders, hPruneFacts,
      hPruneRhsSf, hPruneIfSf, hPruneCasesSf, hPruneValSf, hPruneCondSf, hPruneLetEq, _, _⟩ :=
    pruneDeadAnonBinders_sound allAdts allDefs defPure τs
      (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure origValExpr) baseTy origValExpr origCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  have hSubWf : ∀ v ∈ subVs, WfVcEnvVal allAdts allDefs defPure vc.cone v :=
    fun v hv => hVsWf v (hSubMem v hv)
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2, coneSimRefs allAdts.length allDefs.length vc.cone e = true :=
    fun e he => coneExprRefsIn_implies_coneSimRefs allAdts.length allDefs.length vc.cone e (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, hValSeed, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem (exprStoreFreeGiven defPure origValExpr) baseTy
      p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hSubSf : exprListStoreFreeParam true defPure subVs = true := wfVcEnvVal_list_storeFree hSubWf
  have hSubRefs : coneSimRefsList allAdts.length allDefs.length vc.cone subVs = true :=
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
  have hLetRef : coneSimRefs allAdts.length allDefs.length vc.cone (.let_ baseTy p.2.2.1 p.2.2.2.1) = true := by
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
  have hGoalFullPruned : EvalPureTrue allAdts allDefs
      (fullOpenExpr allAdts τs subVs (.let_ baseTy p.2.2.1 p.2.2.2.1)) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hGoalCone
  rw [hPruneLetEq hValPure0] at hGoalFullPruned
  exact hGoalFullPruned

theorem vcGen_denote_implies_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
          rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts allDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts allDefs τs rawVs rawPathFacts) :
    EvalPureTrue allAdts allDefs
      (.let_ (substTyList τs baseTy)
        (substList allAdts rawVs (substTyListExpr τs origValExpr))
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))) := by
  have hEval := vcGen_denote_implies_evalPureTrue_fullOpen
    hAdts hDefs hDefsPure hPredPure hValPure hDenote hτsLen hVsLen hVsWf hBinders hPathFacts
  rw [fullOpenExpr_eq_substTyListExpr allAdts hτsClosed] at hEval
  exact hEval

theorem vcGen_denote_cast_elide_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy castTy : Ty}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (origLbl : PString)
    (a0 : Nat)
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = true)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
          rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts allDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts allDefs τs rawVs rawPathFacts) :
    ∃ (v : Expr) (fuelElided fuelCast : Nat),
      isVal v = true ∧
      (∀ σ : Store,
        evalSteps fuelElided allAdts allDefs σ a0
          (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ v) ∧
      (∀ σ : Store,
        evalSteps fuelCast allAdts allDefs σ a0
          (substList allAdts rawVs
            (substTyListExpr τs (.refineCast castTy origLbl origValExpr origCondExpr))) = .val σ v) := by
  have hEval := vcGen_denote_implies_evalPureTrue
    hAdts hDefs hDefsPure hPredPure hValPure hDenote hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
  exact cast_elide_evalSteps_sound origLbl hEval a0

theorem vcGen_denote_implies_cond_evalPureTrue
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy : Ty}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr} {w : Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = false)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
          rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone v)
    (hBinders : FullBindersHold allAdts allDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts allDefs τs rawVs rawPathFacts)
    (hwWf : WfVcEnvVal allAdts allDefs defPure
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone w)
    (hwPred : FullValPredHolds allAdts allDefs τs rawEnv rawVs rawActualPred w) :
    EvalPureTrue allAdts allDefs
      (substList allAdts [w]
        (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))) := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
    rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  let p := pruneDeadAnonBinders allAdts (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
    (exprStoreFreeGiven defPure origValExpr) origValExpr origCondExpr rawActualPred
  let s := collectVcConeSeeds (exprStoreFreeGiven defPure origValExpr) baseTy p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  obtain ⟨_, _, _, hVcEq⟩ := buildGeneratedVcItem_eq allAdts allAdtsArr allDefsArr defPure
    siteId castPath tyVarCount rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  have hCondPure0 : exprStoreFreeGiven defPure origCondExpr = true := by
    have h := hPredPure; rw [hVcEq] at h; exact h
  have hValFalse0 : exprStoreFreeGiven defPure origValExpr = false := by
    have h := hValImpure; rw [hVcEq] at h; exact h
  have hConeEq : vc.cone = collectReachableCone allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    dsimp only [vc]; rw [hVcEq]
  have hBindersEq : vc.binders = p.1 := by dsimp only [vc]; rw [hVcEq]
  have hPathFactsEq : vc.pathFacts = p.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hCondExprEq : vc.condOnBvar0Expr = p.2.2.2.1 := by dsimp only [vc]; rw [hVcEq]
  have hActualPredEq : vc.actualPred = p.2.2.2.2 := by dsimp only [vc]; rw [hVcEq]
  have hTyVarEq : vc.tyVarCount = tyVarCount := by dsimp only [vc]; rw [hVcEq]
  obtain ⟨hFiltBinders, hFiltRhsSf, hFiltPredTransfer⟩ :=
    filterEnvPureRhs_sound allAdts allDefs defPure τs rawEnv rawVs hBinders
  obtain ⟨hFiltFacts, hFiltIfSf, hFiltCasesSf⟩ :=
    filterPurePathFacts_sound allAdts allDefs defPure τs rawVs rawPathFacts hPathFacts
  have hVsFiltLen : rawVs.length = (filterEnvPureRhs defPure rawEnv).length := by
    rw [filterEnvPureRhs_length]; exact hVsLen
  obtain ⟨subVs, hSubLen, hSubMem, hPruneBinders, hPruneFacts,
      hPruneRhsSf, hPruneIfSf, hPruneCasesSf, _, hPruneCondSf, _, hPrunePredTransfer, hPruneConsEq⟩ :=
    pruneDeadAnonBinders_sound allAdts allDefs defPure τs
      (filterEnvPureRhs defPure rawEnv) (filterPurePathFacts defPure rawPathFacts)
      (exprStoreFreeGiven defPure origValExpr) baseTy origValExpr origCondExpr rawActualPred
      hVsFiltLen hFiltBinders hFiltFacts
  have hSubWf : ∀ v ∈ subVs, WfVcEnvVal allAdts allDefs defPure vc.cone v :=
    fun v hv => hVsWf v (hSubMem v hv)
  obtain ⟨hCone0, hSeedsRefs0⟩ :=
    collectReachableCone_valid_closed allAdtsArr allDefsArr s.1 s.2.1 s.2.2.1 s.2.2.2
  rw [← hAdts, ← hDefs, ← hConeEq] at hCone0 hSeedsRefs0
  have hSeedSim : ∀ e ∈ s.2.2.2, coneSimRefs allAdts.length allDefs.length vc.cone e = true :=
    fun e he => coneExprRefsIn_implies_coneSimRefs allAdts.length allDefs.length vc.cone e (hSeedsRefs0 e he)
  obtain ⟨hCondSeed, _, hRhsSeed, hIfSeed, hCasesSeed⟩ :=
    collectVcConeSeeds_exprs_mem (exprStoreFreeGiven defPure origValExpr) baseTy
      p.2.2.1 p.2.2.2.1 p.1 p.2.2.2.2 p.2.1
  have hSubSf : exprListStoreFreeParam true defPure subVs = true := wfVcEnvVal_list_storeFree hSubWf
  have hSubRefs : coneSimRefsList allAdts.length allDefs.length vc.cone subVs = true :=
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
  have hPruneW : FullValPredHolds allAdts allDefs τs p.1 subVs p.2.2.2.2 w :=
    hPrunePredTransfer hValFalse0 w (hFiltPredTransfer rawActualPred w hwPred)
  have hConeW := fullValPred_to_coneValPred hCone0 hDefsPure τs p.1 hSubSf hSubRefs
    p.2.2.2.2 hwWf.store_free hwWf.cone_refs hPruneW
  have hCondCone := hForallTarget (remapConeExpr vc.cone w) hConeW
  have hwSubRefs : coneSimRefsList allAdts.length allDefs.length vc.cone (w :: subVs) = true := by
    dsimp only [coneSimRefsList]
    rw [Bool.and_eq_true]
    exact ⟨hwWf.cone_refs, hSubRefs⟩
  have hwSubSf : exprListStoreFreeParam true defPure (w :: subVs) = true := by
    dsimp only [exprListStoreFreeParam]
    rw [Bool.and_eq_true]
    exact ⟨hwWf.store_free, hSubSf⟩
  have ⟨hOpenEq, hOpenRef⟩ := vcOpenExpr_eq_remap_fullOpenExpr hCone0 τs hwSubRefs (hSeedSim p.2.2.2.1 hCondSeed)
  have hCondPureParam : rtStoreFree defPure origCondExpr = true :=
    exprStoreFreeGiven_implies_param true defPure hCondPure0
  have hOpenSf := fullOpenExpr_rtStoreFree allAdts τs hwSubSf (hPruneCondSf hCondPureParam)
  have hConsMap : remapConeExpr vc.cone w :: vsCone = (w :: subVs).map (remapConeExpr vc.cone) := rfl
  rw [hConsMap] at hCondCone
  dsimp only [τsCone] at hCondCone
  rw [hOpenEq] at hCondCone
  have hCondFullPruned : EvalPureTrue allAdts allDefs (fullOpenExpr allAdts τs (w :: subVs) p.2.2.2.1) :=
    (cone_evalPureTrue_iff hCone0 hDefsPure hOpenSf hOpenRef).mp hCondCone
  rw [hPruneConsEq w] at hCondFullPruned
  rw [fullOpenExpr_eq_substTyListExpr allAdts hτsClosed] at hCondFullPruned
  rw [← substList_singleton_liftN_substEnv allAdts hwWf.ty_closed
    (fun u hu => (hVsWf u hu).ty_closed) (substTyListExpr τs origCondExpr)] at hCondFullPruned
  exact hCondFullPruned

theorem vcGen_denote_impure_cast_elide_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {siteId : Nat} {castPath : AstPath} {tyVarCount : Nat}
    {rawEnv : List VcBinderEntry} {rawPathFacts : List VcPathFact}
    {baseTy castTy : Ty}
    {origValExpr origCondExpr : Expr}
    {rawActualPred : ValPredSpec}
    {τs : List Ty} {rawVs : List Expr}
    (origLbl : PString)
    {σ σ' : Store} {a0 a1 : Nat} {v : Expr}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hPredPure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isPredicateStoreFree = true)
    (hValImpure :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).isValStoreFree = false)
    (hDenote :
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).Denote)
    (hτsLen : τs.length = tyVarCount)
    (hτsClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hVsLen : rawVs.length = rawEnv.length)
    (hVsWf : ∀ u ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
          rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone u)
    (hBinders : FullBindersHold allAdts allDefs τs rawEnv rawVs rawEnv rawVs)
    (hPathFacts : FullPathFactsHold allAdts allDefs τs rawVs rawPathFacts)
    (hValEval : StepFnStar allAdts allDefs σ a0
      (substList allAdts rawVs (substTyListExpr τs origValExpr)) σ' a1 v)
    (hvWf : WfVcEnvVal allAdts allDefs defPure
      (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
        rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred).cone v)
    (hvPred : FullValPredHolds allAdts allDefs τs rawEnv rawVs rawActualPred v) :
    ∃ fuelElided fuelCast : Nat,
      evalSteps fuelElided allAdts allDefs σ a0
        (substList allAdts rawVs (substTyListExpr τs origValExpr)) = .val σ' v ∧
      evalSteps fuelCast allAdts allDefs σ a0
        (substList allAdts rawVs
          (substTyListExpr τs (.refineCast castTy origLbl origValExpr origCondExpr))) = .val σ' v := by
  let vc := buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure siteId castPath tyVarCount
    rawEnv rawPathFacts baseTy origValExpr origCondExpr rawActualPred
  let P : Expr → Prop := fun w =>
    WfVcEnvVal allAdts allDefs defPure vc.cone w ∧
    FullValPredHolds allAdts allDefs τs rawEnv rawVs rawActualPred w
  exact impure_cast_elide_evalSteps_sound
    (P := P)
    (ty := substTyList τs castTy)
    origLbl
    (val := substList allAdts rawVs (substTyListExpr τs origValExpr))
    (cond := subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs origCondExpr))
    hValEval
    hvWf.is_val
    ⟨hvWf, hvPred⟩
    (fun _ ⟨hwWf, hwPred⟩ => vcGen_denote_implies_cond_evalPureTrue
      hAdts hDefs hDefsPure hPredPure hValImpure hDenote
      hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts hwWf hwPred)

def RawVc.Denote
    (allAdts : Adts) (allDefs : Defs) (defPure : Nat → Bool) (cone : ReachableCone) (raw : RawVc) : Prop :=
  ∀ (τs : List Ty) (rawVs : List Expr),
    τs.length = raw.tyVarCount →
    (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
    rawVs.length = raw.rawEnv.length →
    (∀ v ∈ rawVs, WfVcEnvVal allAdts allDefs defPure cone v) →
    FullBindersHold allAdts allDefs τs raw.rawEnv rawVs raw.rawEnv rawVs →
    FullPathFactsHold allAdts allDefs τs rawVs raw.rawPathFacts →
    if raw.isValStoreFree then
      EvalPureTrue allAdts allDefs
        (.let_ (substTyList τs raw.baseTy)
          (substList allAdts rawVs (substTyListExpr τs raw.valExpr))
          (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)))
    else
      ∀ (w : Expr),
        WfVcEnvVal allAdts allDefs defPure cone w →
        FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w →
        EvalPureTrue allAdts allDefs
          (substList allAdts [w]
            (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)))

theorem optimizeVc_sound
    {allAdts : Adts} {allAdtsArr : Array AdtDecl}
    {allDefs : Defs} {allDefsArr : Array DefEntry}
    {defPure : Nat → Bool}
    {raw : RawVc}
    (hAdts : allAdts = allAdtsArr.toList)
    (hDefs : allDefs = allDefsArr.toList)
    (hDefsPure : DefsStoreFreeOn allDefs defPure)
    (hRawPredEq : raw.isPredicateStoreFree = exprStoreFreeGiven defPure raw.condOnBvar0Expr)
    (hRawValEq : raw.isValStoreFree = exprStoreFreeGiven defPure raw.valExpr)
    (hPredPure : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).isPredicateStoreFree = true)
    (hDenote : (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).Denote) :
    RawVc.Denote allAdts allDefs defPure (optimizeVc allAdts allAdtsArr allDefsArr defPure raw).cone raw := by
  have hOptEq :
      optimizeVc allAdts allAdtsArr allDefsArr defPure raw =
      buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
        raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
        raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred := by
    unfold buildGeneratedVcItem
    cases raw
    dsimp only at hRawPredEq hRawValEq
    subst hRawPredEq; subst hRawValEq
    rfl
  intro τs rawVs hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
  have hPredPure' := hPredPure; rw [hOptEq] at hPredPure'
  have hDenote' := hDenote; rw [hOptEq] at hDenote'
  have hVsWf' : ∀ v ∈ rawVs,
      WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
          raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
          raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred).cone v := by
    rw [← hOptEq]; exact hVsWf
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
    intro w hwWf hwPred
    have hwWf' : WfVcEnvVal allAdts allDefs defPure
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
          raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
          raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred).cone w := by
      rw [← hOptEq]; exact hwWf
    exact vcGen_denote_implies_cond_evalPureTrue
      hAdts hDefs hDefsPure hPredPure' hValImpure' hDenote'
      hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts hwWf' hwPred
  · simp only [↓reduceIte]
    have hValPure' :
        (buildGeneratedVcItem allAdts allAdtsArr allDefsArr defPure
          raw.siteId raw.castPath raw.tyVarCount raw.rawEnv raw.rawPathFacts
          raw.baseTy raw.valExpr raw.condOnBvar0Expr raw.rawActualPred).isValStoreFree = true := by
      rw [← hOptEq, hValField, hVal]
    exact vcGen_denote_implies_evalPureTrue
      hAdts hDefs hDefsPure hPredPure' hValPure' hDenote'
      hτsLen hτsClosed hVsLen hVsWf' hBinders hPathFacts

def directChildren : Expr → List Expr
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => []
  | .lam _ body => [body]
  | .methVal _ fnBody => [fnBody]
  | .tyLam body => [body]
  | .let_ _ val body | .refineCast _ _ val body => [val, body]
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
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => [a, b]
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
    | asTag _ a b | let_ _ a b | seq a b | tryCatch a b | refineCast _ _ a b | refineCheck _ _ a b =>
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
    (R : Refines) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop) (raw : RawVc) : Prop :=
  ∃ (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
    (predIdx : Nat) (origLbl : PString),
    (R[rId]?).bind (·.predDefIdx) = some predIdx ∧
    raw.isPredicateStoreFree = exprStoreFreeGiven defPure raw.condOnBvar0Expr ∧
    raw.isValStoreFree = exprStoreFreeGiven defPure raw.valExpr ∧
    atRootPath raw.castPath
      (.refineCast (.refine rId rArgs rValArgs raw.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr)

private def RawVcListOriginIn
    (R : Refines) (defPure : Nat → Bool)
    (atRootPath : AstPath → Expr → Prop) (st : Nat × List RawVc) : Prop :=
  ∀ raw ∈ st.2, RawVcOriginIn R defPure atRootPath raw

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
      RawVcListOriginIn R defPure atRootPath st →
      RawVcListOriginIn R defPure atRootPath
        (collectRawVcsInExprFuel fuel Δ R D defPure tvars ΓK ΓR Γ env pathFacts e st curAbsPath)
  | 0, _, _, _, _, _, _, _, _, _, _, hst => hst
  | fuel + 1, tvars, ΓK, ΓR, Γ, env, pathFacts, e, st, curAbsPath, hat, hst => by
    let P := RawVcListOriginIn R defPure atRootPath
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
    case refineCast castTy origLbl valExpr condExpr =>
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
            have h0 := hat [] (.refineCast (.refine rId rArgs rValArgs unfolded) origLbl valExpr condExpr) rfl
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
      | asTag _ a b | seq a b | tryCatch a b | refineCheck _ _ a b =>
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
    (hst : RawVcListOriginIn R defPure atRootPath st) :
    RawVcListOriginIn R defPure atRootPath (collectRawVcsInExpr Δ R D defPure e st curAbsPath) := by
  unfold collectRawVcsInExpr
  exact ite_inv _ (!exprHasRefineCast e) hst
    (collectRawVcsInExprFuel_origin Δ R D defPure atRootPath _ 0 [] [] [] [] [] e st curAbsPath hat hst)

private theorem collectRawVcsInTopDecl_origin
    (Δ : Adts) (R : Refines) (D : Defs) (defPure : Nat → Bool)
    (leafUnit : ModuleUnit)
    (st : Nat × List RawVc)
    (dIdx : Nat) (decl : TopDecl)
    (hDeclGet : leafUnit.decls[dIdx]? = some decl)
    (hst : RawVcListOriginIn R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t) st) :
    RawVcListOriginIn R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t)
      (collectRawVcsInTopDecl Δ R D defPure st dIdx decl) := by
  let P := RawVcListOriginIn R defPure (fun p t => moduleExprAtAstPath p leafUnit = some t)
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
    let allRefines := env.2.1
    let allDefs := env.2.2
    RawVcOriginIn allRefines (storeFreeDefPred allDefs)
      (fun p t => moduleExprAtAstPath p leafUnit = some t) raw := by
  unfold collectRawVcsInModule at hMem
  dsimp only at hMem
  let env := collectDagEnv depUnits leafUnit
  let P := RawVcListOriginIn env.2.1 (storeFreeDefPred env.2.2)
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
      raw.isPredicateStoreFree = exprStoreFreeGiven (storeFreeDefPred allDefs) raw.condOnBvar0Expr ∧
      raw.isValStoreFree = exprStoreFreeGiven (storeFreeDefPred allDefs) raw.valExpr ∧
      raw.baseTy = vc.baseTy ∧
      raw.tyVarCount = vc.tyVarCount ∧
      raw.castPath = vc.castPath ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      InLeafModule leafUnit
        (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      vc = optimizeVc allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw := by
  intro env allAdts allRefines allDefs
  unfold runVcGenAndElide at hMem
  dsimp only at hMem
  split at hMem
  · cases hMem
  · rw [ite_vcs_eq] at hMem
    rcases List.mem_map.mp hMem with ⟨raw, hRawMem, hVcOpt⟩
    have hVcEq := hVcOpt.symm
    obtain ⟨rId, rArgs, rValArgs, predIdx, origLbl, hPred, hPredSf, hValSf, hAtPath⟩ :=
      collectRawVcsInModule_origin hRawMem
    obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq
      allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw
    have hBaseTy : raw.baseTy = vc.baseTy := by rw [hVcEq, hOptFields]
    have hTyVar : raw.tyVarCount = vc.tyVarCount := by rw [hVcEq, hOptFields]
    have hCastPath : raw.castPath = vc.castPath := by rw [hVcEq, hOptFields]
    have hAtPathVc : moduleExprAtAstPath vc.castPath leafUnit =
        some (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) := by
      rw [← hCastPath, ← hBaseTy]; exact hAtPath
    exact ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hRawMem, hPred, hPredSf, hValSf,
      hBaseTy, hTyVar, hCastPath, hAtPathVc, moduleExprAtAstPath_inLeafModule hAtPathVc, hVcEq⟩

theorem runVcGenAndElide_vc_sound
    {depUnits : List ModuleUnit}
    {leafUnit : ModuleUnit}
    {verifiedHashes : List String}
    {vc : GeneratedVcItem}
    (hMem : vc ∈ (runVcGenAndElide depUnits leafUnit verifiedHashes).vcs)
    (hPredPure : vc.isPredicateStoreFree = true)
    (hDenote : vc.Denote) :
    let env := collectDagEnv depUnits leafUnit
    let allAdts := env.1
    let allRefines := env.2.1
    let allDefs := env.2.2
    ∃ (raw : RawVc)
      (rId : Nat) (rArgs : List (Variance × Ty)) (rValArgs : List ValIndex)
      (predIdx : Nat) (origLbl : PString),
      (allRefines[rId]?).bind (·.predDefIdx) = some predIdx ∧
      moduleExprAtAstPath vc.castPath leafUnit =
        some (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      InLeafModule leafUnit
        (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl raw.valExpr raw.condOnBvar0Expr) ∧
      RawVc.Denote allAdts allDefs (storeFreeDefPred allDefs) vc.cone raw ∧
      (vc.isValStoreFree = true →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = raw.rawEnv.length →
          (∀ v ∈ rawVs, WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone v) →
          FullBindersHold allAdts allDefs τs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts allDefs τs rawVs raw.rawPathFacts →
          EvalPureTrue allAdts allDefs
            (.let_ (substTyList τs vc.baseTy)
              (substList allAdts rawVs (substTyListExpr τs raw.valExpr))
              (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))) ∧
          ∀ (a0 : Nat),
            ∃ (v : Expr) (fuelElided fuelCast : Nat),
              isVal v = true ∧
              (∀ σ : Store,
                evalSteps fuelElided allAdts allDefs σ a0
                  (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = .val σ v) ∧
              (∀ σ : Store,
                evalSteps fuelCast allAdts allDefs σ a0
                  (substList allAdts rawVs
                    (substTyListExpr τs
                      (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                        raw.valExpr raw.condOnBvar0Expr))) = .val σ v)) ∧
      (vc.isValStoreFree = false →
        ∀ (τs : List Ty) (rawVs : List Expr),
          τs.length = vc.tyVarCount →
          (∀ τ ∈ τs, ClosedTy 0 0 0 τ) →
          rawVs.length = raw.rawEnv.length →
          (∀ u ∈ rawVs, WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone u) →
          FullBindersHold allAdts allDefs τs raw.rawEnv rawVs raw.rawEnv rawVs →
          FullPathFactsHold allAdts allDefs τs rawVs raw.rawPathFacts →
          (∀ w : Expr,
            WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone w →
            FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w →
            EvalPureTrue allAdts allDefs
              (substList allAdts [w]
                (subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr)))) ∧
          ∀ (σ σ' : Store) (a0 a1 : Nat) (v : Expr),
            StepFnStar allAdts allDefs σ a0
              (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) σ' a1 v →
            WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone v →
            FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred v →
            ∃ fuelElided fuelCast : Nat,
              evalSteps fuelElided allAdts allDefs σ a0
                (substList allAdts rawVs (substTyListExpr τs raw.valExpr)) = .val σ' v ∧
              evalSteps fuelCast allAdts allDefs σ a0
                (substList allAdts rawVs
                  (substTyListExpr τs
                    (.refineCast (.refine rId rArgs rValArgs vc.baseTy) origLbl
                      raw.valExpr raw.condOnBvar0Expr))) = .val σ' v) := by
  intro env allAdts allRefines allDefs
  obtain ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, _, hPred, hPredSf, hValSf,
      hBaseTy, hTyVar, _, hAtPath, hInLeaf, hVcEq⟩ :=
    runVcGenAndElide_vc_origin hMem
  have hPredPure' := hPredPure; rw [hVcEq] at hPredPure'
  have hDenote' := hDenote; rw [hVcEq] at hDenote'
  have hRawDenote0 :
      RawVc.Denote allAdts allDefs (storeFreeDefPred allDefs)
        (optimizeVc allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw).cone raw :=
    optimizeVc_sound
      (@List.toList_toArray _ allAdts).symm
      (@List.toList_toArray _ allDefs).symm
      (storeFreeDefPred_sound allDefs)
      hPredSf hValSf hPredPure' hDenote'
  have hRawDenote : RawVc.Denote allAdts allDefs (storeFreeDefPred allDefs) vc.cone raw := by
    rw [hVcEq]; exact hRawDenote0
  obtain ⟨_, _, _, hOptFields⟩ := optimizeVc_eq
    allAdts allAdts.toArray allDefs.toArray (storeFreeDefPred allDefs) raw
  have hValField : vc.isValStoreFree = raw.isValStoreFree := by
    rw [hVcEq, hOptFields]
  refine ⟨raw, rId, rArgs, rValArgs, predIdx, origLbl, hPred, hAtPath, hInLeaf, hRawDenote, ?_, ?_⟩
  · intro hValPure τs rawVs hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
    have hRawValTrue : raw.isValStoreFree = true := by rw [← hValField]; exact hValPure
    have hEval := hRawDenote τs rawVs (by rw [hTyVar]; exact hτsLen) hτsClosed hVsLen hVsWf hBinders hPathFacts
    rw [hRawValTrue] at hEval
    simp only [↓reduceIte] at hEval
    rw [hBaseTy] at hEval
    exact ⟨hEval, fun a0 => cast_elide_evalSteps_sound origLbl hEval a0⟩
  · intro hValImpure τs rawVs hτsLen hτsClosed hVsLen hVsWf hBinders hPathFacts
    have hRawValFalse : raw.isValStoreFree = false := by rw [← hValField]; exact hValImpure
    have hForall := hRawDenote τs rawVs (by rw [hTyVar]; exact hτsLen) hτsClosed hVsLen hVsWf hBinders hPathFacts
    rw [hRawValFalse] at hForall
    simp only [Bool.false_eq_true, ↓reduceIte] at hForall
    refine ⟨hForall, fun σ σ' a0 a1 v hValEval hvWf hvPred => ?_⟩
    let P : Expr → Prop := fun w =>
      WfVcEnvVal allAdts allDefs (storeFreeDefPred allDefs) vc.cone w ∧
      FullValPredHolds allAdts allDefs τs raw.rawEnv rawVs raw.rawActualPred w
    exact impure_cast_elide_evalSteps_sound
      (P := P)
      (ty := substTyList τs (.refine rId rArgs rValArgs vc.baseTy))
      origLbl
      (val := substList allAdts rawVs (substTyListExpr τs raw.valExpr))
      (cond := subst allAdts (liftN allAdts 1 (substEnv rawVs)) (substTyListExpr τs raw.condOnBvar0Expr))
      hValEval
      hvWf.is_val
      ⟨hvWf, hvPred⟩
      (fun w ⟨hwWf, hwPred⟩ => hForall w hwWf hwPred)

end StaticPyretVerify
