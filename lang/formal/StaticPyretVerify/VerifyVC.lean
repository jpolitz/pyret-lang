import StaticPyret
import StaticPyretVerify.DynSubst

namespace StaticPyretVerify

open StaticPyret

inductive PureRed (Δ : Adts) (D : DynDefs) : Nat → DynExpr → Nat → DynExpr → Prop where
  | refl (alloc : Nat) (e : DynExpr) : PureRed Δ D alloc e alloc e
  | head {alloc alloc1 alloc2 : Nat} {e e1 e2 : DynExpr} :
      isDynVal e = false →
      (∀ σ : DynStore, dynStepFn Δ D σ alloc e = some (σ, alloc1, .step e1)) →
      PureRed Δ D alloc1 e1 alloc2 e2 →
      PureRed Δ D alloc e alloc2 e2

theorem PureRed.trans {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : PureRed Δ D a0 e0 a1 e1) (h2 : PureRed Δ D a1 e1 a2 e2) :
    PureRed Δ D a0 e0 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2)

theorem PureRed.single {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (hnv : isDynVal e0 = false)
    (hstep : ∀ σ : DynStore, dynStepFn Δ D σ a0 e0 = some (σ, a1, .step e1)) :
    PureRed Δ D a0 e0 a1 e1 :=
  .head hnv hstep (.refl a1 e1)

theorem PureRed.to_evalDynSteps {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {e v : DynExpr}
    (h : PureRed Δ D a0 e a1 v) (hv : isDynVal v = true) :
    ∃ fuel : Nat, ∀ σ : DynStore, evalDynSteps fuel Δ D σ a0 e = .val σ v := by
  induction h with
  | refl _ _ =>
    exact ⟨0, fun σ => by simp [evalDynSteps, hv]⟩
  | head hnv hstep _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih hv
    refine ⟨fuel + 1, fun σ => ?_⟩
    simp [evalDynSteps, hnv, hstep σ, hfuel σ]

abbrev PureRed.to_evalSteps := @PureRed.to_evalDynSteps

theorem PureRed.val_inv {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {v e' : DynExpr}
    (hv : isDynVal v = true) (h : PureRed Δ D a0 v a1 e') :
    a1 = a0 ∧ e' = v := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | head hnv _ _ => rw [hv] at hnv; cases hnv

theorem PureRed.det_val {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {e v1 v2 : DynExpr}
    (h1 : PureRed Δ D a0 e a1 v1) (hv1 : isDynVal v1 = true)
    (h2 : PureRed Δ D a0 e a2 v2) (hv2 : isDynVal v2 = true) :
    a1 = a2 ∧ v1 = v2 := by
  induction h1 generalizing a2 v2 with
  | refl _ _ =>
    have ⟨ha, he⟩ := PureRed.val_inv hv1 h2
    exact ⟨ha.symm, he.symm⟩
  | head hnv1 hstep1 _ ih =>
    cases h2 with
    | refl =>
      rw [hv2] at hnv1
      cases hnv1
    | head _ hstep2 hrest2 =>
      have h1s := hstep1 []
      have h2s := hstep2 []
      rw [h1s] at h2s
      rcases Option.some.inj h2s with ⟨_, rfl, rfl⟩
      exact ih hv1 hrest2 hv2

inductive DynStepFnStar (Δ : Adts) (D : DynDefs) :
    DynStore → Nat → DynExpr → DynStore → Nat → DynExpr → Prop where
  | refl (σ : DynStore) (alloc : Nat) (e : DynExpr) : DynStepFnStar Δ D σ alloc e σ alloc e
  | head {σ σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr} :
      isDynVal e0 = false →
      dynStepFn Δ D σ a0 e0 = some (σ1, a1, .step e1) →
      DynStepFnStar Δ D σ1 a1 e1 σ2 a2 e2 →
      DynStepFnStar Δ D σ a0 e0 σ2 a2 e2

theorem DynStepFnStar.trans {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 e2 : DynExpr}
    (h1 : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1)
    (h2 : DynStepFnStar Δ D σ1 a1 e1 σ2 a2 e2) :
    DynStepFnStar Δ D σ0 a0 e0 σ2 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2)

theorem PureRed.to_dynStepFnStar {Δ : Adts} {D : DynDefs}
    {a0 a1 : Nat} {e0 e1 : DynExpr}
    (h : PureRed Δ D a0 e0 a1 e1) (σ : DynStore) :
    DynStepFnStar Δ D σ a0 e0 σ a1 e1 := by
  induction h with
  | refl alloc e => exact .refl σ alloc e
  | head hnv hstep _ ih => exact .head hnv (hstep σ) ih

theorem DynStepFnStar.to_evalDynSteps {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a0 a1 : Nat} {e v : DynExpr}
    (h : DynStepFnStar Δ D σ a0 e σ' a1 v) (hv : isDynVal v = true) :
    ∃ fuel : Nat, evalDynSteps fuel Δ D σ a0 e = .val σ' v := by
  induction h with
  | refl _ _ _ =>
    exact ⟨0, by simp [evalDynSteps, hv]⟩
  | head hnv hstep _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih hv
    exact ⟨fuel + 1, by simp [evalDynSteps, hnv, hstep, hfuel]⟩

def EvalPureVal (Δ : Adts) (D : DynDefs) (e : DynExpr) (P : DynExpr → Prop) : Prop :=
  ∀ alloc : Nat, ∃ alloc' v, isDynVal v = true ∧ PureRed Δ D alloc e alloc' v ∧ P v

def EvalPureEq (Δ : Adts) (D : DynDefs) (e v : DynExpr) : Prop :=
  isDynVal v = true ∧ ∃ alloc alloc' : Nat, PureRed Δ D alloc e alloc' v

def EvalPureTrue (Δ : Adts) (D : DynDefs) (e : DynExpr) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool true))

def EvalPureFalse (Δ : Adts) (D : DynDefs) (e : DynExpr) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool false))

def EvalPureBool (Δ : Adts) (D : DynDefs) (e : DynExpr) (b : Bool) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool b))

def EvalReadOnlyTrue (Δ : Adts) (D : DynDefs) (σ : DynStore) (a0 : Nat) (e : DynExpr) : Prop :=
  ∃ (σ' : DynStore) (a1 : Nat),
    σ <+: σ' ∧
    DynStepFnStar Δ D σ a0 e σ' a1 (.lit (.bool true))

theorem EvalPureTrue.toEvalReadOnlyTrue {Δ : Adts} {D : DynDefs} {e : DynExpr}
    (h : EvalPureTrue Δ D e) (σ : DynStore) (a0 : Nat) :
    EvalReadOnlyTrue Δ D σ a0 e := by
  obtain ⟨a1, hred⟩ := h a0
  exact ⟨σ, a1, List.prefix_refl σ, hred.to_dynStepFnStar σ⟩

theorem EvalPureTrue.to_evalDynSteps {Δ : Adts} {D : DynDefs} {e : DynExpr}
    (h : EvalPureTrue Δ D e) (alloc : Nat) :
    ∃ fuel : Nat, ∀ σ : DynStore, evalDynSteps fuel Δ D σ alloc e = .val σ (.lit (.bool true)) := by
  obtain ⟨alloc', hred⟩ := h alloc
  exact PureRed.to_evalDynSteps hred rfl

abbrev EvalPureTrue.to_evalSteps := @EvalPureTrue.to_evalDynSteps

theorem EvalPureTrue.not_false {Δ : Adts} {D : DynDefs} {e : DynExpr}
    (ht : EvalPureTrue Δ D e) (hf : EvalPureFalse Δ D e) : False := by
  obtain ⟨a1, h1⟩ := ht 0
  obtain ⟨a2, h2⟩ := hf 0
  have ⟨_, heq⟩ := PureRed.det_val h1 rfl h2 rfl
  cases heq

inductive ValNum : DynExpr → Prop where
  | mk (n : NumVal) : ValNum (.lit (.num n))

inductive ValExactNum : DynExpr → Prop where
  | mk (n : Int) (d : Nat) : ValExactNum (.lit (.num (.exact n d)))

inductive ValStr : DynExpr → Prop where
  | mk (s : PString) : ValStr (.lit (.str s))

inductive ValBool : DynExpr → Prop where
  | mk (b : Bool) : ValBool (.lit (.bool b))

inductive ValNothing : DynExpr → Prop where
  | mk : ValNothing (.lit .nothing)

inductive ValList (adtId : Nat) (P : DynExpr → Prop) : DynExpr → Prop where
  | empty (aid : Nat) :
      ValList adtId P (.adtCtor adtId 0 (some aid) [])
  | link (aid : Nat) {h t : DynExpr} :
      P h →
      ValList adtId P t →
      ValList adtId P (.adtCtor adtId 1 (some aid) [h, t])

theorem ValNum.isVal {v : DynExpr} (h : ValNum v) : isDynVal v = true := by
  cases h; rfl

theorem ValExactNum.isVal {v : DynExpr} (h : ValExactNum v) : isDynVal v = true := by
  cases h; rfl

theorem ValExactNum.toValNum {v : DynExpr} (h : ValExactNum v) : ValNum v := by
  cases h with | mk n d => exact .mk (.exact n d)

theorem ValStr.isVal {v : DynExpr} (h : ValStr v) : isDynVal v = true := by
  cases h; rfl

theorem ValBool.isVal {v : DynExpr} (h : ValBool v) : isDynVal v = true := by
  cases h; rfl

theorem ValNothing.isVal {v : DynExpr} (h : ValNothing v) : isDynVal v = true := by
  cases h; rfl

theorem ValList.isVal {adtId : Nat} {P : DynExpr → Prop}
    (hP : ∀ x, P x → isDynVal x = true) {v : DynExpr} (h : ValList adtId P v) :
    isDynVal v = true := by
  induction h with
  | empty _ => rfl
  | link _ hh _ iht =>
    simp [StaticPyret.isDynVal, StaticPyret.isDynValList, hP _ hh, iht]

def HasDirectField (k : PString) (P : DynExpr → Prop) (r : DynExpr) : Prop :=
  isDynVal r = true ∧
  ∃ (aid : Nat) (vfs : List (PString × DynExpr)) (fv : DynExpr),
    r = .record (some aid) vfs ∧
    isDynValFields vfs = true ∧
    lookupDynFieldExpr vfs k = some fv ∧
    (match fv with | .methVal _ => false | _ => true) = true ∧
    P fv

theorem PureRed.getFieldDirect_of_hasDirectField {Δ : Adts} {D : DynDefs}
    {k : PString} {P : DynExpr → Prop} {r : DynExpr}
    (h : HasDirectField k P r) :
    ∃ fv, P fv ∧ ∀ a0 : Nat, PureRed Δ D a0 (.getFieldDirect r k) a0 fv := by
  rcases h with ⟨hrv, aid, vfs, fv, rfl, hvfs, hlook, hnm, hP⟩
  refine ⟨fv, hP, fun a0 => ?_⟩
  refine PureRed.single rfl (fun σ => ?_)
  simp only [dynStepFn, hrv, hvfs, hlook, ↓reduceIte]
  cases fv <;> simp at hnm ⊢

theorem PureRed.congr_if_cond {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {c c' t e : DynExpr}
    (h : PureRed Δ D a0 c a1 c') :
    PureRed Δ D a0 (.if_ c t e) a1 (.if_ c' t e) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hnv, hstep σ]

theorem PureRed.if_true {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {c t e v : DynExpr}
    (hc : PureRed Δ D a0 c a1 (.lit (.bool true)))
    (ht : PureRed Δ D a1 t a2 v) :
    PureRed Δ D a0 (.if_ c t e) a2 v := by
  refine (PureRed.congr_if_cond hc).trans ?_
  refine .head rfl (fun σ => ?_) ht
  simp [dynStepFn, isDynVal]

theorem PureRed.if_false {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {c t e v : DynExpr}
    (hc : PureRed Δ D a0 c a1 (.lit (.bool false)))
    (he : PureRed Δ D a1 e a2 v) :
    PureRed Δ D a0 (.if_ c t e) a2 v := by
  refine (PureRed.congr_if_cond hc).trans ?_
  refine .head rfl (fun σ => ?_) he
  simp [dynStepFn, isDynVal]

theorem PureRed.congr_let_val {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {v v' body : DynExpr}
    (h : PureRed Δ D a0 v a1 v') :
    PureRed Δ D a0 (.let_ v body) a1 (.let_ v' body) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hnv, hstep σ]

theorem PureRed.let_val {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat} {e1 v1 body v : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isDynVal v1 = true)
    (h2 : PureRed Δ D a1 (dynSubstList Δ [v1] body) a2 v) :
    PureRed Δ D a0 (.let_ e1 body) a2 v := by
  refine (PureRed.congr_let_val h1).trans ?_
  refine .head rfl (fun σ => ?_) h2
  simp [dynStepFn, hv1]

theorem PureRed.gvar_step {Δ : Adts} {D : DynDefs} {a0 : Nat} {idx : Nat} {body : DynExpr}
    (hd : D[idx]? = some body) :
    PureRed Δ D a0 (.gvar idx) a0 body :=
  PureRed.single rfl (fun σ => by simp [dynStepFn, hd])

theorem PureRed.congr_app_fn {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {fn fn' : DynExpr} {args : List DynExpr}
    (h : PureRed Δ D a0 fn a1 fn') :
    PureRed Δ D a0 (.app fn args) a1 (.app fn' args) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hnv, hstep σ]

theorem PureRed.congr_app1_arg {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {fn e1 e1' : DynExpr}
    (hfn : isDynVal fn = true) (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.app fn [e1]) a1 (.app fn [e1']) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hfn, hnv, hstep σ]

theorem PureRed.congr_app2_arg1 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {fn e1 e1' e2 : DynExpr}
    (hfn : isDynVal fn = true) (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.app fn [e1, e2]) a1 (.app fn [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hfn, hnv, hstep σ]

theorem PureRed.congr_app2_arg2 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat} {fn v1 e2 e2' : DynExpr}
    (hfn : isDynVal fn = true) (hv1 : isDynVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.app fn [v1, e2]) a1 (.app fn [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hfn, hv1, hnv, hstep σ]

theorem PureRed.app1_lam {Δ : Adts} {D : DynDefs} {a0 a1 a2 a3 : Nat}
    {fn body e1 v1 v : DynExpr}
    (hfn : PureRed Δ D a0 fn a1 (.lam 1 body))
    (h1 : PureRed Δ D a1 e1 a2 v1) (hv1 : isDynVal v1 = true)
    (hbody : PureRed Δ D a2 (dynSubstList Δ [v1] body) a3 v) :
    PureRed Δ D a0 (.app fn [e1]) a3 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine (PureRed.congr_app1_arg rfl h1).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [dynStepFn, dynStepArgList, isDynVal, hv1]

theorem PureRed.app2_lam {Δ : Adts} {D : DynDefs} {a0 a1 a2 a3 a4 : Nat}
    {fn body e1 v1 e2 v2 v : DynExpr}
    (hfn : PureRed Δ D a0 fn a1 (.lam 2 body))
    (h1 : PureRed Δ D a1 e1 a2 v1) (hv1 : isDynVal v1 = true)
    (h2 : PureRed Δ D a2 e2 a3 v2) (hv2 : isDynVal v2 = true)
    (hbody : PureRed Δ D a3 (dynSubstList Δ [v1, v2] body) a4 v) :
    PureRed Δ D a0 (.app fn [e1, e2]) a4 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine (PureRed.congr_app2_arg1 rfl h1).trans ?_
  refine (PureRed.congr_app2_arg2 rfl hv1 h2).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [dynStepFn, dynStepArgList, isDynVal, hv1, hv2]

theorem PureRed.adtCtor0 {Δ : Adts} {D : DynDefs} {a0 : Nat}
    (adtId varIdx : Nat) :
    PureRed Δ D a0 (.adtCtor adtId varIdx none []) (a0 + 1) (.adtCtor adtId varIdx (some a0) []) :=
  PureRed.single rfl (fun σ => by simp [dynStepFn, dynStepArgList])

theorem PureRed.congr_adtCtor2_arg1 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {adtId varIdx : Nat} {e1 e1' e2 : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.adtCtor adtId varIdx none [e1, e2]) a1 (.adtCtor adtId varIdx none [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hnv, hstep σ]

theorem PureRed.congr_adtCtor2_arg2 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {adtId varIdx : Nat} {v1 e2 e2' : DynExpr}
    (hv1 : isDynVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.adtCtor adtId varIdx none [v1, e2]) a1 (.adtCtor adtId varIdx none [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hv1, hnv, hstep σ]

theorem PureRed.adtCtor2 {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat}
    {adtId varIdx : Nat} {e1 v1 e2 v2 : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isDynVal v1 = true)
    (h2 : PureRed Δ D a1 e2 a2 v2) (hv2 : isDynVal v2 = true) :
    PureRed Δ D a0 (.adtCtor adtId varIdx none [e1, e2]) (a2 + 1) (.adtCtor adtId varIdx (some a2) [v1, v2]) := by
  refine (PureRed.congr_adtCtor2_arg1 h1).trans ?_
  refine (PureRed.congr_adtCtor2_arg2 hv1 h2).trans ?_
  exact PureRed.single rfl (fun σ => by simp [dynStepFn, dynStepArgList, hv1, hv2])

theorem PureRed.congr_cases_scrut {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {adtId : Nat} {s s' : DynExpr}
    {branches : List (Nat × DynExpr)} {elseBr : Option DynExpr}
    (h : PureRed Δ D a0 s a1 s') :
    PureRed Δ D a0 (.cases_ adtId s branches elseBr) a1 (.cases_ adtId s' branches elseBr) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hnv, hstep σ]

theorem PureRed.cases_match {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat}
    {adtId sAdtId varIdx aid : Nat}
    {scrut body v : DynExpr} {vs : List DynExpr}
    {branches : List (Nat × DynExpr)} {elseBr : Option DynExpr}
    (hs : PureRed Δ D a0 scrut a1 (.adtCtor sAdtId varIdx (some aid) vs))
    (hvs : isDynValList vs = true)
    (hbr : findDynCasesBranch branches varIdx = some body)
    (hbody : PureRed Δ D a1 (dynSubstList Δ vs body) a2 v) :
    PureRed Δ D a0 (.cases_ adtId scrut branches elseBr) a2 v := by
  refine (PureRed.congr_cases_scrut hs).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [dynStepFn, isDynVal, hvs, hbr]

theorem PureRed.record2_vals {Δ : Adts} {D : DynDefs} {a0 : Nat}
    {k1 k2 : PString} {v1 v2 : DynExpr}
    (hv1 : isDynVal v1 = true) (hv2 : isDynVal v2 = true) :
    PureRed Δ D a0 (.record none [(k1, v1), (k2, v2)]) (a0 + 1) (.record (some a0) [(k1, v1), (k2, v2)]) :=
  PureRed.single rfl (fun σ => by simp [dynStepFn, dynStepFieldList, hv1, hv2])

theorem PureRed.getFieldDirect_record2_fst {Δ : Adts} {D : DynDefs} {a0 aid : Nat}
    {k1 k2 : PString} {v1 v2 : DynExpr}
    (hv1 : isDynVal v1 = true) (hv2 : isDynVal v2 = true)
    (hnm1 : (match v1 with | .methVal _ => false | _ => true) = true) :
    PureRed Δ D a0 (.getFieldDirect (.record (some aid) [(k1, v1), (k2, v2)]) k1) a0 v1 := by
  refine PureRed.single rfl (fun σ => ?_)
  simp only [dynStepFn, isDynVal, isDynValFields, lookupDynFieldExpr, hv1, hv2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases v1 <;> simp at hnm1 ⊢

theorem PureRed.getFieldDirect_record2_snd {Δ : Adts} {D : DynDefs} {a0 aid : Nat}
    {k1 k2 : PString} {v1 v2 : DynExpr}
    (hne : (k1 == k2) = false)
    (hv1 : isDynVal v1 = true) (hv2 : isDynVal v2 = true)
    (hnm2 : (match v2 with | .methVal _ => false | _ => true) = true) :
    PureRed Δ D a0 (.getFieldDirect (.record (some aid) [(k1, v1), (k2, v2)]) k2) a0 v2 := by
  refine PureRed.single rfl (fun σ => ?_)
  simp only [dynStepFn, isDynVal, isDynValFields, lookupDynFieldExpr, hne, hv1, hv2, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  cases v2 <;> simp at hnm2 ⊢

theorem PureRed.congr_prim1 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {p : Prim} {e1 e1' : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.primApp p [e1]) a1 (.primApp p [e1']) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hnv, hstep σ]

theorem PureRed.congr_prim2_arg1 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {p : Prim} {e1 e1' e2 : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.primApp p [e1, e2]) a1 (.primApp p [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hnv, hstep σ]

theorem PureRed.congr_prim2_arg2 {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {p : Prim} {v1 e2 e2' : DynExpr}
    (hv1 : isDynVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.primApp p [v1, e2]) a1 (.primApp p [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, dynStepArgList, hv1, hnv, hstep σ]

theorem PureRed.prim1_val {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {p : Prim} {e1 v1 out : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isDynVal v1 = true)
    (hδ : ∀ σ : DynStore, δ_step Δ σ p [v1] = some (.ok out)) :
    PureRed Δ D a0 (.primApp p [e1]) a1 out := by
  refine (PureRed.congr_prim1 h1).trans ?_
  exact PureRed.single rfl (fun σ => by simp [dynStepFn, dynStepArgList, hv1, hδ σ])

theorem PureRed.prim2_val {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat}
    {p : Prim} {e1 v1 e2 v2 out : DynExpr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isDynVal v1 = true)
    (h2 : PureRed Δ D a1 e2 a2 v2) (hv2 : isDynVal v2 = true)
    (hδ : ∀ σ : DynStore, δ_step Δ σ p [v1, v2] = some (.ok out)) :
    PureRed Δ D a0 (.primApp p [e1, e2]) a2 out := by
  refine (PureRed.congr_prim2_arg1 h1).trans ?_
  refine (PureRed.congr_prim2_arg2 hv1 h2).trans ?_
  exact PureRed.single rfl (fun σ => by simp [dynStepFn, dynStepArgList, hv1, hv2, hδ σ])

theorem PureRed.refineCheck_pass {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat}
    {valExpr v predFn failExpr : DynExpr}
    (hval : PureRed Δ D a0 valExpr a1 v) (hv : isDynVal v = true)
    (hpred : PureRed Δ D a1 (.app (dynSubstList Δ [v] predFn) [v]) a2 (.lit (.bool true))) :
    PureRed Δ D a0 (.let_ valExpr (.if_ (.app predFn [.bvar 0]) (.bvar 0) failExpr)) a2 v := by
  refine PureRed.let_val hval hv ?_
  change PureRed Δ D a1 (.if_ (.app (dynSubstList Δ [v] predFn) [v]) v (dynSubstList Δ [v] failExpr)) a2 v
  exact PureRed.if_true hpred (.refl a2 v)

def exactRatPair (n : Int) (d : Nat) : Int × Nat :=
  match mkExact n d with
  | .exact m q => (m, if q == 0 then 1 else q)
  | .rough _ => (0, 1)

theorem exactRatPair_pos (n : Int) (d : Nat) : 0 < (exactRatPair n d).2 := by
  unfold exactRatPair
  cases mkExact n d with
  | rough _ => simp
  | exact m q => cases q <;> simp

theorem exactRatPair_intPos (n : Int) (d : Nat) : (0 : Int) < Int.ofNat (exactRatPair n d).2 :=
  Int.ofNat_lt.mpr (exactRatPair_pos n d)

theorem delta_numLe_exact (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 ≤
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2))))) :=
  rfl

theorem delta_numLe_any_total (Δ : Adts) (n1 n2 : NumVal) :
    ∃ b : Bool, ∀ σ : DynStore,
      δ_step Δ σ .numLe [.lit (.num n1), .lit (.num n2)] = some (.ok (.lit (.bool b))) := by
  cases n1 <;> cases n2 <;> exact ⟨_, fun _ => rfl⟩

theorem evalPureTrue_numIsRational_iff {Δ : Adts} {D : DynDefs} {v : DynExpr}
    (hv : ValNum v) :
    EvalPureTrue Δ D (.primApp .numIsRational [v]) ↔ ValExactNum v := by
  cases hv with
  | mk nv =>
    cases nv with
    | exact n d =>
      constructor
      · intro _; exact .mk n d
      · intro _ a0
        exact ⟨a0, PureRed.prim1_val (.refl a0 _) rfl (fun _ => rfl)⟩
    | rough bits =>
      constructor
      · intro ht
        obtain ⟨a1, hred⟩ := ht 0
        have hfalse : PureRed Δ D 0 (.primApp .numIsRational [.lit (.num (.rough bits))]) 0 (.lit (.bool false)) :=
          PureRed.prim1_val (.refl 0 _) rfl (fun _ => rfl)
        have ⟨_, heq⟩ := PureRed.det_val hred rfl hfalse rfl
        cases heq
      · intro hex; cases hex

theorem evalPureTrue_numLe_exact_refl (Δ : Adts) (D : DynDefs) (n : Int) (d : Nat) :
    EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n d)), .lit (.num (.exact n d))]) := by
  intro a0
  refine ⟨a0, PureRed.prim2_val (.refl a0 _) rfl (.refl a0 _) rfl (fun σ => ?_)⟩
  rw [delta_numLe_exact]
  have hle : (exactRatPair n d).1 * Int.ofNat (exactRatPair n d).2 ≤
             (exactRatPair n d).1 * Int.ofNat (exactRatPair n d).2 := Int.le_refl _
  rw [decide_eq_true hle]

theorem evalPureFalse_numLe_exact_connex {Δ : Adts} {D : DynDefs}
    {n1 : Int} {d1 : Nat} {n2 : Int} {d2 : Nat}
    (h : EvalPureFalse Δ D (.primApp .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))])) :
    EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n2 d2)), .lit (.num (.exact n1 d1))]) := by
  obtain ⟨af, hredf⟩ := h 0
  obtain ⟨b, hb⟩ := delta_numLe_any_total Δ (.exact n1 d1) (.exact n2 d2)
  have hredb : PureRed Δ D 0 (.primApp .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))]) 0 (.lit (.bool b)) :=
    PureRed.prim2_val (.refl 0 _) rfl (.refl 0 _) rfl hb
  have ⟨_, heqb⟩ := PureRed.det_val hredb rfl hredf rfl
  injection heqb with hlit
  injection hlit with hbEq
  subst hbEq
  have h0 := hb []
  rw [delta_numLe_exact] at h0
  injection h0 with h1
  injection h1 with h2
  injection h2 with h3
  injection h3 with hdec
  have hnot : ¬ ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 ≤
                 (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2) :=
    of_decide_eq_false hdec
  have hle : (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2 ≤
             (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 := by omega
  intro a0
  refine ⟨a0, PureRed.prim2_val (.refl a0 _) rfl (.refl a0 _) rfl (fun σ => ?_)⟩
  rw [delta_numLe_exact, decide_eq_true hle]

theorem evalPureTrue_numLe_exact_trans {Δ : Adts} {D : DynDefs}
    {n1 : Int} {d1 : Nat} {n2 : Int} {d2 : Nat} {n3 : Int} {d3 : Nat}
    (h12 : EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))]))
    (h23 : EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n2 d2)), .lit (.num (.exact n3 d3))])) :
    EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n3 d3))]) := by
  have extractLe : ∀ (a : Int) (da : Nat) (b : Int) (db : Nat),
      EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact a da)), .lit (.num (.exact b db))]) →
      (exactRatPair a da).1 * Int.ofNat (exactRatPair b db).2 ≤
      (exactRatPair b db).1 * Int.ofNat (exactRatPair a da).2 := by
    intro a da b db ht
    obtain ⟨at1, hredt⟩ := ht 0
    obtain ⟨bv, hbv⟩ := delta_numLe_any_total Δ (.exact a da) (.exact b db)
    have hredb : PureRed Δ D 0 (.primApp .numLe [.lit (.num (.exact a da)), .lit (.num (.exact b db))]) 0 (.lit (.bool bv)) :=
      PureRed.prim2_val (.refl 0 _) rfl (.refl 0 _) rfl hbv
    have ⟨_, heq⟩ := PureRed.det_val hredb rfl hredt rfl
    injection heq with hl
    injection hl with hbt
    subst hbt
    have h0 := hbv []
    rw [delta_numLe_exact] at h0
    injection h0 with x1
    injection x1 with x2
    injection x2 with x3
    injection x3 with hdec
    exact of_decide_eq_true hdec
  have hle12 := extractLe n1 d1 n2 d2 h12
  have hle23 := extractLe n2 d2 n3 d3 h23
  let m1 := (exactRatPair n1 d1).1
  let q1 : Int := Int.ofNat (exactRatPair n1 d1).2
  let m2 := (exactRatPair n2 d2).1
  let q2 : Int := Int.ofNat (exactRatPair n2 d2).2
  let m3 := (exactRatPair n3 d3).1
  let q3 : Int := Int.ofNat (exactRatPair n3 d3).2
  have hq1 : 0 ≤ q1 := Int.le_of_lt (exactRatPair_intPos n1 d1)
  have hq2 : 0 < q2 := exactRatPair_intPos n2 d2
  have hq3 : 0 ≤ q3 := Int.le_of_lt (exactRatPair_intPos n3 d3)
  have hm1 : (m1 * q2) * q3 ≤ (m2 * q1) * q3 := Int.mul_le_mul_of_nonneg_right hle12 hq3
  have hm2 : (m2 * q3) * q1 ≤ (m3 * q2) * q1 := Int.mul_le_mul_of_nonneg_right hle23 hq1
  have hmid : (m2 * q1) * q3 = (m2 * q3) * q1 := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm q1 q3]
  have hcomb : (m1 * q3) * q2 ≤ (m3 * q1) * q2 := by
    have h1 : (m1 * q3) * q2 = (m1 * q2) * q3 := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm q3 q2]
    have h2 : (m3 * q1) * q2 = (m3 * q2) * q1 := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm q1 q2]
    rw [h1, h2]
    exact Int.le_trans hm1 (hmid ▸ hm2)
  have hle13 : m1 * q3 ≤ m3 * q1 := Int.le_of_mul_le_mul_right hcomb hq2
  intro a0
  refine ⟨a0, PureRed.prim2_val (.refl a0 _) rfl (.refl a0 _) rfl (fun σ => ?_)⟩
  rw [delta_numLe_exact, decide_eq_true hle13]

theorem evalPureTrue_and_split {Δ : Adts} {D : DynDefs} {c1 c2 : DynExpr}
    (hdet1 : ∃ b1, ∀ a0, PureRed Δ D a0 c1 a0 (.lit (.bool b1)))
    (h : EvalPureTrue Δ D (.if_ c1 c2 (.lit (.bool false)))) :
    EvalPureTrue Δ D c1 ∧ EvalPureTrue Δ D c2 := by
  obtain ⟨b1, hb1⟩ := hdet1
  cases b1 with
  | true =>
    refine ⟨fun a0 => ⟨a0, hb1 a0⟩, ?_⟩
    intro a0
    have splitIf : ∀ {ax ay : Nat} {ex : DynExpr},
        PureRed Δ D ax (.if_ (.lit (.bool true)) c2 (.lit (.bool false))) ay ex →
        isDynVal ex = true →
        PureRed Δ D ax c2 ay ex := by
      intro ax ay ex hr hv
      cases hr with
      | refl => cases hv
      | head _ hst hrest =>
        have hs := hst []
        simp [dynStepFn, isDynVal] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact hrest
    have walkPrefix : ∀ {p0 p1 pf : Nat} {x0 vt : DynExpr},
        PureRed Δ D p0 x0 p1 vt →
        vt = .lit (.bool true) →
        PureRed Δ D p0 (.if_ x0 c2 (.lit (.bool false))) pf (.lit (.bool true)) →
        PureRed Δ D p1 (.if_ (.lit (.bool true)) c2 (.lit (.bool false))) pf (.lit (.bool true)) := by
      intro p0 p1 pf x0 vt hx hvt hif
      induction hx with
      | refl => subst hvt; exact hif
      | head hnv hst _ ih =>
        cases hif with
        | head _ hstIf hrestIf =>
          have s1 := hst []
          have s2 := hstIf []
          simp [dynStepFn, hnv, s1] at s2
          rcases s2 with ⟨rfl, rfl⟩
          exact ih hvt hrestIf
    obtain ⟨af, hfull⟩ := h a0
    exact ⟨af, splitIf (walkPrefix (hb1 a0) rfl hfull) rfl⟩
  | false =>
    have hfalse : PureRed Δ D 0 (.if_ c1 c2 (.lit (.bool false))) 0 (.lit (.bool false)) :=
      PureRed.if_false (hb1 0) (.refl 0 _)
    obtain ⟨a2, htrue⟩ := h 0
    have ⟨_, heq⟩ := PureRed.det_val hfalse rfl htrue rfl
    cases heq

macro "solve_closed_vc" : tactic =>
  `(tactic| (
      repeat' intro _;
      refine ⟨?_, ?_⟩;
      repeat' (first
        | exact PureRed.refl _ (.lit (.bool true))
        | refine PureRed.head rfl (fun _ => rfl) ?_)))

theorem ofNat_mul_eq (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b :=
  Int.natCast_mul a b

theorem mkExact_exists_exact (n : Int) (d : Nat) :
    ∃ (m : Int) (q : Nat), mkExact n d = .exact m q ∧ 0 < q ∧
      m * Int.ofNat (if d == 0 then 1 else d) = n * Int.ofNat q := by
  unfold mkExact
  let d' := if d == 0 then 1 else d
  have hd' : 0 < d' := by cases d <;> simp [d']
  by_cases hn : n == 0
  · have hn0 : n = 0 := eq_of_beq hn
    subst hn0
    exact ⟨0, 1, rfl, by omega, by simp⟩
  · have hnf : (n == 0) = false := Bool.eq_false_iff.mpr hn
    simp only [hnf]
    let g := Nat.gcd n.natAbs d'
    have hg_dvd_d : g ∣ d' := Nat.gcd_dvd_right n.natAbs d'
    have hg_dvd_n_nat : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d'
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd'
    have hq_pos : 0 < d' / g := Nat.div_pos (Nat.le_of_dvd hd' hg_dvd_d) hg_pos
    have hg_dvd_n : (Int.ofNat g) ∣ n := Int.ofNat_dvd_left.mpr hg_dvd_n_nat
    refine ⟨n / Int.ofNat g, d' / g, rfl, hq_pos, ?_⟩
    have h1 : (n / Int.ofNat g) * Int.ofNat g = n := Int.ediv_mul_cancel hg_dvd_n
    have h2 : Int.ofNat (d' / g) * Int.ofNat g = Int.ofNat d' := by
      rw [← ofNat_mul_eq, Nat.div_mul_cancel hg_dvd_d]
    change (n / Int.ofNat g) * Int.ofNat d' = n * Int.ofNat (d' / g)
    rw [← h2, ← Int.mul_assoc, Int.mul_comm (n / Int.ofNat g) (Int.ofNat (d' / g)),
        Int.mul_assoc, h1, Int.mul_comm]

theorem exactRatPair_cross (n : Int) (d : Nat) :
    (exactRatPair n d).1 * Int.ofNat (if d == 0 then 1 else d) =
    n * Int.ofNat (exactRatPair n d).2 := by
  obtain ⟨m, q, hmk, hq_pos, hcross⟩ := mkExact_exists_exact n d
  have hq_ne : (q == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hq_pos)
  unfold exactRatPair
  rw [hmk]
  simp only [hq_ne, Bool.false_eq_true, ↓reduceIte]
  exact hcross

theorem exactRatPair_zero_iff (n : Int) (d : Nat) :
    (exactRatPair n d).1 = 0 ↔ n = 0 := by
  have hc := exactRatPair_cross n d
  have hq : (0 : Int) < Int.ofNat (exactRatPair n d).2 := exactRatPair_intPos n d
  constructor
  · intro h0
    rw [h0, Int.zero_mul] at hc
    cases Int.mul_eq_zero.mp hc.symm with
    | inl hn => exact hn
    | inr hqz => omega
  · intro hn
    subst hn
    simp [exactRatPair, mkExact]

theorem mkExact_ratPair_cross (n : Int) (d : Nat) (hd : 0 < d) :
    ∃ (m : Int) (q : Nat), mkExact n d = .exact m q ∧
      (exactRatPair m q).1 * Int.ofNat d = n * Int.ofNat (exactRatPair m q).2 := by
  obtain ⟨m, q, hmk, hq_pos, hcross1⟩ := mkExact_exists_exact n d
  have hd_ne : (d == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd)
  rw [hd_ne] at hcross1
  simp only [Bool.false_eq_true, ↓reduceIte] at hcross1
  have hcross2 := exactRatPair_cross m q
  have hq_ne : (q == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hq_pos)
  rw [hq_ne] at hcross2
  simp only [Bool.false_eq_true, ↓reduceIte] at hcross2
  refine ⟨m, q, hmk, ?_⟩
  have hq_int : (0 : Int) < Int.ofNat q := Int.ofNat_lt.mpr hq_pos
  have hmul : ((exactRatPair m q).1 * Int.ofNat d) * Int.ofNat q =
              (n * Int.ofNat (exactRatPair m q).2) * Int.ofNat q := by
    calc ((exactRatPair m q).1 * Int.ofNat d) * Int.ofNat q
        = ((exactRatPair m q).1 * Int.ofNat q) * Int.ofNat d := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat q), ← Int.mul_assoc]
      _ = (m * Int.ofNat (exactRatPair m q).2) * Int.ofNat d := by rw [hcross2]
      _ = (m * Int.ofNat d) * Int.ofNat (exactRatPair m q).2 := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (exactRatPair m q).2) (Int.ofNat d), ← Int.mul_assoc]
      _ = (n * Int.ofNat q) * Int.ofNat (exactRatPair m q).2 := by rw [hcross1]
      _ = (n * Int.ofNat (exactRatPair m q).2) * Int.ofNat q := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q) (Int.ofNat (exactRatPair m q).2), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hq_int) hmul

theorem delta_numLt_exact (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numLt [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 <
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2))))) :=
  rfl

theorem delta_numGt_exact (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numGt [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2 <
       (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2))))) :=
  rfl

theorem delta_numAdd_exact_raw (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numAdd [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n1 == 0 then (Except.ok (.exact n2 d2) : Except DynErr NumVal)
           else if n2 == 0 then Except.ok (.exact n1 d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 +
              (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => DynExpr.lit (Lit.num v))) :=
  rfl

theorem delta_numSub_exact_raw (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numSub [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n1 == 0 then (Except.ok (mkExact (-n2) d2) : Except DynErr NumVal)
           else if n2 == 0 then Except.ok (.exact n1 d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 -
              (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => DynExpr.lit (Lit.num v))) :=
  rfl

theorem delta_numMul_exact_raw (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numMul [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if (n1 == 0) || (n2 == 0) then (Except.ok (mkExact 0 1) : Except DynErr NumVal)
           else if exactRatPair n1 d1 == (1, 1) then Except.ok (.exact n2 d2)
           else if exactRatPair n2 d2 == (1, 1) then Except.ok (.exact n1 d1)
           else if exactRatPair n1 d1 == (-1, 1) then Except.ok (mkExact (-n2) d2)
           else if exactRatPair n2 d2 == (-1, 1) then Except.ok (mkExact (-n1) d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * (exactRatPair n2 d2).1)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => DynExpr.lit (Lit.num v))) :=
  rfl

theorem delta_numDiv_exact_raw (Δ : Adts) (σ : DynStore) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numDiv [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n2 == 0 then (Except.error .divByZero : Except DynErr NumVal)
           else if n1 == 0 then Except.ok (mkExact 0 1)
           else Except.ok (mkExact
             ((if (exactRatPair n2 d2).1 < 0 then -1 else 1) * (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).1.natAbs))).map (fun v => DynExpr.lit (Lit.num v))) :=
  rfl

theorem evalPureTrue_bool_prim2_iff {Δ : Adts} {D : DynDefs} {p : Prim} {e1 e2 : DynExpr} {P : Prop} [Decidable P]
    (hv1 : isDynVal e1 = true) (hv2 : isDynVal e2 = true)
    (hδ : ∀ σ : DynStore, δ_step Δ σ p [e1, e2] = some (.ok (.lit (.bool (decide P))))) :
    EvalPureTrue Δ D (.primApp p [e1, e2]) ↔ P := by
  constructor
  · intro ht
    obtain ⟨a1, hred1⟩ := ht 0
    have hred2 : PureRed Δ D 0 (.primApp p [e1, e2]) 0 (.lit (.bool (decide P))) :=
      PureRed.prim2_val (.refl 0 e1) hv1 (.refl 0 e2) hv2 hδ
    have ⟨_, heq⟩ := PureRed.det_val hred2 rfl hred1 rfl
    injection heq with hlit
    injection hlit with hdec
    exact of_decide_eq_true hdec
  · intro hp a0
    refine ⟨a0, PureRed.prim2_val (.refl a0 e1) hv1 (.refl a0 e2) hv2 (fun σ => ?_)⟩
    rw [hδ σ, decide_eq_true hp]

theorem evalPureFalse_bool_prim2_iff {Δ : Adts} {D : DynDefs} {p : Prim} {e1 e2 : DynExpr} {P : Prop} [Decidable P]
    (hv1 : isDynVal e1 = true) (hv2 : isDynVal e2 = true)
    (hδ : ∀ σ : DynStore, δ_step Δ σ p [e1, e2] = some (.ok (.lit (.bool (decide P))))) :
    EvalPureFalse Δ D (.primApp p [e1, e2]) ↔ ¬ P := by
  constructor
  · intro hf
    obtain ⟨a1, hred1⟩ := hf 0
    have hred2 : PureRed Δ D 0 (.primApp p [e1, e2]) 0 (.lit (.bool (decide P))) :=
      PureRed.prim2_val (.refl 0 e1) hv1 (.refl 0 e2) hv2 hδ
    have ⟨_, heq⟩ := PureRed.det_val hred2 rfl hred1 rfl
    injection heq with hlit
    injection hlit with hdec
    exact of_decide_eq_false hdec
  · intro hnp a0
    refine ⟨a0, PureRed.prim2_val (.refl a0 e1) hv1 (.refl a0 e2) hv2 (fun σ => ?_)⟩
    rw [hδ σ, decide_eq_false hnp]

theorem delta_numAdd_exact (Δ : Adts) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    ∃ (n3 : Int) (d3 : Nat),
      (∀ σ : DynStore, δ_step Δ σ .numAdd [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
        some (.ok (.lit (.num (.exact n3 d3))))) ∧
      (exactRatPair n3 d3).1 * Int.ofNat ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2) =
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 +
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2) *
      Int.ofNat (exactRatPair n3 d3).2 := by
  by_cases hz1 : n1 == 0
  · have hn1 : n1 = 0 := eq_of_beq hz1
    have hm1 : (exactRatPair n1 d1).1 = 0 := (exactRatPair_zero_iff n1 d1).mpr hn1
    refine ⟨n2, d2, fun σ => ?_, ?_⟩
    · rw [delta_numAdd_exact_raw, hz1]; rfl
    · rw [hm1, ofNat_mul_eq]; grind
  · have hnz1 : (n1 == 0) = false := Bool.eq_false_iff.mpr hz1
    by_cases hz2 : n2 == 0
    · have hn2 : n2 = 0 := eq_of_beq hz2
      have hm2 : (exactRatPair n2 d2).1 = 0 := (exactRatPair_zero_iff n2 d2).mpr hn2
      refine ⟨n1, d1, fun σ => ?_, ?_⟩
      · rw [delta_numAdd_exact_raw, hnz1, hz2]; rfl
      · rw [hm2, ofNat_mul_eq]; grind
    · have hnz2 : (n2 == 0) = false := Bool.eq_false_iff.mpr hz2
      have hqq_pos : 0 < (exactRatPair n1 d1).2 * (exactRatPair n2 d2).2 :=
        Nat.mul_pos (exactRatPair_pos n1 d1) (exactRatPair_pos n2 d2)
      obtain ⟨m3, q3, hmk3, hcross3⟩ := mkExact_ratPair_cross
        ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 +
         (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
        ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2) hqq_pos
      refine ⟨m3, q3, fun σ => ?_, hcross3⟩
      rw [delta_numAdd_exact_raw, hnz1, hnz2]
      simp only [Bool.false_eq_true, ↓reduceIte, hmk3]
      rfl

theorem delta_numSub_exact (Δ : Adts) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    ∃ (n3 : Int) (d3 : Nat),
      (∀ σ : DynStore, δ_step Δ σ .numSub [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
        some (.ok (.lit (.num (.exact n3 d3))))) ∧
      (exactRatPair n3 d3).1 * Int.ofNat ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2) =
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 -
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2) *
      Int.ofNat (exactRatPair n3 d3).2 := by
  by_cases hz1 : n1 == 0
  · have hn1 : n1 = 0 := eq_of_beq hz1
    have hm1 : (exactRatPair n1 d1).1 = 0 := (exactRatPair_zero_iff n1 d1).mpr hn1
    let d2' := if d2 == 0 then 1 else d2
    have hd2' : 0 < d2' := by cases d2 <;> simp [d2']
    obtain ⟨m3, q3, hmk3, hcross3⟩ := mkExact_ratPair_cross (-n2) d2' hd2'
    have hmk_eq : mkExact (-n2) d2 = mkExact (-n2) d2' := by cases d2 <;> rfl
    rw [← hmk_eq] at hmk3
    refine ⟨m3, q3, fun σ => ?_, ?_⟩
    · rw [delta_numSub_exact_raw, hz1]
      simp only [↓reduceIte, hmk3]
      rfl
    · have hc2 := exactRatPair_cross n2 d2
      change (exactRatPair n2 d2).1 * Int.ofNat d2' = n2 * Int.ofNat (exactRatPair n2 d2).2 at hc2
      have hq1_eq : (exactRatPair n1 d1).2 = 1 := by simp [exactRatPair, mkExact, hn1]
      have hd2_int : (0 : Int) < Int.ofNat d2' := Int.ofNat_lt.mpr hd2'
      have h1 : Int.ofNat 1 = (1 : Int) := rfl
      rw [hm1, ofNat_mul_eq, hq1_eq, h1, Int.one_mul, Int.mul_one, Int.zero_mul, Int.zero_sub]
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd2_int)
      calc ((exactRatPair m3 q3).1 * Int.ofNat (exactRatPair n2 d2).2) * Int.ofNat d2'
          = ((exactRatPair m3 q3).1 * Int.ofNat d2') * Int.ofNat (exactRatPair n2 d2).2 := by grind
        _ = ((-n2) * Int.ofNat (exactRatPair m3 q3).2) * Int.ofNat (exactRatPair n2 d2).2 := by rw [hcross3]
        _ = (-(n2 * Int.ofNat (exactRatPair n2 d2).2)) * Int.ofNat (exactRatPair m3 q3).2 := by grind
        _ = (-((exactRatPair n2 d2).1 * Int.ofNat d2')) * Int.ofNat (exactRatPair m3 q3).2 := by rw [← hc2]
        _ = (-(exactRatPair n2 d2).1 * Int.ofNat (exactRatPair m3 q3).2) * Int.ofNat d2' := by grind
  · have hnz1 : (n1 == 0) = false := Bool.eq_false_iff.mpr hz1
    by_cases hz2 : n2 == 0
    · have hn2 : n2 = 0 := eq_of_beq hz2
      have hm2 : (exactRatPair n2 d2).1 = 0 := (exactRatPair_zero_iff n2 d2).mpr hn2
      refine ⟨n1, d1, fun σ => ?_, ?_⟩
      · rw [delta_numSub_exact_raw, hnz1, hz2]; rfl
      · rw [hm2, ofNat_mul_eq]; grind
    · have hnz2 : (n2 == 0) = false := Bool.eq_false_iff.mpr hz2
      have hqq_pos : 0 < (exactRatPair n1 d1).2 * (exactRatPair n2 d2).2 :=
        Nat.mul_pos (exactRatPair_pos n1 d1) (exactRatPair_pos n2 d2)
      obtain ⟨m3, q3, hmk3, hcross3⟩ := mkExact_ratPair_cross
        ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 -
         (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
        ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2) hqq_pos
      refine ⟨m3, q3, fun σ => ?_, hcross3⟩
      rw [delta_numSub_exact_raw, hnz1, hnz2]
      simp only [Bool.false_eq_true, ↓reduceIte, hmk3]
      rfl

theorem delta_numMul_exact_exists (Δ : Adts) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    ∃ (n3 : Int) (d3 : Nat),
      ∀ σ : DynStore, δ_step Δ σ .numMul [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
        some (.ok (.lit (.num (.exact n3 d3)))) := by
  have hmk : ∀ a b, ∃ m q, mkExact a b = .exact m q := fun a b => by
    obtain ⟨m, q, h, _, _⟩ := mkExact_exists_exact a b
    exact ⟨m, q, h⟩
  cases h0 : (n1 == 0) || (n2 == 0)
  · cases h1 : exactRatPair n1 d1 == (1, 1)
    · cases h2 : exactRatPair n2 d2 == (1, 1)
      · cases h3 : exactRatPair n1 d1 == (-1, 1)
        · cases h4 : exactRatPair n2 d2 == (-1, 1)
          · obtain ⟨m, q, hm⟩ := hmk ((exactRatPair n1 d1).1 * (exactRatPair n2 d2).1)
                                      ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2)
            exact ⟨m, q, fun σ => by rw [delta_numMul_exact_raw, h0, h1, h2, h3, h4]; simp [hm]; rfl⟩
          · obtain ⟨m, q, hm⟩ := hmk (-n1) d1
            exact ⟨m, q, fun σ => by rw [delta_numMul_exact_raw, h0, h1, h2, h3, h4]; simp [hm]; rfl⟩
        · obtain ⟨m, q, hm⟩ := hmk (-n2) d2
          exact ⟨m, q, fun σ => by rw [delta_numMul_exact_raw, h0, h1, h2, h3]; simp [hm]; rfl⟩
      · exact ⟨n1, d1, fun σ => by rw [delta_numMul_exact_raw, h0, h1, h2]; rfl⟩
    · exact ⟨n2, d2, fun σ => by rw [delta_numMul_exact_raw, h0, h1]; rfl⟩
  · exact ⟨0, 1, fun σ => by rw [delta_numMul_exact_raw, h0]; rfl⟩

theorem delta_numDiv_exact_ne_zero (Δ : Adts) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)
    (hne : n2 ≠ 0) :
    ∃ (n3 : Int) (d3 : Nat),
      ∀ σ : DynStore, δ_step Δ σ .numDiv [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
        some (.ok (.lit (.num (.exact n3 d3)))) := by
  have hnz2 : (n2 == 0) = false := beq_eq_false_iff_ne.mpr hne
  cases hz1 : n1 == 0
  · obtain ⟨m3, q3, hmk3, _, _⟩ := mkExact_exists_exact
      ((if (exactRatPair n2 d2).1 < 0 then -1 else 1) * (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2)
      ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).1.natAbs)
    exact ⟨m3, q3, fun σ => by rw [delta_numDiv_exact_raw, hnz2, hz1]; simp only [Bool.false_eq_true, ↓reduceIte, hmk3]; rfl⟩
  · exact ⟨0, 1, fun σ => by rw [delta_numDiv_exact_raw, hnz2, hz1]; rfl⟩

theorem PureRed.record_vals {Δ : Adts} {D : DynDefs} {a0 : Nat}
    {vfs : List (PString × DynExpr)} (hvfs : isDynValFields vfs = true) :
    PureRed Δ D a0 (.record none vfs) (a0 + 1) (.record (some a0) vfs) := by
  refine PureRed.single rfl (fun σ => ?_)
  have hstep : dynStepFieldList Δ D σ a0 vfs = .allVals := by
    induction vfs with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [isDynValFields, Bool.and_eq_true] at hvfs
      simp [dynStepFieldList, hvfs.1, ih hvfs.2]
  simp [dynStepFn, hstep]

theorem PureRed.congr_record_field {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {pre : List (PString × DynExpr)} {k : PString} {e e' : DynExpr} {post : List (PString × DynExpr)}
    (hpre : isDynValFields pre = true)
    (hred : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.record none (pre ++ (k, e) :: post)) a1 (.record none (pre ++ (k, e') :: post)) := by
  have hstepPre : ∀ (σ σ' : DynStore) (ax ay : Nat) (x x' : DynExpr),
      isDynVal x = false →
      dynStepFn Δ D σ ax x = some (σ', ay, DynStepOutcome.step x') →
      dynStepFieldList Δ D σ ax (pre ++ (k, x) :: post) = .stepped σ' ay pre k x' post := by
    intro σ σ' ax ay x x' hnv hst
    induction pre with
    | nil => simp [dynStepFieldList, hnv, hst]
    | cons kv rest ih =>
      rcases kv with ⟨fk, fv⟩
      simp only [isDynValFields, Bool.and_eq_true] at hpre
      simp [dynStepFieldList, hpre.1, ih hpre.2]
  induction hred with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hstepPre σ σ _ _ _ _ hnv (hstep σ)]

theorem PureRed.congr_app_args {Δ : Adts} {D : DynDefs} {a0 a1 : Nat}
    {fn : DynExpr} (hfn : isDynVal fn = true)
    {pre : List DynExpr} {e e' : DynExpr} {post : List DynExpr}
    (hpre : isDynValList pre = true)
    (hred : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.app fn (pre ++ e :: post)) a1 (.app fn (pre ++ e' :: post)) := by
  have hstepPre : ∀ (σ σ' : DynStore) (ax ay : Nat) (x x' : DynExpr),
      isDynVal x = false →
      dynStepFn Δ D σ ax x = some (σ', ay, DynStepOutcome.step x') →
      dynStepArgList Δ D σ ax (pre ++ x :: post) = .stepped σ' ay pre x' post := by
    intro σ σ' ax ay x x' hnv hst
    induction pre with
    | nil => simp [dynStepArgList, hnv, hst]
    | cons p ps ih =>
      simp only [isDynValList, Bool.and_eq_true] at hpre
      simp [dynStepArgList, hpre.1, ih hpre.2]
  induction hred with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [dynStepFn, hfn, hstepPre σ σ _ _ _ _ hnv (hstep σ)]

theorem dynStepArgList_allVals (Δ : Adts) (D : DynDefs) (σ : DynStore) (a1 : Nat)
    {vs : List DynExpr} (hvs : isDynValList vs = true) :
    dynStepArgList Δ D σ a1 vs = .allVals := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [isDynValList, Bool.and_eq_true] at hvs
    simp [dynStepArgList, hvs.1, ih hvs.2]

theorem PureRed.app_vals_lam {Δ : Adts} {D : DynDefs} {a0 a1 a2 : Nat}
    {fn body v : DynExpr} {arity : Nat} {vs : List DynExpr}
    (hfn : PureRed Δ D a0 fn a1 (.lam arity body))
    (hvs : isDynValList vs = true)
    (hlen : vs.length = arity)
    (hbody : PureRed Δ D a1 (dynSubstList Δ vs body) a2 v) :
    PureRed Δ D a0 (.app fn vs) a2 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [dynStepFn, isDynVal, dynStepArgList_allVals Δ D σ a1 hvs, hlen]

def vcDirectDynEnv (keep : Nat) (vs : List DynExpr) (idx : Nat) : DynExpr :=
  if idx < keep then .bvar idx
  else if h : idx - keep < vs.length then vs[idx - keep]
  else .bvar (idx - vs.length)

theorem vcDirectDynEnv_zero_eq_dynSubstEnv (vs : List DynExpr) :
    vcDirectDynEnv 0 vs = dynSubstEnv vs := by
  funext idx
  simp [vcDirectDynEnv, dynSubstEnv]

theorem vcDirectDynEnv_one_eq_dynLiftN (Δ : Adts) {vs : List DynExpr}
    (hClosed : ∀ v ∈ vs, dynRename Δ (fun j => j + 1) v = v) :
    vcDirectDynEnv 1 vs = dynLiftN Δ 1 (dynSubstEnv vs) := by
  funext idx
  cases idx with
  | zero => rfl
  | succ j =>
    have hnl : ¬ (j + 1 < 1) := by omega
    simp only [vcDirectDynEnv, dynLiftN, dynSubstEnv, hnl, ↓reduceIte, Nat.add_sub_cancel]
    split
    · rename_i hj
      exact (hClosed vs[j] (List.getElem_mem hj)).symm
    · dsimp only [dynRename]
      exact congrArg DynExpr.bvar (by omega)

mutual
def directSubstDynBvars (σ : Nat → DynExpr) : DynExpr → DynExpr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam arity body => .lam arity (directSubstDynBvars σ body)
  | .recLam arities bodies idx => .recLam arities (directSubstDynBvarsList σ bodies) idx
  | .letrec arities bodies body =>
    .letrec arities (directSubstDynBvarsList σ bodies) (directSubstDynBvars σ body)
  | .methVal fnBody => .methVal (directSubstDynBvars σ fnBody)
  | .tuple alloc es => .tuple alloc (directSubstDynBvarsList σ es)
  | .tupleGet e idx => .tupleGet (directSubstDynBvars σ e) idx
  | .record alloc fs => .record alloc (directSubstDynBvarsFields σ fs)
  | .recExtend base updates =>
    .recExtend (directSubstDynBvars σ base) (directSubstDynBvarsFields σ updates)
  | .getField e k => .getField (directSubstDynBvars σ e) k
  | .getFieldDirect e k => .getFieldDirect (directSubstDynBvars σ e) k
  | .rowLit alloc fs => .rowLit alloc (directSubstDynBvarsFields σ fs)
  | .rowLit1 col val => .rowLit1 (directSubstDynBvars σ col) (directSubstDynBvars σ val)
  | .rowGet row col => .rowGet (directSubstDynBvars σ row) (directSubstDynBvars σ col)
  | .rowHas row col => .rowHas (directSubstDynBvars σ row) (directSubstDynBvars σ col)
  | .rowColCount row => .rowColCount (directSubstDynBvars σ row)
  | .rowColNameN row idx => .rowColNameN (directSubstDynBvars σ row) (directSubstDynBvars σ idx)
  | .tableLit alloc cols rows => .tableLit alloc cols (directSubstDynBvarsRows σ rows)
  | .tableEmpty1 col => .tableEmpty1 (directSubstDynBvars σ col)
  | .tableEmptyFromRow row => .tableEmptyFromRow (directSubstDynBvars σ row)
  | .tableLen tbl => .tableLen (directSubstDynBvars σ tbl)
  | .tableColCount tbl => .tableColCount (directSubstDynBvars σ tbl)
  | .tableColNameN tbl idx => .tableColNameN (directSubstDynBvars σ tbl) (directSubstDynBvars σ idx)
  | .tableRowN tbl idx => .tableRowN (directSubstDynBvars σ tbl) (directSubstDynBvars σ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (directSubstDynBvars σ tbl) (directSubstDynBvars σ rowIdx) (directSubstDynBvars σ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (directSubstDynBvars σ tbl) (directSubstDynBvars σ rowIdx) (directSubstDynBvars σ colIdx)
  | .tableRow tbl args => .tableRow (directSubstDynBvars σ tbl) (directSubstDynBvarsList σ args)
  | .tableEmpty tbl => .tableEmpty (directSubstDynBvars σ tbl)
  | .tableAddRow tbl row => .tableAddRow (directSubstDynBvars σ tbl) (directSubstDynBvars σ row)
  | .tableStack t1 t2 => .tableStack (directSubstDynBvars σ t1) (directSubstDynBvars σ t2)
  | .tableHConcat t1 t2 => .tableHConcat (directSubstDynBvars σ t1) (directSubstDynBvars σ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (directSubstDynBvars σ tbl) (directSubstDynBvars σ col) (directSubstDynBvars σ valsTbl)
  | .tableDrop tbl col => .tableDrop (directSubstDynBvars σ tbl) (directSubstDynBvars σ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (directSubstDynBvars σ tbl) (directSubstDynBvars σ oldCol) (directSubstDynBvars σ newCol)
  | .tableSelect tbl colsExprs =>
    .tableSelect (directSubstDynBvars σ tbl) (directSubstDynBvarsList σ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef init => .allocRef (directSubstDynBvars σ init)
  | .allocUninit => .allocUninit
  | .deref e => .deref (directSubstDynBvars σ e)
  | .setRef r v => .setRef (directSubstDynBvars σ r) (directSubstDynBvars σ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elems => .rawArrayLit (directSubstDynBvarsList σ elems)
  | .rawArrayOf init count =>
    .rawArrayOf (directSubstDynBvars σ init) (directSubstDynBvars σ count)
  | .rawArrayGet arr idx => .rawArrayGet (directSubstDynBvars σ arr) (directSubstDynBvars σ idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (directSubstDynBvars σ arr) (directSubstDynBvars σ idx) (directSubstDynBvars σ val)
  | .rawArrayLen arr => .rawArrayLen (directSubstDynBvars σ arr)
  | .adtCtor adtId varIdx alloc args =>
    .adtCtor adtId varIdx alloc (directSubstDynBvarsList σ args)
  | .cases_ adtId scrut branches elseBr =>
    .cases_ adtId (directSubstDynBvars σ scrut) branches elseBr
  | .isAdt adtId e => .isAdt adtId (directSubstDynBvars σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (directSubstDynBvars σ e)
  | .asTag tag s e => .asTag tag (directSubstDynBvars σ s) (directSubstDynBvars σ e)
  | .app fn args => .app (directSubstDynBvars σ fn) (directSubstDynBvarsList σ args)
  | .primApp p args => .primApp p (directSubstDynBvarsList σ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (directSubstDynBvarsList σ args)
  | .let_ val body => .let_ (directSubstDynBvars σ val) (directSubstDynBvars σ body)
  | .if_ c t e => .if_ (directSubstDynBvars σ c) (directSubstDynBvars σ t) (directSubstDynBvars σ e)
  | .seq e1 e2 => .seq (directSubstDynBvars σ e1) (directSubstDynBvars σ e2)
  | .tryCatch b h => .tryCatch (directSubstDynBvars σ b) (directSubstDynBvars σ h)
  | .raise e => .raise (directSubstDynBvars σ e)
  | .refineCast lbl val cond => .refineCast lbl (directSubstDynBvars σ val) (directSubstDynBvars σ cond)
  | .refineCheck lbl val cond => .refineCheck lbl (directSubstDynBvars σ val) (directSubstDynBvars σ cond)

def directSubstDynBvarsList (σ : Nat → DynExpr) : List DynExpr → List DynExpr
  | [] => []
  | x :: xs => directSubstDynBvars σ x :: directSubstDynBvarsList σ xs

def directSubstDynBvarsFields (σ : Nat → DynExpr) : List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, x) :: xs => (k, directSubstDynBvars σ x) :: directSubstDynBvarsFields σ xs

def directSubstDynBvarsRows (σ : Nat → DynExpr) : List (List DynExpr) → List (List DynExpr)
  | [] => []
  | r :: rs => directSubstDynBvarsList σ r :: directSubstDynBvarsRows σ rs
end

mutual
theorem directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ {e : DynExpr}, hasInnerDynValBinder e = false → directSubstDynBvars σ e = dynSubst Δ σ e
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit, _ => rfl
  | .lam _ _, h | .recLam _ _ _, h | .letrec _ _ _, h | .methVal _, h
  | .cases_ _ _ _ _, h | .let_ _ _, h | .refineCast _ _ _, h => by simp [hasInnerDynValBinder] at h
  | .tuple _ es, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h]
  | .tupleGet x _, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .record _ fs, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsFields_eq_dynSubstFields_of_not_hasInnerDynValBinder Δ σ h]
  | .recExtend base updates, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsFields_eq_dynSubstFields_of_not_hasInnerDynValBinder Δ σ h.2]
  | .getField x _, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .getFieldDirect x _, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .rowLit _ fs, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsFields_eq_dynSubstFields_of_not_hasInnerDynValBinder Δ σ h]
  | .rowLit1 a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rowGet a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rowHas a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rowColCount x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .rowColNameN a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableLit _ _ rows, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsRows_eq_dynSubstRows_of_not_hasInnerDynValBinder Δ σ h]
  | .tableEmpty1 x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .tableEmptyFromRow x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .tableLen x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .tableColCount x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .tableColNameN a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableRowN a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableCell a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableCellIndex a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableRow tbl args, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableEmpty x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .tableAddRow a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableStack a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableHConcat a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableReplaceCol a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableDrop a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableRename a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tableSelect tbl args, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h.2]
  | .allocRef x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .deref x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .setRef a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rawArrayLit es, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h]
  | .rawArrayOf a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rawArrayGet a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rawArraySet a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .rawArrayLen x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .adtCtor _ _ _ es, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h]
  | .isAdt _ x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .isVariant _ _ x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]
  | .asTag _ a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .app tbl args, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h.2]
  | .primApp _ es, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h]
  | .eqStep _ _ _ es, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h]
  | .if_ a b c, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1.2,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .seq a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .tryCatch a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .refineCheck _ a b, h => by
    simp only [hasInnerDynValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvars, dynSubst,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.2]
  | .raise x, h => by
    simp [hasInnerDynValBinder] at h
    simp [directSubstDynBvars, dynSubst, directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h]

theorem directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ {es : List DynExpr}, hasInnerDynValBinderList es = false →
      directSubstDynBvarsList σ es = dynSubstExprs Δ σ es
  | [], _ => rfl
  | x :: xs, h => by
    simp only [hasInnerDynValBinderList, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvarsList, dynSubstExprs,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h.2]

theorem directSubstDynBvarsFields_eq_dynSubstFields_of_not_hasInnerDynValBinder (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ {fs : List (PString × DynExpr)}, hasInnerDynValBinderFields fs = false →
      directSubstDynBvarsFields σ fs = dynSubstFields Δ σ fs
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [hasInnerDynValBinderFields, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvarsFields, dynSubstFields,
      directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsFields_eq_dynSubstFields_of_not_hasInnerDynValBinder Δ σ h.2]

theorem directSubstDynBvarsRows_eq_dynSubstRows_of_not_hasInnerDynValBinder (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ {rs : List (List DynExpr)}, hasInnerDynValBinderRows rs = false →
      directSubstDynBvarsRows σ rs = dynSubstRows Δ σ rs
  | [], _ => rfl
  | r :: rs, h => by
    simp only [hasInnerDynValBinderRows, Bool.or_eq_false_iff] at h
    simp [directSubstDynBvarsRows, dynSubstRows,
      directSubstDynBvarsList_eq_dynSubstExprs_of_not_hasInnerDynValBinder Δ σ h.1,
      directSubstDynBvarsRows_eq_dynSubstRows_of_not_hasInnerDynValBinder Δ σ h.2]
end

def vcOpenDynExpr (vcAdts : Adts) (vs : List DynExpr) (d : DynExpr) : DynExpr :=
  if !hasInnerDynValBinder d then
    directSubstDynBvars (vcDirectDynEnv 0 vs) d
  else
    dynSubstList vcAdts vs d

theorem vcOpenDynExpr_eq_dynSubstList (vcAdts : Adts) (vs : List DynExpr) (d : DynExpr) :
    vcOpenDynExpr vcAdts vs d = dynSubstList vcAdts vs d := by
  unfold vcOpenDynExpr
  by_cases h : !hasInnerDynValBinder d
  · simp only [h, ↓reduceIte]
    simp only [Bool.not_eq_true'] at h
    rw [directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ h,
      vcDirectDynEnv_zero_eq_dynSubstEnv]
    rfl
  · simp [h]

def vcPureGoalDynExpr
    (vcAdts : Adts) (cone : ReachableCone) (vs : List DynExpr)
    (valExpr condExpr : Expr) : DynExpr :=
  let valDyn := coneDynExpr cone valExpr
  let condDyn := coneDynExpr cone condExpr
  if !hasInnerDynValBinder valDyn && !hasInnerDynValBinder condDyn then
    .let_
      (directSubstDynBvars (vcDirectDynEnv 0 vs) valDyn)
      (directSubstDynBvars (vcDirectDynEnv 1 vs) condDyn)
  else
    vcOpenDynExpr vcAdts vs (.let_ valDyn condDyn)

theorem vcPureGoalDynExpr_eq_dynSubstList
    (vcAdts : Adts) (cone : ReachableCone) {vs : List DynExpr}
    (hClosed : ∀ v ∈ vs, dynRename vcAdts (fun j => j + 1) v = v)
    (valExpr condExpr : Expr) :
    vcPureGoalDynExpr vcAdts cone vs valExpr condExpr =
      dynSubstList vcAdts vs (.let_ (coneDynExpr cone valExpr) (coneDynExpr cone condExpr)) := by
  unfold vcPureGoalDynExpr
  dsimp only
  by_cases hnb : !hasInnerDynValBinder (coneDynExpr cone valExpr) && !hasInnerDynValBinder (coneDynExpr cone condExpr)
  · simp only [hnb, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnb
    rw [directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.1,
        directSubstDynBvars_eq_dynSubst_of_not_hasInnerDynValBinder vcAdts _ hnb.2,
        vcDirectDynEnv_zero_eq_dynSubstEnv,
        vcDirectDynEnv_one_eq_dynLiftN vcAdts hClosed]
    rfl
  · simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    exact vcOpenDynExpr_eq_dynSubstList vcAdts vs _

def resolveValPredArgs
    (cone : ReachableCone)
    (vcDefPure : Nat → Bool)
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : List ValPredArg → Option (List DynExpr)
  | [] => some []
  | .localBvar idx :: rest =>
    match binders[idx]?, vs[idx]? with
    | some ent, some v =>
      if !isPureVcBinder ent then none
      else
        match resolveValPredArgs cone vcDefPure binders vs rest with
        | some tail => some (v :: tail)
        | none => none
    | _, _ => none
  | .globalDef defIdx :: rest =>
    if !coneHasDef cone defIdx || !vcDefPure (coneRemapDef cone defIdx) then none
    else
      match resolveValPredArgs cone vcDefPure binders vs rest with
      | some tail => some (.gvar (coneRemapDef cone defIdx) :: tail)
      | none => none
  | .unresolvable :: _ => none

mutual
def denoteValPred
    (vcAdts : Adts)
    (vcDefs : DynDefs)
    (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : ValPredSpec → DynExpr → Prop
  | .num, v => ValNum v
  | .str, v => ValStr v
  | .bool, v => ValBool v
  | .nothing, v => ValNothing v
  | .anyVal, v => isDynVal v = true
  | .adtOther _ _ _, v => isDynVal v = true
  | .recordSeedOnly _, v => isDynVal v = true
  | .list adtId _ elemPred, v =>
    ValList (coneRemapAdt cone adtId)
      (denoteValPred vcAdts vcDefs vcDefPure cone binders vs elemPred)
      v
  | .record [], v => isDynVal v = true
  | .record (f :: fs), r =>
    isDynVal r = true ∧
    denoteValPredRecordFields vcAdts vcDefs vcDefPure cone binders vs (f :: fs) r
  | .refine base predIdx? _ valArgs, x =>
    match predIdx? with
    | none => denoteValPred vcAdts vcDefs vcDefPure cone binders vs base x
    | some predDefIdx =>
      if !isPureValPredSpec base || !coneHasDef cone predDefIdx || !vcDefPure (coneRemapDef cone predDefIdx) then
        denoteValPred vcAdts vcDefs vcDefPure cone binders vs base x
      else
        match resolveValPredArgs cone vcDefPure binders vs valArgs with
        | none => denoteValPred vcAdts vcDefs vcDefPure cone binders vs base x
        | some argExprs =>
          denoteValPred vcAdts vcDefs vcDefPure cone binders vs base x ∧
          EvalPureTrue vcAdts vcDefs (.app (.gvar (coneRemapDef cone predDefIdx)) (argExprs ++ [x]))

def denoteValPredRecordFields
    (vcAdts : Adts)
    (vcDefs : DynDefs)
    (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (binders : List VcBinderEntry)
    (vs : List DynExpr) : List (PString × ValPredSpec) → DynExpr → Prop
  | [], _ => True
  | [(fnm, fp)], r =>
    HasDirectField fnm (denoteValPred vcAdts vcDefs vcDefPure cone binders vs fp) r
  | (fnm, fp) :: f2 :: rest, r =>
    HasDirectField fnm (denoteValPred vcAdts vcDefs vcDefPure cone binders vs fp) r ∧
    denoteValPredRecordFields vcAdts vcDefs vcDefPure cone binders vs (f2 :: rest) r
end

def denoteVcBinderAt
    (vcAdts : Adts) (vcDefs : DynDefs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (allBinders : List VcBinderEntry) (allVs : List DynExpr)
    (ent : VcBinderEntry) (v : DynExpr) : Prop :=
  if ent.isPolyOrRef then
    isDynVal v = true
  else
    let pProp := denoteValPred vcAdts vcDefs vcDefPure cone allBinders allVs ent.predSpec v
    match ent.letRhs? with
    | some rhs => pProp ∧ EvalPureEq vcAdts vcDefs (vcOpenDynExpr vcAdts allVs (coneDynExpr cone rhs)) v
    | none => pProp

def ConeBindersHold
    (vcAdts : Adts) (vcDefs : DynDefs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (allBinders : List VcBinderEntry) (allVs : List DynExpr) :
    List VcBinderEntry → List DynExpr → Prop
  | [], [] => True
  | ent :: bRest, v :: vRest =>
    denoteVcBinderAt vcAdts vcDefs vcDefPure cone allBinders allVs ent v ∧
    ConeBindersHold vcAdts vcDefs vcDefPure cone allBinders allVs bRest vRest
  | _, _ => False

def denoteVcPathFactAt
    (vcAdts : Adts) (vcDefs : DynDefs)
    (cone : ReachableCone) (allVs : List DynExpr)
    (pf : VcPathFact) (aid : Nat) : Prop :=
  match pf with
  | .ifCond true c => EvalPureTrue vcAdts vcDefs (vcOpenDynExpr vcAdts allVs (coneDynExpr cone c))
  | .ifCond false c => EvalPureFalse vcAdts vcDefs (vcOpenDynExpr vcAdts allVs (coneDynExpr cone c))
  | .casesMatch s adtId vi _ fIdxs =>
    let sDyn := coneDynExpr cone s
    let scrut := vcOpenDynExpr vcAdts allVs sDyn
    let fieldVals := fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)
    let ctor := DynExpr.adtCtor (coneRemapAdt cone adtId) vi (some aid) fieldVals
    match sDyn with
    | .bvar bIdx =>
      if bIdx < allVs.length then
        scrut = ctor
      else
        ∃ a0 a1 : Nat, PureRed vcAdts vcDefs a0 scrut a1 ctor
    | _ =>
      ∃ a0 a1 : Nat, PureRed vcAdts vcDefs a0 scrut a1 ctor

def ConePathFactsHold
    (vcAdts : Adts) (vcDefs : DynDefs)
    (cone : ReachableCone) (allVs : List DynExpr) :
    List VcPathFact → Prop
  | [] => True
  | .ifCond pol c :: rest =>
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.ifCond pol c) 0 ∧
    ConePathFactsHold vcAdts vcDefs cone allVs rest
  | .casesMatch s adtId vi ts fIdxs :: rest =>
    (∃ aid : Nat, denoteVcPathFactAt vcAdts vcDefs cone allVs (.casesMatch s adtId vi ts fIdxs) aid) ∧
    ConePathFactsHold vcAdts vcDefs cone allVs rest

def quantifyVcVals : Nat → List DynExpr → (List DynExpr → Prop) → Prop
  | 0, accRev, k => k accRev.reverse
  | n + 1, accRev, k => ∀ v : DynExpr, quantifyVcVals n (v :: accRev) k

def countCasesMatchFacts : List VcPathFact → Nat
  | [] => 0
  | .casesMatch _ _ _ _ _ :: rest => 1 + countCasesMatchFacts rest
  | .ifCond _ _ :: rest => countCasesMatchFacts rest

def quantifyVcCasesAid : Nat → List Nat → (List Nat → Prop) → Prop
  | 0, accRev, k => k accRev.reverse
  | n + 1, accRev, k => ∀ aid : Nat, quantifyVcCasesAid n (aid :: accRev) k

def denoteVcBindersChain
    (vcAdts : Adts) (vcDefs : DynDefs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (allBinders : List VcBinderEntry) (allVs : List DynExpr) :
    List VcBinderEntry → List DynExpr → Prop → Prop
  | [], _, cont => cont
  | _, [], cont => cont
  | ent :: bRest, v :: vRest, cont =>
    let restProp := denoteVcBindersChain vcAdts vcDefs vcDefPure cone allBinders allVs bRest vRest cont
    if ent.isPolyOrRef then
      (isDynVal v = true) → restProp
    else
      let pProp := denoteValPred vcAdts vcDefs vcDefPure cone allBinders allVs ent.predSpec v
      match ent.letRhs? with
      | some rhs =>
        pProp →
        EvalPureEq vcAdts vcDefs (vcOpenDynExpr vcAdts allVs (coneDynExpr cone rhs)) v →
        restProp
      | none =>
        pProp → restProp

def denoteVcPathFactsChain
    (vcAdts : Adts) (vcDefs : DynDefs)
    (cone : ReachableCone) (allVs : List DynExpr) :
    List VcPathFact → List Nat → Prop → Prop
  | [], _, cont => cont
  | .ifCond pol c :: rest, aids, cont =>
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.ifCond pol c) 0 →
    denoteVcPathFactsChain vcAdts vcDefs cone allVs rest aids cont
  | .casesMatch s adtId vi ts fIdxs :: rest, aid :: aidsRest, cont =>
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.casesMatch s adtId vi ts fIdxs) aid →
    denoteVcPathFactsChain vcAdts vcDefs cone allVs rest aidsRest cont
  | .casesMatch s adtId vi ts fIdxs :: rest, [], cont =>
    denoteVcPathFactAt vcAdts vcDefs cone allVs (.casesMatch s adtId vi ts fIdxs) 0 →
    denoteVcPathFactsChain vcAdts vcDefs cone allVs rest [] cont

def _root_.StaticPyret.GeneratedVcItem.CastSafePropAt
    (vc : GeneratedVcItem) (vs : List DynExpr) : Prop :=
  let vcAdts := coneVcAdts vc.cone
  let vcDefs := coneVcDynDefs vc.cone
  let vcDefPure := dynStoreFreeDefPred vcDefs
  ConeBindersHold vcAdts vcDefs vcDefPure vc.cone vc.binders vs vc.binders vs →
  ConePathFactsHold vcAdts vcDefs vc.cone vs vc.pathFacts →
  if vc.isValStoreFree then
    EvalPureTrue vcAdts vcDefs
      (vcPureGoalDynExpr vcAdts vc.cone vs vc.valExpr vc.condOnBvar0Expr)
  else
    ∀ v_target : DynExpr,
      denoteValPred vcAdts vcDefs vcDefPure vc.cone vc.binders vs vc.actualPred v_target →
      EvalPureTrue vcAdts vcDefs
        (vcOpenDynExpr vcAdts (v_target :: vs) (coneDynExpr vc.cone vc.condOnBvar0Expr))

def _root_.StaticPyret.GeneratedVcItem.CastSafeProp (vc : GeneratedVcItem) : Prop :=
  let vcAdts := coneVcAdts vc.cone
  let vcDefs := coneVcDynDefs vc.cone
  let vcDefPure := dynStoreFreeDefPred vcDefs
  quantifyVcVals vc.binders.length [] (fun vs =>
    quantifyVcCasesAid (countCasesMatchFacts vc.pathFacts) [] (fun aids =>
      if vc.isValStoreFree then
        denoteVcBindersChain vcAdts vcDefs vcDefPure vc.cone vc.binders vs vc.binders vs
          (denoteVcPathFactsChain vcAdts vcDefs vc.cone vs vc.pathFacts aids
            (EvalPureTrue vcAdts vcDefs
              (vcPureGoalDynExpr vcAdts vc.cone vs vc.valExpr vc.condOnBvar0Expr)))
      else
        ∀ v_target : DynExpr,
          denoteVcBindersChain vcAdts vcDefs vcDefPure vc.cone vc.binders vs vc.binders vs
            (denoteVcPathFactsChain vcAdts vcDefs vc.cone vs vc.pathFacts aids
              (denoteValPred vcAdts vcDefs vcDefPure vc.cone vc.binders vs vc.actualPred v_target →
                EvalPureTrue vcAdts vcDefs
                  (vcOpenDynExpr vcAdts (v_target :: vs) (coneDynExpr vc.cone vc.condOnBvar0Expr))))))

private theorem instantiate_quantifyVcVals {k : List DynExpr → Prop} :
    ∀ (vs accRev : List DynExpr),
      quantifyVcVals vs.length accRev k →
      k (accRev.reverse ++ vs)
  | [], accRev, h => by
    simp [quantifyVcVals] at h ⊢
    exact h
  | v :: rest, accRev, h => by
    have ih := instantiate_quantifyVcVals rest (v :: accRev) (h v)
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem instantiate_quantifyVcCasesAid {k : List Nat → Prop} :
    ∀ (aids accRev : List Nat),
      quantifyVcCasesAid aids.length accRev k →
      k (accRev.reverse ++ aids)
  | [], accRev, h => by
    simp [quantifyVcCasesAid] at h ⊢
    exact h
  | a :: rest, accRev, h => by
    have ih := instantiate_quantifyVcCasesAid rest (a :: accRev) (h a)
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem apply_denoteVcBindersChain
    {vcAdts : Adts} {vcDefs : DynDefs} {vcDefPure : Nat → Bool}
    {cone : ReachableCone}
    {allBinders : List VcBinderEntry} {allVs : List DynExpr} {cont : Prop} :
    ∀ {bs : List VcBinderEntry} {vs : List DynExpr},
      denoteVcBindersChain vcAdts vcDefs vcDefPure cone allBinders allVs bs vs cont →
      ConeBindersHold vcAdts vcDefs vcDefPure cone allBinders allVs bs vs →
      cont
  | [], [], hChain, _ => hChain
  | [], _ :: _, _, hHold => False.elim hHold
  | _ :: _, [], _, hHold => False.elim hHold
  | ent :: bRest, v :: vRest, hChain, hHold => by
    rcases hHold with ⟨hHead, hTail⟩
    simp only [denoteVcBindersChain, denoteVcBinderAt] at hChain hHead
    by_cases hipr : ent.isPolyOrRef
    · simp only [hipr, ↓reduceIte] at hChain hHead
      exact apply_denoteVcBindersChain (hChain hHead) hTail
    · simp only [hipr, Bool.false_eq_true, ↓reduceIte] at hChain hHead
      cases hRhs : ent.letRhs? with
      | none =>
        simp only [hRhs] at hChain hHead
        exact apply_denoteVcBindersChain (hChain hHead) hTail
      | some rhs =>
        simp only [hRhs] at hChain hHead
        exact apply_denoteVcBindersChain (hChain hHead.1 hHead.2) hTail

private theorem extract_aids_of_conePathFactsHold
    {vcAdts : Adts} {vcDefs : DynDefs}
    {cone : ReachableCone} {allVs : List DynExpr} :
    ∀ (pfs : List VcPathFact),
      ConePathFactsHold vcAdts vcDefs cone allVs pfs →
      ∃ aids : List Nat,
        aids.length = countCasesMatchFacts pfs ∧
        ∀ {cont : Prop},
          denoteVcPathFactsChain vcAdts vcDefs cone allVs pfs aids cont →
          cont
  | [], _ => ⟨[], rfl, fun h => h⟩
  | .ifCond pol c :: rest, hHold => by
    rcases hHold with ⟨hHead, hTail⟩
    obtain ⟨aids, hLen, hApp⟩ := extract_aids_of_conePathFactsHold rest hTail
    exact ⟨aids, hLen, fun hChain => hApp (hChain hHead)⟩
  | .casesMatch s adtId vi ts fIdxs :: rest, hHold => by
    rcases hHold with ⟨⟨aid, hAid⟩, hTail⟩
    obtain ⟨aids, hLen, hApp⟩ := extract_aids_of_conePathFactsHold rest hTail
    refine ⟨aid :: aids, ?_, fun hChain => hApp (hChain hAid)⟩
    simp [countCasesMatchFacts, hLen, Nat.add_comm]

theorem GeneratedVcItem.CastSafeProp_implies_CastSafePropAt
    {vc : GeneratedVcItem} {vs : List DynExpr}
    (hCastSafeProp : vc.CastSafeProp)
    (hvs : vs.length = vc.binders.length) :
    vc.CastSafePropAt vs := by
  dsimp only [GeneratedVcItem.CastSafeProp] at hCastSafeProp
  dsimp only [GeneratedVcItem.CastSafePropAt]
  rw [← hvs] at hCastSafeProp
  have h2 := instantiate_quantifyVcVals vs [] hCastSafeProp
  simp only [List.reverse_nil, List.nil_append] at h2
  intro hBinders hPathFacts
  obtain ⟨aids, hAidsLen, hApplyFacts⟩ := extract_aids_of_conePathFactsHold vc.pathFacts hPathFacts
  rw [← hAidsLen] at h2
  have h3 := instantiate_quantifyVcCasesAid aids [] h2
  simp only [List.reverse_nil, List.nil_append] at h3
  by_cases hValPure : vc.isValStoreFree
  · simp only [hValPure, ↓reduceIte] at h3 ⊢
    exact hApplyFacts (apply_denoteVcBindersChain h3 hBinders)
  · simp only [hValPure, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
    intro v_target hTarget
    exact hApplyFacts (apply_denoteVcBindersChain (h3 v_target) hBinders) hTarget

private def samplePosDef : DefEntry :=
  { ty := .arrow [.num] .bool
    body := .lam [.num] (.primApp .numGt [.bvar 0, .lit (.num (.exact 0 1))]) }

private def samplePosDynDef : DynExpr :=
  .lam 1 (.primApp .numGt [.bvar 0, .lit (.num (.exact 0 1))])

private def sampleExplicit42Vc : GeneratedVcItem :=
  buildGeneratedVcItem [] #[] #[samplePosDef] (fun i => i == 0) 0 [] 0 [] [] .num
    (.lit (.num (.exact 42 1)))
    (.app (.gvar 0) [.bvar 0])
    .num

theorem sampleExplicit42Vc_denote_defeq :
    sampleExplicit42Vc.CastSafeProp =
      EvalPureTrue [] [samplePosDynDef]
        (.let_ (.lit (.num (.exact 42 1))) (.app (.gvar 0) [.bvar 0])) :=
  rfl

private def sampleGuardPosThenVc : GeneratedVcItem :=
  buildGeneratedVcItem [] #[] #[samplePosDef] (fun i => i == 0) 1 [] 0
    [{ isUserBinder := true, rawName := some (PString.ofString "x"), isPolyOrRef := false, predSpec := .num, letRhs? := none }]
    [.ifCond true (.primApp .numGt [.bvar 0, .lit (.num (.exact 0 1))])]
    .num
    (.bvar 0)
    (.app (.gvar 0) [.bvar 0])
    .num

theorem sampleGuardPosThenVc_denote_defeq :
    sampleGuardPosThenVc.CastSafeProp =
      (∀ v0_x : DynExpr,
        ValNum v0_x →
        EvalPureTrue [] [samplePosDynDef] (.primApp .numGt [v0_x, .lit (.num (.exact 0 1))]) →
        EvalPureTrue [] [samplePosDynDef] (.let_ v0_x (.app (.gvar 0) [.bvar 0]))) :=
  rfl

end StaticPyretVerify
