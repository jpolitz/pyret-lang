import StaticPyret

namespace StaticPyretVerify

open StaticPyret

inductive PureRed (Δ : Adts) (D : Defs) : Nat → Expr → Nat → Expr → Prop where
  | refl (alloc : Nat) (e : Expr) : PureRed Δ D alloc e alloc e
  | head {alloc alloc1 alloc2 : Nat} {e e1 e2 : Expr} :
      isVal e = false →
      (∀ σ : Store, stepFn Δ D σ alloc e = some (σ, alloc1, .step e1)) →
      PureRed Δ D alloc1 e1 alloc2 e2 →
      PureRed Δ D alloc e alloc2 e2

theorem PureRed.trans {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat} {e0 e1 e2 : Expr}
    (h1 : PureRed Δ D a0 e0 a1 e1) (h2 : PureRed Δ D a1 e1 a2 e2) :
    PureRed Δ D a0 e0 a2 e2 := by
  induction h1 with
  | refl => exact h2
  | head hnv hstep _ ih => exact .head hnv hstep (ih h2)

theorem PureRed.single {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e0 e1 : Expr}
    (hnv : isVal e0 = false)
    (hstep : ∀ σ : Store, stepFn Δ D σ a0 e0 = some (σ, a1, .step e1)) :
    PureRed Δ D a0 e0 a1 e1 :=
  .head hnv hstep (.refl a1 e1)

theorem PureRed.to_evalSteps {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e v : Expr}
    (h : PureRed Δ D a0 e a1 v) (hv : isVal v = true) :
    ∃ fuel : Nat, ∀ σ : Store, evalSteps fuel Δ D σ a0 e = .val σ v := by
  induction h with
  | refl alloc e0 =>
    exact ⟨0, fun σ => by simp [evalSteps, hv]⟩
  | head hnv hstep _ ih =>
    obtain ⟨fuel, hfuel⟩ := ih hv
    refine ⟨fuel + 1, fun σ => ?_⟩
    simp [evalSteps, hnv, hstep σ, hfuel σ]

theorem PureRed.val_inv {Δ : Adts} {D : Defs} {a0 a1 : Nat} {v e' : Expr}
    (hv : isVal v = true) (h : PureRed Δ D a0 v a1 e') :
    a1 = a0 ∧ e' = v := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | head hnv _ _ => rw [hv] at hnv; cases hnv

theorem PureRed.det_val {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat} {e v1 v2 : Expr}
    (h1 : PureRed Δ D a0 e a1 v1) (hv1 : isVal v1 = true)
    (h2 : PureRed Δ D a0 e a2 v2) (hv2 : isVal v2 = true) :
    a1 = a2 ∧ v1 = v2 := by
  induction h1 generalizing a2 v2 with
  | refl alloc e0 =>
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

def EvalPureVal (Δ : Adts) (D : Defs) (e : Expr) (P : Expr → Prop) : Prop :=
  ∀ alloc : Nat, ∃ alloc' v, isVal v = true ∧ PureRed Δ D alloc e alloc' v ∧ P v

def EvalPureEq (Δ : Adts) (D : Defs) (e v : Expr) : Prop :=
  isVal v = true ∧ ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' v

def EvalPureTrue (Δ : Adts) (D : Defs) (e : Expr) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool true))

def EvalPureFalse (Δ : Adts) (D : Defs) (e : Expr) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool false))

def EvalPureBool (Δ : Adts) (D : Defs) (e : Expr) (b : Bool) : Prop :=
  ∀ alloc : Nat, ∃ alloc', PureRed Δ D alloc e alloc' (.lit (.bool b))

theorem EvalPureTrue.to_evalSteps {Δ : Adts} {D : Defs} {e : Expr}
    (h : EvalPureTrue Δ D e) (alloc : Nat) :
    ∃ fuel : Nat, ∀ σ : Store, evalSteps fuel Δ D σ alloc e = .val σ (.lit (.bool true)) := by
  obtain ⟨alloc', hred⟩ := h alloc
  exact PureRed.to_evalSteps hred rfl

theorem EvalPureTrue.not_false {Δ : Adts} {D : Defs} {e : Expr}
    (ht : EvalPureTrue Δ D e) (hf : EvalPureFalse Δ D e) : False := by
  obtain ⟨a1, h1⟩ := ht 0
  obtain ⟨a2, h2⟩ := hf 0
  have ⟨_, heq⟩ := PureRed.det_val h1 rfl h2 rfl
  cases heq

inductive ValNum : Expr → Prop where
  | mk (n : NumVal) : ValNum (.lit (.num n))

inductive ValExactNum : Expr → Prop where
  | mk (n : Int) (d : Nat) : ValExactNum (.lit (.num (.exact n d)))

inductive ValStr : Expr → Prop where
  | mk (s : PString) : ValStr (.lit (.str s))

inductive ValBool : Expr → Prop where
  | mk (b : Bool) : ValBool (.lit (.bool b))

inductive ValNothing : Expr → Prop where
  | mk : ValNothing (.lit .nothing)

inductive ValList (adtId : Nat) (elemTy : Ty) (P : Expr → Prop) : Expr → Prop where
  | empty (aid : Nat) :
      ValList adtId elemTy P (.adtCtor adtId 0 [elemTy] (some aid) [])
  | link (aid : Nat) {h t : Expr} :
      P h →
      ValList adtId elemTy P t →
      ValList adtId elemTy P (.adtCtor adtId 1 [elemTy] (some aid) [h, t])

theorem ValNum.isVal {v : Expr} (h : ValNum v) : isVal v = true := by
  cases h; rfl

theorem ValExactNum.isVal {v : Expr} (h : ValExactNum v) : isVal v = true := by
  cases h; rfl

theorem ValExactNum.toValNum {v : Expr} (h : ValExactNum v) : ValNum v := by
  cases h with | mk n d => exact .mk (.exact n d)

theorem ValStr.isVal {v : Expr} (h : ValStr v) : isVal v = true := by
  cases h; rfl

theorem ValBool.isVal {v : Expr} (h : ValBool v) : isVal v = true := by
  cases h; rfl

theorem ValNothing.isVal {v : Expr} (h : ValNothing v) : isVal v = true := by
  cases h; rfl

theorem ValList.isVal {adtId : Nat} {elemTy : Ty} {P : Expr → Prop}
    (hP : ∀ x, P x → isVal x = true) {v : Expr} (h : ValList adtId elemTy P v) :
    isVal v = true := by
  induction h with
  | empty _ => rfl
  | link _ hh _ iht =>
    simp [StaticPyret.isVal, StaticPyret.isValList, hP _ hh, iht]

def HasDirectField (k : PString) (P : Expr → Prop) (r : Expr) : Prop :=
  isVal r = true ∧
  ∃ (aid : Nat) (vfs : List (PString × Expr)) (fv : Expr),
    r = .record (some aid) vfs ∧
    isValFields vfs = true ∧
    lookupFieldExpr vfs k = some fv ∧
    (match fv with | .methVal _ _ => false | _ => true) = true ∧
    P fv

theorem PureRed.getFieldDirect_of_hasDirectField {Δ : Adts} {D : Defs}
    {k : PString} {P : Expr → Prop} {r : Expr}
    (h : HasDirectField k P r) :
    ∃ fv, P fv ∧ ∀ a0 : Nat, PureRed Δ D a0 (.getFieldDirect r k) a0 fv := by
  rcases h with ⟨hrv, aid, vfs, fv, rfl, hvfs, hlook, hnm, hP⟩
  refine ⟨fv, hP, fun a0 => ?_⟩
  refine PureRed.single rfl (fun σ => ?_)
  simp only [stepFn, hrv, hvfs, hlook, ↓reduceIte]
  cases fv <;> simp at hnm ⊢

theorem PureRed.congr_if_cond {Δ : Adts} {D : Defs} {a0 a1 : Nat} {c c' t e : Expr}
    (h : PureRed Δ D a0 c a1 c') :
    PureRed Δ D a0 (.if_ c t e) a1 (.if_ c' t e) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.if_true {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat} {c t e v : Expr}
    (hc : PureRed Δ D a0 c a1 (.lit (.bool true)))
    (ht : PureRed Δ D a1 t a2 v) :
    PureRed Δ D a0 (.if_ c t e) a2 v := by
  refine (PureRed.congr_if_cond hc).trans ?_
  refine .head rfl (fun σ => ?_) ht
  simp [stepFn, isVal]

theorem PureRed.if_false {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat} {c t e v : Expr}
    (hc : PureRed Δ D a0 c a1 (.lit (.bool false)))
    (he : PureRed Δ D a1 e a2 v) :
    PureRed Δ D a0 (.if_ c t e) a2 v := by
  refine (PureRed.congr_if_cond hc).trans ?_
  refine .head rfl (fun σ => ?_) he
  simp [stepFn, isVal]

theorem PureRed.congr_let_val {Δ : Adts} {D : Defs} {a0 a1 : Nat} {ty : Ty} {v v' body : Expr}
    (h : PureRed Δ D a0 v a1 v') :
    PureRed Δ D a0 (.let_ ty v body) a1 (.let_ ty v' body) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.let_val {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat} {ty : Ty} {e1 v1 body v : Expr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isVal v1 = true)
    (h2 : PureRed Δ D a1 (substList Δ [v1] body) a2 v) :
    PureRed Δ D a0 (.let_ ty e1 body) a2 v := by
  refine (PureRed.congr_let_val h1).trans ?_
  refine .head rfl (fun σ => ?_) h2
  simp [stepFn, hv1]

theorem PureRed.congr_sub {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e e' : Expr} {ty : Ty}
    (h : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.sub e ty) a1 (.sub e' ty) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.sub_val {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e v : Expr} {ty : Ty}
    (h : PureRed Δ D a0 e a1 v) (hv : isVal v = true) :
    PureRed Δ D a0 (.sub e ty) a1 v := by
  refine (PureRed.congr_sub h).trans ?_
  exact PureRed.single rfl (fun σ => by simp [stepFn, hv])

theorem PureRed.gvar_step {Δ : Adts} {D : Defs} {a0 : Nat} {idx : Nat} {d : DefEntry}
    (hd : D[idx]? = some d) :
    PureRed Δ D a0 (.gvar idx) a0 d.body :=
  PureRed.single rfl (fun σ => by simp [stepFn, hd])

theorem PureRed.congr_tyApp {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e e' : Expr} {argTy : Ty}
    (h : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.tyApp e argTy) a1 (.tyApp e' argTy) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.tyApp_tyLam {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e body : Expr} {argTy : Ty}
    (h : PureRed Δ D a0 e a1 (.tyLam body)) :
    PureRed Δ D a0 (.tyApp e argTy) a1 (substTyExpr0 argTy body) := by
  refine (PureRed.congr_tyApp h).trans ?_
  exact PureRed.single rfl (fun σ => by simp [stepFn, isVal])

theorem PureRed.congr_app_fn {Δ : Adts} {D : Defs} {a0 a1 : Nat} {fn fn' : Expr} {args : List Expr}
    (h : PureRed Δ D a0 fn a1 fn') :
    PureRed Δ D a0 (.app fn args) a1 (.app fn' args) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.congr_app1_arg {Δ : Adts} {D : Defs} {a0 a1 : Nat} {fn e1 e1' : Expr}
    (hfn : isVal fn = true) (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.app fn [e1]) a1 (.app fn [e1']) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hfn, hnv, hstep σ]

theorem PureRed.congr_app2_arg1 {Δ : Adts} {D : Defs} {a0 a1 : Nat} {fn e1 e1' e2 : Expr}
    (hfn : isVal fn = true) (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.app fn [e1, e2]) a1 (.app fn [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hfn, hnv, hstep σ]

theorem PureRed.congr_app2_arg2 {Δ : Adts} {D : Defs} {a0 a1 : Nat} {fn v1 e2 e2' : Expr}
    (hfn : isVal fn = true) (hv1 : isVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.app fn [v1, e2]) a1 (.app fn [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hfn, hv1, hnv, hstep σ]

theorem PureRed.app1_lam {Δ : Adts} {D : Defs} {a0 a1 a2 a3 : Nat}
    {fn body e1 v1 v : Expr} {t1 : Ty}
    (hfn : PureRed Δ D a0 fn a1 (.lam [t1] body))
    (h1 : PureRed Δ D a1 e1 a2 v1) (hv1 : isVal v1 = true)
    (hbody : PureRed Δ D a2 (substList Δ [v1] body) a3 v) :
    PureRed Δ D a0 (.app fn [e1]) a3 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine (PureRed.congr_app1_arg rfl h1).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [stepFn, stepArgList, isVal, hv1]

theorem PureRed.app2_lam {Δ : Adts} {D : Defs} {a0 a1 a2 a3 a4 : Nat}
    {fn body e1 v1 e2 v2 v : Expr} {t1 t2 : Ty}
    (hfn : PureRed Δ D a0 fn a1 (.lam [t1, t2] body))
    (h1 : PureRed Δ D a1 e1 a2 v1) (hv1 : isVal v1 = true)
    (h2 : PureRed Δ D a2 e2 a3 v2) (hv2 : isVal v2 = true)
    (hbody : PureRed Δ D a3 (substList Δ [v1, v2] body) a4 v) :
    PureRed Δ D a0 (.app fn [e1, e2]) a4 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine (PureRed.congr_app2_arg1 rfl h1).trans ?_
  refine (PureRed.congr_app2_arg2 rfl hv1 h2).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [stepFn, stepArgList, isVal, hv1, hv2]

theorem PureRed.adtCtor0 {Δ : Adts} {D : Defs} {a0 : Nat}
    (adtId varIdx : Nat) (tys : List Ty) :
    PureRed Δ D a0 (.adtCtor adtId varIdx tys none []) (a0 + 1) (.adtCtor adtId varIdx tys (some a0) []) :=
  PureRed.single rfl (fun σ => by simp [stepFn, stepArgList])

theorem PureRed.congr_adtCtor2_arg1 {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {adtId varIdx : Nat} {tys : List Ty} {e1 e1' e2 : Expr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.adtCtor adtId varIdx tys none [e1, e2]) a1 (.adtCtor adtId varIdx tys none [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hnv, hstep σ]

theorem PureRed.congr_adtCtor2_arg2 {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {adtId varIdx : Nat} {tys : List Ty} {v1 e2 e2' : Expr}
    (hv1 : isVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.adtCtor adtId varIdx tys none [v1, e2]) a1 (.adtCtor adtId varIdx tys none [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hv1, hnv, hstep σ]

theorem PureRed.adtCtor2 {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat}
    {adtId varIdx : Nat} {tys : List Ty} {e1 v1 e2 v2 : Expr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isVal v1 = true)
    (h2 : PureRed Δ D a1 e2 a2 v2) (hv2 : isVal v2 = true) :
    PureRed Δ D a0 (.adtCtor adtId varIdx tys none [e1, e2]) (a2 + 1) (.adtCtor adtId varIdx tys (some a2) [v1, v2]) := by
  refine (PureRed.congr_adtCtor2_arg1 h1).trans ?_
  refine (PureRed.congr_adtCtor2_arg2 hv1 h2).trans ?_
  exact PureRed.single rfl (fun σ => by simp [stepFn, stepArgList, hv1, hv2])

theorem PureRed.congr_cases_scrut {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {adtId : Nat} {tyArgs : List Ty} {retTy : Ty} {s s' : Expr}
    {branches : List (Nat × Expr)} {elseBr : Option Expr}
    (h : PureRed Δ D a0 s a1 s') :
    PureRed Δ D a0 (.cases_ adtId tyArgs retTy s branches elseBr) a1 (.cases_ adtId tyArgs retTy s' branches elseBr) := by
  induction h with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hnv, hstep σ]

theorem PureRed.cases_match {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat}
    {adtId sAdtId varIdx aid : Nat} {tyArgs cTys : List Ty} {retTy : Ty}
    {scrut body v : Expr} {vs : List Expr}
    {branches : List (Nat × Expr)} {elseBr : Option Expr}
    (hs : PureRed Δ D a0 scrut a1 (.adtCtor sAdtId varIdx cTys (some aid) vs))
    (hvs : isValList vs = true)
    (hbr : findCasesBranch branches varIdx = some body)
    (hbody : PureRed Δ D a1 (substList Δ vs body) a2 v) :
    PureRed Δ D a0 (.cases_ adtId tyArgs retTy scrut branches elseBr) a2 v := by
  refine (PureRed.congr_cases_scrut hs).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [stepFn, isVal, hvs, hbr]

theorem PureRed.record2_vals {Δ : Adts} {D : Defs} {a0 : Nat}
    {k1 k2 : PString} {v1 v2 : Expr}
    (hv1 : isVal v1 = true) (hv2 : isVal v2 = true) :
    PureRed Δ D a0 (.record none [(k1, v1), (k2, v2)]) (a0 + 1) (.record (some a0) [(k1, v1), (k2, v2)]) :=
  PureRed.single rfl (fun σ => by simp [stepFn, stepFieldList, hv1, hv2])

theorem PureRed.getFieldDirect_record2_fst {Δ : Adts} {D : Defs} {a0 aid : Nat}
    {k1 k2 : PString} {v1 v2 : Expr}
    (hv1 : isVal v1 = true) (hv2 : isVal v2 = true)
    (hnm1 : (match v1 with | .methVal _ _ => false | _ => true) = true) :
    PureRed Δ D a0 (.getFieldDirect (.record (some aid) [(k1, v1), (k2, v2)]) k1) a0 v1 := by
  refine PureRed.single rfl (fun σ => ?_)
  simp only [stepFn, isVal, isValFields, lookupFieldExpr, hv1, hv2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases v1 <;> simp at hnm1 ⊢

theorem PureRed.getFieldDirect_record2_snd {Δ : Adts} {D : Defs} {a0 aid : Nat}
    {k1 k2 : PString} {v1 v2 : Expr}
    (hne : (k1 == k2) = false)
    (hv1 : isVal v1 = true) (hv2 : isVal v2 = true)
    (hnm2 : (match v2 with | .methVal _ _ => false | _ => true) = true) :
    PureRed Δ D a0 (.getFieldDirect (.record (some aid) [(k1, v1), (k2, v2)]) k2) a0 v2 := by
  refine PureRed.single rfl (fun σ => ?_)
  simp only [stepFn, isVal, isValFields, lookupFieldExpr, hne, hv1, hv2, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  cases v2 <;> simp at hnm2 ⊢

theorem PureRed.congr_prim1 {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {p : Prim} {e1 e1' : Expr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.primApp p [e1]) a1 (.primApp p [e1']) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hnv, hstep σ]

theorem PureRed.congr_prim2_arg1 {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {p : Prim} {e1 e1' e2 : Expr}
    (h1 : PureRed Δ D a0 e1 a1 e1') :
    PureRed Δ D a0 (.primApp p [e1, e2]) a1 (.primApp p [e1', e2]) := by
  induction h1 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hnv, hstep σ]

theorem PureRed.congr_prim2_arg2 {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {p : Prim} {v1 e2 e2' : Expr}
    (hv1 : isVal v1 = true) (h2 : PureRed Δ D a0 e2 a1 e2') :
    PureRed Δ D a0 (.primApp p [v1, e2]) a1 (.primApp p [v1, e2']) := by
  induction h2 with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, stepArgList, hv1, hnv, hstep σ]

theorem PureRed.prim1_val {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {p : Prim} {e1 v1 out : Expr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isVal v1 = true)
    (hδ : ∀ σ : Store, δ_step Δ σ p [v1] = some (.ok out)) :
    PureRed Δ D a0 (.primApp p [e1]) a1 out := by
  refine (PureRed.congr_prim1 h1).trans ?_
  exact PureRed.single rfl (fun σ => by simp [stepFn, stepArgList, hv1, hδ σ])

theorem PureRed.prim2_val {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat}
    {p : Prim} {e1 v1 e2 v2 out : Expr}
    (h1 : PureRed Δ D a0 e1 a1 v1) (hv1 : isVal v1 = true)
    (h2 : PureRed Δ D a1 e2 a2 v2) (hv2 : isVal v2 = true)
    (hδ : ∀ σ : Store, δ_step Δ σ p [v1, v2] = some (.ok out)) :
    PureRed Δ D a0 (.primApp p [e1, e2]) a2 out := by
  refine (PureRed.congr_prim2_arg1 h1).trans ?_
  refine (PureRed.congr_prim2_arg2 hv1 h2).trans ?_
  exact PureRed.single rfl (fun σ => by simp [stepFn, stepArgList, hv1, hv2, hδ σ])

theorem PureRed.refineCheck_pass {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat}
    {ty : Ty} {valExpr v predFn failExpr : Expr}
    (hval : PureRed Δ D a0 valExpr a1 v) (hv : isVal v = true)
    (hpred : PureRed Δ D a1 (.app (substList Δ [v] predFn) [v]) a2 (.lit (.bool true))) :
    PureRed Δ D a0 (.let_ ty valExpr (.if_ (.app predFn [.bvar 0]) (.bvar 0) failExpr)) a2 v := by
  refine PureRed.let_val hval hv ?_
  change PureRed Δ D a1 (.if_ (.app (substList Δ [v] predFn) [v]) v (substList Δ [v] failExpr)) a2 v
  exact PureRed.if_true hpred (.refl a2 v)

def exactRatPair (n : Int) (d : Nat) : Int × Nat :=
  match mkExact n d with
  | .exact m q => (m, if q == 0 then 1 else q)
  | .rough _ => (0, 1)

theorem exactRatPair_pos (n : Int) (d : Nat) : 0 < (exactRatPair n d).2 := by
  unfold exactRatPair
  cases mkExact n d with
  | rough _ => simp
  | exact m q =>
    cases q <;> simp

theorem exactRatPair_intPos (n : Int) (d : Nat) : (0 : Int) < Int.ofNat (exactRatPair n d).2 := by
  exact Int.ofNat_lt.mpr (exactRatPair_pos n d)

theorem delta_numLe_exact (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 ≤
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2))))) :=
  rfl

theorem delta_numLe_any_total (Δ : Adts) (n1 n2 : NumVal) :
    ∃ b : Bool, ∀ σ : Store,
      δ_step Δ σ .numLe [.lit (.num n1), .lit (.num n2)] = some (.ok (.lit (.bool b))) := by
  cases n1 <;> cases n2 <;> exact ⟨_, fun _ => rfl⟩

theorem evalPureTrue_numIsRational_iff {Δ : Adts} {D : Defs} {v : Expr}
    (hv : ValNum v) :
    EvalPureTrue Δ D (.primApp .numIsRational [v]) ↔ ValExactNum v := by
  cases hv with
  | mk nv =>
    cases nv with
    | exact n d =>
      constructor
      · intro _; exact .mk n d
      · intro _; intro a0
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

theorem evalPureTrue_numLe_exact_refl (Δ : Adts) (D : Defs) (n : Int) (d : Nat) :
    EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n d)), .lit (.num (.exact n d))]) := by
  intro a0
  refine ⟨a0, PureRed.prim2_val (.refl a0 _) rfl (.refl a0 _) rfl (fun σ => ?_)⟩
  rw [delta_numLe_exact]
  have hle : (exactRatPair n d).1 * Int.ofNat (exactRatPair n d).2 ≤
             (exactRatPair n d).1 * Int.ofNat (exactRatPair n d).2 := Int.le_refl _
  rw [decide_eq_true hle]

theorem evalPureFalse_numLe_exact_connex {Δ : Adts} {D : Defs}
    {n1 : Int} {d1 : Nat} {n2 : Int} {d2 : Nat}
    (h : EvalPureFalse Δ D (.primApp .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))])) :
    EvalPureTrue Δ D (.primApp .numLe [.lit (.num (.exact n2 d2)), .lit (.num (.exact n1 d1))]) := by
  obtain ⟨af, hredf⟩ := h 0
  have hstep0 : ∃ b, (∀ σ, δ_step Δ σ .numLe [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] = some (.ok (.lit (.bool b)))) :=
    delta_numLe_any_total Δ (.exact n1 d1) (.exact n2 d2)
  obtain ⟨b, hb⟩ := hstep0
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

theorem evalPureTrue_numLe_exact_trans {Δ : Adts} {D : Defs}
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

theorem evalPureTrue_and_split {Δ : Adts} {D : Defs} {c1 c2 : Expr}
    (hdet1 : ∃ b1, ∀ a0, PureRed Δ D a0 c1 a0 (.lit (.bool b1)))
    (h : EvalPureTrue Δ D (.if_ c1 c2 (.lit (.bool false)))) :
    EvalPureTrue Δ D c1 ∧ EvalPureTrue Δ D c2 := by
  obtain ⟨b1, hb1⟩ := hdet1
  cases b1 with
  | true =>
    refine ⟨fun a0 => ⟨a0, hb1 a0⟩, ?_⟩
    intro a0
    have splitIf : ∀ {ax ay : Nat} {ex : Expr},
        PureRed Δ D ax (.if_ (.lit (.bool true)) c2 (.lit (.bool false))) ay ex →
        isVal ex = true →
        PureRed Δ D ax c2 ay ex := by
      intro ax ay ex hr hv
      cases hr with
      | refl => cases hv
      | head _ hst hrest =>
        have hs := hst []
        simp [stepFn, isVal] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact hrest
    have walkPrefix : ∀ {p0 p1 pf : Nat} {x0 vt : Expr},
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
          simp [stepFn, hnv, s1] at s2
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
  have hd' : 0 < d' := by
    cases d <;> simp [d']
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
  have hd : (0 : Int) < Int.ofNat (if d == 0 then 1 else d) := by
    cases d <;> simp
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

theorem delta_numLt_exact (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numLt [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 <
       (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2))))) :=
  rfl

theorem delta_numGt_exact (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numGt [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some (.ok (.lit (.bool (decide
      ((exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2 <
       (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2))))) :=
  rfl

theorem delta_numAdd_exact_raw (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numAdd [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n1 == 0 then (Except.ok (.exact n2 d2) : Except DynErr NumVal)
           else if n2 == 0 then Except.ok (.exact n1 d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 +
              (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => Expr.lit (Lit.num v))) :=
  rfl

theorem delta_numSub_exact_raw (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numSub [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n1 == 0 then (Except.ok (mkExact (-n2) d2) : Except DynErr NumVal)
           else if n2 == 0 then Except.ok (.exact n1 d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2 -
              (exactRatPair n2 d2).1 * Int.ofNat (exactRatPair n1 d1).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => Expr.lit (Lit.num v))) :=
  rfl

theorem delta_numMul_exact_raw (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numMul [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if (n1 == 0) || (n2 == 0) then (Except.ok (mkExact 0 1) : Except DynErr NumVal)
           else if exactRatPair n1 d1 == (1, 1) then Except.ok (.exact n2 d2)
           else if exactRatPair n2 d2 == (1, 1) then Except.ok (.exact n1 d1)
           else if exactRatPair n1 d1 == (-1, 1) then Except.ok (mkExact (-n2) d2)
           else if exactRatPair n2 d2 == (-1, 1) then Except.ok (mkExact (-n1) d1)
           else Except.ok (mkExact
             ((exactRatPair n1 d1).1 * (exactRatPair n2 d2).1)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).2))).map (fun v => Expr.lit (Lit.num v))) :=
  rfl

theorem delta_numDiv_exact_raw (Δ : Adts) (σ : Store) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    δ_step Δ σ .numDiv [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
    some ((if n2 == 0 then (Except.error .divByZero : Except DynErr NumVal)
           else if n1 == 0 then Except.ok (mkExact 0 1)
           else Except.ok (mkExact
             ((if (exactRatPair n2 d2).1 < 0 then -1 else 1) * (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2)
             ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).1.natAbs))).map (fun v => Expr.lit (Lit.num v))) :=
  rfl

theorem evalPureTrue_bool_prim2_iff {Δ : Adts} {D : Defs} {p : Prim} {e1 e2 : Expr} {P : Prop} [Decidable P]
    (hv1 : isVal e1 = true) (hv2 : isVal e2 = true)
    (hδ : ∀ σ : Store, δ_step Δ σ p [e1, e2] = some (.ok (.lit (.bool (decide P))))) :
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

theorem evalPureFalse_bool_prim2_iff {Δ : Adts} {D : Defs} {p : Prim} {e1 e2 : Expr} {P : Prop} [Decidable P]
    (hv1 : isVal e1 = true) (hv2 : isVal e2 = true)
    (hδ : ∀ σ : Store, δ_step Δ σ p [e1, e2] = some (.ok (.lit (.bool (decide P))))) :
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
      (∀ σ : Store, δ_step Δ σ .numAdd [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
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
      (∀ σ : Store, δ_step Δ σ .numSub [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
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
      ∀ σ : Store, δ_step Δ σ .numMul [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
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
      ∀ σ : Store, δ_step Δ σ .numDiv [.lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2))] =
        some (.ok (.lit (.num (.exact n3 d3)))) := by
  have hnz2 : (n2 == 0) = false := beq_eq_false_iff_ne.mpr hne
  cases hz1 : n1 == 0
  · obtain ⟨m3, q3, hmk3, _, _⟩ := mkExact_exists_exact
      ((if (exactRatPair n2 d2).1 < 0 then -1 else 1) * (exactRatPair n1 d1).1 * Int.ofNat (exactRatPair n2 d2).2)
      ((exactRatPair n1 d1).2 * (exactRatPair n2 d2).1.natAbs)
    exact ⟨m3, q3, fun σ => by rw [delta_numDiv_exact_raw, hnz2, hz1]; simp only [Bool.false_eq_true, ↓reduceIte, hmk3]; rfl⟩
  · exact ⟨0, 1, fun σ => by rw [delta_numDiv_exact_raw, hnz2, hz1]; rfl⟩

theorem PureRed.record_vals {Δ : Adts} {D : Defs} {a0 : Nat}
    {vfs : List (PString × Expr)} (hvfs : isValFields vfs = true) :
    PureRed Δ D a0 (.record none vfs) (a0 + 1) (.record (some a0) vfs) := by
  refine PureRed.single rfl (fun σ => ?_)
  have hstep : stepFieldList Δ D σ a0 vfs = .allVals := by
    induction vfs with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [isValFields, Bool.and_eq_true] at hvfs
      simp [stepFieldList, hvfs.1, ih hvfs.2]
  simp [stepFn, hstep]

theorem PureRed.congr_record_field {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {pre : List (PString × Expr)} {k : PString} {e e' : Expr} {post : List (PString × Expr)}
    (hpre : isValFields pre = true)
    (hred : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.record none (pre ++ (k, e) :: post)) a1 (.record none (pre ++ (k, e') :: post)) := by
  have hstepPre : ∀ (σ σ' : Store) (ax ay : Nat) (x x' : Expr),
      isVal x = false →
      stepFn Δ D σ ax x = some (σ', ay, StepOutcome.step x') →
      stepFieldList Δ D σ ax (pre ++ (k, x) :: post) = .stepped σ' ay pre k x' post := by
    intro σ σ' ax ay x x' hnv hst
    induction pre with
    | nil => simp [stepFieldList, hnv, hst]
    | cons kv rest ih =>
      rcases kv with ⟨fk, fv⟩
      simp only [isValFields, Bool.and_eq_true] at hpre
      simp [stepFieldList, hpre.1, ih hpre.2]
  induction hred with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hstepPre σ σ _ _ _ _ hnv (hstep σ)]

theorem PureRed.congr_app_args {Δ : Adts} {D : Defs} {a0 a1 : Nat}
    {fn : Expr} (hfn : isVal fn = true)
    {pre : List Expr} {e e' : Expr} {post : List Expr}
    (hpre : isValList pre = true)
    (hred : PureRed Δ D a0 e a1 e') :
    PureRed Δ D a0 (.app fn (pre ++ e :: post)) a1 (.app fn (pre ++ e' :: post)) := by
  have hstepPre : ∀ (σ σ' : Store) (ax ay : Nat) (x x' : Expr),
      isVal x = false →
      stepFn Δ D σ ax x = some (σ', ay, StepOutcome.step x') →
      stepArgList Δ D σ ax (pre ++ x :: post) = .stepped σ' ay pre x' post := by
    intro σ σ' ax ay x x' hnv hst
    induction pre with
    | nil => simp [stepArgList, hnv, hst]
    | cons p ps ih =>
      simp only [isValList, Bool.and_eq_true] at hpre
      simp [stepArgList, hpre.1, ih hpre.2]
  induction hred with
  | refl => exact .refl _ _
  | head hnv hstep _ ih =>
    refine .head rfl (fun σ => ?_) ih
    simp [stepFn, hfn, hstepPre σ σ _ _ _ _ hnv (hstep σ)]

theorem stepArgList_allVals (Δ : Adts) (D : Defs) (σ : Store) (a1 : Nat)
    {vs : List Expr} (hvs : isValList vs = true) :
    stepArgList Δ D σ a1 vs = .allVals := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [isValList, Bool.and_eq_true] at hvs
    simp [stepArgList, hvs.1, ih hvs.2]

theorem PureRed.app_vals_lam {Δ : Adts} {D : Defs} {a0 a1 a2 : Nat}
    {fn body v : Expr} {ps : List Ty} {vs : List Expr}
    (hfn : PureRed Δ D a0 fn a1 (.lam ps body))
    (hvs : isValList vs = true)
    (hlen : vs.length = ps.length)
    (hbody : PureRed Δ D a1 (substList Δ vs body) a2 v) :
    PureRed Δ D a0 (.app fn vs) a2 v := by
  refine (PureRed.congr_app_fn hfn).trans ?_
  refine .head rfl (fun σ => ?_) hbody
  simp [stepFn, isVal, stepArgList_allVals Δ D σ a1 hvs, hlen]

end StaticPyretVerify
